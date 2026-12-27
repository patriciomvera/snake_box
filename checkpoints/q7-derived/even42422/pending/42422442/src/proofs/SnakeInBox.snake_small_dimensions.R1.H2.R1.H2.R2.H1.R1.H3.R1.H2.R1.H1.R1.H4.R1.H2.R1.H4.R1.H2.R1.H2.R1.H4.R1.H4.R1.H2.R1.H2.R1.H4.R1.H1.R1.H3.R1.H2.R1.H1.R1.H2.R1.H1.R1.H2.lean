import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s39838 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293515) (lf 1153003977374351372) (lf 57349)) (node (lf 8486285992611741450374) (lf 15033720928) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 48933703852041) (lf 9371765739143089799212) (lf 48933703852041) (lf 48933703852041)) (node (lf 132506789388489) (lf 1130537656284774412) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 92368171745412) (lf 3219847) (lf 8781478922788425629716) (lf 92368171745412)) (node (lf 1433647) (lf 8855247889082935050268) (lf 1433647) (lf 1433647)) (node (lf 7584096337) (lf 9298167915131978907694) (lf 7584096337) (lf 7584096337)) (node (lf 17114718439) (lf 1130531060825522212) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161207443) (lf 1134993975838007326) (lf 1153040262869221412) (lf 14161207443)) (node (lf 1098979476296204436) (lf 9371729702649489375262) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1810587) (lf 9298167919530025418806) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 17180876870) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606860) (lf 13087703092) (lf 140751984590928) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 7896017203845363302440) (lf 4228309023) (lf 4228309023)) (node (lf 1990885) (lf 131956428636256) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 675614716265152520) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3359063) (lf 1071933684510752780) (lf 1597587)) (node (lf 7046766629) (lf 16912769148) (lf 7046766629) (lf 7046766629)) (node (lf 5167996939) (lf 9298122878036193493036) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 1062934733740933134) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263563) (lf 878288799225069596) (lf 9076536757075279380502) (lf 1946263563)) (node (lf 131403384938639) (lf 9298077833243826683932) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762089264516544363790356) (lf 9298059832039456702516) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 1044926383417786406) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 810733704834072708) (lf 13087604776) (lf 1153049059096592422) (lf 810733704834072708)) (node (lf 135802102669463) (lf 900806792530427934) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820749) (lf 1144024264971288648) (lf 6241820749) (lf 6241820749)) (node (lf 2089211) (lf 1130537661385048152) (lf 2089211) (lf 2089211))) (node (node (lf 1302685) (lf 918844288233209928) (lf 1153055660595642472) (lf 1302685)) (node (lf 2105535) (lf 9371846801737359360040) (lf 2105535) (lf 2105535)) (node (lf 7852597349) (lf 1130485978969063432) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 8560036922513145774088) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3473761) (lf 7231862345302922264590) (lf 13221568645)) (node (lf 128104447385737) (lf 6641584557038233780252) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947140) (lf 8264952088618760306734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873069) (lf 1130533258775068692) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828892453707914) (lf 1008913529384468508) (lf 1153040261929697302) (lf 918828892453707914)) (node (lf 1369155862459154472) (lf 131951865233436) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 999917878962176150) (lf 8855446060660679245876) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 16577880275) (lf 1130533261190987832) (lf 16577880275) (lf 16577880275))) (node (node (lf 819742003734659206) (lf 1080971124496269356) (lf 1153051259327840312) (lf 819742003734659206)) (node (lf 3825639465) (lf 9371909846634584522782) (lf 3825639465) (lf 3825639465)) (node (lf 6510338079) (lf 9298122895628379537484) (lf 6510338079) (lf 6510338079)) (node (lf 14093884496544902529118) (lf 140753864188020) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 88255274378863047984037892) (lf 1008918473160097859) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943859833552900) (lf 9371909852132142661672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547845) (lf 1130531058946473992) (lf 16443547845) (lf 16443547845)) (node (lf 3309863) (lf 1044909887320539144) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 972855590743834638) (lf 4764917767)) (node (lf 1417261) (lf 8264916049926136627228) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 8855355985369596788782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855504637150434525356) (lf 1130537656955863062) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5435940877) (lf 900806791725080606) (lf 882795691616272420) (lf 5435940877)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034163414) (lf 8265060179407863906358) (lf 15034163414) (lf 15034163414)) (node (lf 139104664461493) (lf 1130537660042870852) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1261056275651919880) (lf 11677491246) (lf 1153049061109858372) (lf 1261056275651919880)) (node (lf 1466539) (lf 94569274638376) (lf 1466539) (lf 1466539)) (node (lf 1585320401457348696) (lf 15033172052) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224686305) (lf 5460875831733246869512) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 30239724216359) (lf 688195) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166964805) (lf 95669054717996) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577798375) (lf 747682759690207244) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 1153055654153191432) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 7231952416195958210572) (lf 1138821)) (node (lf 2751782949) (lf 1135030259721961539) (lf 2751782949) (lf 2751782949)) (node (lf 128107668906181) (lf 8265060173910305767468) (lf 128107668906181) (lf 128107668906181)) (node (lf 1080992019110461640) (lf 738675560569667598) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 109962438189190) (lf 3441021) (lf 1153029266679037972) (lf 109962438189190)) (node (lf 3154436111) (lf 7527091322972686172188) (lf 3154436111) (lf 3154436111)) (node (lf 102158438002440724053245970) (lf 9372026949020989390894) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 9372026984762366017710) (lf 1130538757407031332) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329107) (lf 1144021518340046878) (lf 7969822193439333613606) (lf 1946329107)) (node (lf 65424767508503) (lf 8264952079822667284510) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 9372026953419035902006) (lf 1826971) (lf 1826971)) (node (lf 135805189939383) (lf 127553751547984) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 1144013269854871604) (lf 1071986461069115472) (lf 14832345229)) (node (lf 8523341855) (lf 7527091329569755938856) (lf 8523341855) (lf 8523341855)) (node (lf 1990887) (lf 139653010145376) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 6125057697579801018376) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 9076770938758344933388) (lf 1409359877)) (node (lf 3825541129) (lf 17047249022) (lf 3825541129) (lf 3825541129)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 68727060930667) (lf 1130538755930636302) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5167751181) (lf 783712101566103580) (lf 828744800177422358) (lf 5167751181)) (node (lf 1071952929991475342) (lf 1080949679992766492) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 48934106488855) (lf 112162266251316) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303419347177) (lf 1071947981182058534) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691175955) (lf 783720904101576748) (lf 1153029269094957112) (lf 3691175955)) (node (lf 105015642742935) (lf 7896125284738862252062) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241755165) (lf 131954818023496) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 1130533264412213352) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 15033680028) (lf 963880284506996808) (lf 15033680028) (lf 15033680028)) (node (lf 565315) (lf 9298077839840896450600) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1130494775062216712) (lf 7315693637) (lf 7315693637)) (node (lf 3440927) (lf 7969822176946659196936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3162467) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 1044928033423917192) (lf 756690504942682140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939107644646129676) (lf 7527091332868290822190) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104396091621) (lf 140754333892628) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2080497675) (lf 10940022812) (lf 1153056754604359702) (lf 2080497675)) (node (lf 12282405043) (lf 139648446742556) (lf 12282405043) (lf 12282405043)) (node (lf 1108007568553951382) (lf 131953475846196) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2007157) (lf 140754334187576) (lf 2007157) (lf 2007157))) (node (node (lf 963870386419851398) (lf 1144021519279570988) (lf 1044942872669372484) (lf 963870386419851398)) (node (lf 12416622761) (lf 131951999451166) (lf 12416622761) (lf 12416622761)) (node (lf 15101321431) (lf 9371954907919625748556) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953199) (lf 5460866824533992112136) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 95119098552453) (lf 13691805772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878649893058) (lf 9371954888128416448552) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1892455) (lf 1130534357481406472) (lf 1892455) (lf 1892455)) (node (lf 3178801) (lf 140746615734280) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 9076770939857856561166) (lf 11208302727)) (node (lf 7315234829) (lf 9371720694350722990108) (lf 7315234829) (lf 7315234829)) (node (lf 15973728458) (lf 963865983540953134) (lf 15973728458) (lf 15973728458)) (node (lf 69826438324271) (lf 140754333909014) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 106505) (lf 86867056287774) (lf 1153029267752779812) (lf 106505)) (node (lf 134702591025331) (lf 94568603549726) (lf 134702591025331) (lf 134702591025331)) (node (lf 778333) (lf 9371864823832450269238) (lf 778333) (lf 778333)) (node (lf 134706416615604) (lf 10402529350) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 237595) (lf 1135014320159031342) (lf 129749620490310) (lf 237595)) (node (lf 2056363) (lf 6715398561528040243240) (lf 2056363) (lf 2056363)) (node (lf 15101321433) (lf 16912449620) (lf 15101321433) (lf 15101321433)) (node (lf 1157564759124345056) (lf 7969633025762309292040) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 88859811120685952352403462) (lf 138551552344148) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 7527082324569524437036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 1130511268005314572) (lf 16577781927) (lf 16577781927)) (node (lf 3293509) (lf 639588118269378572) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 882782498147827724) (lf 1138823)) (node (lf 3825541159) (lf 1144037463741677664) (lf 3825541159) (lf 3825541159)) (node (lf 127557845983428) (lf 963864884029325356) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992018976014504) (lf 1130504671069667342) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9597722763) (lf 3359103) (lf 1098959680724140052) (lf 9597722763)) (node (lf 25841409253391) (lf 109961632350236) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089988771729391762) (lf 7379517383576880857140) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584211053) (lf 1130504672680280102) (lf 7584211053) (lf 7584211053))) (node (node (lf 46732801187861) (lf 900827139132686376) (lf 91264834388006) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9371756724247253647390) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 918844280784126024) (lf 2056395) (lf 2056395)) (node (lf 1112522164304265398) (lf 130852286480464) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 963877534855512118) (lf 140753998102608) (lf 10551816850382935736334)) (node (lf 2089151) (lf 9297978760649094119464) (lf 2089151) (lf 2089151)) (node (lf 1925315) (lf 9372081028500401651824) (lf 1925315) (lf 1925315)) (node (lf 3178773) (lf 7969732104954111623176) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 6789068429939049660430) (lf 2483134469)) (node (lf 101716168335525) (lf 6198817663272125448220) (lf 101716168335525) (lf 101716168335525)) (node (lf 1679437) (lf 9372026947921477763116) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130504671472320532) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 900805692213452828) (lf 1153022669743390742) (lf 112711552835723)) (node (lf 385069) (lf 8265105201110486532124) (lf 385069) (lf 385069)) (node (lf 103367511432038939215151126) (lf 12080283700) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753663541484) (lf 140754334040102) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 972878680488017976) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9371864810638310735902) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 963882476215369804) (lf 15101304989) (lf 15101304989)) (node (lf 114852565098911132447113276) (lf 140754334580840) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 417827) (lf 13422362691) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1080956277062533160) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1130511267736879112) (lf 6778560549) (lf 6778560549)) (node (lf 3178789) (lf 1153022668803866632) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1153011674090078222) (lf 1006706695)) (node (lf 1400875) (lf 92369446043676) (lf 1400875) (lf 1400875)) (node (lf 130306960629957) (lf 100067235512366) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 1130511268676403222) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745222795) (lf 1135014318951071772) (lf 7969741127546529169444) (lf 11745222795)) (node (lf 16308953267) (lf 7527028273677414498334) (lf 16308953267) (lf 16308953267)) (node (lf 5973401685) (lf 139650057355316) (lf 5973401685) (lf 5973401685)) (node (lf 68727329300565) (lf 138001863278660) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3825393673) (lf 918829992434565166) (lf 1062957271447371844) (lf 3825393673)) (node (lf 1007677) (lf 139648580960286) (lf 1007677) (lf 1007677)) (node (lf 17114587351) (lf 138552156323916) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 7231754255613330292744) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99517413499013) (lf 1144026463994478659) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 138549740404776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 1130538755527983112) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 1071931485487497224) (lf 3424567) (lf 3424567)))) (node (node (node (lf 747680011046158471) (lf 3482023) (lf 675621313334919188) (lf 747680011046158471)) (node (lf 130303739125925) (lf 783712102706954268) (lf 130303739125925) (lf 130303739125925)) (node (lf 15973728398) (lf 1144009971320127534) (lf 15973728398) (lf 15973728398)) (node (lf 132507192090799) (lf 882795697320525860) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225023080049508360) (lf 1008895937332641822) (lf 140748494782500) (lf 1225023080049508360)) (node (lf 101716973625493) (lf 6715398556030482104350) (lf 101716973625493) (lf 101716973625493)) (node (lf 778323) (lf 1135007169977679926) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 127553751547974) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1286299) (lf 918833290969448500) (lf 140751984590918) (lf 1286299)) (node (lf 4094074909) (lf 7895990182247599030312) (lf 4094074909) (lf 4094074909)) (node (lf 17248821465) (lf 123159664394326) (lf 17248821465) (lf 17248821465)) (node (lf 3219847) (lf 666607517010395144) (lf 3219847) (lf 3219847))) (node (node (lf 100616656707719) (lf 1080981571400237142) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 9297969755648862617644) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960349040680) (lf 137998105182220) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293511) (lf 7969660049559096819724) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3391829) (lf 140746884169740) (lf 1204363)) (node (lf 57728185999399) (lf 1135039055815114819) (lf 57728185999399) (lf 57728185999399)) (node (lf 127557845983368) (lf 1144008871808499756) (lf 127557845983368) (lf 127557845983368)) (node (lf 109412288176133265261412394) (lf 137998239318030) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624270987) (lf 3473791) (lf 1153049057888632852) (lf 13624270987)) (node (lf 131403384971431) (lf 7896125283639350624284) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 7896107282434980642868) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 137999849930790) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 810733704834072708) (lf 92364614426664) (lf 1044926379995037734) (lf 810733704834072708)) (node (lf 105015777091751) (lf 100066161770526) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321749) (lf 9371864833728054919240) (lf 6510321749) (lf 6510321749)) (node (lf 1024123) (lf 17181139024) (lf 1024123) (lf 1024123))) (node (node (lf 10671546511) (lf 1135014320695902262) (lf 8781713147352444665944) (lf 10671546511)) (node (lf 12819226783) (lf 7896107275837910876200) (lf 12819226783) (lf 12819226783)) (node (lf 1597603) (lf 1130480481410842632) (lf 1597603) (lf 1597603)) (node (lf 3375389) (lf 6789149491433807593480) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 9076473702282449567758) (lf 4630814725)) (node (lf 128105521160359) (lf 8264852999531353325596) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162629) (lf 6715425586424339398702) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630956) (lf 137998642053140) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112711552966797) (lf 85767544659996) (lf 1062931982679932950) (lf 112711552966797)) (node (lf 925743) (lf 8855446047466539712540) (lf 925743) (lf 925743)) (node (lf 122610110881943) (lf 8855401024664405458996) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986913395) (lf 138001057972280) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 1008913530458210348) (lf 1107986671322398776) (lf 100615985488007)) (node (lf 9076653868811560468630) (lf 1144001175227105310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1135030266232406172) (lf 1144026463994544204) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153060609606975708) (lf 140754334613612) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1466531) (lf 1144024264971190339) (lf 1466531) (lf 1466531)) (node (lf 46734412161093) (lf 8265105207707556298792) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 137997836746760) (lf 15638241445) (lf 15638241445)) (node (lf 3309861) (lf 8560172030501967134728) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3309929) (lf 7969822180245194080270) (lf 1543626759)) (node (lf 15772000427) (lf 6641602571436743295004) (lf 15772000427) (lf 15772000427)) (node (lf 1062970472097464516) (lf 109962840309806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 130307497500845) (lf 1044920335768289302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11745353871) (lf 878296495940796446) (lf 828752496758816804) (lf 11745353871)) (node (lf 64325255864371) (lf 92369580261406) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973385289) (lf 109963377180726) (lf 5973385289) (lf 5973385289)) (node (lf 13724936101522781667380) (lf 1130531062973005892) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5972860937) (lf 1008901984982138926) (lf 8560262135479863541828) (lf 5972860937)) (node (lf 1564851) (lf 7527046293573482151976) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 1080981565829988436) (lf 17114587295) (lf 17114587295)) (node (lf 17249067261) (lf 8559919828922833928200) (lf 17249067261) (lf 17249067261))) (node (node (lf 8412490009117514285188) (lf 123158389325908) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821732469624815622) (lf 783720898799976492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 698139315498287116) (lf 7986798663) (lf 7986798663)) (node (lf 3440955) (lf 8781623031379431981064) (lf 3440955) (lf 3440955)))) (node (node (node (lf 598025) (lf 3252619) (lf 738671708118220820) (lf 598025)) (node (lf 129753983303844) (lf 95667980976156) (lf 129753983303844) (lf 129753983303844)) (node (lf 6510223437) (lf 9298122879135705120814) (lf 6510223437) (lf 6510223437)) (node (lf 140203907735727) (lf 90170356006948) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 1071946878650286116) (lf 10134659219)) (node (lf 828761849185206420) (lf 8264925058224903012382) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827037) (lf 117659958689846) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 138004682096710) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 1008905283517022260) (lf 1044953867785797712) (lf 1286173)) (node (lf 8389107741) (lf 9371729708147047514152) (lf 8389107741) (lf 8389107741)) (node (lf 942187) (lf 9298239994716249522262) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 1153002877594271752) (lf 3350935) (lf 3350935))) (node (node (lf 127005338427527) (lf 1135024766928781398) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745221) (lf 819749695819005996) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960214593576) (lf 1130531059214909452) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457353) (lf 675616915288408076) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 548871) (lf 3391821) (lf 738667309400621068) (lf 548871)) (node (lf 8486322021408760414342) (lf 15033172035) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729796874249) (lf 109962706092076) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388457) (lf 140747891376140) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 109960357789828) (lf 3375485) (lf 9002839851673342902292) (lf 109960357789828)) (node (lf 3154468903) (lf 98966515908636) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078755400) (lf 9371954891426951331886) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773452463) (lf 1062939682415673380) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14161436819) (lf 1135014319085289502) (lf 1153049058962374692) (lf 14161436819)) (node (lf 1499191) (lf 6715425577628246376478) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 9371954895824997842998) (lf 1827027) (lf 1827027)) (node (lf 140204310323415) (lf 17181925446) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 85837127663780156267462668) (lf 1135006073083625524) (lf 1062977062656868432) (lf 85837127663780156267462668)) (node (lf 8523341879) (lf 8264952085320225423400) (lf 8523341879) (lf 8523341879)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163)) (node (lf 3383707) (lf 7969669054559328321544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 1098955282677628940) (lf 7158066364012550996100)) (node (lf 31338833158153) (lf 16912449603) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328511995280900106) (lf 9371909854331165917228) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040943787) (lf 1071941932995690510) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489035) (lf 774708756574732316) (lf 747680006213517334) (lf 5167489035)) (node (lf 131404458745999) (lf 9371864809538799108124) (lf 131404458745999) (lf 131404458745999)) (node (lf 102762974726248130400632852) (lf 9371846808334429126708) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1130531060959739942) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 98966516703364) (lf 1135014319756378152) (lf 882806687403638840) (lf 98966516703364)) (node (lf 100617327796375) (lf 109961766567966) (lf 100617327796375) (lf 100617327796375)) (node (lf 8389369941) (lf 8855401035659521736776) (lf 8389369941) (lf 8389369941)) (node (lf 2056435) (lf 1130538760896692312) (lf 2056435) (lf 2056435))) (node (node (lf 15100797085) (lf 109956800512067) (lf 1153056760107286632) (lf 15100797085)) (node (lf 2105529) (lf 918826688598081576) (lf 2105529) (lf 2105529)) (node (lf 7047258181) (lf 738675560167014408) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 1153012773199069192) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 738668408912248846) (lf 10000375941)) (node (lf 128105521160329) (lf 6715371533333206204444) (lf 128105521160329) (lf 128105521160329)) (node (lf 100344237589254090412032012) (lf 98967723868206) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 1130537656821645332) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7527046286980775231620) (lf 1080953531236483100) (lf 1153049058022850582) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9298239962830412316700) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571222) (lf 123157382692916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880243) (lf 1130534360702631992) (lf 16577880243) (lf 16577880243))) (node (node (lf 963857191810515078) (lf 11544059948) (lf 1153052358839484472) (lf 963857191810515078)) (node (lf 12416639157) (lf 8855446048566051340318) (lf 12416639157) (lf 12416639157)) (node (lf 8523604055) (lf 9371909871923351961676) (lf 8523604055) (lf 8523604055)) (node (lf 14093884496544902529086) (lf 140754334679156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 1080976068271767619) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 8855446054063609479208) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 1062934733338279944) (lf 16443547813) (lf 16443547813)) (node (lf 3326247) (lf 1062924286098456584) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 1044913185855504398) (lf 4765048839)) (node (lf 3020251173) (lf 8855211860285916020764) (lf 3020251173) (lf 3020251173)) (node (lf 1062970472097415308) (lf 112161863598126) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9298226494919463764140) (lf 1107970730551590934) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 122889) (lf 918823944785068062) (lf 882795692287361060) (lf 122889)) (node (lf 93089501971846011145191444) (lf 774706002963824670) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14564376776) (lf 8855355989767643299894) (lf 14564376776) (lf 14564376776)) (node (lf 138554908754148) (lf 1130538759554515012) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1261056277933637652) (lf 13087653934) (lf 1153051260133146692) (lf 1261056277933637652)) (node (lf 1466523) (lf 9297933724652820332584) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348688) (lf 16107044948) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249050865) (lf 6789041405042750504968) (lf 17249050865) (lf 17249050865))) (node (node (lf 88859811120685952419553314) (lf 1597524) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 9297942734051098345516) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 828747552983023628) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 1153056753664835592) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3539277) (lf 828739302619283468) (lf 1204357)) (node (lf 31338833174565) (lf 1135030264486920288) (lf 31338833174565) (lf 31338833174565)) (node (lf 119310502109321) (lf 112161729380396) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461608) (lf 738668412469018638) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 109962438189188) (lf 3473789) (lf 140747421040660) (lf 109962438189188)) (node (lf 7449468967) (lf 8264961085922410414108) (lf 7449468967) (lf 7449468967)) (node (lf 16309215443) (lf 138550143057966) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 140748495478820) (lf 1974385) (lf 1974385))) (node (node (lf 3557007381) (lf 878296496611885096) (lf 8560118003799113007142) (lf 3557007381)) (node (lf 65424633258007) (lf 8855247890182446678046) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 138550679928886) (lf 1728715) (lf 1728715)) (node (lf 1144050111280365782) (lf 138004279394384) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 121506572181645) (lf 900827140072210486) (lf 140753326932048) (lf 121506572181645)) (node (lf 1564855) (lf 7896026211044618059816) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 9372081019704308629600) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 6789140484234552836104) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 1153040261258608652) (lf 2483101701)) (node (lf 7046897705) (lf 1144052854756982908) (lf 7046897705) (lf 7046897705)) (node (lf 1925323) (lf 9371954890327439704108) (lf 1925323) (lf 1925323)) (node (lf 68726792478797) (lf 140754333843470) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 42334217805837) (lf 878297595318222876) (lf 7969822184643240591382) (lf 42334217805837)) (node (lf 1071961176664260750) (lf 10469670940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65427317907527) (lf 9298077846437966217268) (lf 65427317907527) (lf 65427317907527)) (node (lf 1153054011731837160) (lf 1130534359494672422) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 3691241495) (lf 878297596391964716) (lf 101160439038008) (lf 3691241495)) (node (lf 135802505322663) (lf 8855355976573503766558) (lf 135802505322663) (lf 135802505322663)) (node (lf 8389369885) (lf 138551887888456) (lf 8389369885) (lf 8389369885)) (node (lf 14020088513050675347516) (lf 1130534363923857512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 303139) (lf 1080973869248479299) (lf 303139) (lf 303139)) (node (lf 581699) (lf 9371864816135868874792) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 828747552714588168) (lf 7315693605) (lf 7315693605)) (node (lf 3473695) (lf 8560117987306438590472) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3195235) (lf 8707601871202370748430) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 7895963154052764991516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 100344827939109294114897932) (lf 819750795330633774) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823949) (lf 1130493676490096662) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154370575) (lf 10469531676) (lf 6789149506826970382372) (lf 3154370575)) (node (lf 12148170899) (lf 9372080982320913285148) (lf 12148170899) (lf 12148170899)) (node (lf 1777753) (lf 9298239976024551850036) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 107762541969476) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1543675913) (lf 810743601377476654) (lf 140750642266180) (lf 1543675913)) (node (lf 101717040857256) (lf 9298239963929923944478) (lf 101717040857256) (lf 101717040857256)) (node (lf 1843423) (lf 131955086458956) (lf 1843423) (lf 1843423)) (node (lf 141304358953183) (lf 5534653800828964536328) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 125905692598437) (lf 1135019267223158860) (lf 125905692598437) (lf 125905692598437)) (node (lf 918844288368394372) (lf 131952670539816) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449944167) (lf 1098963530357309448) (lf 7449944167) (lf 7449944167)) (node (lf 3424565) (lf 972852292208951304) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 1153040261392826382) (lf 10134610055)) (node (lf 59926403915789) (lf 6641611578635998052380) (lf 59926403915789) (lf 59926403915789)) (node (lf 14899822734) (lf 1008901980485746734) (lf 14899822734) (lf 14899822734)) (node (lf 69826438291503) (lf 747687708499165220) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5435924489) (lf 107212987596830) (lf 90165322760228) (lf 5435924489)) (node (lf 99517816152213) (lf 9297933719155262193694) (lf 99517816152213) (lf 99517816152213)) (node (lf 761939) (lf 1008906378532257846) (lf 761939) (lf 761939)) (node (lf 1135041812513980596) (lf 16844980294) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 253979) (lf 1144009973803499566) (lf 130849266335814) (lf 253979)) (node (lf 2056347) (lf 7379481348182792060968) (lf 2056347) (lf 2056347)) (node (lf 17248821471) (lf 17046683732) (lf 17248821471) (lf 17248821471)) (node (lf 3162371) (lf 1152999579059339272) (lf 3162371) (lf 3162371))) (node (node (lf 100617059377319) (lf 139646433132611) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 8264952087519248678956) (lf 44535120453641) (lf 44535120453641)) (node (lf 1108016365787996326) (lf 85221546967052) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342661) (lf 7969633027961332547596) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 7969876222341210996748) (lf 1204359)) (node (lf 2751782921) (lf 16107044931) (lf 2751782921) (lf 2751782921)) (node (lf 118760746287240) (lf 1080958476085788716) (lf 118760746287240) (lf 118760746287240)) (node (lf 1925227) (lf 882790748645785614) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3383707) (lf 140747421122580) (lf 11476770955)) (node (lf 61026049777679) (lf 9298059818845317169180) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 8264961099116549947444) (lf 64327135158341) (lf 64327135158341)) (node (lf 62129856913489) (lf 882796796832153638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 83418980840616371454885892) (lf 918826688060915747) (lf 1044926379994955814) (lf 83418980840616371454885892)) (node (lf 93696104730988573316399126) (lf 7527091324072197799966) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1663131) (lf 8855355999663247949896) (lf 1663131) (lf 1663131)) (node (lf 1144050110474928310) (lf 138004682096720) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960965571011592206) (lf 1008906383028650038) (lf 8707908156658962727000) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 9371765736944066543656) (lf 12819292335) (lf 12819292335)) (node (lf 1925283) (lf 139654889193596) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 8560027915313891016712) (lf 3375385) (lf 3375385)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 666610815545278478) (lf 4630618117)) (node (lf 92919941079177) (lf 6346391615862070296604) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921925) (lf 138550008840236) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 1130511268542185492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95118293049477) (lf 900827138327379996) (lf 1153029266813255702) (lf 95118293049477)) (node (lf 7583686701) (lf 8855401011470265925660) (lf 7583686701) (lf 7583686701)) (node (lf 103367511432038389123694614) (lf 1135006070466052148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 140753663541480) (lf 1130511270958104632) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 100615985488019) (lf 918828887084392492) (lf 1044936275599687736) (lf 100615985488019)) (node (lf 9076653869361651925142) (lf 1080950779504394270) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353229) (lf 1080976068271833164) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 1071986464089030764) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1351843) (lf 13423370312) (lf 1351843) (lf 1351843)) (node (lf 1663171) (lf 11274977320) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 85221278531592) (lf 15906709733) (lf 15906709733)) (node (lf 3195173) (lf 882780298453483528) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543577607) (lf 3178857) (lf 747675608838094862) (lf 1543577607)) (node (lf 3154485291) (lf 9297915703657241051164) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 9297978763947629002798) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 137998776188950) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96217938911367) (lf 1144003926019784732) (lf 8560036937906308562980) (lf 96217938911367)) (node (lf 16308920467) (lf 756691604454309918) (lf 16308920467) (lf 16308920467)) (node (lf 6510288983) (lf 9372080995515052818484) (lf 6510288983) (lf 6510288983)) (node (lf 68727329300533) (lf 972885282054144068) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5972877321) (lf 918841538044854318) (lf 1071964470836330564) (lf 5972877321)) (node (lf 516147) (lf 9372080983420424912926) (lf 516147) (lf 516147)) (node (lf 14967038111) (lf 139651667968076) (lf 14967038111) (lf 14967038111)) (node (lf 9408965512754617893054) (lf 630578719320277000) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229502117) (lf 1144026468625399884) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027736550504451858498) (lf 139649252048936) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7986864231) (lf 140747891343368) (lf 7986864231) (lf 7986864231)) (node (lf 3506487) (lf 1098953083654373384) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3195253) (lf 7969669061156398088212) (lf 1122313)) (node (lf 130303739125901) (lf 7895990175650529263644) (lf 130303739125901) (lf 130303739125901)) (node (lf 130856783528078) (lf 8265105211006091182126) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194343) (lf 1130511269615927332) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 1008893184392585246) (lf 972867685371740196) (lf 1204243)) (node (lf 134702591025317) (lf 7527055295275178770462) (lf 134702591025317) (lf 134702591025317)) (node (lf 778315) (lf 1144014369366638646) (lf 778315) (lf 778315)) (node (lf 69826975260727) (lf 138004279394374) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1302683) (lf 918841538447507508) (lf 140753058463814) (lf 1302683)) (node (lf 8389107765) (lf 8264925063722461151272) (lf 8389107765) (lf 8389107765)) (node (lf 1153045214564942040) (lf 9298167937122211463254) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293443) (lf 7969660047360073564168) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 14362001475) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 9371756731943835041836) (lf 48933703852101) (lf 48933703852101)) (node (lf 108807456308923179341512744) (lf 972862741059141644) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3342663) (lf 8707529812508821061644) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335435) (lf 3424597) (lf 972854491232206860) (lf 1335435)) (node (lf 57727112241161) (lf 1135039060579942512) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044953874296242312) (lf 8265105209906579554348) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 85221681266702) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3506559) (lf 1153052356423565332) (lf 13624500363)) (node (lf 131403384971407) (lf 8265060165114212745244) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045637) (lf 8265042163909842763828) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584194665) (lf 91269867634726) (lf 7584194665) (lf 7584194665))) (node (node (lf 85771907383428) (lf 107213658685480) (lf 1062940778772955174) (lf 85771907383428)) (node (lf 135802505339063) (lf 9297978755151535980574) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321741) (lf 963880277192114248) (lf 6510321741) (lf 6510321741)) (node (lf 1040507) (lf 17181925456) (lf 1040507) (lf 1040507))) (node (node (lf 14966579351) (lf 1144014371850010678) (lf 1153051261475323992) (lf 14966579351)) (node (lf 17114325167) (lf 8855337967672552390696) (lf 17114325167) (lf 17114325167)) (node (lf 8929278100447367282850) (lf 1130481580922486792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 747672309632122888) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 1153003977508569102) (lf 9463472261)) (node (lf 128104447402121) (lf 8855148809891132719132) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 7527082325669036064814) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016382146554406048989228) (lf 1130522263658627092) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774704907278172292) (lf 107212853379100) (lf 1107967979624726550) (lf 774704907278172292)) (node (lf 368681) (lf 123155772080156) (lf 368681) (lf 368681)) (node (lf 135804250415255) (lf 117659824472116) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577896691) (lf 1130522266074546232) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 1080958476085461027) (lf 140749837041720) (lf 118208171532423)) (node (lf 1515577) (lf 8855401012569777553438) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 8265105227498765598796) (lf 1826911) (lf 1826911)) (node (lf 1153060609606910172) (lf 1130538762373087342) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1351717) (lf 1144024269602144328) (lf 1351717) (lf 1351717)) (node (lf 42336097181701) (lf 8855401018067335692328) (lf 42336097181701) (lf 42336097181701)) (node (lf 16443613413) (lf 972862740790706184) (lf 16443613413) (lf 16443613413)) (node (lf 3326245) (lf 1153029265873731592) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617368583) (lf 3506539) (lf 1153022669206519822) (lf 2617368583)) (node (lf 11745452171) (lf 7527046286976412385308) (lf 11745452171) (lf 11745452171)) (node (lf 990904631520952460) (lf 918829987132964910) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127393965) (lf 1130531059885998102) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 783715955963707422) (lf 8560118002699601379364) (lf 783713206178758790)) (node (lf 31339638464533) (lf 9371702681051725103134) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288969) (lf 9298059833138968330294) (lf 6510288969) (lf 6510288969)) (node (lf 13724904574675183108148) (lf 1062957274601717828) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5973155861) (lf 1008913530592428078) (lf 8707836088069808390212) (lf 5973155861)) (node (lf 1564843) (lf 774711500521963560) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 14362001492) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 9002641686692668473352) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 8412526037914533249156) (lf 131948912214083) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027736550504384708614) (lf 7895990184446622285868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1130484879725854732) (lf 7986798631) (lf 7986798631)) (node (lf 3506491) (lf 1153040260990173192) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4899282953) (lf 3309943) (lf 828743700665794580) (lf 4899282953)) (node (lf 129753983303820) (lf 9297942725255005323292) (lf 129753983303820) (lf 129753983303820)) (node (lf 7583965261) (lf 9371909855430677545006) (lf 7583965261) (lf 7583965261)) (node (lf 16175194287) (lf 137999715794980) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 10603487262) (lf 1098968476817162276) (lf 12013707411)) (node (lf 1098979476296319140) (lf 8855220868584682405918) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810643) (lf 9371909859828724056118) (lf 1810643) (lf 1810643)) (node (lf 13798700558169410289718) (lf 138005084799046) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478020865789331144716) (lf 1008905279020490804) (lf 1062968266563715152) (lf 10478020865789331144716)) (node (lf 11658900734476825231388) (lf 7379508369780556333096) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 106994141370981130044981282) (lf 9372026971011221946454) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3416479) (lf 6124994647185017716744) (lf 3416479) (lf 3416479))) (node (node (lf 127005875298439) (lf 1144031961552699459) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933166948361) (lf 8264961094718503436332) (lf 48933166948361) (lf 48933166948361)) (node (lf 132506789404873) (lf 1062934733606715404) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162443) (lf 7969669056758351577100) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 738667310071709708) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 15033983072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 918828887621337132) (lf 57730333745161) (lf 57730333745161)) (node (lf 128108474212521) (lf 140754333827084) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 900812293645844612) (lf 3391869) (lf 1153022669609173012) (lf 900812293645844612)) (node (lf 7449468971) (lf 9297969746852769595420) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 131953073193006) (lf 1728595) (lf 1728595)) (node (lf 16040911023) (lf 1130533259848810532) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 1144003926154002462) (lf 1153051257985663012) (lf 7748434236364146507923)) (node (lf 31339772698647) (lf 7379508364282998194206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 131953610063926) (lf 1827019) (lf 1827019)) (node (lf 140204310323383) (lf 118757658394704) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10537312397) (lf 1135006070465912884) (lf 1071984262045827152) (lf 10537312397)) (node (lf 4228243487) (lf 98967321215016) (lf 4228243487) (lf 4228243487)) (node (lf 1876131) (lf 9372026976508780085344) (lf 1876131) (lf 1876131)) (node (lf 3358987) (lf 8707538817509052563464) (lf 3358987) (lf 3358987)))) (node (node (node (lf 1089541) (lf 3424599) (lf 140746884251660) (lf 1089541)) (node (lf 57728185999397) (lf 16913031292) (lf 57728185999397) (lf 57728185999397)) (node (lf 1679563) (lf 8855446056262632734764) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 1130534357884059662) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3020136461) (lf 878296495806578716) (lf 7969741119849947774998) (lf 3020136461)) (node (lf 855780147877691534) (lf 963856087936303132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1761367) (lf 8265060178308352278580) (lf 1761367) (lf 1761367)) (node (lf 141303419363565) (lf 1062940781927301158) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1237015) (lf 1144006675268616232) (lf 7969876246530466807864) (lf 1237015)) (node (lf 135801968418983) (lf 9298059819944828796958) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820701) (lf 117661166649416) (lf 6241820701) (lf 6241820701)) (node (lf 2056427) (lf 140754334449752) (lf 2056427) (lf 2056427))) (node (node (lf 1843359) (lf 109964249694280) (lf 1153055660864077932) (lf 1843359)) (node (lf 17181425848) (lf 8855355982071061905448) (lf 17181425848) (lf 17181425848)) (node (lf 7047258149) (lf 1130493675550572552) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 828737102924939272) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 738668409583337486) (lf 11074117765)) (node (lf 828755251310133384) (lf 7379454319987958022172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 100344827885064449117683724) (lf 9297969756748374245422) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 1130538756333289492) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828892453707908) (lf 1080949679992627228) (lf 1153051257046138902) (lf 918828892453707908)) (node (lf 3691421747) (lf 9372026939125384740892) (lf 3691421747) (lf 3691421747)) (node (lf 1108004270019068054) (lf 9298167918430513791028) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16309182643) (lf 1130537659237564472) (lf 16309182643) (lf 16309182643))) (node (node (lf 963870386419851410) (lf 13087637548) (lf 107757508804676) (lf 963870386419851410)) (node (lf 101717107974313) (lf 123155906297886) (lf 101717107974313) (lf 101717107974313)) (node (lf 6376054815) (lf 123158993305676) (lf 6376054815) (lf 6376054815)) (node (lf 14093884496544902398014) (lf 140754334695542) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274414894044026257412) (lf 1080976073842098252) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 112713432342661) (lf 123156577386536) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 1130533257969762312) (lf 15369543845) (lf 15369543845)) (node (lf 3457325) (lf 1071931485487415304) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3162479) (lf 1098956382189256718) (lf 9597689991)) (node (lf 3020201997) (lf 94568469331996) (lf 3020201997) (lf 3020201997)) (node (lf 16040681615) (lf 9298077843139431333934) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 1130538756467507222) (lf 1957999) (lf 1957999))) (node (node (lf 5435940873) (lf 918821190502998046) (lf 7969876235535350530084) (lf 5435940873)) (node (lf 93091568025198314593337364) (lf 7895981169550786134046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159866687688) (lf 112162400469046) (lf 123159866687688) (lf 123159866687688)) (node (lf 1135041812513980596) (lf 140750642962500) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1261056277933637640) (lf 1135002774548742190) (lf 118753162035270) (lf 1261056277933637640)) (node (lf 2056371) (lf 9371720700947792756776) (lf 2056371) (lf 2056371)) (node (lf 1585320401457315920) (lf 1135039055815114836) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17249050849) (lf 639585918575034376) (lf 17249050849) (lf 17249050849))) (node (node (lf 88859811084653856798556166) (lf 138549404860500) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 9371729710346070769708) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577847527) (lf 1130504670935449612) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 6051171644292049518604) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 7969822179145682452492) (lf 1335429)) (node (lf 22542605918217) (lf 1144037461594194016) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595131529) (lf 9298077842039919706156) (lf 128106595131529) (lf 128106595131529)) (node (lf 1049465172316979368) (lf 747682759824424974) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033271307) (lf 3506557) (lf 972858889278717972) (lf 5033271307)) (node (lf 4228243471) (lf 100066027552796) (lf 4228243471) (lf 4228243471)) (node (lf 14430134419) (lf 139649654702126) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 140754334023716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5704491029) (lf 810740302842593320) (lf 1153022670817132582) (lf 5704491029)) (node (lf 65424633159703) (lf 98966650126366) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 139650191573046) (lf 2056403) (lf 2056403)) (node (lf 1144050111280365750) (lf 129752774836304) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 990878240020267148) (lf 918834390481076278) (lf 140753461166160) (lf 990878240020267148)) (node (lf 1564847) (lf 8264961092519480180776) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 138554572243056) (lf 1892515) (lf 1892515)) (node (lf 3358995) (lf 738665110377365512) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 1153051256375050252) (lf 4630585349)) (node (lf 7046766601) (lf 1144052852273938499) (lf 7046766601) (lf 7046766601)) (node (lf 1663115) (lf 131952938975276) (lf 1663115) (lf 1663115)) (node (lf 68726792478765) (lf 1130485979774369812) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 95118293049483) (lf 810733699330375708) (lf 8707691947592964833302) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 1134992876326518812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426780905495) (lf 1008905279020630068) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153054011731837160) (lf 1130537658029604902) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5838725143) (lf 900814488306475052) (lf 972878680487936056) (lf 5838725143)) (node (lf 135801968320663) (lf 112160789856286) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305037) (lf 139651399532616) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 1130537662458789992) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 319523) (lf 1080973874818842696) (lf 319523) (lf 319523)) (node (lf 614467) (lf 963862685006069800) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1130504670667014152) (lf 7852564549) (lf 7852564549)) (node (lf 3490079) (lf 8707691939896383438856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3228003) (lf 9002749776382260445198) (lf 13221798021)) (node (lf 1044936279962468488) (lf 8264898035527627112476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871749) (lf 7896026214343152943150) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823917) (lf 1130494776001740822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911371) (lf 13087506460) (lf 747687702794911780) (lf 96217938911371)) (node (lf 16308936883) (lf 6420223629252828135454) (lf 16308936883) (lf 16308936883)) (node (lf 53332287348821) (lf 9372026952319524274228) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 138001863196740) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3825393685) (lf 819750800632234030) (lf 972885277557784644) (lf 3825393685)) (node (lf 516157) (lf 9372026940224896368670) (lf 516157) (lf 516157)) (node (lf 17114603743) (lf 9298239989218691383372) (lf 17114603743) (lf 17114603743)) (node (lf 141304358953151) (lf 6124949611188743929864) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99517145063557) (lf 1135019264605519939) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412634141899923931268) (lf 9298239969427482083368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 1130537656016338952) (lf 7986815079) (lf 7986815079)) (node (lf 3359031) (lf 1044909887320621064) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 1153049057485979662) (lf 11208351879)) (node (lf 90673421238057828838834188) (lf 6715398554930970476572) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 15973564558) (lf 1080959575597416494) (lf 15973564558) (lf 15973564558)) (node (lf 13503521126143666995246) (lf 1130494776941264932) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 663565) (lf 963857187447791646) (lf 972867685371658276) (lf 663565)) (node (lf 134702322573477) (lf 9371720695450234617886) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1080963973643927606) (lf 761931) (lf 761931)) (node (lf 138554908639412) (lf 118757658394694) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 221203) (lf 1144009971319988270) (lf 17180524614) (lf 221203)) (node (lf 1126004372394033306) (lf 7527055300772736909352) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15101305049) (lf 1144052852273938516) (lf 15101305049) (lf 15101305049)) (node (lf 3187075) (lf 5534689829625983565832) (lf 3187075) (lf 3187075))) (node (node (lf 96218610196615) (lf 139651063988308) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 8855247897879028072492) (lf 57730333745223) (lf 57730333745223)) (node (lf 1908841) (lf 137998105100300) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1152999579327774732) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 1153029266142167052) (lf 1335431)) (node (lf 7046766631) (lf 16107724912) (lf 7046766631) (lf 7046766631)) (node (lf 127556839309448) (lf 11543412780) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 1130511268139532302) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3408255) (lf 8781623037976501747732) (lf 13624254603)) (node (lf 91277957943849737030778894) (lf 9371846795140289593372) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327403610181) (lf 100067638165556) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 1130511269750145062) (lf 7584211049) (lf 7584211049))) (node (node (lf 99516339626131) (lf 918826693899681832) (lf 140748629000230) (lf 99516339626131)) (node (lf 101717107957927) (lf 819741999237611550) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956932425629850) (lf 112163608428616) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9372058511608756486326) (lf 138005084799056) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399830) (lf 13087719478) (lf 8781695132953935151192) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 7527172394363048755240) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 137999849668635) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8707601867903835865096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 6051207674188580175886) (lf 2483200005)) (node (lf 128104447402149) (lf 7379409283991684235292) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 139649520484396) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792233005) (lf 137998641971220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093893) (lf 918820090991370268) (lf 140747555258390) (lf 112710479093893)) (node (lf 385065) (lf 117658213859356) (lf 385065) (lf 385065)) (node (lf 135804250415315) (lf 1144013269855010868) (lf 135804250415315) (lf 135804250415315)) (node (lf 140753663525096) (lf 138001057890360) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 118208171532435) (lf 918841537910636588) (lf 1062950674377605176) (lf 118208171532435)) (node (lf 9076626847213796245654) (lf 10603888670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 13690896460) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513900345131228) (lf 1130534364192292972) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1368227) (lf 1135017065582231619) (lf 1368227) (lf 1368227)) (node (lf 1728707) (lf 1134999473396285480) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 137997836664840) (lf 16443580645) (lf 16443580645)) (node (lf 3227941) (lf 882780299124572168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2617319431) (lf 3211625) (lf 1153012773601722382) (lf 2617319431)) (node (lf 11745468587) (lf 9371702679952213475356) (lf 11745468587) (lf 11745468587)) (node (lf 130305886822541) (lf 9371765740242601426990) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 137998776270870) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480967) (lf 1144000075715338268) (lf 1153012775078117412) (lf 10671480967)) (node (lf 8929043885775664726162) (lf 8264898036627138740254) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401673) (lf 7527172402059630149686) (lf 5973401673) (lf 5973401673)) (node (lf 68727329169461) (lf 1130522266879852612) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5973155863) (lf 95663149309998) (lf 1098986069003206724) (lf 5973155863)) (node (lf 1007679) (lf 6641602578033813061672) (lf 1007679) (lf 1007679)) (node (lf 2089183) (lf 9372081008709192351820) (lf 2089183) (lf 2089183)) (node (lf 141304359002353) (lf 630578719991365640) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 6641602578041397330052) (lf 117653516222531) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12027664485213765386246) (lf 9372080988917983051816) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 140754333794312) (lf 7449927751) (lf 7449927751)) (node (lf 3359035) (lf 140746615816200) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020807) (lf 3277173) (lf 8707538824106122330132) (lf 4899020807)) (node (lf 130303739076749) (lf 8264925057125391384604) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 8855401021365870575662) (lf 5436448841) (lf 5436448841)) (node (lf 132507192058031) (lf 90170355925028) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1543675923) (lf 1008913529518686238) (lf 1044925280483409956) (lf 1543675923)) (node (lf 134702591025301) (lf 783713202218582046) (lf 134702591025301) (lf 134702591025301)) (node (lf 680011) (lf 8265105215404137693238) (lf 680011) (lf 680011)) (node (lf 65428660084791) (lf 129752774836294) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1269907) (lf 98961684193332) (lf 140753863868486) (lf 1269907)) (node (lf 4094009373) (lf 95668786282536) (lf 4094009373) (lf 4094009373)) (node (lf 843877) (lf 9371954913417183887446) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 8707529810309797806088) (lf 3318163) (lf 3318163))) (node (node (lf 100617059360903) (lf 14362894422) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 7379517379178834346028) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1130522263121756172) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408201) (lf 1153002877862707212) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597579) (lf 3473749) (lf 1044912086343876620) (lf 1597579)) (node (lf 3825541157) (lf 1144046255204073539) (lf 3825541157) (lf 3825541157)) (node (lf 1663051) (lf 8855401020266358947884) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1044920335231418382) (lf 15906726091) (lf 15906726091))) (node (node (lf 7453250302387237781643) (lf 734173611149213724) (lf 1153055654958497812) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 8855355975473992138780) (lf 105015105872015) (lf 105015105872015)) (node (lf 64327135043605) (lf 8855337974269622157364) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 137999850012710) (lf 7584194641) (lf 7584194641))) (node (node (lf 98966516703378) (lf 1008913530189774888) (lf 140748629082150) (lf 98966516703378)) (node (lf 101717107859607) (lf 9371765731446508404766) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389402717) (lf 1080973869248577608) (lf 8389402717) (lf 8389402717)) (node (lf 1007723) (lf 1130531064315183192) (lf 1007723) (lf 1007723))) (node (node (lf 12819095695) (lf 1144014369366499382) (lf 1153056759033544792) (lf 12819095695)) (node (lf 17114325151) (lf 109962437656616) (lf 17114325151) (lf 17114325151)) (node (lf 1876069) (lf 698139315229851656) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 747672310303211528) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 6125057700878335901710) (lf 10000343173)) (node (lf 101716168319113) (lf 86871887822876) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162573) (lf 810743596075876398) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104396091627) (lf 1044920335634071572) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918820095354028164) (lf 963856087936163868) (lf 140747555340310) (lf 918820095354028164)) (node (lf 925741) (lf 9298167905236374257692) (lf 925741) (lf 925741)) (node (lf 135804653068439) (lf 9298122882434240004148) (lf 135804653068439) (lf 135804653068439)) (node (lf 16443662547) (lf 1044936279022436408) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 1080958479508570156) (lf 8560262128882793775160) (lf 118209782210711)) (node (lf 3825655861) (lf 117658348077086) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 8855401037858544992332) (lf 6510338135) (lf 6510338135)) (node (lf 1139548161054703836) (lf 140754334629998) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88253503491431971867082756) (lf 112155823800387) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681079912863791333380) (lf 117659019165736) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1130522262853320712) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 74772159971336) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764852231) (lf 3178861) (lf 1153029266276384782) (lf 4764852231)) (node (lf 15772016811) (lf 774704903452196892) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 7896125293534955274286) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9298240007368016167116) (lf 1130533258909286422) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1006739465) (lf 878297595452440606) (lf 8707691955289546227748) (lf 1006739465)) (node (lf 64325255864357) (lf 6420241643651337650206) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709622509769) (lf 918834385179476022) (lf 123709622509769) (lf 123709622509769)) (node (lf 13724936101521842143284) (lf 1130533261996294212) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5973155849) (lf 1080971124630487086) (lf 9076770969544670511172) (lf 5973155849)) (node (lf 1564827) (lf 7895981175048344272936) (lf 1564827) (lf 1564827)) (node (lf 12986944728738600517712) (lf 1135024762163740756) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067249) (lf 9076428662987640897544) (lf 17249067249) (lf 17249067249))) (node (node (lf 8412526040113556504708) (lf 131954482479188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 8264925065921484406828) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 738675560435449868) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1153049057083326472) (lf 3277117) (lf 3277117)))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 7969822183543728963604) (lf 110512261111943)) (node (lf 1062944631225090188) (lf 9371729701549977747484) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223433) (lf 8855446057362144362542) (lf 6510223433) (lf 6510223433)) (node (lf 17114718443) (lf 1130522264732368932) (lf 17114718443) (lf 17114718443))) (node (node (lf 14161191059) (lf 10603749406) (lf 1107975676206120996) (lf 14161191059)) (node (lf 1098979476296319124) (lf 95668115193886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1810635) (lf 8855446061760190873654) (lf 1810635) (lf 1810635)) (node (lf 140204310421719) (lf 138005219033158) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478164980977407000588) (lf 1008913530995081268) (lf 1098997064119550032) (lf 10478164980977407000588)) (node (lf 1564735) (lf 7527082322370501181480) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 138552827412566) (lf 1892581) (lf 1892581)) (node (lf 3449251) (lf 6789077433839769534472) (lf 3449251) (lf 3449251))) (node (node (lf 6715398561535624495238) (lf 1144031966183538774) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729259970569) (lf 100067101294636) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404841) (lf 1130533258238197772) (lf 132506789404841) (lf 132506789404841)) (node (lf 3244363) (lf 8707538819708075819020) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 1106053) (lf 3457357) (lf 747674509326467084) (lf 1106053)) (node (lf 1384489) (lf 1135030262339436640) (lf 1384489) (lf 1384489)) (node (lf 99135164195684672269221896) (lf 7896125292435443646508) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789159081) (lf 738668406630473742) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 900812293645844612) (lf 3416479) (lf 7969876226739257507860) (lf 900812293645844612)) (node (lf 4228243495) (lf 7379517370382741323804) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 9298239972726016966702) (lf 5839167571) (lf 5839167571)) (node (lf 17114718383) (lf 1130537657895387172) (lf 17114718383) (lf 17114718383))) (node (node (lf 1220629) (lf 1144001175226966046) (lf 828753596270444582) (lf 1220629)) (node (lf 65424767508519) (lf 7527082316872943042590) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 9298239977124063477814) (lf 2056415) (lf 2056415)) (node (lf 140204310192311) (lf 138003205521488) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14832345237) (lf 1144013272338382900) (lf 140753058463824) (lf 14832345237)) (node (lf 8523341871) (lf 7379517376979811090472) (lf 8523341871) (lf 8523341871)) (node (lf 1925351) (lf 138553498501216) (lf 1925351) (lf 1925351)) (node (lf 3490059) (lf 1153003977105915912) (lf 3490059) (lf 3490059)))) (node (node (node (lf 872488965) (lf 3473751) (lf 8707836057283482812428) (lf 872488965)) (node (lf 57727112224777) (lf 17046683715) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772262603) (lf 123156845821996) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130537656418992142) (lf 1941613) (lf 1941613))) (node (node (lf 5167620109) (lf 783715955829489692) (lf 1153012774138593302) (lf 5167620109)) (node (lf 1071961176664260774) (lf 1008892084881096732) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 65426915254343) (lf 8855355988668131672116) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 1130533259983028262) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2080563219) (lf 1144021519011135528) (lf 8707746009480191049784) (lf 2080563219)) (node (lf 135801968418967) (lf 918821191039942686) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369933) (lf 123158724870216) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 1062977065811017832) (lf 2072701) (lf 2072701))) (node (node (lf 1843357) (lf 963880282359513160) (lf 1843357) (lf 1843357)) (node (lf 1597507) (lf 112161460944936) (lf 1597507) (lf 1597507)) (node (lf 7852630117) (lf 747682759421771784) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 828737103596027912) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7969732108252646506510) (lf 13221601413)) (node (lf 1044936279962468516) (lf 7527028272577902870556) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 100344827939109294114947084) (lf 9371756733043346669614) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 140747891441684) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 1080971123422527516) (lf 1153052356557783062) (lf 1171471)) (node (lf 7717969971) (lf 138548935098396) (lf 7717969971) (lf 7717969971)) (node (lf 1108007568621101206) (lf 9371954894725486215220) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 9224480056519836713138) (lf 1130538758749208632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 963870385950048390) (lf 1135014320024813612) (lf 972885277557702724) (lf 963870385950048390)) (node (lf 12416639145) (lf 9298167906335885885470) (lf 12416639145) (lf 12416639145)) (node (lf 8523603999) (lf 9298167931624653324364) (lf 8523603999) (lf 8523603999)) (node (lf 14093884496544365527102) (lf 5239505895649074839560) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99517413531813) (lf 13690830915) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907571875973) (lf 9298167911833444024360) (lf 125907571875973) (lf 125907571875973)) (node (lf 9003074085041038983332) (lf 1071941932593037320) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3457327) (lf 1107960283043250184) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134560903) (lf 3211631) (lf 140747018469390) (lf 10134560903)) (node (lf 7315234853) (lf 9297933718055750565916) (lf 7315234853) (lf 7315234853)) (node (lf 16040845455) (lf 9371864819434403758126) (lf 16040845455) (lf 16040845455)) (node (lf 69826572574767) (lf 140747891458070) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 663567) (lf 918841536971112478) (lf 8560172045895129923620) (lf 663567)) (node (lf 101716973740197) (lf 8855211861385427648542) (lf 101716973740197) (lf 101716973740197)) (node (lf 15034163400) (lf 9298077847537477845046) (lf 15034163400) (lf 15034163400)) (node (lf 138554908754100) (lf 140754334285892) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1261056277933621256) (lf 1135002771931029550) (lf 127550328799302) (lf 1261056277933621256)) (node (lf 1400987) (lf 6641611585233067819048) (lf 1400987) (lf 1400987)) (node (lf 1585320401323098192) (lf 1144046255204073556) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 17248952545) (lf 639585919246123016) (lf 17248952545) (lf 17248952545))) (node (node (lf 88859811120682653817520134) (lf 138546787287107) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 7379508371979579588652) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911015) (lf 882790748511567884) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 6789041407241773760524) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 8707691942095406694412) (lf 1597573)) (node (lf 57727112241189) (lf 1144037459110920259) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 9371864818334892130348) (lf 128107668906121) (lf 128107668906121)) (node (lf 1080992019110232232) (lf 1130494775464869902) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 80396297311661228071944203) (lf 3539325) (lf 1062930883168305172) (lf 80396297311661228071944203)) (node (lf 7449468943) (lf 9297978754052024352796) (lf 7449468943) (lf 7449468943)) (node (lf 16309182611) (lf 9372080992216517935150) (lf 16309182611) (lf 16309182611)) (node (lf 62129856946257) (lf 828753601303609382) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5704687637) (lf 900812289282998307) (lf 882796791798988838) (lf 5704687637)) (node (lf 93694038668630720082395158) (lf 9297969747952281223198) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 9372080996614564446262) (lf 1728667) (lf 1728667)) (node (lf 1144050111280234678) (lf 138004547862608) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1302559) (lf 100061195821110) (lf 140753863868496) (lf 1302559)) (node (lf 1564831) (lf 100066832859176) (lf 1564831) (lf 1564831)) (node (lf 1990891) (lf 139654083887216) (lf 1990891) (lf 1990891)) (node (lf 3391763) (lf 738665111048454152) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 6051198666989325418510) (lf 1409392645)) (node (lf 57728185999369) (lf 1144052856904466556) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772246155) (lf 9298239971626505338924) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930637) (lf 1130493676355878932) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112710479093899) (lf 819740898585133084) (lf 9002839852772854530070) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 1144000075715477532) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 1080962874132299828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507124990184) (lf 1130538757541249062) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5838921751) (lf 900827139401121836) (lf 140749836959800) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 9298077834343338311710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 9372081006510169096264) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050138345532) (lf 1130538761970434152) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 352291) (lf 13423108168) (lf 352291) (lf 352291)) (node (lf 680003) (lf 1008898681950863400) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 882790748243132424) (lf 7852564517) (lf 7852564517)) (node (lf 3522847) (lf 8781478916191355863048) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3260771) (lf 9076536752677232869390) (lf 1105927)) (node (lf 1044936279962452104) (lf 8855193845887406506012) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 112713566560397) (lf 8264961095818015064110) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104396091597) (lf 1130504671606538262) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671480971) (lf 1134992876326379548) (lf 747687703466000420) (lf 10671480971)) (node (lf 12282388627) (lf 7379454321087469649950) (lf 12282388627) (lf 12282388627)) (node (lf 48934106603593) (lf 138550545711156) (lf 48934106603593) (lf 48934106603593)) (node (lf 64329148440629) (lf 107762542051396) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 5972877333) (lf 900827139535339566) (lf 1044942872669454404) (lf 5972877333)) (node (lf 499739) (lf 138549069316126) (lf 499739) (lf 499739)) (node (lf 1827031) (lf 9372026965513663807564) (lf 1827031) (lf 1827031)) (node (lf 9445881521099733975230) (lf 6789032397843495747592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 125906229469349) (lf 1135019269370642508) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026930679425286276) (lf 9372026945722454507560) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047274567) (lf 1107970729612066824) (lf 7047274567) (lf 7047274567)) (node (lf 3408183) (lf 1062924286098538504) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3457393) (lf 6789077440436839301140) (lf 11208417415)) (node (lf 95119232770189) (lf 7527055294175667142684) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783528078) (lf 11677630510) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194347) (lf 1130504672546062372) (lf 16175194347) (lf 16175194347))) (node (node (lf 663561) (lf 963877533244899358) (lf 1044925280483328036) (lf 663561)) (node (lf 134702322573461) (lf 6641611579735509680158) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 12214501430) (lf 1007709) (lf 1007709)) (node (lf 2023543) (lf 138003205521478) (lf 2023543) (lf 2023543))) (node (node (lf 221195) (lf 1144021519413788718) (lf 1044953867785797702) (lf 221195)) (node (lf 4094074925) (lf 783718699776720936) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 8855446079352376918102) (lf 17248821469) (lf 17248821469)) (node (lf 3195139) (lf 6789068426640514777096) (lf 3195139) (lf 3195139))) (node (node (lf 127005338443943) (lf 1080981565829988419) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 98967589650476) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 85221547048972) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3211591) (lf 666609716033650700) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3375445) (lf 76971183226892) (lf 1597575)) (node (lf 31338833174537) (lf 1135039058432458864) (lf 31338833174537) (lf 31338833174537)) (node (lf 1044953874296242312) (lf 1135001672419541036) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960523) (lf 85221681184782) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3441023) (lf 1153040261795479572) (lf 11476787339)) (node (lf 96218744414351) (lf 918820091528314908) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 9371765743541136310324) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584211025) (lf 91269867552806) (lf 7584211025) (lf 7584211025))) (node (node (lf 99516339626117) (lf 918841537642201128) (lf 972868784883367974) (lf 99516339626117)) (node (lf 135802102669491) (lf 8264961087021922041886) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810525) (lf 9298077857433082495048) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 138005219033168) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 1135007169977540662) (lf 1153049062452035672) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 900812290088566824) (lf 17114325175) (lf 17114325175)) (node (lf 1990819) (lf 698134917183275016) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 1153011673687425032) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 6124994650483552600078) (lf 4630683653)) (node (lf 101716168335497) (lf 7526983236581629083676) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132727140421) (lf 9372080991117006307372) (lf 51132727140421) (lf 51132727140421)) (node (lf 110016824881924623630630988) (lf 85222083919892) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112711552835717) (lf 918841536836894748) (lf 972859988790345750) (lf 112711552835717)) (node (lf 7583686697) (lf 9371909845535072895004) (lf 7583686697) (lf 7583686697)) (node (lf 119311441748119) (lf 8265105214304626065460) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 101165472284728) (lf 1990771) (lf 1990771))) (node (node (lf 118209782145171) (lf 94563637682220) (lf 1098979471933440056) (lf 118209782145171)) (node (lf 9076653869361651826838) (lf 1134993975838146590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980353181) (lf 1135019264605585484) (lf 16980353181) (lf 16980353181)) (node (lf 1153060609606975724) (lf 1130537662727225452) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1400995) (lf 1135017070347386952) (lf 1400995) (lf 1400995)) (node (lf 1613893) (lf 1144006672785244200) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 85221278613512) (lf 15638241477) (lf 15638241477)) (node (lf 3260709) (lf 7969876220142187741192) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764803079) (lf 3260777) (lf 828740402130911246) (lf 4764803079)) (node (lf 11611234443) (lf 6420241642551826022428) (lf 11611234443) (lf 11611234443)) (node (lf 130306960629901) (lf 7527172397661583638574) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 1130522263792844822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11745222791) (lf 1144021518205829148) (lf 7231952429390097743908) (lf 11745222791)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 900819986669961270) (lf 6510288981) (lf 6510288981)) (node (lf 13724936101522781798452) (lf 1044942876092203076) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3825377289) (lf 963865983540813870) (lf 140750642348100) (lf 3825377289)) (node (lf 94905178124558540946620442) (lf 7379472340983537303592) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826975) (lf 1008923970718318676) (lf 1826975) (lf 1826975)) (node (lf 141304359002337) (lf 7969624018563054534664) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526040113757855906) (lf 123151745450051) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12027736542807803314182) (lf 7379481350381815316524) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 698136016963354636) (lf 7449927719) (lf 7449927719)) (node (lf 3391803) (lf 8560262102494514708488) (lf 3391803) (lf 3391803)))) (node (node (node (lf 335881) (lf 3309941) (lf 1153003977911222292) (lf 335881)) (node (lf 95119165653132) (lf 8855220867485170778140) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192781) (lf 117659421818926) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114734831) (lf 137999715713060) (lf 17114734831) (lf 17114734831))) (node (node (lf 82814444134824463330082835) (lf 1080950779504255006) (lf 1062939679261327396) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608356753915930) (lf 8855401025763917086774) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975162455) (lf 138004547862598) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 107214463991860) (lf 140753998102598) (lf 1269899)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 131955757547606) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 8781316786604770230280) (lf 3326211) (lf 3326211))) (node (node (lf 127005875364007) (lf 1135024762163740739) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 7527091331768779194412) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960348811304) (lf 1044920335097200652) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424585) (lf 6789077436038792790028) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1062926485121794060) (lf 1335443)) (node (lf 2751766537) (lf 1144046259834699888) (lf 2751766537) (lf 2751766537)) (node (lf 7181279307) (lf 117659287601196) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 1130531059349127182) (lf 15906726059) (lf 15906726059))) (node (node (lf 1155085) (lf 711654507528044572) (lf 738672807629848598) (lf 1155085)) (node (lf 131404458746023) (lf 112160655638556) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 109963242962996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 1130522264866586662) (lf 7584161873) (lf 7584161873))) (node (node (lf 98966046916740) (lf 11275624488) (lf 1153040263003439142) (lf 98966046916740)) (node (lf 135802102669479) (lf 7527172388865490616350) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321693) (lf 13422461000) (lf 6510321693) (lf 6510321693)) (node (lf 2072827) (lf 1130533263338471512) (lf 2072827) (lf 2072827))) (node (node (lf 8191210140077751713934) (lf 918844280247222339) (lf 8781713156148537688168) (lf 8191210140077751713934)) (node (lf 1564857) (lf 9298059825442386935848) (lf 1564857) (lf 1564857)) (node (lf 7315726437) (lf 698140414741495816) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 7969741112153366380552) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3440993) (lf 6789140487533087719438) (lf 11074084997)) (node (lf 128105521160357) (lf 6346436651858344083484) (lf 128105521160357) (lf 128105521160357)) (node (lf 59928551661581) (lf 7896017207143898185774) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873101) (lf 1130531059751780372) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918828891447050372) (lf 1008892084880957468) (lf 9076770944255903072278) (lf 918828891447050372)) (node (lf 925737) (lf 9371954881531346681884) (lf 925737) (lf 925737)) (node (lf 1108007568621101266) (lf 9371909858729212428340) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 16443662515) (lf 1130531062167699512) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782145159) (lf 1080958476085649452) (lf 8781623057767711047736) (lf 118209782145159)) (node (lf 3825655849) (lf 9298122870339612098590) (lf 3825655849) (lf 3825655849)) (node (lf 8523620447) (lf 117661435084876) (lf 8523620447) (lf 8523620447)) (node (lf 2089087) (lf 1130538762775740532) (lf 2089087) (lf 2089087))) (node (node (lf 88255274414894044227608610) (lf 112163272949836) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115941660810297348) (lf 9298122875837170237480) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676901) (lf 1044920334828765192) (lf 15906676901) (lf 15906676901)) (node (lf 3211559) (lf 972852292208869384) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3195245) (lf 140747018387470) (lf 2617434119)) (node (lf 8633859947400709554314) (lf 7895981168451274506268) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062970472097464460) (lf 8265060175009817395246) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007368016167084) (lf 1130534358420930582) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 122893) (lf 878301993499017246) (lf 1153022670682914852) (lf 122893)) (node (lf 64325255864341) (lf 6641602572536254922782) (lf 64325255864341) (lf 64325255864341)) (node (lf 123159866687688) (lf 7896125297933001785398) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664576181) (lf 1130534361507938372) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1261038683465875464) (lf 11678277678) (lf 1153040265016705092) (lf 1261038683465875464)) (node (lf 2056383) (lf 8264916056523206393896) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 1144031961552699476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17249067233) (lf 1152998479547695112) (lf 17249067233) (lf 17249067233))) (node (node (lf 1368103) (lf 1335380) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 8855220876281263800364) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040927463) (lf 1130493675819008012) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1153051256106614792) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261111941) (lf 3187075) (lf 8707691946493453205524) (lf 110512261111941)) (node (lf 129753983254668) (lf 8264952078723155656732) (lf 129753983254668) (lf 129753983254668)) (node (lf 7583965257) (lf 123156980039726) (lf 7583965257) (lf 7583965257)) (node (lf 16040943791) (lf 1044925283906158628) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013723795) (lf 13087522846) (lf 140748494864420) (lf 12013723795)) (node (lf 1098977826827436180) (lf 9297942726354516951070) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056413) (lf 123157516910646) (lf 2056413) (lf 2056413)) (node (lf 140204310421687) (lf 17181139014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164998020038606868) (lf 12080930868) (lf 1108004263508508752) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 810740297540993064) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 139652339056726) (lf 1925349) (lf 1925349)) (node (lf 3482023) (lf 675614715594063880) (lf 3482023) (lf 3482023))) (node (node (lf 8486322024707362447522) (lf 1080987068958376032) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57730333810761) (lf 9297978762848117375020) (lf 57730333810761) (lf 57730333810761)) (node (lf 128108608430249) (lf 1071941932861472780) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260747) (lf 9076473701182937939980) (lf 3260747) (lf 3260747)))))))
set_option maxRecDepth 524288 in
private def p39838 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d1635390fea6871f7c3f9929ca683054c84f533f82ba436299ec1850086495a99dc3ab0bb2129c1ec51b3800e005c8d953398026046a99bd32109c14cd687f93338ae2139a998c15920f14cbe09783d8a65b43ec24e9078a6571054273532982a2427a993c2f5023d4c96003801326254c8e41c87c0a64315c487f52b18bca1d24958931f8b1e1a2298ec59f0be94c6e98a85f4a63317d498bd29b262b49bc4295313830a046a988c28b03c94c3e399930d8cbe4c2e2c786e2a6130ea42d68495077d4c1e3ef87f325354c160ae90f2898f1d2487f43d587560f52262c4c50a06131a981c497077d4c062e09278a5ff0ec48d952fd805a0ef4218814b01c603a483c904525f2401297dc04325f3061495452f7861a4b9a97ac5d9095a0f6219bc067010d0cd619a8359066d4bce01d92baa4bb06ac92e52f18dc60b3437352e7835a4b9a977c1470016020a976c1ad060e08640f392850bed4bae005800702814ba60038142a5cf174402f81e6a5cb090c971c40f01154b860b5871b0a7e0e243a291ad03294b7e2a784bea3e70e6c8f941498076020400880be828b05240098144a5bb06cc02281d4a5b7109423546ed81f20462373c6ed0b021b9a3e2c88b10e21f1296cc47108d2026406d52d78b9e17d296ac5c503b94b4e04880baa5a31704372431b86360c5c1b652cf8152407a966c393065d4b2e07c8142a59315f4963c57f0d114b1643f87ed25354b0e2e785d1222107060d5803104d60702960c6bb25614afe30d8662a57b024406d52bb812202fa389c09100451c3e38785890e254ae60da82058bd208128fbc38d23ed4ade1d8852d07a14ad62468553097d4ace1888897912e1f4643e87d0a56317943a4870ca55f0ec42e283d0a55b09e413f825701794aae386870b065a1302954c09101794a9e0bb8171017921ce4408872a54b06dc12b8022a5471d2434452a1860e079a94fc0150b354a762ee929b87560f5a94cc3ab00c60f6294bc7b710eb21a443a529585920db2949c04b02354a460da85e70b354a3e2a5846aa51b08dc2f3806904014a2e03292589ebb03b40778f5ca51317cc943c1e5250b21244294811907220423e4c87f0f912036937880ca507095415252819d8a0b6c721527f893e49f6444881b90fa206a93dc68701b611aa93cc3b1081649de02083cea4eb102430448858bbe182a3bdc8850ef620f42b0527387520ef2938c3ab07a549be43f87eca4db1404289845aa4d70c1c5c3526983560702395c7190e55499e0338082a4cb091c12781ed01051ca638c8728a4bf1c8c92f526385d20db2930c3a90b460fd41de525f8d7a145292ec2db0b4a00d40e1525b8b460fe42fa525984aa025c06d525781f2046a062c559073a1d42060c0c10012031292ac7210aa21c1c3a7525382d60e0409581948e770ddc31a872e89db1c841c8854d0ebe1d3c2f2852f0e76186c091444b8a9a494a222c44509da112a929c7210ebe49461c88750a49f12c43be87a8893305a42b0849902fd4936299873a82471c7c39c873b0d7616ec2cd411d823a002c091524b836600fc2e182f3047a076a045c08b000e0222924c06701111dc602583ca8edf00143b8876ea48f158c3a39245912220ea921c83f0f2b21f43ca524187361d4a91fc5b7079148f60da831d0472080a91dc6950b9617da91cc5a5038148de196921aa42f025c14b80da8007000c0009216a46b0b441b6523385920cc2917c199245e036a918c04b023d48be00c8142a45b21fc429418d82e20632915c567153e02a4532522981f2051a3a9c7210ea5489e1d881b3009a008a912c5bd08a20f4243bc25504ed219643f88648eeb1dd443b4e259c4a388c28a52238f662152910c5c5009a0f3290fc8390fd148760cc81410032036a3d9c8810f65486e35d8710a43303ec1b647bb81f2012417b811e8ef31de43dd409d82ee027290bc5a30bea47641df4829814e02a453147a590521e9290ac52d2427109422d52118392008a8fed1fd0f49483e33282aa8f071e943c1883b0ac5483639082050bce17a43a9520b8bd2080a904c1b50409481e07f8140a40b03e40a0520384aa480634391ff81b20aaa8fec893107547ee1b686c30e2147e606c91f784aa0aaa8fad1df0ac547ce39085550d0e1d428f8c65308b9218643c8860a3df1aec37151eda3da360c3298c28a3db193c32d8c24a3d714b422d51e98a5e479e38f873aa3cb22043f251e390c221e43f34821912620828f0c79b1079477e8d8883c9053224c4414825908a20a23bec77d104947763f488390f71476e3e5887d0f3947663f2888110a9475e3e5887d1111475612a82a6a3a7178430451d184aa19640e582788c2315f4386460f8c1e15f430851cf8f0222328e6c09f0c4e4722437c5e50e191dfe3bf886ea37b0dd48de51cb836e06e41b651c984aa09ea8e3c71f0cb61cf28dac71923691e6e443879aa38b071c13b51c387660ed428a51c1890e12c28dfc2e7237146f629586310e5d46ee16491b984aa0db28dbc1690a5605fa8dac52b0e5946ce2e083ce91331ec4424c87f0f791db63b688490af51f1e44c88710f8d46c64438884a35f224c3d251ad91361eb642287ac9123224c44851ab8af6214c43f88488f031e043d051a9a03e1a448104567814a029c6054565884e1162274c56709d215928d3c42b08d1) (ReplayFast.packedGroup 6 0x2242f6845302ae113e83c9335089e1052229d0eb01123e3c1f88453045a17b45ce841502a2427c037815720f2012c92b92cb03461382229c0890bda093c229909f04921f547c7484b84e60db23eac31d00de39ec73c80e3208a066490e9207242e0a741b644539f1e052c83c80890bda092499a8415266e113e02583b1036a39ec73c80e301d24114802806d01224be40118453089e03f49a046b78d0e4902263c69b0be507a629f924681131f5402790eb075643d442f8f8f00ce01a4032909f219e41140d685dd0112177c2f090f921fa0a4c256830d03d1022604490f510be3e3c263824321d64cb487183e125ca43ca263d0eb0faa217c7c78069219e1774033909f009e0eac87a90d904220ef43e187df0fe61adc87984c70bc24e7a35bc7d500ce055484f44c78faa217c7c78067213e436487a84c721c64d1c9cc44c78faa217c7c78069219e019c84f90d921d6177402783ab04220ef43e187df0fe64e7c3ea804f21d6217c7c78067213e01a48678211077a1f0c3ef886d0fe6019482282890bba43d435b85b321ee212c87c84c70b020eac9d0870a90971854348866c8d6f1f5442f8f8f009e43ac033909f00d2433c10883bd0f861f7c43687bf1102212c0329045051217740d68015002e0eac04483dd21ea18249a286b70d7643ec2d6857b21fe1a9c3549390a68b1a2c2cd86130cda4d1242fc7d5000e005c875808907ba43d41f2935521c51416440885e83d34eac0f44471884a1452236c46d0a0a11c29d7c5ad093a1b6a9d6c041010d4ea613485a9087e4dfa3ead0eb0faa4ea29d5c7c30fbe1fcc1ed53a981120f7487983e121c60fbc9cd8f8ea74f00f404353a58f861f7c43653a38332050a9d0c4a507b54e7e87e84ad07b54e6e02080828fab02241ee933481bb224c3ea83568113022406e9397874643fa9cad27921c54e4687c861521ed4e362a58572a6531aec38540dda65203729bac20701154ca6032904500ce427c86c80070026053483c80df2626401206ec0dd1f1d4c8e254932281bb4364994806b208a055c83c80dd267a40129a9c5b30c361a8c33053238756085c2ee938d077b0c149a64089877a3e3c87a90eb0112090c0409353247a4c8c8675353877a3e3c87a80890486020401e907925ca43cc0a7909e811343ac86c939121b2022484f83ab040e08ec86781ad00c617749918083081e4e549ba83d90fe220e43e0934d03ca0c0c9a95375894a433c03180f926ea051a9cad0d9272e43ca991c5dd00c606b4004800b0076401406f90450332036c0a0929d05020c0c99187f081134e6c9ca8088a73701841d582070476433c2ee8305269a1f0c3ef87f307b212a4879840f2736020a9cec03d01054e6e01e9399829a41e29c2c06327094e5e0ad9078a5fb018c97e85daa72b103c0aa90f2a7270ec41e753918116103c879815b20f24e3e01e8080a71b4ddc1ec5323a64607a29c5c5e10c154e262858505097d4d8e3f2888100c64d8a9b8c03b01011f263e487bca6df00ec0415345a68a43e2996c40d26cd0ef61de90f4a60b11541e8521b8762011c90d43bda1d6038c0749045200a0ef4879815d02b2054c86c9079213e010c0c281990dda0d0c90243bda71203a480280e3208a01dc1de8e7b1cf24cb486c936f21fa4c1486781b50bc64dc29b7c59d26dd4e260749005271243cc0ae815902a6436483c909f008606141a486eca71303a480280e3208a01dc1de859d265a436411c90cf260a43f49b7d36f21c616b487d86bb26ca41e40a5909f03324e1e25d832102894e1699d9383a6ee176a9c0c42508dd176e0d685daa6ff185431d537d8d861c329bdc5b70c150ef603b83bd21d54dce2c5858d00450ef69b983bd219d4de61d5830d25ea4d349bbd3230fe10ef61de930521f94dd618192fd26994c160d685d900ae038c82293050fe220e43e0934d03ca0c0c1868281243a427a9b9c0e301d2411480285e3036a39ec73c932d21b208e49b8c20104060e4c14b9361862a0db2982c5d925350ef61de90eaa43711541e643bda60a433c1de921aa60b17840da936101c641149828151213e0cb425d9342a693114c2278514a68706640a2521ba1e6038c0749045243640129a0c54f0a290ef607483bd200a4364996c15102ae427c99e9078a437177402a81ad24360a040f292fda6861f0a90dd2bd03324d021dec0e9200a038c82285dd00aa06b42f0934926de438c9b883bd03ca0a0497e43bd81d240141d587bf0f8622043ef87e50fe60ef41df83d90862129497c921b26594bf61d58055243a427c94e814b0fde41e444080430fca4bf29b8c3ab00aa0c0c190934d213e1efc44087e525fa052c0219078a6df0ec42db8409008e0f3a994d32921b14be602180e325f241129b6c185008602f2983d3070f854dae02b933a86571afc1b64325864a0cac1b653699102212c2bd47e9836a080a3bac7750fd14d9e2db860ca6cb0bd437453638fde4a729a3c5b7268d4d4e902819926a54a860d680550bb7176c9505361a1b208e49afc31f04054d761d4802d077d4d6e2528303028d4d661308660a68f0ec49a3530ba61619729abc6bb0e661b8a9aac5b7079d4d4e1449044a6a31e6c3d3534f84ba0db29a3c04b268d4d360d685dd03cd48f62f1923ca697221c41e855ea693009401690e3076216dc9a3c409079d)) (q (ReplayFast.packedGroup 6 0x1f723c3c8870f0d1e1644387849007221c40147fd91261ff207bc89301ed023e449808e8f9b224c3e647db90d21f6a1bdc86906f51f6643c87d8891321fc24447d790fe1f5a002c87f0009186642d86188af721442bd4815909e15ea409c84d0af513de41b84f6900320c427b47ff906613da3fec82d09ed1fee41a84f68fbb20bc27b4489902612223edc8150911108e3ff84228fb31ff421147d78ff6108a3c7c80108450dee3ee837a86af1f6c1ab478d8fb20d5a3c3c7d706ad03de3c680f68f0b1e3c07b408f8f0a023a3b5c787011d00163b580048ee71dcc00247778eee0012910c7330b764c3290bc06726e1482e031934ca38f0fbc9b551b583664b520e0c5ab038143fe031929ca1f71c7c92650f9844a49723b8c3b10ee143de3909250a1eb0ec491250f3876248fa875c06d242d04160ba81048d8f1c8c363425f836e097a3a7c7210e9d1d463908750840306d410041ff836a07fa0eec1b303b9076e0d981da83af06cc0eb41d9836607620fec1b503f90f2e1d883ca87a30ec41e846258e4a189239cc71f0e711cde38f87368e6b1c7c39a42d583720b52248c3b5092107560d981d4833f05cc0cf473d8e3e1cf2871c37923690f361d883cc87930ec41e450cf80de482a35bc5550d6d427e037923ca08b0e5c92a40c58e42031273dc3b1244139e629991c687a70174031903c83cf0d841ad83308113079c044822b21e9079e73d83dd21d60eac04485cf213e12941e987f1107221642a781e700c6433c0da805d208a39e494485f7263a48ec2ce85a10b461a2c87b90f921f6438c87f87330bce119430d83b10cba166c228925ea13f43ac0f3805d208a113c84f806721e606649468080a1e743ac0f38063219e0174822844f213e019c0cc922f03d6051273dd249094a43ac227909f00ce022492d90f3272a39ec944c5cf07564c6c1e9525b894a113c87580890b9e0eac1f683d30fe220e442c92d724b616748719277876249da924c44f213e4a24924528d8016050a944d09f21d6079c03190cf089e019c97781eb089e427c87581e700ba4114033922ea45b1ae436d521b87f24e4284fc1e7213e018487550fd8d1a17ba86cc67b0d6541e601b9302a00b061408c8019017521b610a92888fdb08dc04547bd8c361972229c04108210f3e10380808407173c9ad922d25ad079e1e790f303ce41e40ad90f483cf113c1018089042a079c84f806721d6173c1e790f307da4a1c87c803d01f24d6c43f88530bea17dc98e925b10da43fc2ce868b21ee438c87d87330c360ec432f93052009079e04490eb079e43cc1f68203029e05540f3937920f243642d085a321fa43ec22990e287af16f490d43cf8406022410a844f21d60f5c1f190e300820ec41ee93950b9e0eac27184a5079e16f487b869b0be2214c43f87ed07b50f5e9ca8203011243ac2e783ab042a0f5a0f3c1ad0b9e0eac96b885310fe1ef43f6932f03cd46ee1c991ba84070224875844f219e01a410183dd1cf70f8c9cd90e28f431e841ab88450fb5080e22790cf00d2080c83c803d1cf608dc0404e7b889e41e403490eb21b239ec8798155213e03e49dd87f11072216407c844f007a02242e7822b24b621b496b85f7263a438c87d859d0d1643dc1d890ff261e4cf4802d2a504ed39ee9ca90d901124ed4875488181f24ee23f2c2d7023d080e22790cf00d2022487585cf264208dc9cc87ef0fe2220441c87e510b2080c8799371200a00bc98190e3053f01040404203a19e02249ca85ef089e08dc03481b5011239ec73c869521f24a342f38299053e4d841015399889e4ef487e823700d2022487585cf07560f6497a84a5213e0c749cc5321a1b2056c8799395011208ac990808921d6173c1d592d710a621fc3f683d9094a13829dec069046e217a3e1c7df0f85131e11584c6a6b706b41d587bd0fda079c9ad83d8a777113c034808907da173c1d583d92676129487e93b9865a051a9dbc03d24cd4ed62e783ab04560f5a9cac44f011216742d19394a50f08540d6923b05164a1a9d9c42508bd4ec62a792daa7570194041533f8bca4cfa944c1ad05161a549445285a50a17ca9d0c04108160cda9cfc61b234d4c1e2e79306a733113c9cbc147001602029c8c03724b64764981520b836a0cb49055383a62a17ca9afc50b09914d5e2ab9355884a11a242fc1b510bd20664438818a6070ea42d19302a66f0eac99b534b885619721dfc3a9077d4d160d681e6a60b011c98243d787ae4b5a99fc7490e15081603781b5065a0812982c3b10112173c96b931d0b3a4c1487b52298b764d5a7c7c5cf2535113e7c7844f245212948758089080a08b41d585cf00ae0f643f8883902ba054c0ac885921b2427c83c80f910da43ec17a80e9200a010c99ac18502314cc60688022a45302247c7844f099617b420c933524520924044822d080a2e642688b96a4534cc40a9909f00de0c74914533789520f6299acf8f267e113a988c1ad26214cb604a8514a5f3168c2e586950be5113e22790f2a48f4d2c40c444f889e43d69cb90d88fab173c98b43d790a621fc3f683d688a71aec2e09364889f113c8678f8f21d6015c04483f10b9e0eac1168151213e4cdc25d84a521fa4e0c1ec444f9f1e114c86c844f0faa427a227c0891f1e4cdc2f6814b089d21b62d092d690bf17a49af44539f1e) (q (ReplayFast.packedGroup 6 0x4f9e16e93e6a7d316c493953e78b5e070a9f2c3e52535109e2138624a7c70b2419953e18502036a9efc04721c94f763f8929aa7b71a7c1f485f2a7b3016c44c9250a7af49cc8ec85f2a66f00c41329268a61f12941ed527580be0c149a2526180d24e7292ac5c303b5488e01c83e30386488c96b503fa07e215291bc5b903b146f63d988550be5439e01c85b121a60b6c3f587790385435e03185dd2621434e24b83bea0a34cbc3d8504f830a06a2826c4a907ce0f62825c5df24e9412601f827ea08f178c2dc87e90402076c8dd81d8a08717140ed50418b8a076281fc7b3038540d601f8080853f019414f47e580721f940e147cf8ba2086c0f244638f9e0c4222ec45d09fa118a817c5dd00c60a2c8024fe58ca61aba705d213084a13e42344e078542221e2f3920891030a844434437a1ce48321e9c48f0d860412001d255208649541e980690112000c040803b261d000e92a83d311020f740448207047608dc82485cf0d3e15d4429926f0006411c2558437206912ae0309336886f411c1ee903f2379000e440925507a60224001846c886717a491b400384764124205904107ba08dc103869f0aea214c937885523ca000c81a806121ad000e2f380ed1fca173c1ee90d308f210dc21c84332536000c99e902f093a413491b904f24e2121c826904b1c0e382c25587fd1106414439485710e66361a869d261006e4cf4817503fa07e20e486953d587160e929e9c5610fba20f286bc5cf253649bc429869f0bde15d42d1822b21ad4f4622a83d0a79f1a7c2ba53cd85920be29e5c5e904014f260c28300a78f22543a353c584ba166a9e1c5030a1611ba9e0c5090a2611aa9dfc28f0cd94eee2e785a326314ee62c3865ca76b155c0cf53a98c4640f6049825e87a722041ee808924aa40f482185dd07a6411c207840b2092410410a85f78d3e4d3491e43d3a4aa17dc04480ed1fca485c81a903d1102410c2ee83d307ba12a41ec87f30f864ea481f83a320a14ea610883bca737134c6bb53998bbe16cc351860aa72b10e49305391884a11629c1c39706d94de62ad81a8a6d7019c040530d8a5e1cd294ec87d271943a62de83d08bef22041ee820700fa17dc2078243011243a404480e7207e411c821929d02aa40d294ed30d208e051c07c90d382b640ba2fbc8810bee0f74103904921a641e487745f79102022410383dd0bee40f4821869f269a15d22fbc5f7219a1a7c02e85cf253917de91f869f109217da349d29b0d264e0a9adc6bb267d4d36429932fa4de43fa994c6c109214c76296845891030224440925500d24dbc987c0ed1fc948e62d085f4a41b00cc9064881a4aa4c74821903d110240d491c808b040e090c98753238b5a0efa98ed255207a48e4824931d01114c869a2937707b14c7634f9043042a174487f80ed24de3f94429923d0be641042cf83d720954c6e09783d8a61f4a3481f530d860648ba96ac557072a067a928c28903c948e6045888124aa40d404492d5247249449a3902f0486053481f53058476022a981c0410b6e0f3297ac67b08d94bbe16482faa5db091c04552d58112495482383e720854abe2f0860ca55704b41ed529da5364c542ba528d860a48ba943c095017949d635386089127178499445f99126436c10a90ca8bef214c2bac5f90aea17da92ec5bd2765496e692813119b148761698104a1c315640cf50a18852027273ace751cee1452801c305060e4282440c08b21c208ec933820700ce002c0a38303110200ec0449003245e43a6073903ca007400c8214881a4ce01040448881243a022487883df21d1494682183df208143860459267007601040128089040e438492a904920863f9482085cf241a479442a9250a4ab039c04452518d3e48f2801c0e12005439e8ec923ca1c3439c87783f521c1493691e85a3006e21548f283bea49310b4237523f80b60a242e881e4a47b168c2f95239a0920fa4821522fa1fe48969bb920aa43b15c4272520d88764982873c3e907be439a83cc05d20f1401680290fea37b173c34f85f710a649bc94d927100ba411c253904ea1db140c285846aa1cb16dc9c95079a1fe177414490058fe61f0c0f248938456084486948878bce0802440c88121da0f7c872488187e60f9c870487d89f221f243fc54b25b521f627e846a8933147c24c48798bd24aaa438c5d125d921b6021900490d3174443644c78b3e131a42dc5d1250d21460319322909f0134957484d80d64872422c06b245d210e0da920c907301bc44048378d224ea241ac06326f120ce1d592f4877b018c1de4831835648e239dc7190e7513b6276844a905f16dc93a417f82d205fa0c8c16b0321065e0b581968e631c6439841bf835606fa0e2c1ab038906f60d581bc838706ac0e1418182d206020c1c169030505ee0b4817a82fb05a40be43c187520f020cac16b0329064e0b5819287b30eac1ec41e5835a07920f1c1ad03c51d0e38d87428e8b1c6c3a247418e361d02416c71923791cb638c872c87b70eac1ed472f8e321cba3a3c71b0e8d1f861fc90788f5f1f843d747a38fc21e8a3c5c7e10f151fee42287fa8ed721143b54809908a210a3efc84510111e5e42287968eef1f7c3bb478f90721e3a3b9c8390ee51fc641c87f0900f21c440347f990e21fe23c4c8710f111fde43e87f68f9721f43e547dd910e) (ReplayFast.packedGroup 6 0x5c41ae8dfb1e6653f41538ea50516254c05588aa92630d9c13d892902ee05d40d980230a02144c913846102e224c44528ea906ce09ec280851302ee05d4494922708c206cc01181bb11460d74a7782a71d0524a6451836704f605d41ae8177125238344988e83054e06d401183b11dea38340b888a51d53029c6fd4e83a58a144c28484729c1b3a0ca758dfa9253228c1b3827b0a2605d41ae850102ee11841d88023036a0a9c9628e0d12523a0c7938dfa9d0709941348e829c1b383414782891d51383628985090a02143c706828b1c494b160bb817301b53c9e6f08dd71bba0a2413389289147228c9e0493d82ea05dc79348a391460d9c13d94f30a26140422f893d040e4b146f08209042a377491b8df6a58b05d40bb826912623bd421e92271d360824044493d82ea05dc49e826912623bd421e83b1244e3a6c774802301121774031858503820f343d883dd258924f60ba817702e637bc34e93e11bba099c4988ef50762008c9ee893ca7c305d40bb81730366489c0118ef5138a4f7633d80da9e4f07640d98583004524c60ba8177126224d40114ef59dea10f421c8de69deb37bc21f8ece9db73b6c104821f1b4d3b6e73582131b45228e1b3827b02ea05dc76d80231bf606cc741826502e2228c77a80a712613bd6289850108bd3b6e1b3827b29e637ec28985010762118476d8ef51d06099449a843b1e193bd62c181d91dea3c9c12094fa9deb081c7528ef500c617741d88edb07c64f7403185dd02ee05cc3e0923f03ca4f8471054f38a2605d42808177036a008c1d8858308c253cc6fd94f91d060764a7ec23329f703a46e154f982e253c613294f0a9e7140428983b108c253cca7754f7a37a20c2a79c5010a260ec42308267126a53cc6f384391bdd53d60ae8df2a9e70ec421f843d1d9d53be2c1817129de09a4a78c935014e2292a77c17502e237740ec82310466378c6cb815702363762a76cdff1bf6167c1b3827b02ea0d740bb8de1054e0a2c49482671bba489c6f38deb00c60f8c434492982ea05dc4958929004553ae1338ddca9d304b40c954e781560602a72c63f0c96166aa71c3b50981538606c92f48c431c943108514a9bf06dc0da82a4a9bb147ca1a54db826a04ec01154d98a7e1c6c0b4851f0fb9535e27384c4a9ab0bdca2254d384b60aaaa68c3b107661162a67c6490c7a166aa66c6df0dc2166aa65d2450ac153262c4857d0dd1531e0f592cd049a0d8435382a6a98b147ca5754c3884a52ec22c54c18a3e52bc8f08560a97f147ca5791e10ac5211e8fe84e88f171e2c42354bd8bf61042a5dc5c127e24e4ca5cc0b5031952de0cb94b5a3fa1582a59c891235e0e24a4881970cca031c23954b18a9e4d7c23952e18dde049497054af86ea02940c054ada29e3f341f291669f4b0f7c1fb8fa4a95707ac15454a9890e134425154a78a6e479aa52d2f105f151162e181dc855b1a1c154c2ad06b60aa239dc51b288a1ceaa51c64f08b15286126949fa9320912a4ec1eb06691d6e3ad94978cf2525aa4dc1e7054d52662dc81dca92f0e6c3a8548d8a5e5232a4ac5e903fd524e2468104a8ef01b40fe4889a8ee2222a48c3890a8e1d1aa47c55121ed512e216809c8e63041ca25418386ea060c36a87a3111e1cc2a46c76523cd522e07d811ea63f162498f54898a4e1cbaa43c1ed03ea0d2aa42c6c32821483e063920ea907155487b41d78b7e075aa40c71b0e3234baa3fc1eb054d51f63a48330a8f7170c2df873c8e6318d42938730a8f3149c39d54779036128aa3ac1f5259951ce32686410b3520961b986d50e5912c641284b0a8e3071c16582f8a8df178c304546d8cce1d1aa35c1c7048951a616482fca8cf16f49c954658dde049419a54638a5e1ce2a14d4290881225e44b8744a3af0dcc8eb872ca8b314bca2c546183fe1a04236545f8bce07faa2ec8910e8d516e3d1881ea8b31d84a23545784ee51562df81daa8a70de429586270e5d51460e3944d289f1ccc13c544d838e0beaa25c6c905f951260368022a88f19448f35445911a20242ae544387121d14a20d1ad032d50fe2f2870aa87b497c374543b813e50e6313827aa86f1be46bb5435821605fa8ebd1d705c950ce1b08278a863031c8fb542f86b609e28aec6351585133e1dc84cf22b950b637c8744a85750ac221418386de14840558111030550ae403879e904b209444d54298fbe2232a13c5c303ad50964458807088d508e13b82590cb9508602481d4a83f04943778332a83b07ac15250a38b72075a3d5c7890f553dee851941d00c601847bd541da1463e6c02f8f7ea147014c02a805721454cde2d89336a83716e401f81d8a833087499b54098b6a5022a0bc03927ce4774984418b808604840b8818b0a2950562ee81e4a8274a54374541181f60b52703c06d1c0d503e2e885a5281b1a7c2f9540b8f62214c41882bd0be550262ef86a70c154c8e24e9322a64312941819320910301b44405407808a07620dec2db03794fb602493ec8fcb16c43f2540586da500e35f82d4a80308048dd87e8a7ff01bc18e87e8a7fb01242e182f703b54fee2d29336a7f3097c1b653f78c46097a2bfc58f0afe1ba29fac5a50b961a548de9336a7e7171402693928d27172c34953f180964bfa823c235208d4c462eb9310a7df061496953ed847e16e49f5c2f103b5)))) (q (q (ReplayFast.packedGroup 6 0x1c0908e7f054211aa1aec35d01de3a6a1aec055000e04844518051079e3c441ae85df1cfe0a0470b8e2381de3ba270bc5dd20090d760ef800706ba038c70b902f1c453c460038121008e3c441f283f71dd13c4676583eb1d9d0d761b3835d054e4b1273fc00d001e16cc280861b0d46166c3448e7f0cba02dc32f4ed78d524882028c8a312ba01441ee83d726b23b5a418c89910613b5e028895d11460f741eb94f91dad3c260d980450045014602880ef1e11113e2de804727a101464ae8f1100a20094016802b01de113a8fad3172471113e451817102ee3b6c061827521d239c2028c073079e228c0b8817700a203bc05e80bb25f2098413a87eb23ea113a97cc4311cb23b6a028c8a3000e4ebc97c843100a2479472c80ef1db54ebe022800700e60f3c13080510f6620c474bc0ef089d014602887ef01de3e3c774405182ee05cc02b805500a23a5c70b82a101b54be60b880c0a3eb1de44184f1192ba03bc7748f110b9e0f3c45181710d2a47d476d92a701820094023804504c239c42d294f6a3eb173c02b83cf262e4be276dc4551d9d39fe73f8e3d024539fe284835d06c6143c36387330e9d39662d192729c7b186c3a486a50d1137fe8fa872e9bbb477c39743cf9146081c6ff83cf1cb23a2c0908ddd00da38f272cc22d043e39fa71ec3cf0a26142471e8472879f37fc1e7820712ba36fc74582211b4538f66ff82071bba179c75e93ff045a087c72c8e7f0b7e3a2c090800703b60bc40a58e3c9d7b08b4a814dff9bfe081c4ae8e8b808a503a6ffc3cf040e3b6c2f18e8b1bfe374a745c3cf1db6081c10f85e31d1637fe2d98dfe9d1f1ccc6e9422f845e36fc6d382191b551dd63ba93ae845f08bc75e821b1d1d08be11782171d41503e2df827503b10f3e1e7926d8076001c09043cf879e144c2848f0d80ca11aa451c8a31e19489e01e811aa37b04a43b74eb7913249a2754c36702e205dc05e80c1008a09e26fdd36327d1370ea7e92689147370c4518dfb06ce398e13c8e218a2605c42808177018202ec02384589b87228c6fd851302ea14040bb80451c42144c284846b00ca03bc6e14e21a44e116495348a3914603ac6e148a39cc6388404f80651145398e06393c09c6f2d640528a469c37151c0cb4df78b3e086c2f94deb8a560de43974de182621be47314ddd842608b47504dd78bca0ce264ec17102e606a24aec5f712b921461f788508bef048403285f71bae03b470d45f781be039c6f7412192ba228c2fb893d02423274784823b273132760908def0bee24f464e888101be386a64ec95d0bee06d46f081211d9e168c6f788a3127a186c289850108b60d9c0ba8177040e08dc1198eb704ee49b404494190f66215464e80230b063ba433083e30b9e1a2c91e4c9d81123adc0b88363007a38dc17c8ea905b6029c52c412192ba17dc0da8de102423274103823b0466377476b8e7f1de210ec01982650b6249a41ef91dd24e5377628985090a02143c34f8ddd1bd6483421b87eb0b9e1de49fd8e749bd73b2c73885cf1bc74fec2d291bc9bbb0fa41fa8eca993b17dc64e893c824317dc49e8121193b22049e0412192ba17dc0da8de11bce24f4451835d06c6081c11d8237046637dc6f18ddd0d3e0fd4090803d00fe376417c82db193a1a941d241218072168c0ba81711bd6173c9ed88550f66070c87c82d702423762936cdef04ca02226ffc6a90c1517de2fb95092a0d37860ba81770762010401145f7aa1e0d9ca8582772a0e257445180ed0a2614246f08ddd041217dc9368dff1bee1034a7984689bff08241f4934d281d17de0ba81770bee379c2de8041079a008c1ee8593205e19846ff86a51c0517de2ee83df205e37fc9a985f71bed543e9e0859106ce542c13b88a30b06144c28083b108b619841ae92c52a1b19ec153550b8a261424235950702ee05d4913895d2a1203b46f38de107be17740318177007e05cc06d828125361fcc3e183cf03c954260768deaaa0f3ba474d8def12ba228c0bb817300c6177406f8e1b01b60a04a838089041207943df87c10f661fc499b90ff1d9e0f740209466aa0f1774031817502ee489c01f8ecf079e07943e087f121fe0f741f1808504823c22a82c2dd16a953ce2d986a329e553d6a7a8de2a887151ca21550384523af2a80c027005a379aa7fc2390c1553f644c81e4a9f700ac0138ddca9f30f9477854d580925352a79c5df0c1153be6d783e31b654d661fe83f11d95365e218935892bb365c4ae80e91b2d53b61508e6a9e4f163c3314d979e4e365a434c06310d14fee11093faa9d7015c1ec53e18c364a429eec5cd0be94dce0e882769e6705d40b8811a9d4b05d40bb93728c27184c3b64e838b0e198a706c4090c19228e4518dfb01da3c32451c36704f6228c7418e0d1d4a3c9e0768db69d4b3834752804101da3b3a752c5010a260104230803d04d210fc75280ed1c6d3aa60b88a5b007a00fc1b1810b17d20d2417c4ea582e2296c0868c049c1b144c2808d97008200fc2308e0d1dea302a741c0e912bb03bc6f7486390c6487c939493d8a12144c23449318a8252da494c5e30401228e1b3827b0a2605d41ae850102ee228c49481b30376489c49e802308c224c4741826929de37fc6f38deb1bc253b41538691051637dc4ae82410c0e365c1f2894e9d071404289846106ce) (q (ReplayFast.packedGroup 6 0x173c9ed443787ea10da9ddc3e3277541362e0904ca81f0e1ca364f09884a3c224c0c5cb13014fd62d093dc8bef16bc2fb53e580ae4f929f6c54529d138362db8e0ca7d30dc4a1a41bd806a06f29d1c22127e9494603593a2a1a700dc86947db80b6494207bc16d01ed12261d784888e3b0ebc3ed46198e3a18623c2c16d0f091dae0b7876a811f05bc04747d9875a1f623c7c3ad0f1d1f5e1d687d688470eb4211525d86ea4972927c547249d41e61c19078a7a3152c9c053af8a963b5a709c3791c254d6629693b2a64700e49f44e3d8bca38f298bc063282920962918824a61700dc991530380ce4b2a91fc215247d20ce03088329e23155c78844518b7e11426cec2ef1b39365e2e08d96a083013482052f98a6e1ce2962c24128354a7e2069302a36b01348da528583de4752936c51b08ee158a92ec52929cd493e1c487448e630de4295879b236205fc39890e2a1fb148c086837902fd43860f592cca0f3150ca16504d879214d4a5d50058a4a52ba6d7c5291b5d3c461cc80d9033d3c2692e845a9de33ba42cd8723059a46e2776c2cb1c393ba60f7867523a937d629e851f0ac137ce6fa8df30a293b6e09e92d49daf14b42b94ed3a49e0652765c545025a0652750c4d309d13a6e2a0871b0ac607a441d8665235e47dc06381969d2f1094299865b08bd3a4e2b08e8fa48a1d1273fc393283939c62ac839d0e9d39ae33b80c49c470d840e382789c3b0a9c15580912891385ea1982fa9c2714ac0c04e09825606426ecc1811b9f1e8c447872e9b9701b495c4dc78096519a6ddc65b21f536de3c181969b5f029c0c04da785f204549524da3838e093a6cfc39d21c11146022827503b9113622684510a291ffe2dd93e0877f173c2d192d7005a215442991e524de0efc26894ea869f0d441a787fe9b3b03eca0147cf80aa1f3a3f2c7b30fc9365e02583d09303167c87e493d89564ddc93a47c3825a04bc58c469382ea05dc78446138b764c2a2fbc2e103850f3e031869280a3479472c4027a50a0792001d3c1004e000c2fb8db300a236ec0358d9f00da369c2ee804f079e228c6db83e7205e413441a8dc70fe6373c3e185e5282a0a0471e8dd28bef014401380031b7625741e78173257a0a046db8d9d1b4e36cc1f3836a86bb0d747768ee907e63b2a1aec35d1da60f9c767435d87c20f7c7824003a4da0f3c451817102ee17dc1ee800302424a9c05d8edb0862115413086131b3a0d72309d26d02ee05c400181210176098445192a708aa10c476d85f707ba0f3c0b98981257a0a04309818b12792606001812124da228c76d85f707ba4a9c22a817702e202ec1308431079e0d76788818b1c11000e2fb83dd24da014445185090a1e01a40328067098225749538edb08aa000c0bb8171017609849538431079e365c0c5c5b106b901464c0802703160144451895d07ae53bc6d785a31b66173c1e785130a1236dc9ed885324de11a423590ff258a369a028c051004e36fc4c0c18b0bef144c2848f0d26de04820c5c051079e144c28483dd0316102c93685f71de22604750846b1b3b144c28492c508d126064c0817702e6018c83c8e1d1cfe036a4c0c06900ca3a8483c8e1c8bef2604451817102ee3a6c2fb49818bee0f741e785130a123c344c04d979d963a4c83c8e12930305c40bb80bd086202ec13085130a12140428781731302168c1ae8e750112173c9ed88531c124af499794ed08d12606289850902e63b2c7678e710b9e1a7c2d285f310a63c4499792bd1d260a84234493d9d960dac74946138a261424280850f1cea39ac1b5c0631c2d0d7601c9004831701444ae88a3089e1052028c8a30a26142402886a308d10146013835d081e10246d78db307ba228c2d983cf06d6369c028861b0bbe062c305823f1b4600e499787b10fc637ec6cb93e88317177c451861b004e103c2048daf12ba0f741e7817102ee184c0c58275008a02ea309c95d0b66182c12282751d1e197a1b5c02706ba103c2048daf1b6625741ee88a30b660f3c74b893d0c26062c9148dd2831736ac6d1803906d6144c0ba850906c6143c17d8dcb27ce1ee490f932303163672309c8a30b6624f41d5840f004e373c2ec8612927b178ca7f4613881e009c2048daf1146257474b8da3007216c42f181b507ba16cc1e786131ba61ccc49e87eb0ef237ec1308ed6927b00e49f484312615184e6d58dcf1b4606ac1b1850f05f6372c36386b905ba4f9c4c087b10c26166a1aec8a30b660d74a3788a329e6144c2848dd9127a388a788cecf01ce384a704c08901ce3822711c027079e228c4ae83d700a137ee01c85b124d137661e78027114604841eb8dd9007601426ecc8a306ba16cc7528608927b0194239435d91461a8c49e40519b6636dc6e38daf1b4e0f7c81740298ca602f2013c8a300a2009c1ee94f31279009e71180511bf6009c014835d2a0253ec6ec934727da53d21aec8a306ba37ec015802d253e3c44738529f91460d7476dc17102ee3a6e13a80ba9bf737ec49e4e97846a3a2a6fdc95d114601442d985090c361a8c94f865d0cbe10c413a8e9725b64b140778e9b1bf63b6a962c17702e60a8403680da9d2f01cc74b529f86ba2574451817102ee02f432d80baa3bb005c94f5005a4e647749344f1188aa4a9a73fc2811c2d0d7649e88a300a20d742f185090a26) (ReplayFast.packedGroup 6 0xb24ac281a111820e94063819906661bbc35d859b0b7609e4956825105722ae43ae8fe5157e19941c382950f8e1d0a389c1c70e26093c2f195fd24111c4e0da8069110e48242c4857d08da572446087130dc65132389c36105961c4c8e256299b5a08ac6e0562780ee0cfc0958f7cac4b584430556238d4e11b2b0bc2bf18f957f603695fcac070ae415a8bc288af01a4b0b419b874a586c0e38245048e115c0cd81a8ab13071c1bc9589289a0be4364810721c6473c8db55898a560de41b08e23238a189cac44457ab92071cb01944d05f216d40c28115238a09fc37181b704ae1aa42c4859508ad580eae481b906c20b2c71191c50b661aa405c80ad0cba16442c38457804601f4304419bac36071c12295c9048e0e940d0819b08ae513417c93392c0558862fe859aac07041c2da86c91b0e020c20786e30d761314b01445782e606e41b083650596388c8e286a90ed215646cf806501224aa401184572385066e0e382452b92091c03381990336020c30286072c42495c17c56219c464d2e23592db2695587e2f08752ac3b496495e827aac3731fc15a8bc4ac33153c2345617a71e4dc404081d105f258561b08276ab93071c01e803b2b91569e2a795a6ac27154c387561183a616d417d560f8bd201b4100560d80ca5824040560b8bc21c32b04c00901b533f667e8c4eac0f151c1c490b1032a0c1c3d6889b249d04c62a2838920f204c4ac84cfd99fa2c5c6819605870a5762b01cd711576358429590fd28b652a2b00c7cd0f3157e603b95f8abff0cfc88655b380ce56cc04050d5a21a3e8c11190d4ab670744ad955fd80de4ed2afdc1d1022e0be2afcc1e1067e3e62af2c0b32bc950ee1bc943aabef00ec13b5373a6e60202afac0d9054957ce8dd957502ee000c4ae80230c4e02dc75455f180d64962af7c6652922226c3d695c0abaf095415291d5018e1994aeb8e1aabdb074c70b539780ce4e5aaf5c0690fd14dce9b89372abd309548ff8768abcf1c8ca9e55e5830a02b4a9f82f8a09f0be482791c4abc7004405e55e184f20db439194729de3506c3208ef0abbf093c12392b980d24ae2aeec247110f01a444355db81b247daaecc6672a42575e8d69490abab536c78855d38a86503aae8d2eb26d5573e12a91fea8371934a0d51ff873247faae6c0b304ed470626891c0ab9704ac18855c9a38a571e1b082f8aaf755ec69355c589b23582ae1c065276956d6a2f95b4ab83151c92955bf8a4e10f439755bd80de52c2addc0b90a6a4ecaadcd0ed098156dea4a81fd00de1312adad47708d954d68db90e3020e54d2ad9c03d05f11b6e94b86daaa9b15641ce954cab631c1c3a951ff8cf647faacdc6652b3556be29993b2a483071c13f46838d064902ad6c65304fd34ee23d8d3aab571cf4a6695a984ba5502ad3d52f098156968e18122ab47073417c55a1839a0c02aa7c39b0d060a9c2f49506aa9b553caa69506ab3f1ccc180557d8cee55f2acec64f21f5566e0639380ab332aec6d78d44a9fb017ca7e55978cee11a2acacb7301962b52776c35906c23bb2ac9d24f2b2346b40ca541fa49e507c0ca558f8aae19ec06c9380ab1b06e4a9f46798cf20312907d491241e386aac5c43f2245562604f8dd8a3f31a1c8fc558786b20be2a1dd1b10f3614ac3988e130e5e0d84a1d55858e4a09641b655838a9e4e02a90c5472a41560633286aeaaab555463e5537817254daabfc2cd05f155f62aa8750aaa30354aa8557b88ea3512abcc065048955de1c28196a663035c998557582ea0b2c8dc55478a560de4ab8817e81a7034caa355738e0e0ccaa5cc117297153ee065838529f55186a3b9460aae3473c871556f89fa0632ab6c1d1255155ae95e800725751dd635c8774aad31b8c17d556780de0802ab2c4d11ac1558e37182fca3c7478c31d5561822a045c011555f8a4652a2aaec361054d556e24e924caab3186c13c555786c20bac13b555581962d0aaa9c4910a2955460678022aa9f0814421806d1b3d5536703884300de067aaa5c36106ce4f12aa4c36105f5551e0668022907320e417e5545859a1b1a3bac7752615550e17d82fd009207628fcc39b23f155062158624aa7f0b2c011553da372472ca9dc2cd0b35373e1bb852b1b9e52eaa9cc0d908d954de29a818caa6b1b2417f55338f2a0592a81c7052a0554c60f680d3055154be2858468aa5b0a9ca9482aa9c4305c4164952c8a2714042898e2108bd54b61cd87210e0a1bfc9e2d1cb278a0db2a95c04525a554a603687e8aa4f496495e91c4aa4b0b341b6552387621042a90c0cb032d547e2c0857d0e21547616682fea86b50d417f47b590c21ed2a8dc36d239609642cd5519876611a2a8bc0810829545600c8146aa271b042cd551180d207f2a87c255000646fc13b550b812e097aa84c27905ce0db2a83c559073a1d4aa81c6ff0b35540612c8426a9ff181c35754fb8a8a065aa7cc79b1b5d53de05c827aa9eb032c70454f381724722a77c39506d953b60988545032953a62858458a91318bca4454e7839e093aa5dc52b295d51be33882a6a8db0f0c2e35449905a14ac8e794aea86b0d8413e542d8d964da2a0ec66f0ce6166aa0dc1d30ceb095413c46718ce219d42cd541587be1f520f4c71b03d10efe1f183be927b177449e43cf87d20f3a6fbc5d11bed488e2d89222a7b7))) (q (ReplayFast.packedGroup 6 0x594e3d4879502bd594626c83b9093e13d4220564f848e093c0349208ac9b5484a7a8d02ac970124b24c0fd02351f7e3ef8446ac8f14cc327873cac8b006408d564391361eb4765564180d60502b1fc065010158f602392d2ac77154c0cf563983520e3c1d256378e361c646c5563588724c8ab19c37f070e340ab18d62b2c5f0ac463f55938eb2564ca41562d872255f2b15c19b184d589e2f4870caae355c4a5d562587221d741d2561f87225842b0dc511013210ac9fc54e588de19cc2cd94e52c2f170422c56118eba55f2b03c7992bff0e1c8d79520abfb512ca6d55f78ab2470aaf9c5df2c3d3b4e2a28ed2ab2719f4ac955d78a4a575aaf4d2bd000e4aa2af1d3710076578aaebc10d02fd570e0328069054951461b082ed04f108be38f8e71018a15642f295a48337066c1178349038e570c1c68255074a51448e28279059a195c32d873306024bec9b682ab054a00749f055c3833608bc1a481c7285e56266c082b918fd50be3b18651118350bc1d2422f833608bcac483a31181369e38f950904f21404179873c91830e3464e884b03520e341a195db1b4e179c4605589978a562457c484b8e3e14dc97c94a705ea0ba4425818cab674dacae18080ab1308bc1a1819b0ec61944ace94a70e6e0bcc13f92ad0076001c0fe876314eb01dc53a5535821a52a2a00c3d1109e011c13b422f83361c7cad98c9d23762f140cd95b3071a0e943ac876304aa1c7c11781b9059a5004a9a81a12b120a842f387e9002e01bcaeb819f27c213e4af48278ab130e341d2871f2aea09548fb952d0b165622a9ad5b3071a066c1d287630eb2500438f822f059a06e4aba8255035214dcaf395350bce1fa400b95e904f2195c9f055e9859a074c17693e10e79579e0e895cca803095415280d92801562606981d104ee09e405b92fb2b3d54d612a838d23ee54b42c59330a80350049a595349d4b0744afb422faaea09541b6800312ba189c7548279016e06cc0e98ea5045e56246d5422fa3aa22141174ea5abce01a475287e8abcf000c313850102ee0954152806529a2008aaf2c759074957260078021023556ce0cd95b32b921d8cb018b72ab9356cc0cd8b73074a0e3c0d494a70ca2580a99cd38f007a4ce2ad9c19b2b660e3cae455e18bce1a22ad9c19b2b6657261d2876315f156ce0cd81a90742529c3288af8ab2b15543a8874f0cfa540aac9c6812999564637086570e6d56262f19624aa9f151c1c482c9066248a4a99c6ef024a564aa88c0a702f92be615a96168337066c1c68af8a6e70de46d750a7845208b4109910aa09f1994a484dd9aa661ea257cc19b07222be26dfc379236d2be60cd839f03360e3c1ad83591b7e066c1c58dd928ee07f4a88806f07160e3c82783a115f2565456a812b20752be615a8af92c4e2dca6ecc19b071e0d6c1ac8dbf03360e2c6ec904f989e0ad45c64ef18ca61ac275ed4732a82166a6ecc19b071e0e841c58dd903360e84aff819b07420e3c1ac81e115f20cfc03b812b216256cc7d84dd9ab2a2b545e49443025637644269055060e416a6ecd607214d36fe0e3904e88af0e242a395912921066e0cd8dd908ae0d2475e81712a9e3bc40fc85e3178a09541a4937302e201dc6df4ef186920d0c3f4801704aa54b4034867f178a3bc40e98279273201dc7ee82211f2d553e1d184569d7b06a40d0819b1bb2115c1a483431182179caed4dbf9baa3f748dc822105ce3e5a460c17304aa4ffca9487e92a5a067c00b95d71de2141c30d950888af37640da819b04aa230422b81c7238a07b40d48a052bc9115e460819b074a37640da81a902e2115c0fa81f723761c843b4941b140a36fa22bc19b1182376422b83a504aa480c3b48bc50cf647dca96806d0bc62d1467f833f025601dc7be96292aea05026dfd5f30e461c942cd4dab9d7a36fc1158daaa8030afc5a152038d0e1adc2f4952ca37f01dc19f8fa69de3579c94848c183360e946ec81b504aa361c0b981a1237e071cac4827911823bc49018768a37f066c1d28dd92bd205cc12a87212a9e46eca00952900de367a6eccdd92b920d24af091bf033557d61f18fbca37f095415280d7035205c412a9373237e2f12af0c3a32b93066c1d295c923a9575e003801103a609e413b865901795726343867b0ed154d615f8d84a6970e24aeb51bf80ee29d46ea91bea4fb3e8c10a8fdca4530b241974dd98336369e12a95f4957f0de4a9a419b83360d24b0d4a759f4608247cb495b86f214ac6ec47c7829e3de23d2d5711c251d0e138836c805300a413b4713912241e214ad5512769066e6c383a50336586c0e382950e260b240f8944d05f21b240d481712bf606140c38115238a09fc1b492a50c4e48a44ad88f52386276419980cb0a76148c09281930f4a1ca2389c1c7074a1c4c12785e3241201b40d4874305f258440c2827f0d521da42aa934a8e87071c389824f03520d8471191c50d5202e40c2861306011c4e0e381b500d25724904858b035257948e283611b4d0a566c3961b2b12071c0cd81b502e606844608a750e260b240f9944d2b0a0be43648107052a093cb08859b0d760ccc99e8aa7027a09fc2918ab10c4e52a493e8728852b0e94ac481a1036a05cc46081c7059251340f981f103be08ecae4829505722ae43ae95e1254a04cc199819f0d76154c385429582e6) (q (ReplayFast.packedGroup 6 0x47343974a4d84aa0e645265043809a410ab45c79d0f960b8aa01d40301fe3c42b44c5b50dc95a1e12880dcad0b0e341d256838016004c04056818336331cb028cc0a4ab09ec13c804524a9580eb018af916e51b76110821f1f551b66022804305f115de36e85770db148061cc9200acff16940e1461d8c3a11cab32d2570e552ae617e804905f5066e0cd8ab8ac63360415e8c26a80f0614a03562b8022001c05f56138eb247caae2c01d001e02eaadcc73d0dc21b7ca6982a703de56aa70dc547071206524ffc3891c35066eb18838d03361d8c4ff83a4ab4317ec20a55798e5600fc17c554fab8a349aa98d2eb24cd53fe2a791c2a9bf19ec9c0547d824a064aa36c55301b24b6a932c55901b21a1c9c04ffd84b602bc8504ff38b7216d41804a118a9e56e20cdc9ff0335282e33280c7055127fe1a49682927318d46e747c5827251d23d2c5bb0cbd09b62f4871083371e940b8963103360e341d2826d05921f145038a0b12721da4390836d04b6388450889ff2ac20bf2710c74929bd27fe5058e2092731f143d29631071a0e9413681a1168e066c614875d1b16553c0f582bb178d23d612d944a8f8b58c43d2838d02e209b416483a503363fcc17e82fb022e04540d987c50ed21c841b6825b11ea008c0fa947d142123d649c82bd13fd1f1616482fb03660bf408a81172c620e341d281a10336589447a962b0f8a1a9cb4081eb21c2073c198824d0ce21c0498147c585920bec0d987c49fe709b41649631071a1e941d281711fe654c4b1887a502e20e341368ff31ffa0e9435386e32c5658c42e1968103d6091a7fec2c90d76537ca924ff384da58c41c687a5074a066c7fe92650ed23886a2082c90d6e3884b3081171fe53ff6b18838d288249947fe5441836e06d415352658b2a160c3714ffd8f4a5894b18826d071a0684364962b06ee0b24b18819b1fe6045cb3782f9008a063428b872d11060aec5e4941f15a93fce16487c5022a598439586e303d61aec1984a1183ea51d403582a891eb0b242c188f514224994aa147c5a66251b2136cd8704da2ae2214c5510ea509b6b1887a504da19ec502819b184e58c41c6842903720b34ad0968088532814b18838d02e24d3c17e82fb022e04540d99683039e568c12d802303da4cc4154426dac6219ec13642eda9220e242a3944084db1e940d08a050336309cb18838d04da06e41b082cd05960bbc17682ab054e584c03692072d0210a43e292f10b76403c7f9814d1ff91f1670e803b049e180c371442986c20aac153806d059606e450286270c6a351429a94b9084e3bb4214426d8f4a28140cd8c272c620e34b41966f04da04540c3818529aa1f14a7f95790b2e1614371557982e24d3c011825b06da568c2dd8dfd04ca3a12a7fc6270c6a4ecc6a244298046096c21495a30b8211823e2c1ed2af20aa2395c2f92cc20762136c7a50336309cb0982f9037606ccb309631071a05c49a786c906ee568ca7f82510e561f141365613813e02a40c685351a8953feb1887a5071a05c49a7966105f206ccad1825b2cde066c61386270c6a351429a818d031202fca7f94c2ab4705c4a9282a703de166aad0d5a306c20b2c1559331022e5682ad1c1712cde4d3c17e82fb022a073c998859b03de0aa29a7c725269d54c63b487210e920db4a6fc29906614b3614b92cca9a719fc342859a978755fc969430b9122413c38d838102d646bc4488e1b0616031c06e8251055504ce09c81330045293606c8f112cfa01bc15247a58f4a58ac15d9631071a0e9416481a9149a0bf417d804917862f12a36c2a929a607d40114bc3a4ae4382526c6c9149a07ac8708bc3066204f49ad526583d6553a5e1d0e1033252aa3d2c7a5157358ac530c2bd1b010c2e1c18547249e0c2c0ca47a5ac6219ecb1582bb14c258c41c683a50eba1e944ae81a901b20e34a6f82ab0552534c1b083692a920bf40248bc52a6207bc0e78a0500464f1407c80fd033e584c3634a61ac56361c364957115751e96b18838d0336027c55c96251786568c3d286c92afe4b4c34382aa8f4b1e9415e8a609573066c0609631071a0e9455c957f25a602ecb3f94df003a05dc12d94d32a4a1da435386a50ce2073ca369264aa4b1c8ca92557f808601141804ab9813e58c40cd86c92d061e9415e8a612b462ae4abf55a386c2096c05d80432b4555fe060838d074a599412782450d5217f430186a7036a0aac21392d3001e010cabf859aaccb0e340d982ed0b86073496980bb055600740bb96650ce12ae61c6803b25a602ec33d94d294c3360cab88ab88f4b30a43d28a60949b29345e356838336309cb40c2bb17892f0eb408b5f057a2f0ab40c2bb057e3092b3ed67d055559fe96980bb0022096ca69967d854a59ee2f387e8a7ef025c9fb422f8a6e05c4a53822f0c360312b3cc53321f6190c11754b98a6a52e2b3bc6070d6559d69c7937103192936ab88a4cace71aec30886e2aae70e7409e9572ace3123428a566f822e568ab36c7a92cd71e540b1566985fa598492f86e2accf1b2408394a8a80f5984a0382f8a83f151c1c4941eaccb1c8c1b6541fa35e2244a0f5663ac5e309ab30c2f90b860bf2b2fc6ef099159762ab846d08d2596e0ce961aa9cb10ac331446f884a11bc33794e4a9df0b24a775659a35e4fb2b2bc7ad06ad595617d85bf2a85) (ReplayFast.packedGroup 6 0x5bee2df81dca36b46d40ee85bf08b15be6b4f836cad5b5a9cb2055cd839257324bcc1a112f108be1ce81710e42472c117569f864e5a7ab54cf55203605647f74af980764aa24bcc979168647cc57c56a78032004c06d5513a386544c28a5427a3ba007406d41d7a84e075c39a567982e61c848e59678ad3f03fcb40c6c305a9598e09596ac968736045a182bf1789594e0379206ac9b06349fe8276ac6f083c7e65521870e5482553c10b154d58ce1c9969e9b0b36149c74ff5823a3fd2b18d65303292d0e1038b42ac5f0e64b5455d5809209daae5c13d1e21562624584bea8df154c0b88295030a123408283650a292d0ea378b42aa1b043ca54546f8336330c4bc96bb0342543497c94a70b761944b31968506761c7c0b8838d168a55eca378cfeaaab1ea43e89488a8df04ac162816b2396309c6c48a0506de1c6cae087a70f521e1c3e88251061e0db40ef86bf28dd54364bc819b2aaa330cb5d81a1071a5a1419d8b452af6543467f8d8902560b14ae087a90fa20c3c0ef867b23a955ee1c083891a055436b5d81a1071a5a1419d8b4519fe362409582c502d658dcae087a70f521f4418781df184e0dbc3c382512a195556b1b897903425aec0cd96332aaa0cec63f8cc3168a05acb2687a70f521f4467f82c502560c3c1628d8706e60a0c3c35555ad7658cc0cd81a1074a0d6c63f8cc32d4e58bc6139533168a59343d487950fa233fc162812b061e077caaa86072af644eaaaac24d00e6057c0878d60aa67194ca7b5489858a0cf4ae54d858026047a67ec57d0b7e593a5a1cb4312f2529c97c871f033658c432296bb2b1216ec0b8838d04aa472caea836d0d7e166c0f794d323a90b9619e82e498fb00f420a4b4392f206845a14c6b872607ac1c4854721c254cc1984b4392f258c46c3819b16860e341d28d81198636241b98255168a4d2c8eb8231110609dca4480b91a892d0eb5d968119fa2d0c162833d236e0ae46354b43ad025aec67e82c506e658cc38c8d8518fa55545a189ff02d61e9c3d6878711360a14a48568183362c24b408c40adcb0724b7255d5abaa0db2b7bc5c10dd15bd60e58246ac43180cb1056f380da4af2b78c2770c365bbe2df865cadd3006c00a80daad8b0e5c2aa96e90cfa1d4a4bcc9790351298634396da92f32984b6291f912f15bb619e8310add7189c13f44ef82160dc40b4968b05c613bc3c651dba3b64fa2b45c37102165a2c9f456e98aaa166ca8186810ea55a461bc9690adcf010c08c56e5816e09dab71c6c5091a0b524bccd8912f22f12b70c65b24aa39e2b6fc65124aa1cda8e6c38d23995b761688330adb707ac1c991d48d8f123c36356d5ad1a03b40778f5ead27419c0718fd4ad1b40940748fd4899f1be426755fd8e460b4c1b655d58b2a008416a55998032002c05e497992f206a28ebd1af1122483a4bcc979157546de36a8523021e475a4bcc19b1986066c53096c512f246dc1b8959914c25b144bc8173071a095438f836d2daa0b0c3cc96a706e205a41c6871b19fe0e0cb5451b782e60e3412a871f06da474473c8cc18d7e1ba24bcc255033625e48db8cc5194a0de49b987a3111e522466051b792f205a41c6871b06e246dc3cc96d52d4e33fc1c182c52d5146de1b88daf236e351a4bcc25503365a4c662897d12f25a3444896d52baa324c13b9079039232dc78880d92bf9575605880b712f225f4b6a8c9320f2575465b5693ab1e5a4ab6cc6650e815a4e12a87692d765a9c67f82c502165a4c6c356d7867a0b8ab6ac25501b239fab62d6c503515b4e1b99488ad9f04448e78824ad9b06cc0da8246ad970e3c1a583a4ad8b2f14b62819b19855b1655d8a612d9e5b14b538c7f2d9a0e8c1b896cb0ca2479c39b85170d92042c9f4879d0f960b941628cfeada3072405b827ead9b31fc1c796cd07495b3eb628c7f2d765b363b196cb85723602b62c19b19865b1455d56c9807602f2b63c57d0d114ace09792b2ad8b361c29593e90f46223c4128d60a36f042c8db569386e214acb4991b6ad8704747f74a6194c2309a157d1af112227fca4880c7055d5b0630386b4a88b091ca22824c855f199415756bf8d761c32530c1a92cc6538453056bda3b605eaad8c3972b615aee1c596b9868e0e92b5bc04504895ad6299864f27655ace3aa8e6aad631aeca64870c8f1b1f2c3c65633ac66313c1c18c828f431e840bd56af83d639fc1548e2186c23882a4dc39303d60d1cb5787ad1136493ca4886ef0cca526ab57c3470712151c4ff8195018e0494b35d66b1cfd55760c98125293a43843a4955cad5b0e043e691af061e06440ef80c7054959ae1b090e0a7ef59ac3ce429b85364fda131c38304c60372a22c03f28895aae0f581e7293a066473f56a98f9a03741288f1101b2049415281df061d4ace1c186f9256641e2b53c33d19fd5a963ae8e6a8cf31d7433c56a383ea0a928ffc323054933068ff8cc0ad4316e40ed569fa35e2244a0f8361241d473612a91cd112a1e9c9074aa7821e2a9ab4ec5b904fd5a6e33d86b0ad3314ac9f456978bc654a2088c3710a4a04440bf51cd86f214ac3cd91b123995a3e1c6968ea41f0e24907569584a247fab49c79d0f461f2c44782e30e5e06ec3138278ad1f0954b475691a6e6473ca4454ed870253b2b47d2030d0e4752b46c3790a561e6444191cd9c26))))) (q (q (q (ReplayFast.packedGroup 6 0x33c06c8bd70bfa180c54b9209048a0734ac6965c97af035406c86af049a3a0c90482c92cb92a5e1649229066608d48f782fa8c9f0e8c04b855b0ec606a40cc80d501b2155c16593552b16193c44bcbd72e55193e2ad84e70d16193c3548e832e6a0804884863f1f96054485b464f8ab6139c35790f30c7e44c47e5914d203645ec1148e368c7f156c27392f0812f1d8c31f96b90a9e4d5431f855b0eba0684b89854107420b2c7a68c9d0746031c688970b0ac620ec41e91af236227fc0cb8a97069a0e043978627012e57e231fc3a31e9a5ce42ad8c9d0596139c3ae95ab2972109429a88970d5e0934327864b0c7e519c0369213074206840c292bd21d607ac0f795252b461c34ab19207098a531c85b8ef524b623faa63c47d136518962fe9208812f1abc30185fd2e720b24b91809701a2531c0f58331054e5c141b484fd2ac253fc9654097ae22509cb0d80db012e18927a6c3a30596031c3ae8f4d2b5634443b1970b03425c4c2a08563107620f48d791b113fe065c54b834d07021cbc31386af2a820b24afcc4d719e53d36a5c84250a6a225c357864f0c96519c7a68185242556ae2ad83a30596139c3b195712b1755fc95d5571a5e2550e7e580e920355506a9e860d2a861624371553d8b6a16e417d52f181de3eae0768f569a2311e423e84d71a213cce2d1886897af0ad415d8bd6912f1aa487284588627225c1894d5d89ae134c6ae4a9789ae35b2165c2cb0c0e156c20a84190692093c42784252c32138217bc51f0a36146454b42cb9f560b2c17b84150d5e3f9487442f78ec60b2c7d5875d0d5217ec3008f330ab60e8c1d081a92ad22ab42ab80d9019e03540cc951908d2469cac682010046142c212859b245204141e892ad08260bdc26595451d271bbc978853f1d2615841c38383107a314c3988a6ca5e34bc45e954b79e9e03b47d352f1991a57e46864f338c0217ec35482cb1f56156cadd83d10826132c27096190a1614442a791a72a321d8c35495bb2e1605c4063875d07460e840d095412e4654f4b5684c90dde4bc479994a596f25c3c56d52f18a7e3a4ca2191bf870e0e0c5784f339e661504a5b8381070a3152799cb31163a11e48df42cb9f56156c9788f33082a562c1654f339f564bc42ad860105971d8c1d18f4d1e6606a408d80d905965972978cfab0ab64bc420a84190d5e13842de9619084a0f42978c6010bf61aa47d584fd0ab61d8c1d183a11e9a55a408a818527660f4420984e10a9e54648d393312e22166a7d5cfab03a2529420a804700964bc413b54a59f560744354827f04f2010c978c36107460be27d5cfab082a0f1c025804d0ec652927d5c55b0bf618049788fab2a7703640d452f1801a003cb9f81730aae11a48d3859b059a596a853d4cd0e793eae006800f09fa05c408b818d0166011cad084150d5218047d595ab074655fa7d5c00d001e5cfc2ab965d234e54ea27ec4f909f938de21f8e369ebb3d7429f8561107a46c452894c121c62d8a7aeca5517aa55c45b24f598a7e3a4a7a6c1d925e13d2e8538f4b042a08ac7cc4f4ba14e3e841088faa80bf3d740768f4d1eb23d2c7a7805f10e15d3e29984588e57046c39555538596554a793c5811e4d554e1b282cd2aa54346ac682fd05f606ccab04f91a1a23e7c1048f90a1a3087c10990d0ae2b14d422c55418ec61aa40b881a107460e84ab4954124b25c52aa0d569246e4bc408a95612662025cb889540a5e31cac9788300a94b0e8ca528300acb31504498856107120e0441d965919f5081610284beae7306ccb9c4a33814e28caba6c5410f06064ab93c6270d5d5506aa09726ae971b640614e838afa3a0aa5ac541296a064aba4c27f04f24ab41b086d8ae8f1b6405e57458a3a147c28d8aa0ae8701b43a9574189a6136c692573f8012001c06d573d9c6e029c0548a3eab1716f43574aad8a3a147c28c8aaca24b562c89a5109a27a3ea4884821b22495cee0e38662ae7306d41225461ab42482277ad16522f20fc47e547538aaa51849e583970ea5228e77a88a2ae6f365c17d57358b7a0f2237fc3970dfe5b72b99d1fd03295cc62a094b503295cbe05480a5146d5cb6a818752a7071c841649382ae57136c5ce57298b821b8a9d1d3a301115c9e2cd9441284d5c9626b84db1a3d5c8e035806d24515c8628e851b165d5c7e23e8d16ae3b05c4a9fd1cb2a7e0db2b8dc8090ac55c6607180e71f9555fe36c957f25e216ec2da86aeaad306cc0dc9568ae2f194cadd44fd89fa11a2b8ad5251d795c4e26b8b34aad3165c2c29568ae2305c42c7950b2a494496884913f201a44c489e91250bae10da5ebc4db17ad5c3e1c2893098af11f423c8c56ae1b11e45ca570b8a3a146c28c8d36ae1319dc2aa80652a32008ab83c18d004613ec082570585fa1aecab156f9901213a2b5cc4d309ae356aab1d6612ac55456008951485230e140b58290ac0716542c186e8a58f05ccb7c819e968722142ef92c6852346bc3e680dd03220a44187431586da0c541524979968625e48f99602ab4b52141b6555582e256926ecc12d1bb125e6b5c8979168647cc2aa8391074a1d3c1a486ef2aa95ae65a183972d71569629b95a4aaab330c5a28c7f19fe0e14aaa94f4ae070e04aaa5701a1d60c92b7fc34706920b52a13d6e9284e166ab04c0652c12020ab7ec5c30dd5) (q (ReplayFast.packedGroup 6 0x3d62b2dc5190a3a2ed2b2cc3472d55544629495108bef00d42fb54dd86e2537247ac0d111e91b1e16986c6ab5319fcad4543986ce50e4001544180560222101c06304053a6e1c48e9a9c3b510470e54c38a6a530ab25c54f08d552ce2a394b29bff14746ff55fd82ea57f2af6c5b52bd958aeb15896f2e1e2422b15ce93071258a61c388dc9d2714fc7498560abf3153c270556b89a6307aa52c3770e59496e28e851f11a1269629f854115b518fe4d484cd13490f2e2f08e3683ff14fc2a0853d1681017eab583cb0cde19cc33d86a703fe18fc02f875d0ab61d8c92d93b109c1496e1d184cb0ab6496c16494a4a9cf141c23554a589ce1054427973705f1496e0b886650742496ca2f920929ce00448ee95251b46097a92dcf4b049a496ca52556b8c7e4de2a52cad90a82158441d8891292255aca5255e781965c3aad5c06f2595568e3cd8e13013e09ec1b08730aaef032cabb557f986e4dcc534556b81962de29e4d7390c194b5607180df01ce3d5270bc1851ead0f262a784c083ff4f241e4863f00be156c1e586a50cf619cc96a81a90746368c1d095bb2ad608040ff806f05920ccc508935b2e82385c9f9957eaad73d2cab555719b2e55229e4c05f2c453d1e07780ed1e8d3fae00880070175133eb99856287930f2c339867b0d4e1a9433283a30c7e017c3ae855b03520e843b192d5099e5c2c1e497131ed234441c481e8899f109429a94c308b24ecc9f993c88793193c2ad81a9193a0f24ab893a9030a58aca9295630592481c9048a11049a133a7b4c4db1a593d5e7ab8f6901d23faa88cc227041a4462ab6c51b0a322e8a31fc63f2ada156c273463f87961a9c31f805f07461a942ab92db082a213c0d09748aadb0f2c35383a300be19ec339863f1b4604e47a592d52ad75caca95d719221203bc7b452d587961a9c20c4ebd8b36096475e5109ae3241825c7d5a32211133e3878bbd17662e745e98b8f099e2e9a946c51b0a3234d2884cfb72b563f5a7abc0df01c63d5a7cfd71b11353a3e74785629d27517441d4bc3a19e4b54a4a4ad386b20bea09cd45f04020e5409c93b48c7f0e8c2ab805f0c7e5ce41e586a70cf619cc126824f039a1d8c1c793b5034201bc92b92090592558c2ca8133112f10b4235463f8746155c0b9805f0ab60f2c353867b0cde1d8c1c79569276a068431f84e709c211ac20a813b026a0ecc216825f004654941e3941c8c7f19ec2ab841925b6030444b95708797017c23640978032002c05f405f812e1d7435286a70cf619cc337805f0ec60e8c6d188810796119c232855b074206a47a58da31eba156c0b980cf033218fc56984e72e563e7c77a911722ca44c494690b695a748a4556855b0832073c26584e1059a122c74984c88c7f2f0c29c910906c20da428a96692c9609fa1e5c46708ca56ecb8583a31b4622047a58da32b76031c0d0973f2c3a01ac31f83cb15a60f4231fcf4b082a5cac31f55278412087c7ce4f5d836657e25e1c2792ada09ea5acc5370e79017e1d180970cde19cc33d86a70d4a1d742ad87630742017c0d4956908ca5c44a1394e716b25c5429a81cf1e12410482693c896b35c2cab5846708ca031c2ad88811e962b4c273972b2ae12b4e0b88419082a132c1db884f0b82529418082fb0a7e041c0c383650ac2145441d883d090a52cc40c84a115a5017e3b183a32ad20e8404b829b0cde19cc23286a70d4a1d740b981990342549402f81cf2a56093c2ad84e7155a22047a5972b1eba1b245e19570839f10541d883c30b35017e04b829b2a4a0e8cab4846708ca19ec353875d0d16156c29c805f049a093c0e78e07283a0b24ae4966880bf22047a5922910de017c54b972b16b1017e1ee84190996017aa77c84f082950ce283851108d1496e28e851b17513e7e23e80ef1f523e0c7cf928d1f7d017e060805f16b313a441e879b23622d6202fc0ef00bd442605e81d128661b625b1c38916f12d66a77910916b22d8c9b98a3ea213442492d54ef85760ad45f051ef82e653ba165d629045208b475f4097812e156c16586532b764d5c0d4513d876a16542c5870d097d18fe2ad84e722790b2e31f855b035232741d183a10ec65c2c04b82cb018e1d748f792592a4a549caf380d128361b8c86895190a0e153c8dd97412cb223faa93c55b012e18fc3ae82cb0ec65c2c1d191ef09ce0f24b0e952701b61aa404c957f2c325ae2abfc64f152e45e47e5914d07fa2e728f7c55b09ce0f24063806b00da44f4ad396b8a27b47bc7e5914d226242dc88b916507ca08a4946463f812e1d8c1d183a10596036406780d503420664abf965b1b4644f431f8f4b2e55596e354827f03a649042ad860d0c7e1784a6b96b88c7f156c273863f2a8555feabf80bcab47568c8ac83e522dd586e7e590b702964232afcc1b704f156ae1f18fbeab470fc41fe9146ab17146c28c8c5aaa83147428c89e8aa5f16fc331552ba7e65c54a95845ca9ff5584ac69706a98f3f2c85b815122614bc63138002a4b72a7ca3c8ac6a3df11f423c8b1f1e9a346289ed47727964f8a884c2b116ee24e45b64f4d871224c271bd52f09912f5e1338265203d2a5e23e970c8ee303a480643c99cf60f243b885c10601193e327822904563f5a327cfa9045a44f204bc3a30ab6327404b81a90ec60e842ab864f26aa155ca8c819901aa) (ReplayFast.packedGroup 6 0x5dc457847738bba018c10387230e421c2c990870c82df36d46d48207060e48bc6da83df1b7105b60b6816f1b2a06b43b94f2387e2015c3ea4ec38e461c7c3714e9f82ba3a7a1deceb51d863acc91c80611b5a081c7328ebf0bfa17842ef8ec7077a1f043f891c71d7638647644ec380c209340308dad1d6a0f9474882071e46177c7614f239d22081c7918ec3a05e3b0a791c2071d561a9c7644eab8e4a1c84344828106d5399603085ed0499397e2e8805510a62124937931b2415393621f92729c53054472d485187e20ff47664575a4de3e3a1ecc3e327e636c2186c36506be0cbc03082070a0e143412687e10aea17242fe85df09920c346e88ec71d5e399477e88511e4638647a2430d9ef60d7c1b2832f061a0f641b4835f054e3a6477c81e5860e07921ecc36906be0a9c39083d91c9a3aac18484ad18a233ec3338cf687b3176c18387c10fe25d5c0f28e5e861b0da41af82a706ca0cbc7488e4f1d6a3b0c18684ad07b1262e77383e51ba915d60d9836506be0cbc030824d0b721f8439287232472166c126857506ca0d7c1978e29131648349388dd11dfa0f947715271932a0c1c1868e4ea41b36a474c83e51d2938a61b2835f065e081c1ee8607135238647588f451c4b0c1c4ca4e198e3e1c842b8876893533a447278eb5106a3b1a2bac36506be0cbc10385751b5a393c0a98eba8aeb141c28684c90aea393474c8e9f1d5e129c18489908aeb2bc44d485751cc926a618289949317141c28684c906ca0d7c1978721131626a44dd86f91d8e3abc1828e6495e32bc46de8eef07ca3b52578caf11b620fbc7664af187c20fec6da47e18e461c84b0543bd9d223b0cbb6931083cb0a2c628406183ca01841ee93f307790f661458c4c877b0ef41f483f51d990ef677583e31da1079603081e507ba00fc93341e5848208cc751823d1d7e396c182835f06d2081c01f806107ba3bcc1b2832f077a4eac1528e1f0512141c0cf8af10f821fc42ee80632555018612080611de6018412092fd04664cbc7514061a5fa49bc424823d040e07941ec80608aeb395c9c28e5287b30f6487f8e5287b3174493a90ff1d69018611981e525fa49bc72697691d32018494d41e584665da410392fd109215d43f0923f03ca4d141408e2924de081c4249311268a0c0c0f28281247e1444391850709fe1c8428683d90e2a17944268e2487b312941ec884d1c3138a6181823d1c5221347084e29840e4bf442485db109a38a23f0c57504664bf4937929b1d3115d69e78001040e08cc11e92fd0aea21548f2884924e2018cbb787e12ee60a2c77c85e524723b3472c976b08624e549068ef71bda09d49795773840e078c181884c8fc30da4391835f0e420a0415381e30bca0c0c91c87151d9a12ec77787e1261238d43dd8efaa4e308cc9e7824125fa49bc1b4835f24e20a9c033803f0106179491c87230e421044bb8c4bb0e1549c674c805d1c1e49c442253cf846608f497e926f10924f3cbb78e9900ba383abb7d23f00c638629e7d76d040e4f3c140976f00c6078c1838efcaedf0d941af83311d3206640a29271894a49c29e7c36506be4f3abb6ceb500c63a42bb5ce9d00c63baa9e7c33110994bf6429823d0466090410385751d7e3a8c77992fd048208cc103823d10a615d47518ef306d609047978ef304663a8c10387230e420a2c795922f060621ba91cc7250e4606cc1d885c50b353cfe26392391e6d15d691d85752ed24f3c1408f3f06d63b3491e869f1dd54f3ebb493cf1d6a3acc2d193db1d715da62e785d11d314f3e3928721098e4f3c2f286890d1648f476e8e3d1dcd4f3e79f93cf1dc63bf42d193db1e2d4f3e18397590b4648bc7664f3f9d325d7474a45758e4a1c8c0d983b10b8a166c2e485e51e7e15d434f8e9c9e7f3cfc9e785750d3e3c5c9c28eeaa79f15d434f8eb89e7f4f3c0318f3f1d763b1c98093f51d893cfe91c8f3f1e0e3c8c34f88709e7f4c0479f88710d3e3c529e7ceef24724c0477d523ba4764f3c78957679de63b641f28dc0aecb168c2d08ee0aec7177410487db113237eabb0c26724d1009e02d82150512009abafc4770c5e37fabaec5a307c64b5abadc5df0bce0922a08c2eb28215d662e885f4aeaf018425683daaeab0f7c21c85a92536000493940278ba2009a8ffc36123fd5d4e08693f72bad5d4633381e8ae931204065972cae6f0ddc3188dfeae5b150428e8db6a77f0e4cb9653a7821a36fc8f093a6927b04ac929833d2cd9082e105893ca1ab435410b820b1f2d4a6694c916d22960fcc8b853a585b60b7484e47c9851e08442eb81e5274a4efa160c06305164c443e482c0a5334a648af83df23014a661f3973690c7177494c4837887e00cc4318836ae6f455c1f0916c8aef00e424a82dd0aee4f9ab9ac2e120f54e9e2668df4a48b01a49d351a58a82158c922924e8a07140c2b94d1388fa11e4689519ba3364692569cad307493a3e29f8e8eae3702248c782dd22754a5e1ad83a4a337466c24a91628aef4a5c2bb571982fa47842af52478a3214f492394a8ae2304ac1c09730a86b1d9439c5351838e50d2959cdbf26a20652776c2c525650b3616694d31dd95c3e3b1959cae1b524492284e88c871a042aa8468884f190c21357078eb24112444c8250daa2222b34c37102fd24a603689289787583c5e1565d870e))) (q (ReplayFast.packedGroup 6 0x17ec490859a8f2f0eac38f8f0b082a173c34d8b97121e2e7c5ca85f30d9618ac8d54579858e1dac02480610af20f6403093fd1e2a1e5c783849517651e5e3cb806127fa012419687bb25c63c2a3ddceb91e1e3c542d685cf1e7e21548f280331be20204008936c806700cc726479780c24ff478a85ad0e4a1c7c2df865d0ede3c2c3cb8f130d4a3c6a3cbc32d00c221a474e806920691dbe3548f1a858f01843b593fd07b21c9438f876f087210ec16385b90ba21e1432e86a328651e162dc832d00c21c9439181b31e6e1e142cd85e30bbe3a9c8178f348f0b244448d840f092a3c7a2e8c0610ba23a2c0778dc48ba303bc6cc42c7887610e42e88785058e1e5c6fc8d9900ae5054bae479780c23a2c7608dc502a24cf472e478580c2012420a87852d06046a3c2c43b00c20124040804f030a4eec6fc45d180c24ff4196871f09260bc42df8f370c32174420a476f87b21dba3b9c5110a0e3c34040476b87b238e43b5876f80c22e9a3b5c061087210ec7208e8b1bb51c5e9b58e508d9f21943364639a4de1c9439189110b3617a487f8e948c6f170c761431f8e461c842f4831f0e1918665cf8b970daa2dea2e8c03f0af30bc46c244ef9d7e1bbc283835f06ca143472d84c9066612b41848b8a8937043c721449380924faa231c6951429085e10b92a08843084c758441f85162daa196c3dd065a107c73d842108c60fac1f28ed088c736e41ef8db088430cb41ee841f1cf636d46ca8ecc883f0f749f983d980c2144427f845b1d1611621bdc8511b6a0f8c6d8432d87ba0b1e030808a846b3bbc78e83e91e0d07560ea82351dde0f7c783423587e60f8477541d59d9a3b441f38ed4811f01841b481d503b616fc13d406180c2023c77541cd9d7e3acc7628e310d32556a0b7c02d27290186077808f00c236d20b1c505285a18da047c06102c60b1c6d88db9011e08d403081631b82168c0e685cf040e1a7c9ed843710aa214c6cc91e524de5d540b785bf1b8905be2e787250e3e3e3cbaa80011b8a396413a816e858f023c39285110e46141c1d885c5252211a20e6c08f046a01840b18dc107ba0f620b1c163011e08d4578416f8862198a0b1c08f040e1c9439183f102c60ec42e292911e4648ea0b1c3f10b9e023c118820702c605bc7598ec50b460efc16381cd038e0cb491e93db0d160ef4764432d805a21548f28e59086203a40718de5257638420b7c057040e4eec0b74311897604a2163c5c30e461c7c375416f82c63b840ab81511c661eec728416d8e461c842f4832d0e29058e10383f10b9e015c8fa41298e461c842f4870a811f01840478da901de3a72047ce6500c2023c0b782070ba204a44298849247e366c0b6926f02c6374497b8da11b6a018c9878e9e85070f8c985416da41636d20b1c16306060c849738da082c71c8c390886f1b6a435c6e44129811e01840b78e650ba2081c07b85f10b421f546e640f78d3e36e2047ce65011e03dc1f88055260d03de047884910a639942e8816f040e1f5407b8eeb08065032047ce65011e100c1f88eea81ef168477d408f82de1f5410380551cca1dcc91f85d1268a0c0c3e782811bee03dc0478e271df6213472f8e6081ef1dcc429932f1d99023e02a820702de39943b98df710b203a442a91e50a0a215cbb287cf050648fc2e8934506fe06b419d8717075200b472c935d2616126c249930902da03bc15c82b1011e4da416386b90d961b3c31c80f708421dbc094878508c503de3b5844706ae202c1bd87a302f9023e103816f1cca1dcc6fb802d01de21548f2930900aa5d949ae849309364c2c72c83a901d221cc3e78283262248fc2e89345035a0cec2bc841f0c321dac313862b0fa61b5c162831125ee058c3c9808f01ee1dba188c1bb1cca1f3c103816f05060cec2e88055268a0dfc16284ef056252241888125025e0da4288835f09fe1c7c0d98c33144a2b1c5a78d7d039251bc13d476b8f2e1dac8de81628c33107c3ef86189bef5d9410397588fab1c8c38f8eaa8ee7015410393110ee603bc78947739cca48e4103816f0e461c7c2f280e91e761dcc6fb93f50faa3dec22896fd1c013dee391871f2dfa3cda3eac5c50e4a1c7c17981c71e6e380422a86628ee7399402a87d50ee53cee0778f169d570bccb7e4df78d3637da74fc303268539960b7823f00c23704578c0ef1e15265628894e682df01840b7824c861b12ec92841e58e461c84385870d094a0c0c4ca416f861a0184283835f06ca14340b785fd0bc217fc19881e515e212fc70c83a495e32bc43908cd91a5a349437c8f4495e31c7c3908769034a05120f2d3f303c90ef670c8f0683cb2bc470c898b1e0505be0d985b902de0ef418680610e4a1c8c91c859b03ca1dca6cac3f71dd51dce0778eea83cb1dcc1f28d951cca0d941af83311c4a079430389b283cb1c840f28a290a0e143437c8e9f13e907961b2835f03c93a7e25f8e191d6139961038eaf1366181c755902f1e7536563b983e5040e1c8c390870b0e1a129425d83031d3e265691288628ee7081c39187211d2a17743b98ee30e161c3425284bb06062bc4905937729d51dce74a835f06ca1bbc18381e5866226520b7ce65077a0c340308dc103ca48e40b78db083cb36a41b4835f06ca17842ef83311ba20a9c0f28dc882df0edc6da8da90e461c840b78dd10ee6) (q (ReplayFast.packedGroup 6 0x3bc2bc8dc082df0cb40b780ef1b52372410a902e82df03bc01692390bca0184821832d1b52374410a806310e236b41798dcd269a4fd2026c02d00c201343b9408f8af248e202ec4791a9500ce2538bba805b0b1c039805d07b200cc19680611d9a00b47798415011e3bdc7458ded087608b45ca408f80663b340168ef300ba0b1c039841507b20cb403085110a0e10e40b78b9523ca086c42a8e990c56260477c402d858e00cc766802d00ba0f641968061036616e42108ef70b5210e493987e710c2023c13082171df210dc3458884842f1a3c9bf408f80663b3402e84211dee10e4163802d065a16a493987e3109216e41d480610e4a1c8c0d990a3246e003c2cd85e10bc6023c77e8e991df6085c1798eb4886f1c9439185df0b3627143538f02884300cc1ec84370d523c0a163c03300c236d401f8772843314442838f0c839b1a3c21e826926fd023e2e485df0bc2178c77c8efd1d32185435c81ad0ed901760198eea806f18bc3188c0a80670cb4030803700ba07342108f0b0b9e168c2e88f15011e3c3c30c80331be24b7410c82f11c720a0c8f288550d3617ba10cc22b1d7100ce1ec803700ba07342108f0b0ba23c5404786191e1e168c2e7832d00c21444283803323ca2154163942105e23ae410c8e9d130218ac78942c78b4600cc8f28855087e3c5438f8e39093a301469b86310bdd023e19680611d1616fc116822b042a36e475c8e9d007e4ef4249808f1e2e0b1c71c461984c201740e684211e16168c1968f0f0c323c4c30a868d0c5237c421f91e3006518a60e684211e1600dc0308045045a08546dc8e9d00d2020230cc1cd1e1e00dc02e84211e16168c2e7832d00c208b411582150d3636e475c8e9d277a179c78b93ff1caa17bc98a88328ba308b41158db924963ae2210d433039a16e401b80610e4a1c8c0d985df0b36003c39287230bbe4774288850708d6220474e8213010236e20e6c05d006e0f6403087250a221c8c2838721036650cc0e685b90bbe47742cd800f246e1744210868908d6220406c86191d4e084c0408dc48c330d7c390843913a64d2c473442186d21a9c13d80e71c56220421093711ba91746392871f0d4619720e6d433006e01842e880e71c3e22047518213039a37022e8d4330a22141c235803700c222042e8822d039a36a22e8c215006d10de392871f2ddd0b1e16b877480bb50cc4ca806100ba3b642dc87230e4a177c4408e9523ba00dc10990351b6101767688037065a173c1638e1500ba1fc442c832d045608b434f8eb31b62492cbb285ee858f173c7688037065a0184115822d042a1a7c7598db11d2a00fc032924b10be5d9477185ef10a649bc4198716839b019481a403787b20cb403080371da2073471993fd058e3b642e79765086e37a47458edd0d3217cc429926f00ba4bec70a405d80ba3e3a21bc03701da3b42163c03707b21c9438f85b9058e3b7421b865c839b00dc1ec87250e3e073476e85bf0cba50cc3528ee6839b00dc76883d9065a018439287230e3e1c840d98627058e3b642e7859f0d3217cc42981cd12222e7c5ca8b9b0c6a2d5c35785d10c724a4477186291d29174619680610e3e170c0e986191dc1073601b82c71db2173c1968ed1082210542e8857d0b861bcc77181cd03ca3a520e6c107277a0c440e6814d1ca11bce01b82c71db2167c2e7832d1da21a642f9885307b2018428885070e3e1c8431494331d2a18ae440846a8ba30b1c01b8ed90b3e173c1968ed10d3217cc42983d900c21c94391871f0e42174477194330c523a5449092908c5349bc42483ab035a482c43186f50df21db45ea862b1755174601b82c71db2167c76887250e4606cc2e8859b0bd2179474a83cf1dbd17460308920858f0cb403081b30b720b1c39287231222166c2bcc5df28650b1e2dc80371da20184392872303661a7416344379dce0ef63539432858f1eec5e5403787b201841de803708722e9a01bc0370b720ef416383d9065a01840d98ec30e4a1c8c38f8f15173a12745d38bb5123618bc2cd85fb176100de1de82c7006e0f6419680610e3e10dc2e185d10b9e15e478a849d176a2e8c317924c8af34e548ec85788ba33c2c7968439093a2e8a21bc3bd0b520b1c01b83d907560cb403087250e461c7c39081b3086e174478584391752245c4898bab24e62e94314859b0fc61a3c2e488491e561db494885e51d463cbc379920a8ba310dc1de83d900c2174421c8699174917462e783bd058e0cb4391871f0d36174221bc3bd0b520b1c01b832d0e461c7c345876f0b9e17cc9268855093a47949ca84368edf1a2c1de85a9058e00dc1ec832d00c21c8c0d98f0b08722e5448b9273082a1f9c01f886103b209849bf941d1e550ef616383d9065a1c94391871f077a3c3c2df865d0d161dbc78585cf0ba3493424e84378dc63c521dec2c707b20cb40308637086e1e5c1de849d172e246c3e78f290f0a17423e7c0610e4a1c8c38f81b31d1616fc6fc859b0bf619723cbc10700c213fc04f843b031a2e8c0868a46886f173c3cb869f086d1e5e16383d90c6e173c1968061077a12745d1847b24991dae94894328af3173c34c923c877b018479b8e8b1c010b1e3b582c70af236e41de80e91be10ef603093fd1e2a16b41ec832d03663a2c78787970b722e7420984cb0e4a1c8c78d83bd0f77) (ReplayFast.packedGroup 6 0x16c410b916b0516175c1e0868b0d5245a430a80330d9e1ec21e0c3b1228a0fe48b383dd061b162c2c18608842f0ec48a283f922ce132c94c83dd0b06412a0f1c599039a0ec42659299040e0f742c183e707c20fb48a78243048208ec8918089221e018c0f1904b22a5078e0bc87270b22160c1d893110f7e1ecc0f18deb22a2223435487810cbe36fc13081bc83c74c443df87b30a0a003c1d8801d0b56099c3488615038218ec8088431017907362e883b110b5016e03d82070b320f740bc858b0b06217c1e083f70de60f7c1fa87790ed63f247e0860920961a2c3548fc51f8616a402d8f8d0072099c93487b526fd016e2d4861507ee0fd41ef8fc11b6a36cc1038021002e003c823823f1f363e942eb805b1eca073442e884924ea078c7bf830d1f8d0736007801d039a085c7a982610175016e02d87c88ef3217c2cc83c107be0fdc1ee8017001e020c7df43c190be01ec1e08a0487fb0ff4afa43c1840e0ec4274883d0f3646c43bf8dbf1c26438c6f5802f013e16b4313845d07821fac3bc81c101125a644b981c7297624d242fc59907ba0ec442f88571f6a2814274883d0f3603a4709485f8762217c2cc876b01de3eca42fc59907ba0ec41f5885f10ae3eea42fc59907d20fac1ee83b110be215c7dc485f8b320fac1ee852b0b06412c3b5885f013e384c3cd883d140a158429d951890bf0ec40768f508ed70f7442b407b8b320f7400b800f010e166403d876a90b7216c7d983e71f69216e1f983e11f791dae1ee858b0b060ec43b58fb51f7a0f8c42d476b87ba162c2c1876b07be0fd43068fc08ed70f742c5858307623ecc1f4860d1f7101ee2cc83dd0b16160c1d8885f00f620f42e884e907ee0fac201860d229117461fd85d080f716641d8879b23621dac7098deb013e189c22e807b122d217e2cc807b12391dae2cc83dd0b16160c1d8876b0efe45141f8885b8c1a52b2347c68f1b7d1a86350937290af005c007808290a320f42744787835e06c43c34833907a1e6c87e4773870a5d2230fc52b285237aa2ccc7730faa0ade2cc82b70bdf15c42b4856d1e323c6c8e142b78c3e0adc2cc8179001e007405e883310a217bc4df80a70ade4092428c56f230120ce15b8599106617bc7838f050a96470a419c00f02f2007430f80bd0b3226fc0538def204a37c42b591c28fcf005c00783b108261c5c20847df85920d0c39847cf858a5bb23b9c2b70b321dcc27485ef13c51dce3b989c9076220f43cd91b11c2637ac04f862708b91dce15b8773107a1dfe3cd91b11c2610fc6f547738b3214ac2748563099614ec2a0853d0a7e1dfc3b987bb8766565a3bfc7bb13f91dceb488a148d43029ca1542b78b321dcc29587d5056e384c3cd883d09d2158c265853b0a8214f41d988ff13ea11ac0cc94e2856f16641d8914522ae1dcc3ea83790e4e027c3e780a71392117470589e30c4e199435286d11bd61da450a888b0d0e37fc3bf89630a7a0adc94486a08f9f0ec42cc87270b06165437191548ee70ec48ab8ed11d9e1f4a3a5c58b0b2a1d2c38546398ae2455a2ccc9b30c721dbc2cc87df13b116662cc876f0ee6132c1bc852b13ea121caeb810d0f2f1e7440d84a08ee713743ea476f8b32132c295876f08621dac41e85610a7e1dcc514476f8ede0ec43cd91b10f9d18e64d985990a560ec437986390f2e27643f3883d0f3646c47098deb013e189c22e89be8fcf132c2b085410a7e23ac4f689bf26ae19dc24089dc8f2f187c4df46398de626cc31c876f907a1dbc2cc84cb0a5628144e485610a8214fc47f8a2926ae19dc3cb47858f0a15823b7c61f139116662cc800f02f2007430f80bd13920ec43b747df801e05e400e861f017a0ec44df876f814e1bcc80a8de70ad61dba2ccc5990fab1f54b6789d88c3f14b430f47d5833625f23b7c3b1202a37a43b747d38ad61dbe2b791c28b330ec42cc876f107a1e6c8d8876b0f9f384c6f5809f0c4e117487e89be8b330ec4209853b0a8214fc3c287970f761664010800f07660074b84846a8f77538c89e813d12111e5e2408a148f0b14fc29e853b076627f42348677090227c23bac4d313e91dce1d989c908ee1554acb8a148edf14ac3b6c56109ae278a3b5c3790f3646c4adf8e128e2f181c04046f588f2239a379c43b0872256a347d1cf1bd518e63cd91b11b7e127487146378d92041caa3462b8e4215348e14629929e0ae44d6461f87660ec4a68845b0c33189c04f895a8bdf125424b95468ba30ec420083ef22890f0624e83c086330c649b045c58c36187c1554579ac8a4db20f1c3070516078a21bc10f02162922210cb7f021a2902196c5a50be50b1e1bb86310a3a1cba07bc21d2265023e1ef93632c69018630d96c70cb9013629794348067099c10e9268805b143428387230e4a0184196802d076241042e29239009a0b1c78380f71d72213c0478f0b0456108494885e91dd63c4c7f28f17097e1a5401944219d3a08ac775976b270a216c78b85e51e25023e047802c87b312ac72742c787b201341638f0a87b300b420493f2858f013431b8f150b4217b407b804d005a48e42e485c5065a3bac93c8db90596015c98c40f787463c6c026c04d01ed05be10a822b1d2103de07b80ef1b6903de392802d07621c8c2e2876b005a48e40b780ef01ee1a5c6e085df1b9105be016923902de)))) (q (q (ReplayFast.packedGroup 6 0x1de447c8a1f0bde1dbc15182a126951dbe6cd88c707660ec443e846b08b2152c32d8a0514361dbc5da47798bde162c2c886891b32160c1d987790a9614b40f1846b0c4e0a8c150800323861c7c32f8d9b12fa4d2c3a547e9805a0ec474e976b1da23bac04485dd041200e42d88dc28ef317bc2c585910d1236642b584cb0cca28143f487791b360af44a447e989021facb8687e88fd70ecc1d88d1309d220ec44894911b0a25f23f4cd9b057a23623bcc3b30762344c6c2874a8bdf15ac3bc8a150bde11ec4e44779940a26443bc40ab81561fa23bcc7eb0b22160c32e876923161de45124d958762455c8b683e3230d1fae3f5854b0a9e13842b54d378c16545a3f5c58b0b221a2438f87eb238614bc4398d9903512426086951086f70decbb3485f9a6e1c7c4f14775857222aa3a5c85f145d1b5e29f8541121118a6016836904f115ae2b58d99039a0ec436b84130c511b5e15b8a05076a15ac1d9855708d606641e48775002e003c1d8808301021044103823b048615ac1d9855708d606642c585911b321a2415b8a05039a06846ca87490eb21b5c5cb821780b6085a36bd17f22ca445c41a90b68ad70adc50285910b16160c010801707621b5c20984110c1608ec1218c0503521a241c683a50ed221cc2a784670e96050c3ba966b0ad642fc8528e252155366e1d983b10a6a02e422d4d998766155c06c846a9b2b0e441d24d858cb65d3a689c5910b060ecc1d895c508b61174473c5330cbd22864b9853f03d2158c1a68389107a2284a7c88e69323120468948df82ae41ca2b5c56b132204b446f4d378a2e25cc0b891c29a2711e44e247858f0a13a2602c555002e0ecc00e927b08d12ed6240847d13592e5e24088c6971712046894b5787622d5ca5683e316ff0fc47da4b57876245141fe916695e30ecc1d886a32e29291e364891a9483134c096973092270f7448947bb8aaa1eea4fad603123524760b9891c93db233402d8a2493d3135c2af91e12bad03de11080f692fb25f445049e38a3a146c4e7493d821e24f24ecc55f23c253724e9d1fd0abd26fe0b8853523852606097975292fb016c4814977868658924b9c51f0a3622da4b7c39f06d92486ac383a491171d8c97c94a70ca214dc445818d29aa162c00b896f2d0a0e941c5897312ee24849c786072c9d25deafc887292e7244c49782b1129d25be3b192f90a6e222c0c68021001e4c9a490c3b10825247639095f69237194439b47d38a661f4a489c4e70399243e08f818c88c30ecc1d8865308c11e363b1944685c71e3417148ef8ca219d2475c3dd09cd22ee43e818c9117003c00e970f0ec602fc32894a690f70d0c9ea48738e3e05c429b91c290e3388ca26485185920d0c17e47e9916e23442c88583001e0ec400e80c30cc62294a3c8635111a458c8168809087613a237dc2c906860e2c19740ab80b6273c2c88583001e0ec400e80c30cc6251c055925d202a40b43cd843910a11b2e8f084e8892b22cc4d080ab125d0e9e02d810d13d10c760638192838b0e1c749411b8042003c1d881c5238605c477287390236391c24e89e900b622ea0e2c49507623b9c010800f13c61274724811b038a138439085950b161c2c7a28f030042005c4fa84ad1cd2068c0a141c5894a00b41b289e30042003c1d88ee7093a392408f82fb10e216b4781871f0b16005c1da887307ba2894365888b09923d142ec831d038a1fbc43194eb1d62375411b87e8838b0ec4773802d1d1a00e40d5871f0b22160c1d391e50f664da499181c50c5a10c413086631e710c762ec8303063a1bec758887b0fe2218a445c721005a3a342c585950e1a0c7c1a28eb104122482439c9b31e060ec400b800f0106262a438c02d1d1a008400782d705c2047c724449587623b9c792849513c521961d983b51e823d0c28a44618a6a02e4230485b88f2158a3f3c10d2e311f26092814b033e031c07842b78f921f9c15b47d387660ec4a5147c98f920adc3e9854b00f61a9c2b947c9839a1f223dac24103b50ade2a587d30b22160c00b800f0b2a0ec400e885b08260adc9d785730a5e14c432e80bd0102572412182410dc609fc3da8a1b057a251a3dac3010f69217e02d88d6856f1d9403d854b076611ac2c585910ebe1a2406c8665018e07340d38a25056e235c17688a090b70c343e947eb802e003c95381208c5705c4298862a8fab274ca3c89488fa70ec420886d68f9314bc29889b700b622ca3dac76b0762466c8829141274a25da3bfc909019625ba3bcca150c5e27223b5c76b138a18d44a0476b8c5e18c449a46f38a92130236bc1cd13651b3e1c692828b5716acbb045d784ce37ea2e8c3972d5d073600783dd002e020c0e64599adf222322b7c8750dad15ae095812f11dd0f062a88514839b07341e0450580b622da267c3b525bd0f061d883c11f6e3efc1ef8fca87830ec41e083eb07ee451a1e0c3b1229a0f948b2435d8a820e0426742178902286a0f1c52d29a101ee2a5951880b71664019805b07660ed403d85ef0ae215a42b683df1dfe3c0c28a407b8762078c1ae807a83c70ec40ea407b87621f4c94c405b87660ec41da805b253215bc2b581d506ba145202dc3b10ae215a42b68ee71dca470a019c07b00b6078c2cc803308fa1f52019c1cd0762132c94c914507f2459c1218241047644ac04491110072) (q (ReplayFast.packedGroup 6 0x1c5e2c885830156198437a80210faa1c5c2c885830cc21dd23eac00f003a02fc20784cb0b22160c05586610dea1f543b5901f01d23f3a3eac00f003a02fc37a807b140a1d64274883b107a46bc3cd85910b0602ac33086f500f628144a294c50faa02a44e447d58042407c8d48f550fd6287c07181a113fe23e23bac76b231502ae42f80ab0ec61f5400786f50b06181c0ec8089001e007406194f120491c5e27e91e681571c5c3ea86f500f628141d88413082a132c30380ab001e160c0ec808900f628143dd8775043e0e8c10e8fa68fab01ec50287bb0dea0f7401085910b06003c1d8801d1116198c05f871708261054265860703b202243ba821f1fa23d547da8fcf0b5316a441b4717801e005c38b885e8eeb1dd429f89268deb008423680c7076611a42ab85550a761f9c265807b140a264437a88651116278c3ea486580f606a23eac9310ac20e2441e8a2f23621f5242fc0210b22160c35986af0ec6198a3f3c3b10826104403d8a05002e003c38b89908ad70084a194569802e0ec4a9184130c0e4dc2282c9a1125e18d44db42b78ef61cba0f1c02d04ce022208dc3e908063eca03dc02100f500cea938088804314140f18727004228140198531056e160c2ca85710dc6046a282c021140a15a415b42178a46121c087888883c728940108a0500660adc2b488728237046c432403380422814019852d042e078c32983b10766571422d40338ad600cc28289ce8fa7087c10482211f4100ce3f3856b0042281415b85910b06003c1d8801d0ada15a405e87d30cc6228c8e180a7076200cc6fe84391bd11f9e2b58021140a0adc007801d0ada15a405e87d311a216442c183b10cc622944518635015237f48e147d3802e04848e18369005a09da2b5c021140a0adc2b4856d042e005c007801d0e3e51648e180c302410a8e86582131f1500ce15b8def1be215b42b491c280431f9c3e9853f0066156c10b86650ad6008444581a113c622da010c56b10be1f9c3e9853f006619944b988a103d2158c010838710762244151485f8fce1f4c01982170cca1d8c4f181e9071227b40d088fe854714fc42f89690342016c455402183420e3c0b987e70ab6085c2c880210b2a007438f88c70d461944b1c825f06da5bfc15148c78e3e00cc2ad8217001e1cdc46388cda55a58e417989f4918f156c2c8801d04be0db4b1c82e92c0522de7cf885fa92258a43a347e788f200cc3e982170cf6254c332853f070e1d1c44d87ad2a421bd40d086650fa614fc23c8033042e19ec4a983870e8e226c3d688950f361fa400783b1003a25cc05e88b700b653143f38e932a4224d43b184cb0dea194413f891b08260e3c92583a48fd311e423e89a08fcf11e44e747d3842e1eec514477fa2ae45b41f28fd48ef3215c5ab474b8a7e1d02315c38303d1168e36594dc8aeb135c3f3456b8cf6085a1d3c53f13b10a8e00b800f076202045ab841512220ad44a74033806610c410b868b07660ec41d38af10a6a5c5422d86a522ae45b48c38d950b9e168c15180891d16081c91e93d710a600042ba43a7842e1f4c01982170f7619943a5853f119a147c0f48563069a20f43cd83a702fd119e133818a8547168c01c822127ad00ce10b83b307621f4c019971513d900ce01982170d46194c31387d30f7619941d882a3145e147423e89bb082219ec265877f2c550a8e10b82a311361eb423389032a4219ec4b444678546226c3d688952362085c28e872f06ee2364a90867b12550a8e29f82170cca52443a383870cf62372019c2170fa6189c32980330342085c3dd866511ae2344452853f0a3a0ddc33d872f1156220c1c3945c8067085c35186530fa6156c01982170f7628bc4a3853f076211f44db84110996530210bc2a30ef2085c299891d1809085e2338a050ad6085c3bc8467140a15ac15187210fd2156431547e9980a0a8a3bcc467140a26442b5462b937e2e5a2f7c5910b06239c330456b8c5617bc2c8858313da15aca468d130cc115ae2b5862b035115ae42f82a30ad617bc31587e913da0e442c885832cf239c433095c909c2139c39b84bb2c0642e484787790692053489a485f8fd215ac2f7862b13da189c87d8a05099613a441e879b128a53143f5c8c70c6622da3f4c2a30c561d644f6476b8ed6286c4a38633139d18ae31582a28eeb242c48b873b124518ae0d08c048baf4cbc3d885d68bdf17bc0d0856b054617bc31587210aaa26fc502887310be1a1c1da87e90e92138426481250eea25a448180cb2e991fa639089bf0c56281442f887309961384822877513325c444814775942a258c3b988fe8bdf0a8c2f786870eea016c007801d0fd225a43b78759017a254c05390248fd30ae42f747798b16160c00b800f076234da3b7c7591b7517be46382a300b6286c007801d180a247429980bd138a029c4ee88c72b9204347f74467854615ac602856d12390a8e33285910b160ecc34482811b3217bc3bc82a308ce09846cd876f140a152c29681e308d6189c15087e90006470a3b7c8c711f2287c1c4851f03d1119e151858b0b221a246cc877911f2287c2b584cb0cca0ecc233846b0a965c3450242a38b22162c1d982a308ce11ac3bc854f13e21a246cc88f9143e0e2433296432921119e2f785910b060ecc1d884671a265c54439865e8547162c2c886891b32) (ReplayFast.packedGroup 6 0x49bc07c81c329d60b5c252814309be068c08e44c786063b240168e8d04163754111802b06be1c841b28eb106620cbc781920b0f7e1ecc9f3815d1e863c942f984bb0386224c2d28f3083f73b240168e8d04163754111802b06be1c841b284c70606176c0fd8eb1065e04fc781920b0f7e1ecc9f38f43112617ccb3f8f3083f7131c764802d1d1a082c6ea82230e4a1c8c283835f00da07c403781fb03ea38ac0cf8f0323ba1bd479883f116d6032c56746f59d9200b4746820b1baa088c1b285b50b6e54f47a1898b05ba2dea2edc35f06ca0cc40378332898f3b241058dd5098e01bc30944c79e063ac42ee84c71e8a3b240168e8d04163754111802b0e461c840ae8f250bb63d0c9f387b110924c5c93a8e6900d612ec71587150526179479e45db8e3e1c84b3944c79d62013c764802d1d1a082c6ea822300560c1c2ed87bf0f664f9c7a18f03098e48ba309c1511cd1131e8d9898a84173b2410584c70dae184c0168e8d043a0d9431f82fb0dea08ec5c246f58e460d7c390836506620cbc2f097708c7f1c8c38f863e8daf00b474687230e3e0b5c16e96891e85184e263802d1d1a3b2410e87230e3e184c31fc5b50dc5184e3f08f451d9200b41b282fb170a08ec75883071929131e76484c70be700b4746871f05ae0b743738f42898f3cc41058f030b9e00b474685a51d92087438f863f26023b9c01c83e303861ee43d9921f10aa49cc2f984c708621a2c3098f388c7f3cc4781802d06ca0bec64f85f987d23c6a105c20b1d621c8c28387210a1a17e443c84be8bf33c9478185f90c7e05b47a2868d894e349231fcf251d92055473445f9801e06d4392872307da0f847988ee70bc616dc2cd420b9e4a00b47468ec90bf239a4781863f041517e67648f250bf21f043f88f0321fe18fe1f38f1a8bf300b4746821d1e06177490593170fb60c0c140884d1c5517be2be870a8b530d7c1b286ef066249aa2cfc207005a3a3410f82091baa49147584595821a05f22c8c00f04f609e40489210886f15a413c4177801e0e4c12a82c9237655d40bb94390db2008cb9196a288530e442144421886e10822c5c44f2dee1cf22c1c583175e134c5d6458389ae13445dc456b801e16fc9f04569801e1a4c090450580164ba21d9c3b30a0a406c21c90128a0b10f421f914c876745ec813843b22b50c3640d880480f712b47a240178ab20c32007c00f00f60ecc00b8d9b0351133e1c48ecb09a6211a007c3b300f628140078991099e003c00b807b140a285447f8a2913920e24aec851b1d36258a267c3b318090c4e162831283b30e2c0ec44bd868648ca24ac53f281d11ce2408463870e5d42230c3912bc900861c691d4801f01ec00783b30351003e3dd8a29002e01ec502800f034211843dd86d70eda20ec44891af004209541c6920f11fd008601085910b16160c2ca942708d9118600b807b140a278c230925a876b14fc42d43b380420ecc2ab8468801f005c03d800f11161944b878763119a1cda1d8c0d908e50c363ac90f683b30d0c9f141cd8a9e1322061c0c321ba08a47ca40c3843a087c7d640ab87123b2a042c3a3049d00762fc821d044208248854017928a021401083b11c16008427e83b1010a4e44313846d018e0ecc234855526ae005cb0c82bd00f6281450a970f0ad2132c00e89030a3a0ddc6ee8784803b132c00e89f913fa016e28e8f4c803b04b426595412969005e00e8017125e0af44d64017802e007403d8a050b16160c5da860916ad005e042801d00b6005c9b7405b87660ec422d85ef08b9007602d80850042003c1d8801d0176382a02dc08507660ec4b8a805b00f6281423e885707622d5c354877e80b701ec50287bb010a5c3c2b583b3076224bc4dd89b70a7e14741bb805b11665c544df86270e5e2234404851d076a1584265863f099e12f41e4408580f6281405587e90156005c00783b1039a030c8b49151061a02140ec430d87620734061915122d20c34055846304863f3c1f289b288c70ec40e680c322a245a418680ab08c608ec0ec4463839a030c89a83b122a2118c04485b1040e00848c491692236018c24a93110f7e1ecca0c87d5203d12561d881cd018645448b480ab03b1118e0e680c322d20ec48a8830d01564b140eccfcf07ca0762061c07b0b22160c3308663061a1aa4055888b1226003c00e80c3092a4092186c5910b060c3442f8660861b073405583b122d245448c183e303b32684497800f003a02fc96741cd8156008431381cd061a118c3bc81d888c71d8c355430d839a217c3b541cd8c4e02ac03d8a0500420c3435887630a0a07342658774861b02ac18641d9925e268431989ac815716442c1800f076200741ee86f50156198438b841508c602240ec8233017e1f9c346859f229e16a480e468d8042408413487ea8b3f167c007801d017e1a344e289410152405c43490068fcf00841d89169231245448c18f332235118e1d887170dea003c00e84630fce453c4328935087e20da432c00f003a09ac41bc0bf20391f9e23180ab0fcd1fae01083b122a6003c00e8935087e02fc81047e784ce1a6c4a047d5a5e611b2231c7170b22160c05586610dea00848c4846323051dd601083b3144a27244a2873b0a7611a238bc0ab0dea1c5c1d88413258a02242c885830cc20084007801d017e28548d482651289))) (q (ReplayFast.packedGroup 6 0x144439184ff0e3e060c1839689010e386435482790612030c10581e304464d1c22c831101123ae416e8f1486230c445ce83f71d660b747704311805a39cc74283f708722e520f1c02d06d209e45bd8b5503c60fac77b82671ced0c2600797392c41082e061802d1b5a369419095051b99030e01680c31b5a08746d240c3805a087c1148e6e810f1c7c391807b03460c1cb44802d06d2144427f8721010e16dc2d982790186180c3b481a708b20474060822304062fba061c71f0e460c1cb4480870b6e16cc061802d066d030e016836904f2030c184820b1b9a3b841fb8f1486133aec75983fb1b59082e10e82dd16aa01e419040c3805a0da413c820b01863c7c7608edd282e3cda043c00f005a1c943918086860f003c01687250e460d94a9e8087860e166c2f18087048a183a043c5fd010d0c1e2c693c8860b1c9438f82df8b661972111c02d044639bc74382df1c5d088e94082dd05c238c210cc5b3060d060e0de9305030507566978a9519465b3c690418380f6068c0c1933306be1c7c390836504320cc43778223027a0c14a19904b132a16dca9e81a7018e075418494431a590c265928a35160a5b3c590430580f61444283871f0e421da4353846884331f8403385070a1a499c00584bf028d060e03d933303460d7c1b281830fc24c14197418383460d7c1b283330306178c11d95ea83070da401681a3043209dc4ca80650116020c103803d008213fc288818d005a0d9417c835f06661c7c22d81d5030626a418290031cd90c16188830506123aba0c1cc91150e2fd466a8cd70306336a188ce571c5a439c72843078d52197a0f2c02d1d120b6c72241bd834601ec01683651d7e0794183824700d20c7c1bd82f926de38fc0168e81043a0da427f871f0e4237e413b818d04ca06f45f88bf314b21edc0ad814d021a14ac43a8f1d1cb615c41888beb1e5e14fc2b0883d2362438c2d7922c86f70794016830724c2091a18fc1e5005a0c1c12380691d023afc16d939d1c7d0c1e04581e5805a3a0475f821d06ca093c0f282fb1e5a0b745bd837b005a3a0418f8b5504ce099426341e5805a3a046e0824f1d7e087477983cf03ca055c0748e3f1bf20c1c797933d09dd0c1e8678e2883cb00b47408ebf043a0da41af8ea30b523cbc0f285e5060e3caa1e7c3cf06f5131e6fc83d71e51107e0168221042a39b21e7c7230e3e5ca21dec22104123a8a19bc08901de3692190c02d1b4a099c6e241e383c63c3a101c02d0642080c742432184ce09946fe431f805a0da413b83d70c51086610c936e84d30b5c373420b84ce300a101c2691bbd068e1d1807a810f0ef4307407b805a3a3478180871e62082c2cf8e4906423b9c2d883371e4a0f8486987e324de01ec758806310c64cec25282231e8901ee0d18f03010e3cc410583371e4a167c724802d1d1a0c8477385b107c2434c3f1926f063e375424b909f04064ef4734807b1a350c7e0168e8d041a471c758831f1e890cde0438f310346082c0168e8d04123ac410184e28643082c10380871e6200b474683211c1a178c1048eb08643003c78180871e62082c10385b7255e3d142cf8e49005a3a3439287230a0e143479284bf094e0c844d3859b0bc63ac41068dd500820cdc0a78e6886433c940438f310b6e3c0c1f792771ba9082e10580871e623c0c0d185070a1a0f3c2f087e104460c8426084c71c1a137a1e7c20b010e3cc478181a30a0e14341e784bf0992131c20f84dfa5ca262a20fd3a1083d131e781820b010e3cc40d18243083f37541f58f1a879f107c1058bbd010e3cc478181a3048637541f783ce883f021c7988f03094a088c7a284a7079f138c79242238e461c842f0870a8417021c79881a304163ac411c8b9c8417003c78180871e621c9439182231e7a177c105802d1d1a16dc2d98ee70bae3ce2183c2a7083d088e8178f028407141c286909f063e1322043cf03005a3a342d280871e4a0fb41018f45094e0c1c944420383460c7c7588f0304063cf40438f2507da00b474685a510d1080e78180871e4a1c8c28387210a1a080c75888791e06021c79283ed0a0e14347a284bf0d19080e1f6802d1d1a1694107806304063d149ee93152675080e0168e8d041e0fb42f281e4810f3c0c2fc81a3010e0c7c7588307005a3a342d28f0303ca179479e83cf1e35021e78180871baa0fc40168e8d060e169479192d683f716ec37140879e8a0c1c0d180870fda3c0c7588067060e00b474681fb04063b9c9b78e0520a24cda101c067005a3a342d293011e864fd4101885501f21ecc1118e4883f73c0c1f181fb1dcd021e7a28f030a0e143473484c9095a021c75885f91069021e78181a3046e01a45cc808707c601047734307805a08847464223805a3a3401a87230e3e070c2fb82d725a23d0a105c9af0b3507ee0209266834707ec79881a304163754764802d1d1a3c0c2d2822300560fc496b8cd9067a40fa0fdc1a303f61f847a241fb801e3b2436b81a3041600b4392872306ca18fc17d8c9f192a25fc1838eb10bc6166c78185b71315068e781800f098e06d41058ec9005a3a3439283690e460d940d18f310bc6166c2da85b70b6654f47a1898b1e7209e416e826717cd068e764820b1baa184c2e7802d1d1a16941058dd507e207ec764822300564b5c0ae815710aa214c7928e490f66) (q (ReplayFast.packedGroup 6 0x46e412a91c504ee074418985a901a259f2189c25504ee0e3403d91c90b7e54948e584c723ee01b401042cb84aa01ec1c682cb2aae50e41b642cb871a01ec0219575262507ee0fd82cb045608a47c942cb83f6436c1168f8a83f7087436e407b86ca1c7c391802d05f601ec0fd862881f322749a588d280f70d9401682fb0e461c7c371872506ca00b417d871f071a0e9403d87670f4a15c40d281a705f2041c364803106d2144428384ff0e4214342e0953d083611643f5807f0fda091c0f59257040659cc2618c3515d2475c40b80f92a8e30ca07cca5d14ce557c52f407b86ca00b417c82fb0e4a0da4288872309fe0e3407c818500f6030415582a5044a0c4cb0b40f98e3e1c841c683a50ed20d9401682f905f61c8c38f80f9007a1b8ca9e85bb0596093c3ff40f9871a0d9401682f905f61c8c283871f101a045407c81a90dc6067ca9e85bb040620dc15086ae906f091c00e8b60901b0d9401682fb0e461c7c371838d06ca00b417d83690a221614a9e85bb04062034ae1802301a20272406c02d0596093c5b047ff84062d823f6d74b0db259123f5c0311c324ce420d47e98022001c05e47e78cb653da3f2c7190a461f7227ac529021a16541dc879f0f3a201c40d844309ea1282213c25d084d1f8e23e84e88fc31484b2847db942211b4092866508ad1f5634391f68f83134c2b047bf8a7a18fa3ddc0190026175a3dbc7030dfa07923dac4d31be91ece2a095768f0b14dc32d80b927651dfe32d94f28ef714fc28c877b104915ae12a82a5239215ac13b477984aa02b4068944a8eeb15343af83910e9d1db6297938c8ed759b40ca47178a9a14bc346c74f0d1a1d4238ac6810cfa0792385c02b041a015475b93448deb178436181e48dd743b496f46d784264c42349c3e9090620347c7468d8bca479c30d81228ce35cb41a68dfe8c7f14642b045f38a8e17ca309c799110617d22fcc3c5016a116a2face131bd6027c31393588be70e248d7889113fe1d1c063866527a117c6243853d095d17a62a097330abd0b36023844f07a2170439e400f801e0b322edc00f277d175e00790d08b9b003ca8d45c9801e3af22d8c00f214d16a6007958c8b43003ca7f459f801e54fa2cdc00f2e3913be00795608267003c09944ed801e5b1226fc00f2b71131e00794d288df003c23744ab801e507214ac00f052912a6007959287b3003caca43d7801e4cc21e7c00f2aa1034e00780d2877f003c9e2437b801e552a1afc00f2a050cde0078e1c8643003c349431f801e4f82189c00f0ffd0c4600794728613003c3384307801e536a15bc00f299d09a600794cc846b003c9524225801e4a42105c00f09d9048e007812283cb003c2cd4023801e008a0f1c76912f107062e685a10be106f601f87b48347147429f82b680f7010c9f7403180f64ccc018416f8352066426440878a462222018c031046a05bc04385ed0346081c1658069275905b69e5833303f900c60b78031037a1434288802d0a0e13fc73a816d0416070437784bf1a490706007816f006206f42868511005a141c27f8e7502da021c10581b50e4a1c8c74485e90b3606fe2ce928882db00b425284a709523a240b68e4a837b003c0d1808702de08d410581b5005a1c9439185070e420d9428685a5037a17049f8859b05f217242f485f5097e21543d981bf16f6328c64c81c303e600d464886f91c8906fe00780870b4a068c0b7820b0e461c940da8235037a17042cd93f10bd200c40df81c1094e4a220e0ceb505b638d20dfc1e51d8d06f600780870b4a068c0b78031046a082c0da81df005a1c9439185070e420d9428682fb037e16f42cd85c90bd217d425f88531a4a2e746968c9f24de150c0f981bd095633642538383062506fe016836503460bec10581bf1d823cdc16e8c9e837f00b41b281a305f6021c2d2816f006208d410581bf037a088c2e792d70096215442987b324de070425581e31bca393c07c933483c70b740ae8e61060e37320dfc02d06ca068c17d820b04ce18a45f34031846a082c04381a3005a144428384ff0a1a39f475d85a5044a3bbc96b88550f6643e471d93f11e42078c9f381bf006237cc1eb8268846b082c04381a3046a3b540168e7d1d7608942d287230e3e3bbc91192d705ae078c42a87b31bf61bac2dd826984ce3c7a11ac20b02de021c0d182350b4a09a47598ecd044a173c96b885510a61ecc93790f9095605747198e511b6200f4183c06f010509a61348eb50442173c2d283bf25ae486c6d6885510a638c4183926f07b109a62d287230a0e1c842868225282e0c2413483bf1df60c7c01c85a50e461c7c3d98dfb03860b5c37585bb04ce3bda134c71f1b6a37341349222861308942d287230a0e1c84286830906220c7e42a93dd10f23bf2188d0e71c6a0c1c0aa8e52861301a411290e7282e1c7c91182d7273a1b9c721430781f200f43f24235805a144428384ff0a1a39cc73a85cf005a39bc11583bf243636949308e2e8417021c10583ed07fe3baa105c5ed046905be043820b02de0c1c6de83ed1b690c1e20283f11ddd05be0d1808702de17b4016820b04962e72105c1a3005a021c2f692ec83c73aec16e8f20837b3bec16e8eb48307060c0de8be90c5e2fb20dec6350c62329a0c1ccab17e218cc66540c380964392043c1bd034601ec016872506d2) (ReplayFast.packedGroup 6 0x342544287801a0a1a1ebc00d07ad0f3e00683ce81a70034069435f801a0d7a188c00d06210c260068308860f003418342b7801a0ada134c00d04d1082e006820a8247003409141e5801a0792011c00d00450cae1958738843b189cac04203842208747c4400d840609840064873823e107a425d0d5221a437c1068fb0906f150440647ff912246bc2a387ff0329203624097368a9b0494b2f439b873615323ffd465249d1eee0e586748eaf1acc30d86b4865353dc3138dfe81eb093401f824680b30ca4191836c800b03d402c80048eab0b3ca49402b80561694a05475190fa213426047358b6a16cc39a474384de0c9238bc00b000e051a110c2211bc51bd643994dc8dcb09fc821845c81ef03dc04446d7a0fa052c7d4468d87260d8416883128bf30e5c71045f1899a17c22e4c02d0e85165e29a85f88b2b14942ca43fd87ea0ff22c9c35923fd163619e8eec8273220409c405580aa1b5a0dcc1b90de9161601e936a8a13002c3dd44bd871612f2111c35b044506f62dc81bc89ff191ca8043d9805a3a321dec71f2aa90c561c98314873b0e6c90141398bce04e21bdc4ab0b910d8e1b19552852716cc67e428d82e2212a144c5b32bd90a1e1cb83d884470da41bd41b78aa21edc3a741b58aa206720d9d56d2cb65c3c28c8bb10a3e29243c282bd16b506761c8802881f311f42408b9a80531d64346401f8eaa567200dc2552a6500563ab8716801b080c006819d1eba189c001839d036e06cc13b802901720a2400a8965129625ac4a883730a4e1cbc4468809034e0ed44ac4015802a13fc3138003073a06d400d81a703424db4b7480f9003e280207cc287051a383a00fc5850b2e1b9415a80f9122a007c4b840f9836a0ad407c8987124a007e1a38222802b189c001839d036a005400f81a703420504b7483bd0526266c4c68993070e03e2149c1b506fe142414988e3120a03e44784509836a28ac4e58a0701f3146c07c42938c4e04ac1bf858d0a3a15040ca87a723620a4c28489708b1b06d450680cb08ae0a2c81b450986e61cba1dec96512a22534444895911b6149c149c47906b90a26014895f036e06cc13b80b9036a006c0d0936d2dd221d41cf83a305263ac41448e2a873b06dc0dc872107220db2014c39d12ca00a415c8a16873b06dc0d98277013e3d74313895b114e00a415c88c284cf1c7c1b6418b814e256a07cc47903d20a2c1479052801b080c07c8179050206d400681b70366099c3678629006209dc95483dd086211541de81b503660e741b58e6d03163a521cece7703163b3207cc19d040606d40db81b3071a008413386cf0e4218a413b85930b0a06d433d80d90cba02e407c42a387360db210fc2a30412087c7cc4293906e080a133c38d106d067638f8203106e0e7410185930b1a06d400a801f0366006c3ff839f07420e341c5942f10f220340ce868926da21d40a0826704320a4c863814d2135099e1c6826711b50e761ce8751072214220cec0150036067406d48a180be066a284c509035122761b88dae911713742624293836a44348a1905b21620a4c444c8db025625323a8c1a7111115362a68750911321e4006801b0176203405e4879836e06cc13b82028fff05cc38f87fe841f3e6c1078fc0877b081c0da8021071a3d7441b9399077921d60dc81b305f121ce3cd8869907a1ed2165c345059518de17d863705f11d6e2a6875a90cf219c33648658a82494a1cec1730739217e4ff8a0b2921215e7ed90c10296425a42ac51d0ac12126052817a908f135c31f449b8826090c208439d8e420e748e5441f8a6e0632101c203071a257c1588942850b224406e82850e8d099e4a5838b071a25341c78015003e0504095833d073e42c210cc28f05164152101c49b108e250c006801b043202ec10186271b9e232210cc847083e1c7c4248943083e16142cb88470e3e1b942c981b503663a1c7568f4304ca082413383a31c023cdc0c2821904465b34486449b908e107c2c285970e3e1b94006801f130621244f2811f0935107e423871f083e0d24ab4441f923e0aec4a143bd836a06cc20f83bd1d01211e0db81b9108e0db2424ca2112fe1b544ef4847801a005400d81710176048241bc1b703723d74978836c901b196c7ae47ff871e472a014c00d036e06cc00d80291eb917d63cd91b10be91fb637c87ce8fd713444c046dd858a46da2b5c485094114260b8871f239513fe0b884fe8a0f1c1c35b44ff8716472a261c39304aa0aac0b8836d059e0b442b580ad0166008a19bc1c904890c86b5c954e859707ac9194177a5aa3d1c7b380e91fd101ee05480a714d1003e007943900f60e34aba825506c61b6419b83a505960bf417c81c728120c84ae181b302ee36acb308687258219940b885090a1e05cc2618bd3258205cc56c86650a12143c22b91cd024a13242838de109fe2e42283cbbf09ff1b7c26344c394aa28c45218457026204942648a4a88b311647c090a902ae41c222cc4591ee2054483d4459829a052c7d3441b817206a2189c2ab063e0a92007c31305960e341d2800f083609d4acf441b871a003c189807b237646e412a82791c46514439e80451cf214dc22c400f86260e3403d91b92396095420d827903a601140074459a5521fa4b3e441b85960c4c13a83010b760e3412a95250dc50c4e03d91bb071a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28244e08759003e25e200ac0e1002a069c1cd891f069e227c45e875111a90d3e1cd81a5080e0d3c4834407802a14940b4840707520ebc1d6871b0ffa205c473434f880e0e6c07089fb025a0d3a203c39b01c2101c2a3854513f5101e1cd81a501c223b42a189068737069c1cd434f802a14940b483a9075e0eac257890510461c6440c8a2d11b2127a00ac34f01c200541d783ab034e0e6c4fd89b9034a241c2a2812d09aa12bc413882b0ff21ebc203819329f611d423f80c712da274450e854b29bd0e6e10580e1002a06941cd88ed11c2227c48084d50a56587c47b847f0d42101c47285f50fe90e6e3ba86ef0ebe082c0708015075e0e6c4fb8935025a3b4c1c291f312cd0e6e22580e10736587c34389ef0572255a1cdc7750dde1d7c2a2871902d60ebc1d583ad025a12cc411882b0fba1ebc295839a869f038400a89d51346249447181a511d10c363b28dba81c30384265834f061a112430f89bd080e1fd440c84410fed187e224830d01c2132c30f84070fea200c478844387520eb405385290885187e30f881d034e1104465461f88920c3407084cb0ff2101a224c30d069e03842658015133e268c224880b1369112629080e109960ea41d783ad291a013431386c912290c361a78015061a11244cf847b1355112623a847f13850c3600a834f0c3e1a2c402830d08ea27340d39459116a24cc220945b20090c361a780e1099600541d483af075a267c4da89170a42523402680a90c4e1b241868448900b0054070834f0c3e132c402880b8f2e069c4584805802a03841a7861f099611d43cb87f7834e22d230fc91d13790d3e4f080e1099623fc3cb88ff01c2132c00a8441103a207c3fc87a3144626c43b2970f080e36ec802834e8883149407084cb11f10d3e49f847f125903860d389030a9200540708441124e23141a787f711610d3e49385290d4214a40d283a9075e0eb405384431016201c3d18daf069e237448085471459110607089030882187c29483a9075e0eb405384431016201c3d18daf069e069447e85471446082c513444181c2240c00a88b11286110446787650fef22e4495444187520eb42938441100a1fdc45c840681c3240c2a4801508f624bc294847513561d9cb0f8573034a14bc23a88e1136a26e4a40854707120de4070492f88ea22c246ec52f0ae5231600a88c508ea58b44d548c5841610c446e962d14322314350c3a9075a1a82481c01512064ebc4cf892f1255249e3b38a1292071d7c51381a7138e1c6c3af8765075e0eb40d288cb1446240c0b489269207240c47e49438c4e18bca4688ce91bb23744678529139924161d783ab120925062f98612926b27dc26a89b4925f13644de492b875645c2493c6130a561ff2492c4d909aa2752491c3a9075e209436a927e923f278400a84d91361101e1d483ab00f2101a48ec4751345245e00a89ab136a5164496491588820c36186849e9173136445c461f87520eb430f49138792569c508848b091a1a9c20884ab078e0f3a482c8c3104612ba3cbc52b07520ebc086879721f923e61d483af11cd00560d2801511f9227e0d281a7113d22a6b878a1c8ea3151c1c48ecb09a2241200ac7510a5e00543b2938c8ea31d4451189f313c21f962a2816b075e0eb426887e511511d4647c801514461c642a4857309f6145c1e481250ea20e242a389128ea3005447c8751122a27aa3a8c5490ea1245647c80150a9215cc43e80c709f60f2409285311446232c87e8799235e06441c2896123e6289a489c16b075e0eb427b87af032924461c487db8fb62436063819728861eb4377889b209e242e9c4961891f323e451149058f521df446d48f98ebe23e4481c547144d23e63af88f911ff069c46548f98e3200540b583af075a14ac1bc87fd0fba1e6444187a71b7e4fa439692530d92041c47c8e1b131221444ce48f9829e05341d183ab225922a641188da873755dc454868707351d469c691f3208a13ec3a840e182d60ebc1d684f70f5e1e8c0cb80e10301237629585271169187e317861e802b137426589f311ba238c00a8a2691cf043425040158a8a236c41587af002a0df476548e38a8a236c41587af0155237626e88dd13e6132c2a288e311ce279c29588f1834e22e2473c16b075e0eb43f28525034e233a471c54511b620ac3d7816b11860d5476548dd89ba23742a289f291bb208c26589f311b70ebc1d5812d095d2366364804c91af01dc1a0816691a70614aea811e849f072c301824e91a3095416782792392011401148cdae3e351a464c88923c22272463c1c72bbd0ed629383b48f9f4fa4b0087ce91870eb41d787dc916f135c4128087111a13c440488469167330c6b086d51b0d22ae020840d21c915e60218578914f0e2c870949d03d60d8437796d9054d22962b1853f0a822d42365d0fd09ae1b2a451c6532391222628d83b490f30e44299800c8db7066c64d461d8a964d520e1c61b0c3900a636d81c2801b0034014419d801a06720dac00d036906de00681b68e2b003438a47b7801a1eda00ac00d0029130e00684c28b2300342c845db801a176a1bdc00d06f516c600685b0839f00340e745a1801a168243ac00d2a2513be00684ee877b00341de4133801a04ca276c00d09d9137e00684de898f0034263446f801a11ba255c00d09550a5600682948953) (ReplayFast.packedGroup 6 0x147429f861909024e6c5598561105620f230cc51d1aee118c63b4109834204246bf44898c324e42084c10908f231dc69f96b9070e1474749866526ad04264578c7704c2147429f8563107a46c43cd883b11221a2c38c838703d21d143348ab502d24dcc70990fd1b7e438c6f580a10212169c35c863b10ba1f5c24487fc915f14fc4578a73297e2f6a457c51d0a7e158c41e879b115e52fc87e8c10915f0ac452f48ad890211e469e48a986e65d7a44fc53f0ac620f43cd88a908c6227a454ccb929ba2aca44fca7329ba30fa44ac2b514951a86350853f156e51246bd482b8f3643f46ac482789d214fc40048178a7e35ea147c28f01e11fee448924f0dde46bc70d8125066a07d4a0f82cf015d1a864068ab30d42530200dc01b1ae119c615f8bb886530af460d401b803606a43fd88171afa2cf419486711aee208e15f8bbc8ce3150428e838d1046209c1d18d770902158c41d91af19f217460f585d08653150428e8d7b090220342b18c23107646bc9298cfb06520afc5e0432984aa12042a083471cfe003c0638cbf0ce20dcc31783291a8517462e880c72ab9205e3fd88171056207a446cc75057e2dc242ac2b5177520ae6bb877318ed209eb5d8cf8904704acb88835d09024e6a40fcaf705722cea40ed5492b8e1b240c296eb0e51205e63c82b91af1201609585e89003135c6af47fb8036587c6bf4637856a2f0200dc01b1ae10c2e33d802080370c2c00d863704aa0e344008b3d23ae20ec3fd480184aa2cfc6bc91d7090220ec6ae84e88c6f18dc28e879710021fee28e853f0ac6211c2408d588f2f2bdc2398b3a80370c2c0d4879704aa0e3400d8b3d23ae1fea00dc01b071a095459f8d4123ae20ec4444797861606a43cb880516791fee41d87fa90175484ae08c4c900b1fec400c83b235e548463b47fb876a5c5c69f47f784660be23cbcb3f18f254848d7883b11125c5c6a046ab838e47140c28920861735c429f830b0d56307c4068d768d57308415e8d788d43135c6ac4637967e31e4b028d788beb04ac67c430b89660e3459e85f5183e0aec6be851d06ee33e409597110616115c5de97411106199430397270e5d17d6a4d84f7983e0aec5de44b398ee0ac460f44af8622234224cc5370f191126b8192528887071c1648636875f4e0c1a1835f03a655220a3c6652bb503fe07f8146845f1d6411743ad81fe1b3c2c9814780de051a1d5c6510aae05cc73c8533084a5d3c92f85c109564d5a1d4c91b0ca2564436f84ab06f617ec35543558ebe47ca1a8c73101c10d3e0d3876883c30b241a28c6a832b18a40fb831081c31e9c44a924f1c361bbc09281d8802b06541a7835501c20ea400a40e186a223f200ac443069e0d54b5280e1002a147c1d783ad0e3205a49e9853d06f20eac3cb89d5137a276c9328481289225542d184e9126e25d441e879b2362384c6df90e30e5e027c08386c90c4e4d4442893b1123251dc4c781e12221110e00a834f06aa20043cb89ea87530054070851f08f21a821a7c3a9032a0d3c1d48759032a0054070851f02d20ebc1d583ad1e024f4a1a7c0e1002a14f41a784e9107a200c40c8449088612ba224c0e10fee00521a7c53b10f20d44224834f11c9112629d887901c211e407096a50902270a1d4c19510020054070851f13d604341d4881f10321e8c41e817d09d2029c24088a913a10d560708449100228b41a8890101c20054b528a19090213a441e88190fee279a1a8c01501c2147c2a083510932065425985610e320d5441d883d2e6246bc3cd8125025a4fa492989f7130a265c38381d889330d4407085411002005428f8169075e0eb4516871906f213dc3fd88c30f46223441e90e3093227aa1a8c01501c2147c405880506a217d42594805901620142fac7590be9201600a80e10a3e15042b0883d0f36202c40080150eb22012405c0e1002a147c1d581951e0212ca402d5d713d517d640085f501c106560ca80e09003038429f80150a3e0ebc1d6871b02d206549e947f98cfa06da3fbc10d07511fd61a1800e803f2ae40994015802a007c50147e5884a58623eec8910ea11ebe24683ce8efb154c183819e8ea31d1c3a286650dde242a30fc49f0c1517d626b89ea8a4317d48268521083d02be05780b50045127e2da85b316b1112626b89e6803f007c0cac4d713c1007e465801f01c2112428e871b09660652224c01f01c2232c22481a111fa1c6c24f970f09661e1428c8937057a276a24fc71b093e12ca224c8cb003e03840d089010e36112425943a987520ebc28c84a08beb012c9f8946716b114862278b5888831c1c264401f9196110400f8a23144e135629b81b4889314644f3401f803e27ca0cec5370339110622084490329110600a819b12f611044eb44b3875e0eb40b5854127a512be4de89d50aa221e2224c5410891127e00a849f13ae14844e0449f8a32146c4de444982d60eb41d787190a3a1f7441e88548883148c491401f803e2782203c55510f106762aa819c873714dc166841f0096365c1e885bd16b10d3e00a88f308ee587c47b401f803e00541d483af0756065445f853d0a321efc41d883d1042206425784a1093e04bc083810f0d9222bc42888ac832b068447e40e1802a280a00fc015075e0eb40b58545025a236c3f2882b0efa1ebc3a8819506aa200428c8521141e)) (q (ReplayFast.packedGroup 6 0x69c6b887d7034220543ac81a71ae207fc1d0800d083e05c438f87ff16b2024c26f80450b86077405c826f11620db441d91af167a1ecc63b89051cfe1e5e16783d689bf069c3ac8d710ff6137c44688e329360bae175889b101213a49cd82bd2ad5137e3fd8759034e35c40ff83a3074202e413c867509be22c41b08797057220eca0f8d7a8ff7207c33a88f089bf1d640d38d7103fe0e8c1d080b904f219d445883610f2e31eca0f883a812720540d0800d034e1d646b887ff07460e8420f853702e22474274883b235e224426f83610126571cb37826f017e223447188f10ff60baa26fc1ff0e3e4a5459e84df115d1ffe3ac81a70ffe2474274883b11ea223447181eb293623b448547ff8eb207fc39983a30742107c0d381710172195c3228273116220ec8d7880b103e1e5c3d9881318f607941c481f30ffd202e1338921059e24123f3c7970172223208ac14b2109003640a8537030a1f9c00692f910161f9c1c68815001a069c97c84e1030a05c438f96bb1b3a0db412a94d5123a44048158265183d003600683a30fce205408a88e085df19949e14115871a003c08b400d822a20540d081a7030a1f9c1c6800d07461ccc8e494d505de14dc492891d123e2392177c1710e3e0bbc1b6934f04b6248a492d3b31159248e29b85b109de07bc122824700ca177c15442eb85d6307a490ce7904aa22b448296db1cfe204c928933f293924166b883bf83fe22c441d91af167a475c4824115902a2d641d1800d0fce0e340c281a7034214dc0b8871f022a045c48f870f11ea22b490986550a4248c407d86c7077e131c0f785ff0bd5247e0f5891f049a091424f804903b9247e981803d29160cba47ac91d11cb35c42748c1f1076224459e82eb91c60af4472924e822f05c412a88d301f6099a08ac1a7123a138440a83a3001a1f9c1c68185034205c438f819b022a045c00788f505d60db412d85d703da248448f83d700fa3d5a490c4e91076242c15e8c1e921722448d78b3b10be35ea47ac38d2a9223d41eb85d72b863d5a405c8e104aa5932006c7e7071a205429b800c8fcf069c0d0881510160d6c1c8838b074225e43cb87e711191e5e0ff88ad0f2e22bc8d7883b1216158a405c80b1119247e240847d1a45239e00c80fb27f1202e0c281a70342202c01e973f09c224747ab48d7a486235a3cbcb290a361e5a461d01b01be4182458c9070ac6146c6a1480b902a14dc0068785030a069c0d0880b023e004c458480b923a22b40cd955703fe242c3cb855f107646bc3d98c7b10160d0ca0f48b1902a1e1429b800d034e247427088ad030a068448f811f01f65a9c7ab938f1186239a456c8b1115a35ba473d6bb11cd230e1d1881f11ce24844618d74924313a441d91af283e1ecc63d48e78e1e239c81480df20d1247e0b884ef2aae095c133400d8aaa003248ed6b91ae12466b1e9390922f1b7c13484ab2b4211b4979806508d2107c21684ee81ff03fc152446f884a497c2374915908e34c2485c5190a3634c2483c8891a7d24169298cfa9207095492a49018166008a47fc51915491e5e3cb8b4091fb147c28d8a9891f301dc1a0816491ef195c32281e491e7095ca2548f1967623b615e8ae491d30e4ca3f482390462392473cc77057223966bd943719ed238e6bd82bd184523864708b5d057a2eea470c2bf05763072446c88d18ea0af45ed488d85720ac460e47fd8ffa2aca42ac88d0572215246ed1d504db0c94361826c802b169c00a43b5a6e647841da48db8a2a1b1424848d991b232ea00ac01526fd236636a8d5a8a7714ec0ff88d58eba525a467c721084a1adc2aa93290a29232e3c7857a918b14742b191df28f1230e63996051add22fe5598861156d22f6b039372917322e405480a714bd22e660380a515311e0e2a087830f6522c62408d3a90c32ac42398a7290bb19ec35886418c821aca40ac2871af9204e391923484fb05c405c953706da504413e401590c219e2002c0150009058e00a81628eef00543bb4679802a204a2bdc0150af518de00a88148913027c9ac42878cf20a1a225c6532d350a1e00d8ab50c6e069442e801b0c6e2ad40d288b10a9614b422587750d0219f445c8b3d0e42109445e82871e120f0c24448bdaa3e051443a85f51ccd22e600d8637156a069445884e3275d22c63af885d8c262cf42f98d7e8c6f34fc42e801b156a18dc9b987a3111e22c245ac07701e122c63b3867b28a61ac2320c627000616ccb42825523ee008432082390bc654a40f28723063118de69f876726e61e648d781a52c3e2cf440596bb18ee548431b480b901633ec63d838129e922beabb92531899217655a8d3f2d2235da415c31b23f51ff615f8a4a89eb029c23a84d909e915ae21293910a2a0edc2b547ab821a4aca350c723098d19e60d3801a8c7727fc3d580f0821303b47f6401b821235cc00d81a11562066c65b96cf1aad042600d8d7d021218ec0d091f90cf2499455a8d7728925a44603463b821235f400d863b03420e3c0b987690d420954b4280d91e2247dc36783ad0d0a0db49ff8e2b046e038c6ea46a18d42307a31dc1091afa006c0d0958f2b9e2ad460f89391a7d04266be801b02120684b0f86190fae1b2c634863b0faf12046bb463b8d960ae46ac461994e60ae455941099afa006c08481a10c3231ec15c8d7a8c33) (q (ReplayFast.packedGroup 6 0x2de24becb8b08b125ee95e806b098925d689d884d02a242f24b9c27712d6124a4b8d6a72e7e047a4b6d5c326e125ae13d85bf04ed25a6b6a88272c12419a4b3d11d04263f524b2c8130c8d23b698f86890c8e23b24b1c96125bd256eb85895b112d258628696e306d9257e288961892b714fc0f4862b069a3414589975f1635027601185c30139256628e851b18c9255e57f87fb15dd255624596e312a756140f24951890211e4630494f826e08d402c494d81665cfc0bb494b890211e45d249498c065bd2172c2c502160b9246bc10f09ae235c2af4947880a0fe47da49458a3e27a24a1d4bd062120ce4198846927f10440208418926f23f41eb493589f653a2499c54f09564d52497c03b255924b605b88fe925711e423e8d1488bb0edc22e4927821a34e2491c923155d2496255846892472aa4a078a70924314cc2d8411199a235ac0888ac8923f1c1c262458b89f6122c39c858b23cd243e2dc86089217180c3574907808a4aa2482cd1715262274650489796722c443fd8b528dcb02dcb6886e4860f153c4898307019e225a481d1af112227fcacd9490920344ec84981571fa923fe1e787d691fb05d4b3848f5884a11a4784871491e3135c59947d78fae02c401148ef8832104c2db83d091db096413d42a38e420954151445f88be54da472cfa70426441a471d5850f6d23860359204917f2e2c8c048b78a8236da22fc5350172109422f44418aa21102322c6450afe2d62458c4d718dd12ce2598b3480bb120402e48af827e04dc011402ba4de00aa456c479113f354465487fb1a692186440886084fb191c13e48958b120b52446c57d0bc20f4420b47af8f5e1322430c2c90671191e32c864703c91f5e3eb802290ab1c2438091dc90575a848218416904f039c06f902488bf116c6e3845e8ce3558cb8286708b9b0b2438485cc90471c242f5481fa12642f40a6913a902f52b41fe8b7f2289202e188827e8fcf1f9c1e7480188fa11e468c47ff89f6123448747fdae563d5a3fdc10f116d1f9e24683c88faf08d4850479784aa5732388c0b30dbb00f420f46bb823e008c056841e8d1b23dc5ac46718916132230cd3c30791170e05689008b17195c37445838ca247222bcc4d71ad514ee2a783c925c212fa27bcd511a560ee46b444298a32146c5934319a8be52542144195832a0c62259c6d516190dbe19e86dc818b0ca440a80c50f1a14040be891b0ca21c7c1c783a506de09544778da706da170c660436f82fa20546dd836f08f234fa1b7c00d02fa031440a961f09665aec27b887b1b7623f41b782b518f630fc4648c5c86df2f0429f836e89ef225453944b3818a587c2ad881502fa2474270838f074a246c328800d1b7623f455a8d3f09660efc6d382f304ae09fc5de96c90fd207f47c844b388f212cc2af853f1afd0dbe2ad858313b22e02062c00d26f205f440a871f02e60dbc12a9685018a036418a40c582fa031440a8dbb0ab6003438784f7077e138448e882323390dbe006855b018a05f41b78855077f0d24b1c40c5871e05cc0be88150e3e39c406285e5077e09544159684877f0efc0be96bb10a90efe2ad881502fa2474270800d0c3239c406285e5071e05cc6dd871f0e221aec361873706da09cc6bb82b918ba029c81543298ab600340d4417d902a1d943b183bf1ade05f419443bf801a20543ac876302fa2ad460f87d70a3e52bc3cd883d104e52fa1b7cab50fae0dba0bec3a302fa003c1d088150ec61d643b2800d035232746b882550e3e0db429d88130af25b841df87fc8af35aac99f96da8a7713dca018e7889ef2ad41dfcd7f120e12cc69f436f8a3e0efa0bec8150eca35c400688150eb21d8c1d18765074232741b7817d1cf2196c29981a909ee155c212939124be162a27bc00d102a1d643b183a30c32147c3b283a1193a0dbc0be865b0a6624941dfc89f1afd05f673c865b0e3e066ca28891d06da3a5c04f826f0602041c1df851f02fa1e6c41e84e90ac2120440b43bf956e2acc47f886086df20543b187590eca00341df836e89bf200427444b3907a1e6c44e8cba877f003440a83bf0ec60e8c2598301038e2152259c00d0af10c06ae3944f06010efe3b187590eca0efc1b7cd71115a23f445f836f1afe31dc46482b919710efe3b183a3012e21521b7cd3d1a86118c62e4097838e471413f87332a91003640a800d0a6e1e3404b84f685d70c644098309054d025e40a800d0a6e1d8c97c878d2e1e069c0d081710e3e5aec175968506920efc04b836f03fd0efe00688150ec60bacb428349071a5aec29b92f90f1a069c0d081710e3e107c6ce836d06df0944b0f8d710a762cf465d8c1f19f235fc0b5925306de0b141c0871b2cad0bae40a800d0a6e1e3425941ff873e0d24a0240938026001c08f400984be002408f400d902a14dc0ff91e725f216ec049800d083e05c438f88e110aa02cc1399685071a0cac1b6828d06261e5c1a541ff81262054006841f034e07fc45680b911c107fe04981a703fe19c46b741ff8746024c40a81ff16b2238442a800f120507fe1d088150eb2024c006841f034205c438f88e110aa195c0598273077e0db416783d70d19024e0d3809312f21f5c40a85370126479cb5d81a712f2003420f81a103fe137c1c683bf05d623c21dfc0b904e60efa26fc1a70fcd07fe0ce88148127) (ReplayFast.packedGroup 6 0x9dc8e285c90d760c9c276876884df327409e81a10aa60e8406a826f052a12343aa83c90992047470c87011b460a242e6426f827a154c1d0800b0392021412285ff0c0a0dbc2c8881311ee0c7cad8876883e3156c64e80db00e20e841d1884d096e238c0d481f1038e0914036830683e307c470c854f2d4e25c444692bd00da26dc12285ff0c0a09bc4aa836d115b5a04264488d8ffe107c26487691b961c0c1268605115907c61e484c51b96223412681f10489238e1d180db00e212e642684b8915b1da44c881c712aa1324b4088e2897306842a984b707420a5406a848d060e13240e381cb1b964ac408e824d2926469c0dc40db806201c41d1855b193a139c06d824f097201642a783c90a16122c492405980d6066492c961d00b21aa412644b981b6156c2738c9d00e20e841d1884d09721f9c2fec24f11420f244aa89610bfa26dc92c40db8ab6139c03883a31716178406d88ad118606a4954891f0ed2025c08e8755079d230e27385e103425a9c48f87691186025c43948c3a57a25ec0368709121d22b60e4973f010a09140d085e30c120a24405c11d08b1036e64e8031134e01ac0cc894d01b6253c04c89d92c31178642684c51b9609342f0890e8a77202c29f853b249e46fc3a2453b91361eb4404853b18ae13a2405c80109d220ec8d7853b12b22bf4b888c548c4b04fc4ef453b8f665c84b2e8b508973001c0e480850c4a091225bc00703920c1a1b7c36104b20ccc38081e485df15e41779712860f021412285ff24110bbe29d82ef08ad07c630281c712a901c69d8807083cf072c04241cd838e0c0209bc09d0f36241204ec79b1c262a42038c30707420e8c2ad84e700e2181c0e6809d108601f44ef81370e021c24188827f03960dea09bc335066608ccb0a409d9db606a409f81371086277c03f8235238a234cab7809c839b0c1c2ad84e700e2181c3b1875d09960e8c0f3899703420cdc0e68185108601f40f841cd8ab6139c0bb807d00fe07342d08257238907363ff81cc866f5c2c37788c7115a225a0f3c3070ab6139c03886070ec60e8c25d884300fa079c4e5933d03e3170ca3886e70d8e11b444389490955079e183855b09ce01c4303880b108501c6183855b09ce079c19b89df03e204fc03e8070866f23cc0f383070746156c64e836f1396156c1d18307193a079c1b781a9096e12e470c84e7066e1d641664843a9de0212166c87d08da0b3431085df08290cde3b489c72a9a0cda1b7c4b7097238642ad84e709960e840d0818906de103c03e920706da09bcaee846c86df0dbc3ac82cd082a17fc310846c86df04942ad8769108601bc12281c72e16230c24084791a0a2744699836f1a99230eb8589a309d220f48d889cf104a274a421d20710860db4137824483cf0c1c1d18e190ab6139c64e817700fa01fc4618edb0352079c21744418aa21c1c26481d90ffd10be2a7887d08da43b426484410e1218820f3c4bb026e253c25e81e70d7610bc13d896b0cb9230e46188f38a9e11b487692b10991230e183855b09ce05dc405c07f101623cc4c9480b82ee01f44f24307a7620c1c49783a10746156c46189df03e204fc19a87091015230e183892f07462844461803b00ce020c30386eb2bbe213c20848c393c624ac4ed480b92920cbc168837a860f25740bb892f07420e8c461807d00fe0c1c4a18361046a04dc199832f0e021c24119880a928709dc13d8813109e250a183ca1102ee230c03f807d125e156c4f28307035127960d092051175230e49588c293c7104c20c804713c318141e849df9db606a42e1818513bb04dc3aa492f8a9e11b42359389085624ba461d7251185243e126890f0489276eb92910893b3093412285b92095275e11a85909193358c46482b918e12756124975b2411274e6859711169d274668297111615273e621898b1619268e4d1898b166927366558c3b194e1dcc58349cb8a9e4ec44e4c46b085a5b22497c5e52545248e11e892f04fd232629f8d6312460ae462d88c91879271e29c80bd254e4cb244bc9570f06597444b49c5ad5a0f22483d1c9120e09e24e1c07724f9239626b8aa8843308640f48b788423239411482109383209c83349bf8e46191c31449bd8822106402095b288a7114c9b54115822a42c24ddd5cb1499263615c898c9373263415c89ac936f01b4032824c812b154c0cf813b01061df404a8176936b072412349b384aa515c8e449b1abfa07924d7d03504ed26b65278bb10d962f321e3c047078e26424d5c57d2771143e2878960935326043c18b63116d269e0cc81a893472bd41ae8c4a8ffb022c2ad81a9132e3b6c09d81352b6e1f5c7a580b70ff926865228b9517420ed45cf499f86c2095cba3499d871a09548e4896b0b8a19724cdc99923061a548c449998d221a6c8c2499783520e84b1d499582ea48624c9c1a907421df24c8d42304fd263e0e39549238908663c18adb070e08620fed47728be07f4a4a95bc92af13a441d91af12ae15049298c3918961fec629495792ae2bd210cc21903d126365b78b77104a2d9a4c5c54113a61eca4c2c9851ed603a47f649899fb6038c8354987952e0ad462b498581c6037c7af49839fb6084c88f421184223e72217c259004610bc04e41c392d609ec0e1865c8c431884344498195b62b342318ad692ff26943a08adb0f06)))) (q (q (ReplayFast.packedGroup 6 0x13ec26441f1837a02542a780590ab607c4450832508f22e9c32987e50c5219bc3538673082a073c821848b04fe32749a443258ab622843b183a304de06840cc880a83e307c40de83a10746025402c855b0ed20f2c4a5832487971c7c2a784250f0a3a5c29980b711fa0f3c0d443258a9e1c7c19285fd018e156c64e81a90c220e6cab684150c86127c19a87090c150c962a7817301aa033c0d08199064a116408e82890c1622141e54325882a116408e804b064a167a0f8c0590eba07c41e3c481179507c62ad809500b20e843ae8c9d0e4206f41d1854f03e206a41e38535017256ec47a92130916113220bc54f0832104caf9937a878f1c842a7855b193a06a43088459030a25c4aab836d064a1054af982890c150c96427957083e31d643ae81bd07420e8c04a854f00b206840cc89ad064a07c43f283c50e921eba192c413082a132caf9860b09d20a24166c83d236226320f8c84f078e43a495641bd874602542a780590ab64ec4235846d21da05dc28881f1037a1a9c2ef82cd0e921324ab3805d042107c604a854f08d610b40bb93b1074201642ad81f1059a1d8c4509623082a106402384cb0efa09bc23c8ba917562df43bd8ba2859b43b49e093b10a9e0b343b441f1812a11b42a7846b085a05dc9d883a1074601643ae8759125e252c26584e904de20f40d0877d236226b40238415110a0a244c6409583e21d8c04a8b8b0cb63a5c73c8533272202dc97f409580b202542f081f10ec6105c1d183248c8726043c188b716f20e0c5b443258116153c2fe821106491846b9f884d2be201ac94a961d257a515a2f0c1f1082e016404a808b0ec6156c1d181990bc20c962ad972b09d220ec448832500f2139c7e5432597362dac24a8ba083e30c942ad8059012a022c20b876903e2016e23e8479018e156c22088cd10022c7c688805a83e3156c45081a1033224ac32986e5079e047427381f10eaa524c169861125690c9602c80950116153c1d1832504de08442fec88100da4b62192c3a30ab6066419285e184221736b0794d6882f0164045875900b2025422f875d0c1e105c07c83a31e95105e02c809508be0e8c20b821104dd117e4409742882f0e8c0cc80d5064a08444408752864b156cb9584e7298d08ae2c08610812b01640458094813b29442d18b84812b156c19287630eba00c402c8177013e025423c847d013a06f435395831a2906f61d1854f1b563d2c0fd81fd21da18943a184c8813b2a5c5b58b9f1742117cac18387013a14fc33293c6812b0c941d18233012a08acb1181bc812b0c94b1183250ec60164b2d81b902ee0c943b1875d0742153c02c81a1082e26842358817008e0252192c54f064a016430781bd074608cc115855b2e56139c8844417874601642ad81a109ce1ff2192d2db171509beb2d81b88467415c0718fa6837b3f34071906283732dd43c18ad880e32d443c18c8c80b301c402c806507420e8c2ad8c9d03725cfcb5381a92516587495e854f12d6471413b8233037a172419288130d7609bc18884ab10450c964268961115906e62ad807100b20e841d181a103320c9420b81b900fe1d8c3ae8553052a244c24682cf0eaa132c2648107023a2ab437787010e1251341bd83110d92242c33285cd0a7e532c3a045cd9b26551c56440f189d21e2c07841b980ca020c0e4803b04fe19340dc4417864a1d8c3ae8071033206842ad805900ca0e841d184170c0e01fc2a982951226123426584c9155a1bbc95c88c7129204741e989330b9a3d64b2e838318a117366a9853b88f213b627484b9907a12de3cd8110882f020c0e4803b04fe1aa4aef94d6864b01c40cc81a10ab6327402c83a10746105c25b8553052a1234167875507921324ab99585065e386419287692bc204749ab899f012d12de0e4803b04ee09fc1b09573065e1da40f9865706dd105e02c855b074601c42a98199082e01fc0d083a1052a12341e484c90996103c37792b126ae577c8d381c703961edc02e82f709d220ec41e88910f3623240888f592cba0d341c195d714d9105e0328083039200ec13f8293082e4ae4a6b4417936a474ca6b432789961bbc29d41b9a9ae1c04384837a81b713a42b184db0a7e34b202cc0710746156c06d8c9d0372194c31496d1082e016422081a1064e181c4db8da313ae04743aa4441ae2e06a2193c4e70372194c3148c9d082e0164b68824f064d105e0dc841709ce181c7f28e070499105e42681b90ca65b441278c9d074217f4193c1a103e10c1e245870c83e3035447f88a112664ad408e83d2837332741d081b903e206a43c2826f860e0c9c3b441f183e209bc0dc41f1837232741d084e703e25cfc0d48307118507c609e891f0ed2196c0f3d6d10fcd06e642681b903521f942128785017214d470392b10ed2190c22d824d105e13120dcc4b909ce178206dc0db00e20e841d1855b193a06e41278607136e0214126802d03ce01640f9836f10260db418882cf0b21079e06d81b90c0e021442783a3049a01c44db94608373156c64e80db00e20e841d181f104de5cfcb5381a9060e06e470c83270ed2079c20b85ff06de204c94a8645284d105e4db8da30d75079e24f81e6864f5cfc38384412de60cd20dcc91f079213143b4850d07365c0420b9229065e181432281b8860f5a9cb9f806b2be24af4b0e881312d6) (q (ReplayFast.packedGroup 6 0x6e4b494027836e007402c802704ea1ad2013c1b700b25aec00e867309321a2c08b855b2c9e0d2435a831104e61c8c01381b903b61b0c4b741db8dce24ac363807d0b8506e607780e71ed5009e39191870112419cb4985a5110e0e7c88e836d004e23ac22f41b780b200d2084c4e7079100d64138109138100762a78035003a177c344842b08d5007601a931f2592016408b866503720ef40db871f25f2529c13a831f04e600741c59412803b068402e801d06960e7c146401d874a00741be81b3043106de0dc83bd016600d402c855b00c206dc964887b0716076c13c89df0c4a0d8412c95e110aa0ce20dbc1b9034206da1dec035263e4b2402c83bd25f214dcb26835b074a0a3437443bd806a4b2402c8061132209ec1ad83a5092622ea0dcc035263e4b2402c81b9077a4be4a538275063e091c1a486e8877b01640d080352d7601740dc8061077a071c332970b12b60c943c18956877b4c7c02c96bb10de081c0d0827904b257840c287110dd6120423c895109962cac065809c8373261498f96bb2592221c0dc92f9077a071c37443bd883e4be49b2824683734b24030899104f608f494b403580b20684822854f07221d3c340867d077a00d40dbc1b712a20ad44a541b7ae160f1c0dc40358a9e016434083910e9e19f41de86ef074a41140d083490dca00d41219692806b01640d090450a9e0e443a786ef0d0219f41de83a506921b940db81cb0d4a00d44439692806b061410382610112419c88e9187212648fc01a88308e230224833911d230e424c8c5923f006a22642d546e5890211e45958d05139a150422446a580b2270225fc4c5097e4bac3ff465ba9921cda322c2dd2e69190e12a91d12dca07bc4d883d68c57153c2328936895f07d4257856906d91886283876889871b3c0fa84c28b0b0954483427d8d9e521c3eb411780062574088c6271d51016613e805904aa156c08b89bb1e22044409d81352dca23fa08bc3a3001e32740d487790b0a045c3b445858a9e0e3412a867b2c3247dc010895f0a16035c1b684af240e178436184c8822f0e3412a871f04ce14dc08b841f01661614305c54f071a09544b085150c42035c23283d70c160082310c54f23ee1b3c342965326fa1322305d5fd0bc112be16881f7095d178690396270991161616783d70b8615d60fa86ce88bf153c4b189612d3e1302088c0590746003c2ad8c9d04fa153c1c682550342573c06c95cb2bb61da44b086650e3e4b1c96f84cb05ee0174274883d0f36044429f8e930c560d346778945151909f602c86b70e061bf43ea80d7018e141cb47868704aa48043ac875d0e420e342ad83a3193a06a4007836d04fa2584903948508be0f24b8584cb0a22153c27e91a7031a1edc04f860501e201cc4214511890211e468297111655117e00785070d6e1c841c682550ab632741b694850faa035c90092072d1e06a43cb87030dfa09f4041897c83735c2c0dc4317862e254a229c70709790f0639083c0885f0ad4ac543cb89ae33ba1e3c325078e5c4415f8b48878f31443c18b18864b5c4c3c188b08603147c2ba41f18b665a720e1d36b2ba20b24afd41bd81c641920b6c5b7110903de180826e813b11e424089511a66353c5958519070e24c204ac3250599016604a80590ab606f404e80f700ca4dc481a816d06d209da07bc0f70ec61d740de83a1012a153c02c93b108da43b4b1186650d4a07c410884cb276a1324b8586ef038611e41928c672bce2cc2192ce932cba0e2457942cd96625c4467441c389d220ec448874b00e103de04e81bd012a01642ad80f7059a1da438f816d80ca0e841d18c9d26e20c9481a844d081e09dc00e836102d903de2ad8059012a06f404e80f72762144207bc3a303860b343b4871f00ca0e8c81a8325081e03da166c45f0e4201941d19035064a103c00e41c3a78224bc20780f7206a019c21788f2813b06f402c81c300ca0b349b8903504fe194c04e830188f22e9a04ec2cd037a01640e18065271e0e8c04a9371010240d4b9f82770342066448995c701390b3602c83c7059a06f40e1809500b2156c3b4871f0602103c192c065074232742269371206a569c2628e3d04fd0c060de81c3012a01642ad876900ca4e3c1d083a326e2020481a841f2e7e0c044de809d89960272166c1bd038601941d083a30a9e025402c8759059a57cc30585b30b724dc413f42cd80ca4e3c9b88081206a5cfc13b81a1137a571c4d684cb059a13a20e1c1bd074202542a78059276211b4876866503861d743b196230d4a596c0f884cb04224ed426489a50dde158441d889112fe1d0423c8baa8423485c824936a83e3114c50841c3a1da11b49e0887d276206f403983a30a9e01642ad892f1296132c274883f0f2a070c31087690bca1324092936b0b0a058401f8711060210820e1c0592762252c49784cb09d220f48d881bd21da11b443e83a30a9e1d643a484c9242e4dac2c281c3007e0634ae389b8837b0e8c04a80590ab606f40f883250ec62284108847907961a9c3f2889e889b066430843cb8746105482181fa8423084422688810fc90c9619281f1037a0e8c04a80590ab61da41e5844d0a230ad44a8444d842224a420a884f01ed0c960f881bd07420e8c04a854f00b2156c3ae845f082e08447a595f30812182c2d9805d0fca56ec9c88749134e) (ReplayFast.packedGroup 6 0x1542a7918d22da4b64817806d2239015600e846c809f0164b5d855b004e06a400e948f009e126402a96ad00b6535c377970b064a225a06dd6a704c25a348c685c300da45b4160911c80ab156c01381a9009e126402c96bb003a523c02a953101b5015624c96bb291e015406dc619064e52c202ad48f0ab6049402a84e71311015626582ee809f0164013801d094a2e2c8c6896908da582495e8fd5009e01b48b6911d0baa0f6c9bb8054804f07540138199036601642a98117003a523c06d81f110f609640329371206a4e3c13f816f0d6509660ea802700b2007408b81b30332036c0f8838f022e1acc35885fb0622549413996d483e30e3c1d296cb02131acc35889290b6617ec11f82590621036e01381990366156c06d878d09f6042206dc059034207542ad802703320074a47974501b621ec49594d70dde0bc41458bd281b70684ba2805903aa156c0138199018e06cc1c783a5022e0074a4796cb1256535c18d8709047e0c4406d86ad107a21040f8879b0f12027c45a845e83ab06cc02c838f074a00740ea82430d65075602c81b3003a59dc02c81a10ab60efcb5d8027033206cc00e948f1256535c37782e72e8a0754178ce8f07060e1c62841d58ab63da427381d500f23f6a173d6b1123505be2fd840f062205bcac4428b856a323211fc7010e120c5a10cc307098906ce02c838f074a06842a980270332035406781b32d92016400e948f043240d404583dd2c32569c28582f70996103c26486ef047e120423c89512cba353a11fd18d204a4e8c8c34219840e090c11b823d00ba463485e9025230e447404493fb0b960a2ca7e421583a20b9c1789493079d06ce013805903320174b4692fb0925009e0d08059004e06e20b7c70d2d7e547204ac94b012905062a78bc31c6d02560d989a881030cac47b406197165a32019c61b0bbe1a8c344401d822e007423280590ab605044408033011601941ee9371010240d4b9f803d03b609fc13b838f03420d844d38061012a0ce4380870906221a2204ac06103424e642a7855b2d960bfc04a86730ca20c4429c925e812b4c7c02e886f223a45b485e91872322085441a4061a08a06dcb6585bb05fd00ce0a08117003a11942a780590ab600cc030821902de025433983a52c7221341ac835b071e253424c823f2732230413d96a125f619c210cc4650a9e0864339832d0d6a194411f432d871622049cc86010c5212ac226870104b30b4419c4219871622045a192c904320d841b48259089a375c344409580b200742328117028200cc030834b02de0ea40a0803300b20074232811700c205bc339854f0cca156c426970b047e4e6430086290956122c28a83c9099214e426586ef03420624b468479012908fe20a86b50c9a0c441e8872309165cfc312851482df01645a192c9082a0f44023805d2d1901862a7855b07224114abe874f036e105c1d2834b2b22132c25a970b078214e40d081890a225a32019c01d0282220402c855b006601841d2838b08d5018600e81411102045c02c855b00c219cc0b7830306360c4411f431b87161c8c380844d29ad08fe13086b50c1a16742dc898701123f5488e916d0bba1c2a0b7c01d02822204019855b08d5018600e8141110200cc08b855b263e0f1c0b7871f00c218a20b7c39f089a535c384831b04b21a22019c05907224114abe81b7074a0d2c5c5860f03a6022401991871faa45b41f8832c8283045c00e84650a9e01642ad96bb047e01942e4807f093605bc33986070d6a194418887230916145431296a7028227142c584c9099608f419b4625834214e22c5d259257a09da0b7c0652d76153c98f886f02de0e94b1c884d06b60e3c35584c9257a1ffa0b7d6bb263e21bc2a7823d069218940ed80610d1253242c592f902dd126e03284650a9e0e443a781b7074a18942de849b096a0f0435286570a711a960d0818924b225aa312c0652c3a0684491432da30e44748b692c3265e0dac42982b90659172600e80592d76156c2e4962d08d50e9e5638ccf074e364a2e4c55b003a016411f9609071e06844d394d70bca0e941218065010607240ed803b04fe010401e8025040e09845c58689011206dc2ce85bb24d21ee490f8283a126455c8c3918f050645b211fc01d00b25aec703855b047e0e94b1c824d06b60e441c786ab12e211ac303805d120111ae42683c709ce122c1e4423f803a0164b5d8e0708d616942ef823f0c0a06dc0ed86070d11169620a884f049111ae00e80592d7611ac11f85a50d4609fc97d884d1256124a2d2c46b0bbe007402c96bb171618240f892fb109a124e84990bd02963f52235c01d00b25aec70381170ab609240e581b708d61ad4255839f109a172436194d688d7156c98f83c688bf2e14a6e8a50878f21bc42694d6877b2e2c4ba8fd486fb18a4a8483a4863f135c69a4027804e00d2108c0590371076e12c9558836f0e443fc401d836e016400e81b9004f153c4e4401d80b20074339802703b61a8c10881b901164dc42078067142108460f881770c1a08442078a10851b0e2c4094219a80210520edc027003a19cc24c81a10cca016401a962d0a9e045c35a81b9062209cc9b887230916019c03484c914221bbc38086c32e16132c1b6837d1eb20b3423c9187223a085410c4027803a016401386a30372090c12088c08373))) (q (ReplayFast.packedGroup 6 0x14fc2b1883d0f3600740d081b702de06b415e81b4836f00740d0851b00b214fc2b1883d0f36118c41482b114c61654609405988f200bc2bc801d005e0a2c0178059003a146c4c581b68517322415e8be480b313a441e879b003a00bc0d0807b01e60162141cae724ba28ea0dbcaed05662d320daca570b2a2f620d6c0a70152295a0b7ca7729822f7a079c2b1057230c2067c16f18dd0166638859514f900be3ac802f2c3e5c9402c402f805e06d429b9378805f06d429b97072a9a00740608479003a00ba051c4d718de30541598d62805f1d640db83dd036a14dc280855107221d3cb8390f70e3e129488e887d204a45b40d6806310c60354067829b0fde1fcc1b691e505060474b40909301e600bc051877685070e443ac871f095204442cf85b30b7a31f41414287874607ea13ec69d133106de0db948284df0dc417242598ece217211ec4cd0f7d08de393828684630e2c94a421789a2085a102c383040908b61919652818b0074062421580ca4dc2109c2551cfd08461c982ca82c7169c0b1420989a6491a102c12f0fd907f68d6875083e3026c12f41e7a94e18f43248537288e4be42a7839b122d07764988e93018e00fa0edc2690e71075628d85191a6506fe095851906b906ce26b8d66833f135c6b44195918a51e431a84f3284905be6b184631ad504e626b8aaa82231b8439b4109813e165207ccc310c5e30da07bc4ef083d03c60ee8049008a107a06dc03b0db902ce2a7943c813b0954257408f80060444a1c4081840a0f2201fc66508d900f601f803c80c3153c96c961908da01ac9af403d807a571c75240598ab6139c45f405580820f42027c16f077d00ae38096dc803b016400e802b0896007408b8059071a5a14027802b04aa0154030834b032a0074185802a80c30e3412a941b06fa0c24320405b8c52542202ac8132a4a0d2a027c059003a5a141c6855b0056013c0d4830b1dd2095411881ed10ee19d42e195fd0621013e00e95cf0057016400e968504aa156c015804f00aa06a402bd537017225ca02ac01d1376013e0158059003a5a141c682550ab65b9402780d9035254dc05c8877005a26541eb404f86920954b7291d1071a47dc367827d0bce08c4afe81db03c900ae00e838d009e035c02a802b04aa25b44d7402b80aa013c00e811700b212942ad806107ba016c31483051baa3cc478183d9045a015c2e7802b07a9016e06c80d701a25a141c6825506da016cb6a406180aa007402780d901ae034408b80592d0a0e3412a855b00c200c41b6805b835202cc2e1859b059e0d2a02ac01d009e0364063805923e6045cb42838d04aa156cb5d8349035225843cb83d72bfa0154039823d046e21dc010809f10de4b7c265805d01e1015600e838d04aa013c06c855b00b206a43cb83d72bfa045cb5d96850692258410380d723e6153c252805b07ba020401081ef046208e42f08675269e0db47988f0300aa06fc32e40819c0e131c30285a480b700741c6804f01b2156c02c81a90f2e045cb5d82552d0a0d248f9806100620624305836c809f0074367805923ee179c02789bb022e0e3412a855b035201544ce896d0371015638f94a70a6e0202027c01d0d9e0164b4282370371007602a8059003a156c02d808f2c1a013a047c5530342022c04780652c7e269c21287e526e240d41e2845b04fe13ec32c84c9036e17948f888ec811f0e3c2a9819f242e00d202dc05b00b200742ad841b2da9016e02a8059003a156c02d86530c520e3c1d2855302e610c404e8ef10ce61ad40cc813901b60f7419686012d9624cc10a848b04fe4d24047896701ed023e0778fa31f923f7c7cb808f1f7503de8c5808908ce455a06dc4e70c1a13042db893480b7016400e805500b60f743f2813901b601dc93e8fa3110a08242dc8f9681b72f2c240916d223a0ae41b5405b871e02740cc855b0b9a139c02d97251305016e07c805a813b154c0cf8985026a04ec49640959fce03a47b14055809e016400e855b00aa02540d49537017225c41a49297238902563f2854f2d7636ec1c781a1077e213408e86e7012a06dc04e84c910de4c7c1e986532da20f3a04ec1730fca12344aa83cf0bbe01fc1e28414812b0f0c32c81cb0c0a171a02ac04f003a01642ad80951de20154220409580b2016c240847d1a51016e2ad84e72e4a460202ac4e72d76213423581b70cb2079a027d3b10039009e6a98d9326e62b2200ec04f004e007402a960d08d90156013805900aa21ec10896ad018e156c0d4805b09321a2c02781fd0a9e0074a47809508f25864ad3970b0a16132c26482cd0dde510cb2e8af2812b3f5488e821301b5016e0278059004e0074a4780950421015602d804f0ab6009c0d4811700b200742a780552e7e58fc0d984990d6603dc2fe92d92d420274035884b071604220d9c059003a523c04a409da8ee0d2c0f84095818e02542a785fd2c324b64285806500d60f24265809d12cd016e018804f0116156c01381a9022e016400e948f0366031c0ea838b0c22173412c849900b609bc21784e7064a260a12ccb8b0c1e02547ea822d230d0756b9f808b0ab606a4a3b834b03aa126402d826f03e3212cb508f4a83ab022c1de41b3809e022c108404f8ab6009c0d48059009e05be1a492970d55013e02c801d009e59dc02783dd00b2081c013801d00ba) (q (ReplayFast.packedGroup 6 0x3222198cb4f166a085c586421d907620f444891b10e8e08743974283871229020edd079163105965a88c8d1afe01861c28a40805f01dc19f8164800b00bc030800505060cc2002c061076200140d08d4b090214fc00e81da80c300145968061003a0ec4002854126f2352c6058d53101a13546a843bd95c2401459343b1876200bc196833087630ec40d08061a51a00140308b2c876300bca70937880c30e2403043a9946e4fa45834331800a354a18bca9f27d232a20edcc0b297e2a7a002c005005e076c141c6872a71076e23c81db034200120edc1db050600140c7833106d60af418b436b8152146ca5f925d09e61e7c3cd8807107a111c274863303650cc629f94bf064f0af4560428383b600741418c34863b165460c4283803a00bc002851b111220f43cd8803185a29940538daf063a111c1a6841d03d21994141431d911220f43cd851b1b5e0d3434881e886370af456142838aa60ec20fac0a92049076e00294e1005d06ae9b98c32832b0d1c453412386925a1202ecae70c6a2d2a002c05d005e00142a8801d11aa048c15e801d00ba2ba2091c47911e22b9c27480a9107a06543cd8b4b09aa0a0a02ec005005e017415e802f003a00142a0851b08f2158c41d91af24a6141c5fe405d8aa2235428d854108f2158c283834a800b0014091805d0779048e0d582bd003a048c57441ab800a2d24091c83b235e15049298005003a4de40b7812306960af46004123805e00740b7883d2362150441d91af0246363c0d582bd057e2d920d5c54f071a0d1c0f5811300561c240d5939f0cc2127c2df824683572d64ad4826903ca127ca224123803a0f12089c1eb293a0cc4092831d0b25001628d83d508f24de40178005107a46c440c880302261d8c97c86c90a6e479c31e86490c4e5a140b8801d0a362ba40548447088a10741db82bb064e02cc06b8b3503b60d24b3a87e12b422b3a089c01d075102fe29f8ae90e762d3a012c3932529001623c9379107646bc2a09253107a200c0b8801d0a3600bc00285370ec6479c39c96850c4e19240b78025180202a415d8447172610741a480b2804b1d8c29b91e70c7a1924b4287390e3e0e342a0883b235e05c4b5d887b05d60d84a648123004a0ce4092813f032659d406381b8804b5aec0fa82972cea06e2002c83b235e1504929883d23624de400e83d9000a10bcb5d836b088230da002c02f071a20ec8d7854124a620f48d88891003a0e2470d89ff10be493c8eb81250dde096c20d831b0192031c0938179293621ec0fa86e72cea261443692dd017e009402380e31f763f847cb8f790356127417080050f22044a20dc4fb09f213221ecc02f107646bc2a09253003a0f6421783a30835112e9c7957888830aec5ea442f9a1e2314600441b907a46c41c68541107646bc1b58c3705762f540f5867b054e52ac1b080c728fa0cba1ecc02f107646bc2a09253107a46c400e838906360e8cb1943d587b2150423c83d487b3146c42d43bd8a360ef41ea853f08ee2d321eac563078f14fc5a8409d805a027218dc51b063651e468543c586d6364a1e0d25d18590ef628d83bc80bb150428d805d24da06cc2b043bda4da23c42b043a9969e51e4574439b89ae32c21b5d47918690c2e2a0830a86bb4fa492e8bf0869720ec8d792531a090c6e172831a80bb150428d805d0ac10cde9f4925d17e50cb62a888d4864f1c7c2a7925f0a2a12ac9e142ef88f2029c08683010b2a13cc278879f0f3a201c40d82ee864b18cc8ae42ef888e0bbc25143238c6a364218dc80517f90c5e56281a116990bbe31382ee8617135c49e42cb947e297446b8a58805f00bc1658c62860f14746a843058a3e2a7a178c4810b320b1a177c6c90e6d0b9ea248a9e859700bc158801d181507763ee8798805f11e4017406183ba017629f873f00b900be017806105960b9c0548195057a321a0cac51b03290b9e165801d17c10b2e0178061056200741658c3285cb135c60a42cb8596068428d878315d10b2e53296911859018603082cb059b587c64642cb80c20074017851b0a7e158c41e91b10583322ca3c8be0836b165460b4061ac3e01840da85790a7e0e1c44487dd107506d6160961f005e06d2160c01d0a361e0c1588ae880c3587c01784cb00c206d60d084e9107a1e6c00e81b5056255fa0dac2b1036908863cd937314c906d653283b51865018626584e9107a46c4b0f801d005e146c3c181b5070e07a433284cb0a3600bc00e961f09d220f48d88783036a5974377806083cf02a451941b596a651e457641ad969651e457340a3a8f22f3202cc62f0c662baa017c02f2e4a11e402c8763005e156c273918080bb132c2bc89112e2500be23c8059005e146c02e80a3114a15e4b89816f836e20ea051c05900ba1d8c78c916d0d160f7428d84a50ab613a441e8803018a06a429b94a725f2079c313863d0c92532409180b301e24644030841d0112176435184470442461a02ec7630a9e00bc28d855b03420074060902500f606b41c38e8f03d21bbc332846d2c32269c9af405980ba028c28d80590a7e158c41d81b7003a06d41608afa81470074051816e836f22448d7854f2966386c0db924e8583146c16082bd15b90b0629f828b8ac620ec8d7854f2966469470d81b78a1615320dac51b00b20074231878305622b9a0b7c51b00b2) (ReplayFast.packedGroup 6 0x30b415d80a2843b0ec415e975f17c5073601381cd0ab608260ce81a883a70ae457e40718d9201c20e6d37902e2009c1c88721000a073412a82a30d0e237435b41cdac3e073457e81d185722d220e6c51b018a134c23c853d0abe20ec8d794fb14820d34645975f1909071e1c885d12d09070e1ae93e9030637aa0b2d61f004d04ce8d8879b157d033e0e3872123de095c1cb82c902e656140e981d106be04cca8388611b3d02b61cb961080e30e5c39082c902e20db412b9585068657ec1d785d703b201bc919404f85920d140e382f92cce5132013c0ad009e009c038407b857a2bb2038cc35057a363a013c027000a0034027807109a6156c3b181a100f65aec0a284e1218204bc0968b1c80f72f4c15d8c3480e3146c269853d08f2157c41e91b10789013e0028027001a146c038807b019e05940e181a1001a134c2ad82090692073402741c382ca001400684d30ab61da402781a104110596002800d0ab61fd40e1876902ca0d0c0e6c2cb012d070e3fa855b009e05960d081c2819f01ec0028027001a01c428d853d09a6158441f8795005e0bbc002800d0fea068415f833e80f70014013800d00e2146c29e84d31b1e33444548d930e3e01ea038c4790a3612640678071039a0684269851b04120d24007816484132b6cb888b92839b14f42698561107a46c41a187f5059206840e181c7289a0be43648107030a08248e2881d1ad9070e5bc806115b501c6067853d09a6158441f8795005e01c4686402f825e00ba038c7f5034201c2067c4990a7a134c2b0883d2362364c66883730e5e189c314807b80f63434b8881a116a101ee29e84d30ac220ec8d781a116a205949f680c70985009e002802700f6033c0e1847906d6308c29e83011831070e56282bd14d1033e03d84790ab6070c0678ab714d214f446282bb159629543b183be819f033c92e831c838711e4564851b066e033e3cd883d0f6a137a013c0cf0a36031426984790a7a157c41e879b0ab6009c10e81c315922f4ca8883bf0692041c0e642ef857e342210ec4d30a75070e15f8d8e819f4de41c7851b018a134c23c853d0abe21043c480050ab6009c3b186510f1a246cb1c84e109f20e9c06782f305ea09fc9569097013e1c5c3e490c0819f134c27640278a36031426984790a7a157c41e879b004d02b606781a1043a02b4002800d0a360a0c5a48147857a2ba2056c21d000a02b400688891076224428d828303b61c7c006828302e214fc1c5814704aa130c13382cf24a206540e141478506051c57e42cb830a073210ec005001a222441d80ad0a360a0c24c8763034200344488ae903b60aecb5d8ad883eb1be425840ad834202b205fc2bd15d502b628d8005001a0a0c2698479017e0684002800d015a146c29f84d30ac220ec44890790506156c3b48b192d76070e5a482bf15b1051e2398b48815b0014006851b0a7e134c2b0883b112241e4141814716321fd412a838d107a46c40b8851b169e2c341b9872f0c4e472431480ad09860db406b88d0828f146c00684d3050614fc2b0883b1122076c57e965d0dde051c1a182c910f6017c0ec84bd03864c0c3fb414785060cc2067c14708f20f6428d853f09a6158441d889120f2033c10e8a8d018207d41938a6483eb1d8c0fa851b0ec65aec29f887b05950876269851b0a7e1584a5f883d182a20643cd84d30a36121c086859529b210d4250414788f20f64067814704390a3e18d8a66843b033c563853f118a29920dac2b114c9051e28d853f09a6158441e879b014e0ed4a5f81b4819f11e40a39379071e05cc00280cf04aa099c06c83ad1e2104de8fb80210b0a07dc47b40cf87b204dc28d80cf043a2b0204bc097009d08762318a78819f14fc269851b0aba20f43cd80a70b2a033a0a3c47907b214fc269851b0aba20ec4489079026e4de410e82ef028e0a3c54741478a7e146c2ae883b112241e441e8d050c5e051a177c51b05de0ed4683846318a50bbe682846314d908761ec8137043a0bba0a3d1b10a7e146c397834d028e1d1a10ec7f50ab61da410e96bb083a2b0c15f8a52883b14fc54188a915810bbe1ec81370a7e134c28d855d05de29e420dc2b915810bbe41e879b1076224429f8daf076a0d343a38d8d0cce322a09bc47907b2134c002855b026e0e9c3b1853f09a6146c2ae883b112241e4269851b151a0bbc67743a78ec658e448d865110f65aec27096df023a095c84b842100ee3f6cb64924b04fd04de1ec81370a7e134c28d855d1076224483c8a8d051f20ec4489079076a342a09bd37902e6001409b8255051a0a3c3268311061207dc010428f8fea09541c78173239218a42c282790fd256641b68213062a01149b883ad0232116210ec4d30a360ed41d341378a7e0f64269851b0aba20f43cd9379071e106c09b887b2d7629e415a845e826f0e3c1d1853f09a615744208789107a46c441d88910ab62b1c53c83872cba1d1c377841d085e027c147807300f22284563883d15060dcc09b8607043910be21786270e5e1ca41b986c9131e2a0a217c27b04fe0d8412b81c902660cca20ec2b514a1106e29f84d30a36157441e883b11221e6c6d79511076a0d340838745074e1bbc1a182c910f6017c19982f900ce071c81a43d9800a031423c853f156a52fc60f43d58e2620ea1d8cbdf28f2321a19fcb4d00c2))))) (q (q (q (ReplayFast.packedGroup 6 0x13e40c804e85ef3064a5d8aae85eb14fc3a382f38cca1f92174c4db0fc50b8e162837f05c50736174894703990ba61f983ff08023ee216acfcd1dea0fb47de42cb85960b540ad815d1eed0b5684a81571fb10b2e89f908102b23eba11fc3390b6a08fa160d56512390ab600980070e5503c629b947b01e106c63999654835f06bc0d880dc84cf1b7c15b422f84aa0e3438f84990ec61e34328858312365a14280858506fa566492a831503fd04de16283832c5d002e026948d0b761d94297871f071a0954b42808f04ce0cac0d382e911ee131c010813703de0b540059599136507d6a28925483ab195c2da873c839b453c8bc83fb1f9906760b882a282230cf40e693e8802f067400b8097004e00142ad875903aa08bc18f84e1028a003408890c083ab07540ce80970eb2009c2ad82f726f239c437781f5055a14f426981ab025e20ec41f88210f2a470401783bf174507d60138005033a025c9bc801719be2a2429e84d3298207d41658bf6833b06740d080271aa2009c54f8027002e07542ad800500360b04ba281ab107a46c487186c91bd6189c3cd8dbf020e384c04f82f326a2159a179c4d32e8a06ac41f8795005e2e9a160d745035620f48d8879b09a614f46738a892982384c6df8deb21c62fdc04f81070c4e1b248e4935118920ad45c441f589025a94671419d8ab600140ce801a83ab075400281f5001a134c00b8097004e156c006822f0eb20514088822189c243020eac027113d067600b802709a62cb467283072e210446097812d1625005e08881a1002d04460888017033a025a088c017012e009c0028133102a0c1c0d5883d236220ec8d78721165a01849f680c70221071e1a381c6822335446a58c63058e130c6054017812e07549bc81f50e4247bc3ac8017068639c4311870506be09a408885bf2a9107d60138005153e147c1608d3e8267587c04b40cf8592033c09941d5ae8a009c0028815035620f40ea8a9f06060bca0ead745000a009c1608814812f009c04b8d52817f134c29f83830df207d42758f58812f02fc0d08005004e025c69f84d30a7e0754275851f03ea2a220eac027035620ec448907919c9025e0ea80bf062e0bd40d08027060a009c6a5871f035620ec41e88910f36125416091ef012e34d46059005153d025e1a180270ab61fd44cf8097057e2db20eac005004e02fc0d0853f153234c426b80c52982301a05fc027000a02fc0ea802709a614fc11084eb0a320c6c0fa8b12863704c466e4221850606ac1ea8b1283ab14fc5948cdf24a646bc41d8914817f0bd405f802703aa08842698429063a02aa110c027066d075659581d5050502fe19882f5004e02fc18d82f704420a0c0d5883b107a22443cd849507522bcc3fa83bc86372cac54e851f05050c5eb85831703420c6a18bc005004e0bd440a81ab1076224483c883d23621e6c18b8a8919ce338c709882d1bd6125404f8bf70c4e47246244317804e0bd40028815035620f43cd883b11220cfc5508d4d27d20c5c24a8cab0fea319219fc027035620f48d8883b11220cfc24a82c7035620f416083430592302c007873114dd0cfe3cd8a9d27d21f7c653431b804e0bd4002831b0a3a5c846a68d410156134c18ed1af10761204274431b804e0bd418d831d05062cac1418027035620ec448849515e62cbc41e91b1058e2b8412a907916260e4c0b8853f000a1fd4583848106e637fc313862909860db416782bf24a20654568431d800a003418dd745004e0cdc29f8027000a2a6418d8d4085eb4a3417a41f5a0f204bc0fa42f5804e354c18e82f4866f0a0c5964331800a0032193c4d3090e06ac41e8819094220fc3ca883b1042597437786f727c615ec09287f10be24f940b0431d804e0014006828303422cb218dc8331a610bd617b82f4862f52bc60642f5804e0ab416082f5035620ec44880270ec60c5c551907910f62a2218bc763035620f440c883b1122134c29e8027062e34e449394c12952291c6074317a0f2134c29e8027000a156c67283a72982302a17ac2c105ea2a7a180c25b00450bd60d5883d107622446a9907905e735443ef8ce4858306ac41e879b062d0ab600280271a7d08865518283146d082609683890bd1073608593f683871b54a8641ab8a7a1f02051c3452451009e05181a1004e073417984d308f200142ad81ab0eb208220d5c51b004e028c0e682f309a611e429e855f107a587c00281c3035603648f98f110d6e0e8c90082ad06c210cc41c41ab804e587c0e682f30a7a146c26984790abe20f48d881ab08f252fca3c831a835746c43cd82c1035606d20e1d1b10f3611e428d81c3051e231411042f3800a156c0be800d11720304b5c82ef89c240aa0e6c02708f20734165c759018a134c002855b041313848c041cd804e028c8fc80a30342146c06284d308f214f42af883d0f36073453c93731915073601381cd04110876039834928d50826b0f841a839b009cb0f851b018a134c23c853d0abe20f43cd9373057236320d6c0cf06864f320b2c0cf06864bba051c0270ab6082405140bf800a0ca2051c1650a36001440a84d308f214f42af883d2362073401380a3035a02fc23c853d118a2ba2051c51b09a611e429e855f107a46c441d91af29f629041a6821d23e60e8c05182bd2ebe30ca051c83d236220ec8d7834b038e) (q (ReplayFast.packedGroup 6 0x596a112d3b12c1a105a10ec55b0352001429a855b193a154439084250a2a122c10e97252bce0ae4104421d8aa21c8429a842511fa4ec43f286810cfa1c5447a8185015e3fcc03281ce838b00bc00a821d000a5c3c01780152c3e06d4b898b5105e6071210ec01d043a0ae4573421d85662d22104c51d0a3235920dac51d0a322cda0d6c4810f05059628f8519155104ce28f851914e10426b878132805f00bc621407182b60554959402f802a005c0178afd2e1e322c2a0807118a20b241a18109107604be4238c6e82130e2ca0f82cc80e314744589710805f005c9bc802f15fa321464585410902203428e856317c220ec41e80c52a6e46bc40c828318de041ca768c8d295201c462840cf82e21c84118845321d64ec2017cafd0a823214240802f14f252fc5f0801d0ede0422017cafd080e32341c48171190a120438f88b118de1464b8882092e6224c4628800d024a00ba01ec48118d900be063823103b21bec38095832592188c1124015802a310c00a803d005e025c01780cf02ca04bc0d08109818a0594084883d1032323453c80bf0a3e314416483430e62322c73c86c92a6a31ba0b2c4d318ed04be06781a1021220f43cd8a79298a2f82084c4e9090229dc3da8c74819f22c400e80cf035a14fc64640cf8342007453b82bd14ad00be00b85590ab621e40b2801b09a60684084812f0a3a06ac41e883f0f3646c43ca8a79274e033c7098dbf1bd6438c04f81070c4e1b249a8802e825f156443c8c8a8213156c00d84d30a7a322c08493a7025d059600e81a11162322c0b2848119090596274883d0f360424a6286cb17b1042653b82f114ad00f6b0f803c805f312c0178b6e807b005401e8c47012e14fcb878c45034229ac4198c3c807b025cb878c8b0a3a156cb878165003606840d5883d036a194c53c93a72b460d0c01e8108836b134c29e8a79035b53045f04165ae1e0684645801d116229e4646853f106604bea608bd8807b02fc6254015835a00f400a81a102ca005c3b7801d057204ba0d6c017007a00542ac887902ca2fbc667839b05e233220b2d61f002b00f40b281a1035a06840628cd10d16025c269970f199e00545414165807a05940d081ad99a23324239851f1505059601e81a102ca5c3c04b416599a20e6c29f81650a3a158441e879b060d059654294c117e104be540831b1995045608a815702a241da07ac24701ea5bea046cf871f6205347bc403d811a00f4b528559002e06d417b812f035a059408386c90a3e21e4062821d29520ae46b2421d818a2064434412f85ee005c062954d0ab21ed441f879510f2134c6858d69025e00bc0868161043a2f4217bd6a50342005c2ac887905722b0a0dac51d007a023406284d30a7a158441e879b236206d406793a71c2636fc8718deb013e041c364862726a214f428e84d30ac220fc3ca8cef005e2eca0dac03d2d4a068420d408d807a5a9415c82b11859017e1588c12802b0e1c28f8f591d261bc437b8669002900f6046803d002e5c3c17b803d0342005cb87831c809f0e1c269851d1d2619a4b2e86f10d921b44a348107064d00f6182831f0662068419b81b5102a0e3c05f8ac7151a017c28e8343007a2aac0d595b3009e20f2198c1a1060a156c198801b066f04e400b8387084a2ab474986652c310cc605f887b15190c7e18281a1063b14fc18e884715550c7641d8891062f1254560430583422b2217bc1a105722b1217ad005186d042626982f6811b023404b40158a7e147c2b0883d0f3653049b98014814318dc33c871d0fb24f4a00ac53f0a3e158441e91b11d261c6c0b4837903461cb43c38014811b0c14050808d2d720bd408480c501e5042605096b91bea20f43cd94c501425ae46fa883d0f360ae46b38c3102123a5a17ac8150a3e37d441e879b236220fc3ca833105720bd217bcdf5107a1e6c0bc90fd06960bdc1a4943a85eb30c46c883791c2636fc396872f013e041c364862710a24d44684802f179d023621285570862147c0b481730e3614fc1c382f5062e1c9c38f85332d721454749965d0ac212143348667107a4f4c3cd8819063a1bc46b1810d0b2a52a4250808d0b5a15bc211431d818a307218bc3870a7e147c40a84d31d261584333883d0f36363487e8d6285eb14fcb5c94c08143155c0b9842505ea1c7c2998515090a0c7c00e84310a3e05a438d853f070e0c5c18e84d71d2659742b093d30cd219ac333883d12761e6c40c810d0b2a128c25080a10d7216b446542f585ea0c7e00e80f285eb007428f853f05ea0c5c419831d88e6304a18bc53f2982132c1c3853f06390bd600e851f08e630bc1c394c50f32224417a430582f20c1428f831f066e205419c833f06f2134c6fa883d0f3646c4709872f013e189c18b924106970de428f8df5107a46c439686c90f3636fc083883f0f2a4e9c5db8851005e33ca19fc51f186e134c3da8653107a1e6c40c8d6d090e04342ca84a1013e1172182c55702e60eac1824339902a0e1c2ab851f09a63a4c3329354866f155c0bc817304c20c1440a83318a7a134ca60431f803a0c7c1588c34863f05cc2ab8179003a0c1429f8387063e30cc4198c14863f14fca60853f09960c760ee94c4863732e49d38cae84af095c8504317a74e3062183cbef199e52ec54143058a665674b5a964700be11bc01dc03b25a5) (ReplayFast.packedGroup 6 0xe3414181cd23ad058e051816312ee00145a882d7009e058c1a182c9036a52e40b881b10a3a00142ad853f0ac220f48d88ae9294a1b2442882fd0a120da412d8023004a51d4457930309c254aa0b1c1b501460b5c027800502c62d443ae832d05ea00320b1c1b10a3a028c16b804f08621a2c00282810a7e158441e91b1166a2ba447d8b1906ee52941c181a31d263d6431685d302c506d60d880a3036a07e4108897706860b2409c83510af108460fc81b501460b5c02796b907960cb41c0822483f306d40d880a305ae013c2a0851d0ac220f441d81f9059225dc1a196330e622b220fcc5410a3a158441e879b2e2207e44198e13014a2fe20fcc51d2e222a320dac1b101460b5c027838d000a584451e8b35078e20ca0d8c0a32e1e067c05182d7009e06d40d8970f03f2003410882198a3235a2108c12d296a07f606392f483f3028c16b804f03c319ec3f241d9825a08820e6c9ff10be003406382992b0506c60da80a32e1e0b5c02781cd065a25dc0d841cd836a028cb8782d7009e07341a1854103b2211c6b441d9907620f4b19879b056507360da80a32e1e067c0fe41b581465c3c0028b4e82c7058c43341b19aba07f2051c0a3002d03de7e484ad1fc5028e16b804f014647cc2ad8005035214d405183a308c2327416b804f062e155421286b7036a233c1b180fd2e0902ee18393b0814702ec43d855b0ed20c5c07f80bb06860b2400296b909c20b5c027838d03523274a5c823104b603dc0f58211014604940d880c72e460a6c2eb8733112608f45a481e1060252d20d8c2d7009e07ac1c680a30422156c64e823104b600140d483432d721384154935b0bae21440338e1681ef06c4a0395ae81770c5cb5c855b09c200140a280bb218203460d487c3001902ee2ad8005035252e41d18c9d0ed203fc16b804f071a03dc10c80050ab60c5c38780f7035252e41d1876901fe0b5c027838d039a034406b80bb09de175c2d4825d05360be4399826903b24b142f541d98ab606a416394c2839b14cc16b804f05521a1433f85b104d2195426390ed2a8903de2ad87690a660c5c00281452d72138416b804f071a06a41d194b901ee0bbc15281d903f2187c327841905e614840e640f781a2035c07b42a585520a94342867f06c20bc210cc1ed03de08647fe80bb0bae0974134431785ae013c002855b276206a429a94b9084a034406b830709de16a438f87230e4a00b417f87a52c2e1b8a10cc38d21d60a840f79525084e0862180c5191acd00961c683432e460c0401243078a9e109449b430581c640c217ec2c9004a00b417d41cd839a2e3a179c2f317310bde1f5916e85e72e1c05f8ba080af095402b4115a34645cc25690c2811b045404642f1836216c2177d67d06c2096ca0385a0800b001400b41d980d240d4b3e938f2b8d001600282d72b1e013a05dd4b90b35007e2ff860503c9001616b804f000a007c091400583b20b5c0278f1105ae013c00f91f30176007c00284a50ab61384b5c809729724dac4c440bb85ae013c06c801705ae013c1cc801f074a05cc05d825500b61964a9283128177007c16b804f10f6001478884a5272e545438b80bb1309007e00f8016847b08f43488695232508f68cc869b232903de07b85a9280d007e16b804f1e22066400f40ff8e421c7c3b4401f85ae013c788823d05ae013c00284a501fe0d24164965903d639fc154825b26b6007a07fc005094a0b5c027823d0692068400783990e2e545492b80bb01fe499417e92210ab656bc3b442c783de17fc126423d87460b5c0278f11000a0b5c027800f094a5ae42ad84e10732068411e82c90f8a599422586d91ead08f638b966501ff0d8407f40058ab6031411e8005001a05f406088b9123a0bba11ec2d7009e08f440a817d0a661ce437086df01b2155c2639380847b0b5ca36804e8433248432a81e483b30b5c06c804e83a3086426040cf91be3e0a027c0cf005e005402741b58e421554238406f96660b1c571404f802e134c252804f070a04b476580610f5a13ac44d8ed30dde06d41c582c906860bc40ec84bd05f21414037802d028600640ba859f06860b2428c851f094a0744b878407047a0c5c557423d883e54dc42293a908d9074628b8aad2a6e0bca0dac04f00c2146428e8017094a05140da970f1ad106d61c28ecb0f5a226c03085190a3a04b426984a50ab613848608d690eb2358cae98d6a809f005c0e8970f036a06ac41e91b105ee08f41c582c906862d3c3988a3d11f62cd45a8804f294a5c5c57442f7ac3e074217ac4a50ab6138426981450f86430211ec23d167202fc58a423d847a20ec44881db16a10bce0c695630b1e40f2178c107070a14f42528061025a13ac3b58ed306761bbc9f195ab24650b36481883a804f10c401340cf802a033c19441c58c961ad2067c0cf03890ace6b682f51595089626580050a8215e448693b083fb15045568561107a1e6cb888cf117fe401454740cf805e0054067802f000a0074b0f970f0a8255dc8d7883b03fa579c31f851d043b0ac460b40cf800a033c1c281fd2bce14642a093b10fca031c3328197235e1eb441d889b09d252442408d6683fb0e142a084cb0af207f4abb40cf800a156c0d480cf0a6a32742a88879072208741a483a3063215443a78721000a109428a84b5044a5c9404595e71306))) (q (ReplayFast.packedGroup 6 0x23c41d91af10ca3432015c08f005636440478097002a013c15e8c368057023c6c78061001a068400a808f012e1dfc03d8541000a005404780970efe03c42bc84e9107646bc0158d6b047a2f4a030c08f1b1e005404780970efe01840d0807a80c3018400a808f012e1dfc15e8c1880c3134c274883f0f2a04b441d91af27da043c0718160809f0e4c0b88255102654dc05c827712d600b40248995036100aeb87838d0a6a0d1c0f58245048e044c015849f0e12474c111801f081a0a9c30d8564807b0d1cb35402f82e200ba00bc2550726204c1848016805f1de433d801784aa0e4c40991d503ee02741888278802b00bc00b8015007a013c08480610a7e028ca6e879b107a04ba051c017007a0424027802f002a29c43fd8a7a807b028c29f804f005e005c00a8133007a20f43cd94dd01e500f60178847007a158a079c02f14f1028e0cf802f8146042400b81a1005e0e1c29f801501e6134c40a813929ba1e6444881ac81e7028c084801703422ab4017853f002a158441e879b29ba042456387fb1555028e00b81a1005e005407980a305720592051c53f0146134c2658847070e11cc4728d5903ba5372079c017034200bc00a883b107a22443cd849529ba2b02017c017002a00bc3fd808f01e603141588c1881e7023c00b804f002a00bc3fd86f5155d013e0d08016805f023c04b8017002a068401780c5009e5c3c159404f802e00540d0804f107a023c2bc84e900bf12046c7404f811e0b5c25b402f82de023c16b84b90355005e00b802f009e2cd43fd8b0c802f017c01780172e1e2d3a030c08f050a29f2017d37901e6017c00b802f00c231bc218868b038e00342a088470a9e0b32030c05f01e600bc1c480170a821ecc3d6889b0e8e19940ec80610fca0032030c0612e2e08720ecc7b3235e20ec2a08846805f023c0ec802f191e1fec63841d9811e1ecc8d7883b1ad6150404785790c7d06b6265875082df023c28f82a481e7005cb87805f80be2d2402f816f018a03cc57e84730a320ac457140f382de031402f808f01e62c020b7c05f02de2bf4240849511362024750416f811e2d4202fc05f02de005c0d681d918ea0e24636851909ae24c474980c70cca560a0ecc43118da071e1c4871b0a8205ac28c84cd090e3d644988e9327a61bdc06481d883671204145416f802e06cc24081ad00be071c28c8c6902de22c427441c789020e242ad88b703d219940d480c72b0600320d9c481099e06b602f819f811e323202fc017033e58140d68519041205943c2805e835b067caf384cb0f661eb444d9605235e20ec1c2854109a6211c3a88d58833f023c0cf83012bce023c0d9419f8f6646bc41d848109d2023c2bc412982de211a047c1c7033e47e40cf828f038d008635b8687035a008404781290545071e160819f2c2600140e382e105d62fbc41b8b0c85d7071cb0f800519910b86002961f19960af45f841c7838e0b060cf9265002d071e0cf9613038e067c147c1ad002d071e14781c70ff62cd441b8c14838f071c40a8b4f0582342c1858d688583141c0cf41c7851e12040cf853d09a613a441d883f235e1e54160973715d204b443288f917fa071c5b042c1851e120426984e9107e1e5441d91af028e134c29e819f025a219447c8d0b038e2f42147c19f2c3e0a3c40a8b490a821adc28386ef08923412147d61f051e08240d5428fac3e2d2409684d30a7a067c41d883f058246bc3ca81c711f22f2a10cc255239250e44b241ad84aa0e4439085550faa1adc34380d7004213fc321839d0bb65c0432c8436833f067c2038016833f587c0d680150342067c3fd8219018a2aac3fd94dd0f46223c6b18481105a0b942d14219835a00540cf87fb03421bd4555419f835a068400a961f0432031414794dd0f3620f46c68481033e13a210cc1ad0342005437a8ac6835b0864017804f2c3e333c28e81ad05722c2a0d6c1ad1991086610c801d102a587c170821705d62cd43b98c6e85c3007440a84d31b1a1204274883b235e2d3c3d98c8a8433587c10c82eb0ff60b8441b8b3485d71fec6b14219ac3e36342408b4f191608643c142e195d21dcc5f040618a3a0182160c83b235e53b468241b5836a2ad2159c2b1186d0aae7f5936e8287019c0a141c58c0607120dac1b515910a9628c8aae850b00bc63896cf191d08961c3871b050907d61b081f4825304a4112429bad720b020e1c52303850a66b92954e845f5c3c117426d805e3102027c2d7009d095e058825684d30e4c175425b91a6047211ec51911ad0506788814084630d6c1b7422586c209b2110c17511cd00a62d7802884231c8c19541f997ae02220edcb5103b62cf20f3c6311aa9076630b866d0f1e21aa0e6d08d05c245f20dac6f9151906c626383d70555058e58d8b5320f22cfa07cc0f9181d028e27485610902059202bc1e72e5e2b82012c7632d09001601282d7009e005c002855b001e0e8c007812300ae06a2012c01701460b5c02781b5004a134c006832d0af20014b898389044900960da94b90362147405182d7009e058c2a08561107620f48d881cd068658cc1a18977059205c461a94a50d92214417e8509030a0da412d8023004a51d40338176839b06c40b181b501460b5c0278005039a1474b88855b1a1a1d74196800d028a07620e6c51d0a82158441d8891235e) (q (ReplayFast.packedGroup 6 0x5aec0dfc1bf062e0aec0e341bf856206fa11fc30b056207a2113c227060207d601387630ca2246cb1c865b03e9089e1a183711b5e1e743e58027044e0b94195826e844f0dc46d7879d0f961d8c48d86c904de01ba0fad5cf071e05cc76d813d2d76035435a81f5040208fa10dc71b0e3204a2106c21b22260834877421b844e086c866436386b60fa47eb435f81124464b1b8f9c86b70b5417b83ff07ce3f0217bc40308020bda16ac2d51dea10141f7916683ab14bc0ea411b86b6205c1fe811a86bb449c89a843b201d0d6e40b835b07ee0f7c7e0435b9f720fac8a4411f891a047a1a8c1390eca36321a7c33d043902fe26e80be869b1d843b6434b850a0d0e0d081a2867f042cb5e833e864b14b448c9358864714b49c841e783ce41d485681571f09079e0f3907f02963eb20f3c151029a3dd2067c1e7019e05740ad8f6c83cf3df4855815920dd03e607c83230c66079a191c3231a9d0c3e52d86311541016602c8ae10c622cba02ec05d165508865318325153905260ba83d7000e0486090856906ce000c3138e62801314dc3b191e70c7a002420f903d0291002629b876323ce18f438f839f044200240a4c39f0a6e1d8c39c91e70b7605c410886e881b7036c0139683029221ca078c0f10581077eb02816081e30b140958381067a494c3d487d1061e077c087893d2c6201cc03b8127053205bc1a183a107461d8c22b82450272199c078934b02c10d0e29b831f0056181c078824883bb0ae415881dc837f0ad40df433f858a042cb6b4197a35e13c40cb4339804e08ca19bc12d03650cc62db85bd0d6909f613e899b0d2e1a7c8cf432d8a8a04b43d54005800a2a9a0f1c00503c50cae00288b28653001436d4327800a1a4a18fc00512f10c76002957a863700148f64319800a33d218bc00517b90c2e0028c80861300146c14301800a361a17ec0051a8d0bd60028abc85e700146a242f1800a313a177c00515150bae0028c9285d3001467042e5800a3402170c0051a050b360028cea858300146b042b3800a306a152c0051ae10a8e0028a38851f001458b428b800a2c22142c00516890a0e0028bea847b00146524235800a32b2119c0051985088e0028cc4843b00146634209800a2fea0f4c005185107860028c0883bb001461241d9800a309a0e8c0051705071e0028b72837f00145af41b3800a2b520d8c005171906be0028bc6835b001454d41ab800a29fa0d1c0051575067e0028bc8833700145d7416f800a2f120b2c0050905058e0028c5e82c3001463f4139800a3602099c005168d04be0028d48825300146c54127800a3622089c005190504260028c2a81e7001469340d386ea2122062c1d10ce6569a05fc5470fb5005e00b96db01a602fa00bc213012203140b880f301921eec00b40f394c203141a796ba81a719ecb6d40c58426024412a80c5019209e402280bc8193189c3268003002d0316b6d821303d6095404887e92b324aa4b64859103921ef42d98248817f0954b7891c881771c0c34140b18b661ef2051c7230e4a0792050c005196e2c240988c92813b1d3438395a4812f08cc07380ef1ec5023e11a85c304ed01ee2598b4e80570014015406f800a33fa02fc54b0a2900aea238978804f00140cd40158c52009a002c00526f2005406c8557011e4b6c04b402782e60e4c12a91c906da02dc05882cf01a615d4011401d857a2992002c1a1003a00145868015011e025c015806f004e147402f40278056009c037c08f003a0014668402b80560074002801500f601bc00a8005003a00ac03d853f011e025c585880d15be031405f804f160501be29f851d003a0014141800d00de04a4657407b811e025c5888ccd196a120441b81bf17e6013c64b4061884a4d02015c02b003a001403d8ccb161e32cc24084d7099e018465e407b811e025c01580150efe027400e800507360074002806100f5027600a808f012e1dfc29f800d09a6027400e8005108e13a42408cae813b001400e883b235e02ac03dcadf057a2c2a015c01d000a023c04b8015199a334c3bf82bd17e5007600e807b0ff6068459a401d80f600ac28e8015003a023c04b805f8506017a03dc01d00f604240d08b4e80f700ac00e8027802a023c04b802700bf07840064027802a042434580270502071c6b4401d805614fc00e87fb00be134c06281a100f623c44068ae280f701ec015801d00be134c0478097001a01bc68295ef0fc901ee02f84d3018a003400e802b002a526c3fd806f18260aec5d8406f8a3a14fc0d9405f803a0dcc3fd851d005614fc0478097002a15840d1883d0c4e46c4a79872d0da61b3402f81a100de14fc2b0883b112246bc38d802702d60e244ff8e1b2922493c0d780c9024e174c30a80a080bf00ac00e8015011e025c1b981a30c4e53cc28e853f0ac220f48d8883b235e02ac3fd81a100dd007600e84d71ac6134c06282bd05c900760d0805f169201ec02f801d028d01ee02f8b4900be120400a808f012e13a441d8891028e023c3bf804f02c5017e015805f001a018629f808f012e14d400a8425036e20ec42382e909d212046b28d1d0e3e165c05d405f802a163414184cf015604b428c84810f5233b43ca949b11f22ec2015c02b0ff6023c6b5402b8056023c0848d928057023c02f802b011e06845a88541011e01844238d6a80c3) (ReplayFast.packedGroup 6 0x6aa064c07702dd00560b9838b0672042c013817904aa08bc0fb828d03ea0054064862904f204641b681bb00ee0b0cb45852b035d032612a864d01920334189411984aa472431482790b0a578cacc8045062a04647b740158ca600520fbd53b1cfd078619883d0836f01bc19e8232835703bc074900a8303106412b809e82f70cc49c9416b86ba402421c900a8237105408d809e826f0ee404f410987420db2079d5992dcd02961a28442813f03cc08481371a5605ec694816b1a5a03cc0528c03034a2c8c12c8c592a4222f43d3809f1a29029605281371a560de4295817b1a5205ac69680f30a9606ac68a81a5164606043cc91af13fe548406394df18b106ae07981ab086205ec69480f304c204dc695852b0ece05ac69694af117a1e6462c91af071a19ec4ff86b30d62031c2d985c50cc504de0db8137152106de0d380f2826f05ac69680f3034a2c8c297817b1a521e34601970f1a2a1d9c92e8799235e27fc70d95212b82031c0928c5919b219ec01e813682f703cc0bd8d2b0eca069c54881b71b76300c05281f70f3246bc0f041f78b2a347a0f0c0f3036e0694591816b1a5a10944ff80ab018e592c69241b781e605ec69582b918b2002c15e8c0282f703cc0bd81ab834a2c8a0bdc16b1a5a03ccb028c5902f64734084417b81e6300ca24810882d703cc3af816b2c3e34a20b5c2b923e6316209bc2a90d6607dc39a860c8213069c54840f189f6140a002c005026e06aa04fc79b0ca61224709407b81e2027c03d40f181520cac07886d5034e2b1c1b895d70f3246bc0848c8b0eb6364cae08d0b293609640b182bb18650426a90961f1b2503c619580f1034e2aaa078cd6901520cac29593e90f3246bcb0f8d6b01e231bc0d2807b03fa27fa078d61f1ad60cac0548d690a564fa43cc91af2a4203c2054c32b015203c60d2807a81530cac0548ccf1962069cb0f8a8319a20de4aeb83890f320cb40db88d88153333c65885230656332404f807b01522a0c1bc811d021a575c3ce881b2d221a3c65486270a5a152c4a08cd10e421d7c72393af099615aa054c1a70655027e0d2832a803703c409c809f0eba1d8c099812905ca009c111858d0035027e078813901520b940998e6b0272009c11182c503420bd41b8810b02d204a410d838302120c2c0b583570f0205eca88809f014a0bf445181e882d704e4013822302125a54185410982520e0c10d833d058a068417a8371021604e4084816b04a207840bd87990f9a081400dc0d5003507860f4809f014e09ec18d82fc82d70dc4162821b02520e0c08481e902d20d5c1718781037605eca88809f2b5a0bf2084c169014a094c3d040a9804e04e407880a90932246c3c686c90a2e04240f082a302d60a2a0f0c3430f1a145c48d86c92e1e05ac131823c82d7476c1374109827202a424c878d0a2e246c364970f01e20a3c17482eb05de0b3444e810b0f3a206ca5480d5063102a605480f1069502a60bc81a900de04e4b8780a90506078444e87990f9a587c06a8109040a0aca054c23302725c3c0bc80a90182042c7fa40f182720c04013816b0a8e1cfc0c781a900de03c4119416bac3e049a06ec38102d603741289662859701ac9654199804e1bb40d4819906090ad61b092cc84db0d1c870425785aa0d6c17b83631f7d058e0b18bd0847f16042f742359b1e493c5a4423186e61cbc29382f2844f1a9c3b441f584660d040b741ad9386428c53a416397661b545c2405f8a5a109402f40a9815202940d6413da01a3fdc0a98f4e8277302c1738d5081ab06840138233004e0d0c06a810b022104d615a816e82231c9c195954681ab0d0c06a82f3022204f478880d904aa26ec09a813b04ae5b94011413d82220c04013970f0ede39e4a64857f0d121f92088c111014a0762088c1d9057a044209bc10d04690446088813706a20c7a09bd58f2e1e0ac4185411186ea05a406a80271a960bf411e810b02f61e64b59812f0e36009c11e82b102c6572c01282e9067604da06ac1f5063e035415e835081ab07640fa80d501b2072a06ac1f50672035409e81110395079e15c82f0839705840a0c2b90271044638f80270aa6063c1cc8f1104aa049428792c702820d2c29481108283132c96f4111822201ba09ec31f05ca0bd4184833d06e2042c44e80a7067e1e740dd8795071e04f49da83a3024a057c0398077035e09140f187d52a9904f606c813c81ab0ce40fa95cb01aa0c2409ec2b90615035676d80d5063e04f4ae583950862154c0b981410cca072c168822711ee1c2471b41cb8e3e0e8c218836d065e0ccc9e587010e1223dc11881cb04fe4bec9548af9008e079c042860508b2001427382990872421a0a0c31f2e0e1c7c76d80d5074604f4ae5839502e60504380870911ee089c1b69585065e08c434493cb039609fc97d8af9010a0b2c30284e6844f0d84167827904f601141e741419db6035409e8395066a0ccc1b082cf05a2089c4408140844f07cc47b859083eb009c11381ab044608fc0fa82638ca21d8c11a96cb09ea5b04194423f804e538414182b104d9089e1a1816906e236bc0538799044e08fc1b382e503d20b1419f961f0436098c09443678862030405383670216009cb614367ad660dc46d7879d0f2a042c2a9876301de58e419d815f02ce049426580c4847f089cae5823f0ec6)))) (q (q (ReplayFast.packedGroup 6 0x3e40a7817900da05cc03583a30cae1d9401387630e3e05c40c18155021209cc0d54183804e09d4138825b083d05ce1d1973f136e05ca0bcd6a72e7e1aea0b9d455050e06cc0cf9605038d0556122861f02e622520a7c1a10eca009c00a96a72e7e019435d41378ec61d940ee40158eca1d8c09c801502270ae417440158222195c3b2876302721d6438f82bf0572044c00a81790695044e0b88113033e1de48fb80790d9e053c16984c6802b1d9409b8161071a1de48fb86cf04aa199426384572bfa00540a7c79703da008a09bc7650e3e130c0b041118eca1d8c18240f983ea06dc09382852936077a04cc099012247aa079c279049e07247d940cd861608f2064c3811c1102a606e879880f70c840968f82802b04ac0d84005802a04e401381a1023a001418f80d50536138415c82bd0746076483e81f502c254ec1094015802a06840d18027000a044200ac1a1034602a400a807b03d100560d081a32e1e00540ec40a986021d8cb5d82bb02dd027e12f950b249101c608d824b039e213a02cc43d1a9500e610b82cc8053180c2da85b30b720a3401c802900b216dc191930d15a623048c5971b030500a6014875f00b3180c09c82f70b66180c3dd81ca806f0ae40b040298c0a00a427380c8805300a401c828d0b6e16cc302913522a215c48bd815502b6027c85c908f276e3f3a014c605266616e4146808900e216d430285b7005203242d9832300b203348be82dd229a13dc01c80a9051200da066c14f1ad218bc69a40598b6616dc06483230b720a3404480710b6a081c393849f03aa0304066914d00b2406a066c0c12456408c2bb901081930a342dc85b30b6a180c30287690192127c044811d0532073419c407180720a342db8605224644c4113912a80b310fc1358c0a805300e414685b90b6e16cc2da86030c0a081c02c807119920bec164822b027202241919137224644e46a5813704f600a2038c2d70c0604e401c828d0b7216dc2d985b501120c8c89b8d4b0c8a03cc06640598c0604e401c828d0b7216dc2d985b504c60a3c66480c910e206940d3832300b203041108d4b01f20e242a381f9076601c4617428f8c0616d42d985b70b720a3409c82d701120c8c16e82db1a964554848843f01e6408a131c571027108f617a9156847308e4131809f229508e67e482271f7501d611e9170807300e414682430b6e1814031c063229a3ed4131914480c7018c04f823d22c9018e7de82271f9500e62dc828d0112081c12185b7007218142d980750b561ec493784e700c6138a03ac28f22a1018e252823904860a342db860500ea3ef47ce8063061d01d62528605051a090c2db823900ea0c3c2b8916c851f45a411e8fce80531ae4014428d851a180c3028315051e352a18ac5b30b6e180c146832302710a36302828c86274114682430f87b617747ce823d221d0c2e185822504a63eea185cfc90516452a0b5c41313c2060201cc089288200e47da40cd86ba03340b5422184422994319830e8613529c3b182e985d20c1609c82f7857a0762160c10f05810ba60b094a716b205c4ad48255004e1c7c1c6807905d21afc3dd84c7250a07920bfc00505ee0c7c19c81b700de068c16083710a4a1fac0bf82a50f3246bc3ac81272b820bf606a828485ef0014195811d0dce42740db83a30dce001408e832b21050bd67ea823d22d90bce978851285e316f402a42ef830a033a133cfdb1fba095c7e441bd81de06f20fec26703f90ba6399925485cf152c96d9287251d077609c81dd057a0c5a171c0f10de503ce0c280f285b30c9443f42d5a0824c7474591ea842320940cd41f1a4be07c410842b397a20d1c68542a98b6e412a151cd4b190a363c5a48ac1117a36320b2c3dd02c9027e1fd809e852b0fe404f428f88ea027a146c47f013d0a2e1fb809e85070fd404f427b8776027a03ac075013d09e6200809e84df0fc404f426387de027a12bc3ed013d094e1f5809e84a30fa404f424f87ce027a11ec3e5013d08be1f1809e844f0f8404f422587be027a111c403013d086e1ff809e837706ec058400187d2000210cc38d043100868fc802083ff1d2411340b18d4602c20fed463004d02ee2a880ba8193032439e41f7868e07fa0f9c0a310e907261f9809e829f136404f407984aa0e341b6405d80f2027a02cc05900b9033e067814e8217042c0d5c1ab296d042e08580ef01d25aa2085c10b02b60722085cf7101da3d22067c10b019d07267d595428377177c9a988f70d7a1ce20cccf7101ce3d820a7c0cf0dae053c0a98f6e82d3586c0b4814f02b23e020b9c24527160cd20b4d08d20e2054c7b84167821a043c5418345036904666b1810d1581042e0a6815502a23dca066c43d22490326297802680a316f493c400182ca0c9c407800100a101ee0bc807b002a06a203dd70f0672042c013830100f6551a00ac33902160464b34879d0f2a005406480cd02ce035414d41198a2e14ac294878d05f9033619c8371021605e40b4833b2c4a58e409382f302c21d8c44e83010f320354aa3817d05b2150c11240c9802a05cc1c5833906e2042c0b4807300f2027c06496bb068e093c303875d0ec6093410d81f3019a0c0409381612d32551c1bd83870f320b64b438812819b032403c809f0c0e01cc1a396bb010a07241c58339021605e40cc82952b32) (q (ReplayFast.packedGroup 6 0x12030c75f0009013e0d28004809315cc002403f8ada001201ec531000900e62978004806f14b4002402f9b261be4685402b90ae00ac3e38f86805705640a99076805315c40024027a42a0012010c1a70009006e30780290c1100561bc8719067a0b140549698801b087c1148202800b0034002816f05760762004c92908d900160028161001a0ac40ec4005800a00dc010961f2936049a002c2850042587c0c780050342035400481a3046e14ac19c93e90f321f34093820500dd0026010868b00360c0c002802b001206a2006c0212c3e00dc0028285006e008400281a9007a002401781612e2e032c19c800d0c0e049c17695ff0cca220c357862704620c02006c037007a0d1c01f8127006e001401081a9005e5a9cb9f93ab001a009c0b080cb002a510c37784e7007225c4085400d806e00140d48015001a4944272807a807f008401b8005035200bc0b080cb024e00fc176403d804200dc00281a9005e04d40b04039830a25eca95819902b6025a01bc0212c3e00dc14280210d16006c0138037046606a403782c506e600540db812b00721e4c160815e807304ac38c829102c20e3406e403780421a2c00d81a10672068cb4c812700de1e643e6820501aa0a92015c02b026500860108027035200140bf402b800a0b92010c02106720684004831f005601840be402b85fa063c0d48021863e0e8c09c802700121da401081b7005604ac0e582f70d6e009c004819d2d3e0cac37390ae8043008409c80370012188418f402b80120c7c3b48139004e06dc17582e5057a08240f3819d058646dc166402182720c1401582b900420582015c00900560c1440a812d0a8a04e40138015063a3b2c3d391b1007204c401e8129043a58c4b6981072a6e04ba01cc009102a00ac0d08027007100f6098834e805700ac18f83a30092013c0ee803d04da527415a82d1267e23a2024c04903421414033808302860b3c015831f07460e8409c8027001205c407f87690212013c0ee81eb269e17e437f801f01ea09f2027c02b0012013c09c40498056002409c802700da01240db804f809e00da024c06d00560c7c1d1802703ba06dc0d081eb0092093412294990a0a1384067406d8056002440a812d063e0e8c013801503423df40a28505039607ac02794a08057002440a8139004e0afc0364015805606840048815034e01dc00a81b30a8a06bc01381d1010a038c0c987a71032070c0cd401580e200ac0d08015028a02040c280da810300ac0d08015028a021407780e91ff100560388347010205740ab8015030a03bc846401582ae05740428071010e061c00a80e91ff5021e0748ff081030d1c03981ab068e069c043802700e200ac0398009034206240c280e3011e2114040804f809e005a047d05902b240c200ac0710056068400a82cb0319021e038807305de03a409e408580e2069c01580770012205403981a1024a0544068833702a60d1c17787708103141442292bb03d610948da8244807300e41704071834e00ac270406d83a206bc10b819a80c304cc10b8b348073028401c82e4805700ac0d38009004e0cac37381bc805700ac03081a70342002426580c7004e07d403b81b303a206bc0cd810f236e20940438353032e220a030c1a7004e00ac03984e700da01c429a8061030a10943f28f090b2e1a8431540618a6a063405a806080e301b40d3802b09ce01c430390d9034e01cc042884f265501c6036838d034e009c004802b09ce01cc0d08171063e1da407f83a30176020428386b7290a027437e934f21d6007c0384081834e0c7c1d1802b00e603bc35b84bb08b101b60d380270056139c03981a12e7e25c40b080610282181c08d884f07a2021419840618a6a0184a9b84250fca46d4703824504920e8c303831e80570174062802b034e01cc00481a1004e020405780b92d4e5cfc036882b01b604fc04740b98a0e00bc0f140af8012069c03b8081035e009c0e880c5005602bc0d081b3018e141c0cf89ff0f4e46c410840af8102069c0df4081834e009c02e80c5005601cc0d0834700c202bc05c804903d65cfc2a7811f01010126122824d0092526205cc34700e6036c09f810b257a4aec0f596b6815f01cc01580c500ba069c01380610012068400b973f02d501b60d0897080c30d1c0d08061017254dc4b882c70431018629a81a102e20d1c03089dd031a02bc05a806d293e26da030c0f9009200b408f806081f30d1c12281eb12e100560398014805700ac06240159eae057400a402b8056017403981a101f2036c97588ee81f301740d3802700e6068447083c9091a48c420940db80e603bc0b440c580e605dca95818502b2025607180ef206500ae9d881a10056587c2a787e50cf65ab4062402b884a153c9d88535034e009c039800903420c7c02e87e50832104c2cb85df03fe0f0c05184bf0c5625ea00ac07301c60252004c537002a1ce40d3831f004e529c2dd802b0e4e03e4b5d970f07160e9400480db02e21c7c134867b08da0a5c0d6816e81f30c7c345801a8057005429b81a70055005638f81710eca009c00a80f905020e3418487330222195c03c825501ae03ec22885c305a61a3426382a703de178c10a828702dd03ee013841f01f6096a07cc7650ec604e407c8733022503e629b873d03421d943ac80270ec604e409b80152d4e) (ReplayFast.packedGroup 6 0xac0a6908b044a4222015d12f044a44a2006c00d002700ac00d93750082022c04193ab00d2012c121803d00b2022c020808300260d24918403d803601042e0803d0799016602c90f12116445482f917500ea45ca02cc05904a2419c849911d231e022403ac135247d01668d0906d2242440c84c85f70bba4f62025c01b0082020c034808b005622ac123403d81e6006a015c01b1cf60104079401b803617b4099401b807a3f7400d8fd521e60c2a00dc03d1fba006c6e98fd500620c2c2db802a807b006c01e9187019a4d1c249403d82660334129801b006216dc8798eff0057031402f812f02a212aa00dc01b000200ac0a9826680573f6c8cb826f22e1006e03d8074800342f400090b30036012c015803d000242cc04880f10792060485a90c10036042402a8815015a129c864403d800242cc0158091127e0604861801b015e03ec178803d25524004862869900b100ae015801b0002012c859401b800242cc00d80850b6e42d41278253218249e47c34085803600ae86182512169006e00090b30122025a000c001076e04b2000c08d003600042078096803700040158085081e024c00d80af1a9600e427e843901624312049c02b000202140af8065081e4304303938f26e241dc8008497087634d2042c09900550006000869f2185000604284312186000485a4085812643040e483b7082100ae7c380eb2002039481d92fb012600aa025c09300e2012494f85b700960212049c093013a3e1c111828b218643cc859409d8126026685a812d04a24a7c8614093812242cc046840f218642d434f800108764004073903b00422be2025c04b0055006e038868b1cce39a434e8697218a431c05885df0072006c02481bb081e14547c3846501ca40ea048c40b217a02360778f8680f7030c01540639bb24fb201dc07b00ee0272008c1850555003604980988013003410381fb0022002404886a92b52178c23680d72d2e0a7414b81210076018c2db881303c900ee008802901210046006803b03f6178c10386a7110219ecada95670402004404682c905f24db40bb4091801a00ec0fd82070d6216cc004813901ba0094a72406bae1e2052028c1e50c8e56a2023c207018a01440939399008d014602880290176081c14f80c500a2081c0c086a702d9014610380970076031403580912732011c02893f306be04dc06a82510fa63e4a048c0bb006e007c9d9406b8176025c01d8037040e01ac9d98127042a10244e1406b812e031401d82072732011c20589c2808f02ec01b9213042a046a01dc2070075010e0808103066500ee05d88810189007e00f802115f2013c0ae95e90182002c04880bd008e1614038939f05be046a00fc04f0042010c062801f00ca00ec95e8685016d007e062804308aa046c2ef86a300c600a400f801a80c7104c0314043884a01c4234804f0042038c093804701fe4af403580650c52010c0a483a300524c940674149a64a374c733814b1c8d010e027802101c6049c02380ff257a019402f814900861b0405a931f00da007c35a4149808e052401484e3096a4f7c35a9393016a4b220a4c181055203c2021c05f009e00840718127008e03fc95e806b00ca5a9c01b80430922050403b83a3019d03fe0a4862907ae01e4081805e816f0e3402780b724b2191cafe83d6803f01c40ab8037013a109420480ff273e11a431385b32732007c35185df00061c8c92f81f30a2a013405a86c50cbe01e40194157809e008403880c12bd2057400585850b6602c48d3865c8087010c0ab92fa822701dc0894095812a06620afc40f01f5057601080c101ba57a20add6bb074a33941a4838102561f3c654415981760a8406240fd99ca1be46a9402781fa59249498043004d055eb24805e82ab013c0a241518916138a0a7c3c11a95050e3e185f5167904de1068136815b08fc056951e823f07f408f4137841e3e3206ac2530419024e09b80d4811b024c04640d580520352096c12d216900b612a8277005a4724313838d2a1e003a0a0c07b00ee012209cc07108d104de0148139044a0a0c8b940d581aa04dc8c3413fae1e1e34060413d8cf65cfa099c13f026604f41298fdc827f461c8b6826f1fa904f61288132827303548a5825122c104de117916c826b22642fb4133a2e6088c7e4412f8bbe006a03ac23922be01d47ed412da166089485e412989fa02ba04cc129013103ce9d580ba80c7018c0798063025a3edc1128fbe825b018c129828b228d04a6096821b025104b6096824f03924522096d14f044e459a094c09904ae0a548a240e98252408c0748fd2825303bc0768f5a813302648a6914704a2456204cc09922ca08bc8bc4099844a0a0c8b7400581320012093c3230009047e8f4800482270b8c002411185aa0012087c2e70009042e16c800482130d340024107861a001207fd31d000903ee94e800481e303c400240f9a51e001202fc05f0009038e1928004817f02fc002400b8016001206ec2590009036e4a0800481ab18e400240d186aa0012062c61d000902ee43f80048173222c00240b58eea0012057d38d000902a63098004814317cc002404d809a001204eced70009025e9d78004811f52340024087a8b20012042d2b700090206105800480f71524002407789ba0012038c54b000901be3b0800480db1d9c00240678eca))) (q (ReplayFast.packedGroup 6 0x1400381db04265b6c00f8685043100165a88b4f000a20540ed85430329001600283a3001e0032003c04715b2001c052800d961a5b3c59a40018022004c00080152d22005c6a9800d00335814631401780260054295969100c20e4405a86ef02b6004c00a9691057e2e9a00ac0151592034415c8a78802b000c54f960514f20e3412a934b23ae045c44196d31506003c3fa802d00b60d243f489ab2cf654b2000c011008e005452880011592581453c838d23a24d2c0f681ef024226fc028805f0d8a01e2000c04714a201841c880b5012e0e94b5d938700022a3200ac0470026036c00b8019071a03445e9801b1a1a00546688349001d006e02380d100662f4a00cc04716ea32340308391016a025c1d296bb270e00046284017815246bc06d804701960e14a7d8191102a0494002806117a603240198d0c80272b1c0098047002e322cb028d9300c20e4405a8097074a4e1c15980018256000200bc38d01a2364c0ac934a8027354423d80a7057e0ae45e88c8b002e03446858d93002604ac02e84570c761994a1840118022007400c813b2d2200aa009cd932c0a004c6458815293604c468540198216189c15e8c3328921a3c0868c148023051c00e806701020af461a960517c200640088371182a2fbc48481231816011c5b040198006020461a85470712023c02685bb00ce1e643cd91af0142494c765922b018219845fe8c1f1c0610ac07080388023575c60a400d953e354409d8d53239a2cb2004c6ef01720032003d2eb018a02ecb569641006e1234008803110de012a002c03b0019000e036803d00b2000c03b80690281000e00480032d760552001c021000e001401e805900521d5c35980650ce6006c001801910f600f4014800905265cecb27401980060d240044003807a0164003802100521acc339801b00ca006431380030eae0154b0f8009023a1b9c011943f09560c442df825f004a1434081896f2c9e0e2c021402580e200f402c80290d66001c010811d000a56643138003009200fc08283650a2a119401a402387a61b1a00dc041056e0474247921c800f001cb5d8008800f001c02a8087102a001401e80590c4e587c027802100460094017818b0369001e0388083000a00f402c8627000600a43ab86b3009200fc26580552c3e002400388151d0654bc95f8f272c9e16f4248833b004e0924039807f003610b407c8515018e0f3c9798063166a0084011922700ae059c6ed4027807a00a402940078106001401e80290d6601643248007004e014e443811a804f009c01e805900521acc004839f01ea19cc020402780e200f402c86490e3e189c0018049007e00240138021027e01340bb83a5003607dc1a4809b2879009e01e80290d66020c02c871f0c4e000c3ab8049007e0154a85846500de0db2002c071010a01f402a806b00120714218803d00b2189c00180290eae1acc024803f0d164b6c03d80050816009c000811500a612b403a4005807a00a4004811b000a006a042c009038a00f401486b3002212aa041c065007901f601e802900b200240e2862700061d5c3598049007e01ec8bb8071007a00a48b9916d0012071421880590c4e000c3598049007e081c34584250956059492f881122ea21640e0407b80e2179421281f280eb0c9c8c8406f80e20d9446d404980e200f4024805900d300f40148411127e43d202ac113007b002402a806d009e0034975817b007900de01b830680cb00a486c4059ad82002202ac06d2d75012e03b92de808b00245e5401182ea0042020c06f023d002e083800a807300e4059403da4ce0332019cd931ad60294b678cd080570af461940298c0e0022013c0f70121008e0a181450e1e008a003c00900aa0784427800713a9008e85d80ed01ce008a012c0fd1a7d008e81c801f1ffd002600480710cf64d5400480dd001219ec01180250d65008e0148022804b002433d846d0012009c012802325ca03640ae806d2da9009e03680090cf61ac401e802a8047002433d80268013013c0388009004600dc2128653272211a4019806d0d6900ce33986a726ce102404b4023804601b401996d500420574022810e8067012c011800900da010433b803304fe05740dc404b801201b435a864d0082008c08d844f07a204f40bb4041804601b4236801f2da9009e036812880130024013803d8ce601b435880c51d05009e004802300da00f421282f3022203143378027006e192c1989390804f011c0388425006e008405181e500be497c362802705fe058c21080e9003e025201ec02300da008406096d4805701c479385b3273e0792004c023005600f401c808700de047c0eb970f0042002409f811d2e7a10847a480ef1fdd00f6015807100de021c2c4857d0ce6008402683a50dd20d6415692d8805701c4043803d005616242be8587013e00e403791e70c4e1c7c026839f0006498c374402b80de021c01c8071011e01341cf86270c7a00aa01ec06f010e00e4038866f0ce6023c026839f0c4e00ae15b800303e1008eb06807125b6008403695e30069006e03f807d0045004e1c480be80231c8c247805e801b004c00d808b001a090411d802b273a019401e939d00ca45b48ab8089223a419cbb1826104ca0044812403d807a039c82e403d844a417c06f9325203100ae00d808b001a090c0098001103e) (q (ReplayFast.packedGroup 3 0x34a002c0030002352c5a48021158200146c78007190a54843d3879b1212358a003c003000200845608b491a960014003804d011e16ec0338d8f014e0e34005814f018219843cc8e0304ba4d3c8d78891055e02ac11a822d001235da003c0030002363c6a58b4900422b046c682a31272473461640058006020403080d11b1a32149b980cb070a1e648d78ecb01920c4c40a4001804200440008081020e002c0e98007000a2b24b028a78800f00646a940058016019c04082b9191a0014a8882bf0f322dd48d796bb2b823142002c10d18dd00060088001000a03440e94005969e28f4b488b2d008e2b64054889103a6) (ReplayFast.packedGroup 1 0x13c001800100422b045a48005008e01140038d8f010201840688d8d190a02a406591af01925aec682400780062b0406d80a11b1a1e640838c2d0232)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39838 : (runProg 6 (evenMask 217) (s39838,get4 s39838 0) p39838).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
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
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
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
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h60 h64 h72 h76 h80 h94 h96 h99 h103 h104 h106 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s39838 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3668,(R Z6931 u64 64),(R u1 Z3 1)⟩,⟨Z985,(R (R Z4698 u60 60) u124 124),Z985,Z985⟩,⟨Z1836,Z5453,Z1836,Z1836⟩,⟨Z2666,Z6092,Z2666,Z2666⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z3868,Z7244,(R (R Z188 u72 72) u76 76)⟩,⟨Z1148,Z5123,Z1148,Z1148⟩,⟨(R u8 Z2050 8),Z5579,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R u103 Z2830 103),Z6380,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z447 65),Z4247,(R Z7551 u64 64),(R u65 Z447 65)⟩,⟨(R Z1359 u94 94),Z5234,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u109 Z2317 109),Z5700,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R (R Z6599 u64 64) u99 99),Z3041,Z3041⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4460 u60 60) u124 124),(R (R Z7802 u64 64) u104 104),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),Z5346,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2508 113),(R (R Z5863 u60 60) u124 124),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,(R Z6771 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z7012 u104 104),(R u65 Z32 65)⟩,⟨(R u24 Z1002 24),(R (R Z4722 u60 60) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 Z1880 45),Z5497,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z6150,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4124,Z7318,(R u8 Z249 8)⟩,⟨Z1193,Z5163,Z1193,Z1193⟩,⟨Z2158,Z5615,Z2158,Z2158⟩,⟨(R Z2861 u64 64),Z6426,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4304 u60 60) u124 124),(R Z7622 u64 64),(R Z510 u106 106)⟩,⟨Z1396,(R Z5270 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2334 45),(R Z5773 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6644,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4556,(R Z7841 u64 64),(R u96 (R u80 Z806 80) 96)⟩,⟨(R u96 (R u80 Z1642 80) 96),Z5381,(R u96 (R u80 Z1642 80) 96),(R u96 (R u80 Z1642 80) 96)⟩,⟨(R u49 Z2524 49),Z5968,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6812,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3761,Z7085,(R u65 Z65 65)⟩,⟨Z1031,Z5075,Z1031,Z1031⟩,⟨Z1945,Z5516,Z1945,Z1945⟩,⟨Z2764,Z6216,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u72 72),Z4172,(R Z7382 u64 64),(R Z297 u72 72)⟩,⟨(R (R u24 Z1223 24) u32 32),(R (R Z5187 u60 60) u124 124),(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨(R Z2237 u99 99),Z5643,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R u113 Z2933 113),Z6516,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4356,(R Z7726 u64 64),(R Z559 u76 76)⟩,⟨(R u12 Z1427 12),Z5302,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2386 45),Z5805,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3232 u64 64),(R Z6706 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z906,Z4603,Z906,Z906⟩,⟨Z1737,Z5407,Z1737,Z1737⟩,⟨(R u113 Z2556 113),Z6008,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3505,(R Z6850 u99 99),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R Z7145 u104 104),(R u1 Z103 1)⟩,⟨Z1095,Z5097,Z1095,Z1095⟩,⟨Z1975,Z5555,Z1975,Z1975⟩,⟨Z2783,Z6284,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z357 8),Z4215,(R Z7522 u99 99),(R u8 Z357 8)⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z5675,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z2990,Z6560,Z2990,Z2990⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z4411 u60 60) u124 124),(R Z7758 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5324 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z5844 u60 60) u106 106) u124 124),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3304,Z6731,Z3304,Z3304⟩⟩,⟨⟨Z941,(R (R (R Z4663 u60 60) u106 106) u124 124),Z941,Z941⟩,⟨Z1820,(R (R Z5428 u60 60) u124 124),Z1820,Z1820⟩,⟨(R u113 Z2603 113),Z6050,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z6882 u64 64),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,Z6982,(R u65 Z20 65)⟩,⟨(R u24 Z990 24),Z4703,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1858,Z5476,Z1858,Z1858⟩,⟨(R Z2675 u124 124),Z6114,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z3876,(R Z7256 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1154 24),Z5129,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2107,Z5583,Z2107,Z2107⟩,⟨Z2835,Z6396,Z2835,Z2835⟩⟩,⟨⟨(R u12 Z460 12),Z4252,Z7581,(R u12 Z460 12)⟩,⟨Z1370,Z5242,Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z5704,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3045,(R Z6606 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z712 80),Z4467,(R Z7808 u104 104),(R u80 Z712 80)⟩,⟨(R u29 Z1569 29),Z5354,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2512 113),(R (R Z5867 u60 60) u124 124),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3395,Z6793,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7020,(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R (R Z4728 u60 60) u124 124),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2736,Z6164,Z2736,Z2736⟩⟩,⟨⟨(R u8 Z263 8),Z4135,(R Z7345 u104 104),(R u8 Z263 8)⟩,⟨(R Z1197 u88 88),(R Z5174 u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2198,(R (R Z5622 u60 60) u124 124),Z2198,Z2198⟩,⟨Z2877,Z6434,Z2877,Z2877⟩⟩,⟨⟨(R u12 Z515 12),Z4314,(R Z7696 u64 64),(R u12 Z515 12)⟩,⟨Z1403,Z5279,Z1403,Z1403⟩,⟨(R u45 Z2338 45),(R (R Z5783 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3179 u64 64),Z6656,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4568,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5388,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z5980,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3463,Z6832,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,Z7089,(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R Z5081 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1949,Z5523,Z1949,Z1949⟩,⟨Z2771,(R Z6232 u64 64),Z2771,Z2771⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4178 u60 60) u124 124),(R Z7397 u64 64),(R u8 Z302 8)⟩,⟨(R u93 Z1281 93),(R (R Z5191 u60 60) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2241 u99 99),(R (R Z5647 u60 60) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z2946,(R Z6532 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R Z563 u76 76),Z4368,(R Z7735 u99 99),(R Z563 u76 76)⟩,⟨(R u96 Z1450 96),(R (R Z5307 u60 60) u124 124),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u109 Z2409 109),Z5810,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3242,Z6714,Z3242,Z3242⟩⟩,⟨⟨Z921,(R (R Z4612 u60 60) u124 124),Z921,Z921⟩,⟨(R Z1759 u106 106),Z5411,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2575,Z6016,Z2575,Z2575⟩,⟨Z3545,(R (R Z6855 u64 64) u99 99),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7156,(R u65 Z117 65)⟩,⟨(R u24 Z1111 24),Z5101,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z5566 u106 106),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨Z2802,(R Z6292 u64 64),Z2802,Z2802⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4227 u106 106),(R Z7530 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1337,(R (R Z5219 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u45 Z2297 45),Z5679,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R Z6570 u99 99) u104 104),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4416,(R (R Z7771 u99 99) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5328,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2468 80),(R (R (R Z5850 u60 60) u106 106) u124 124),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3311 u124 124),Z6741,(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z962,(R Z4668 u106 106),Z962,Z962⟩,⟨Z1824,Z5434,Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z6064,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3639,(R Z6893 u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,(R Z6993 u104 104),(R u65 Z24 65)⟩,⟨(R u24 Z994 24),Z4708,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R (R Z1865 u99 99) u104 104),(R Z5488 u106 106),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R Z2680 u124 124),Z6128,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3880,(R Z7269 u104 104),(R u65 Z221 65)⟩,⟨Z1160,(R (R Z5154 u60 60) u124 124),Z1160,Z1160⟩,⟨(R Z2133 u106 106),Z5588,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u24 Z2844 24),Z6408,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z478,Z4276,(R (R Z7597 u99 99) u104 104),Z478⟩,⟨Z1383,Z5246,Z1383,Z1383⟩,⟨(R u109 Z2325 109),(R Z5754 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3049 u124 124),(R Z6614 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4492,(R (R Z7817 u64 64) u104 104),(R Z745 u16 16)⟩,⟨(R u96 (R u93 Z1583 93) 96),Z5361,(R u96 (R u93 Z1583 93) 96),(R u96 (R u93 Z1583 93) 96)⟩,⟨(R u113 Z2516 113),Z5871,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3412,Z6799,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,Z7042,(R u1 Z41 1)⟩,⟨Z1017,Z5057,Z1017,Z1017⟩,⟨Z1924,Z5505,Z1924,Z1924⟩,⟨Z2749,Z6192,Z2749,Z2749⟩⟩,⟨⟨Z283,Z4151,(R Z7352 u64 64),Z283⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5178,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨Z2212,(R (R (R Z5635 u60 60) u106 106) u124 124),Z2212,Z2212⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6448 u64 64),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z531,Z4334,(R Z7705 u104 104),Z531⟩,⟨Z1408,Z5284,Z1408,Z1408⟩,⟨(R u109 Z2359 109),(R Z5796 u106 106),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3183,(R Z6672 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4579 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5399 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),Z5992,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3488,(R Z6838 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R Z7094 u64 64),(R u1 Z89 1)⟩,⟨Z1042,(R (R Z5085 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1967,(R (R Z5529 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2775,Z6256,Z2775,Z2775⟩⟩,⟨⟨(R u103 Z342 103),Z4184,Z7494,(R u103 Z342 103)⟩,⟨(R u93 Z1293 93),Z5199,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u12 Z2246 12),(R (R Z5651 u60 60) u124 124),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2963,(R Z6540 u104 104),Z2963,Z2963⟩⟩,⟨⟨(R u12 Z573 12),Z4386,(R Z7743 u104 104),(R u12 Z573 12)⟩,⟨(R u29 Z1472 29),(R (R Z5311 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2420 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3261,Z6721,Z3261,Z3261⟩⟩,⟨⟨Z926,Z4619,Z926,Z926⟩,⟨(R Z1763 u106 106),(R (R Z5415 u60 60) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2579 49),Z6024,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,(R Z6859 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3830,(R Z7180 u104 104),(R Z139 u99 99)⟩,⟨Z1128,(R Z5108 u106 106),Z1128,Z1128⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z5571 u106 106),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2817,Z6362,Z2817,Z2817⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4234,(R (R Z7538 u64 64) u99 99),(R (R u8 Z375 8) u16 16)⟩,⟨Z1347,Z5223,Z1347,Z1347⟩,⟨(R u45 Z2302 45),(R Z5691 u106 106),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,(R Z6578 u99 99),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4434,(R (R Z7781 u64 64) u99 99),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z5334,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2480 80),(R (R Z5854 u60 60) u124 124),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3320,(R Z6756 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z970,Z4680,Z970,Z970⟩,⟨Z1828,Z5441,Z1828,Z1828⟩,⟨(R Z2650 u60 60),(R Z6072 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3649,Z6910,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3708,(R (R Z7008 u64 64) u99 99),(R u65 Z28 65)⟩,⟨Z998,Z4715,Z998,Z998⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5493 u106 106),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨Z2705,(R Z6136 u99 99),Z2705,Z2705⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R Z7282 u64 64),(R u65 Z233 65)⟩,⟨Z1187,Z5159,Z1187,Z1187⟩,⟨Z2152,Z5611,Z2152,Z2152⟩,⟨Z2852,(R Z6416 u99 99),Z2852,Z2852⟩⟩,⟨⟨(R Z506 u76 76),(R Z4287 u106 106),(R Z7606 u104 104),(R Z506 u76 76)⟩,⟨Z1391,(R (R Z5255 u60 60) u124 124),Z1391,Z1391⟩,⟨(R u45 Z2330 45),Z5760,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6626 u64 64) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z755 80),Z4508,Z7823,(R u80 Z755 80)⟩,⟨(R u93 Z1593 93),Z5376,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2520 113),Z5956,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3451,Z6807,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7066,(R u1 Z45 1)⟩,⟨Z1024,Z5068,Z1024,Z1024⟩,⟨Z1936,Z5509,Z1936,Z1936⟩,⟨Z2756,(R Z6204 u104 104),Z2756,Z2756⟩⟩,⟨⟨Z293,(R Z4163 u106 106),(R Z7372 u104 104),Z293⟩,⟨(R u24 (R u8 Z1211 8) 24),Z5183,(R u24 (R u8 Z1211 8) 24),(R u24 (R u8 Z1211 8) 24)⟩,⟨Z2222,Z5639,Z2222,Z2222⟩,⟨(R u49 Z2895 49),(R Z6504 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,Z4352,(R Z7710 u104 104),Z555⟩,⟨Z1412,(R Z5297 u106 106),Z1412,Z1412⟩,⟨(R Z2381 u106 106),(R Z5801 u106 106),(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨(R Z3207 u94 94),(R Z6688 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4587,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1723,Z5403,Z1723,Z1723⟩,⟨(R u113 Z2552 113),(R Z6000 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3495,Z6842,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3799,Z7121,(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z5089,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1971 u104 104),(R (R Z5548 u60 60) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2779,Z6270,Z2779,Z2779⟩⟩,⟨⟨(R u103 Z346 103),Z4196,(R Z7514 u104 104),(R u103 Z346 103)⟩,⟨Z1311,(R (R Z5205 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u12 Z2257 12),(R (R Z5669 u60 60) u124 124),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2969 u60 60),Z6548,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u12 Z580 12),Z4402,Z7748,(R u12 Z580 12)⟩,⟨(R u93 Z1489 93),Z5318,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),(R Z5839 u106 106),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u96 Z3294 96),Z6725,(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩,⟨⟨Z932,(R Z4656 u106 106),Z932,Z932⟩,⟨Z1789,(R Z5424 u106 106),Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6034,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3593,Z6865,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3854,(R Z7207 u104 104),(R u12 (R u8 Z159 8) 12)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z5112 u60 60) u124 124),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u8 Z2045 8),Z5575,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2822,(R Z6370 u104 104),Z2822,Z2822⟩⟩,⟨⟨(R u65 Z434 65),Z4240,(R Z7542 u104 104),(R u65 Z434 65)⟩,⟨(R Z1354 u94 94),Z5230,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u109 Z2313 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R Z6588 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z671,Z4450,(R Z7797 u104 104),Z671⟩,⟨(R u29 Z1510 29),Z5339,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2499 49),Z5858,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3328,(R Z6763 u64 64),Z3328,Z3328⟩⟩,⟨⟨Z981,Z4688,Z981,Z981⟩,⟨Z1832,(R Z5447 u106 106),Z1832,Z1832⟩,⟨(R Z2654 u60 60),Z6080,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3656,(R Z6924 u104 104),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R Z6950 u99 99),(R u1 Z11 1)⟩,⟨Z986,(R (R Z4699 u60 60) u124 124),Z986,Z986⟩,⟨Z1837,(R (R Z5470 u60 60) u124 124),Z1837,Z1837⟩,⟨Z2667,(R Z6098 u64 64),Z2667,Z2667⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3873,Z7245,(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1149 24),(R (R Z5124 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R Z2051 u39 39),Z5580,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2831,Z6382,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z452 65),Z4248,(R Z7556 u64 64),(R u65 Z452 65)⟩,⟨Z1360,Z5235,Z1360,Z1360⟩,⟨(R u109 Z2318 109),Z5701,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3042,(R (R Z6600 u64 64) u99 99),Z3042,Z3042⟩⟩,⟨⟨Z696,Z4462,(R Z7803 u104 104),Z696⟩,⟨(R u29 Z1566 29),Z5347,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3341,Z6772,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z7013 u104 104),(R u65 Z34 65)⟩,⟨Z1003,(R (R Z4723 u60 60) u124 124),Z1003,Z1003⟩,⟨(R Z1894 u39 39),Z5498,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2720 113),Z6154,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z251 8),Z4130,(R Z7323 u99 99),(R u8 Z251 8)⟩,⟨Z1194,Z5164,Z1194,Z1194⟩,⟨Z2159,Z5616,Z2159,Z2159⟩,⟨Z2867,Z6428,Z2867,Z2867⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4308,(R Z7689 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R (R Z5274 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u45 Z2335 45),Z5775,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6648,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4563 u106 106),(R Z7842 u64 64),(R u80 Z807 80)⟩,⟨(R u96 (R u80 Z1651 80) 96),(R Z5383 u106 106),(R u96 (R u80 Z1651 80) 96),(R u96 (R u80 Z1651 80) 96)⟩,⟨(R u49 Z2525 49),Z5974,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,(R Z6817 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,(R Z7086 u99 99),(R u65 Z66 65)⟩,⟨Z1035,Z5076,Z1035,Z1035⟩,⟨Z1946,(R (R Z5518 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2768,Z6224,Z2768,Z2768⟩⟩,⟨⟨Z298,Z4174,(R Z7387 u64 64),Z298⟩,⟨Z1254,Z5188,Z1254,Z1254⟩,⟨Z2238,(R (R Z5644 u60 60) u124 124),Z2238,Z2238⟩,⟨(R u113 Z2934 113),Z6520,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4358 u60 60) u124 124),(R Z7729 u64 64),(R Z560 u76 76)⟩,⟨(R u96 Z1440 96),Z5303,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u45 Z2394 45),Z5806,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3233 u64 64),(R Z6708 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z907,Z4607,Z907,Z907⟩,⟨Z1750,Z5408,Z1750,Z1750⟩,⟨(R u113 Z2557 113),Z6010,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3506,(R Z6851 u99 99),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,(R Z7146 u104 104),(R u1 Z104 1)⟩,⟨(R u24 Z1096 24),Z5098,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1976 u104 104),(R (R Z5556 u60 60) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2785,Z6286,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4218,(R Z7523 u104 104),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1328,(R Z5215 u106 106),Z1328,Z1328⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5676,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2993 u106 106) u124 124),Z6564,(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4412 u60 60) u124 124),(R Z7762 u64 64),(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1494 93),Z5325,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z5847 u60 60) u106 106) u124 124),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u96 Z3305 96),Z6737,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩,⟨⟨Z958,(R (R (R Z4664 u60 60) u106 106) u124 124),Z958,Z958⟩,⟨Z1821,Z5429,Z1821,Z1821⟩,⟨(R u113 Z2605 113),Z6058,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R Z6883 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R Z6984 u104 104),(R u65 Z21 65)⟩,⟨Z991,Z4704,Z991,Z991⟩,⟨Z1859,(R (R Z5478 u60 60) u124 124),Z1859,Z1859⟩,⟨(R Z2676 u124 124),Z6115,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z3877,(R (R Z7264 u64 64) u99 99),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1155 24),Z5133,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2121 109),(R (R Z5584 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R Z6398 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u12 Z471 12),Z4256,Z7582,(R u12 Z471 12)⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3046 u124 124),(R Z6608 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z715,Z4476,(R (R Z7811 u64 64) u104 104),Z715⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5357,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R u113 Z2513 113),Z5868,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3399,Z6795,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7021 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1007 24),Z4730,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5502,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2742,(R Z6168 u64 64),Z2742,Z2742⟩⟩,⟨⟨Z267,Z4136,Z7346,Z267⟩,⟨(R Z1198 u88 88),(R (R (R Z5175 u60 60) u106 106) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2206,Z5623,Z2206,Z2206⟩,⟨(R Z2887 u104 104),Z6436,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u12 Z518 12),Z4316,(R (R Z7697 u99 99) u104 104),(R u12 Z518 12)⟩,⟨Z1404,Z5281,Z1404,Z1404⟩,⟨(R u45 Z2339 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3180 u64 64),Z6660,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4575,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5389,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z5986,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3464,Z6833,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,Z7090,(R u65 Z70 65)⟩,⟨Z1039,Z5082,Z1039,Z1039⟩,⟨Z1950,(R Z5525 u106 106),Z1950,Z1950⟩,⟨Z2772,Z6240,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4179 u60 60) u124 124),Z7490,(R u8 Z308 8)⟩,⟨(R u93 Z1286 93),Z5192,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2242,Z5648,Z2242,Z2242⟩,⟨Z2952,(R Z6534 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R u12 Z567 12),Z4370,(R (R Z7740 u64 64) u99 99),(R u12 Z567 12)⟩,⟨(R (R Z1463 u76 76) u124 124),Z5308,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5811 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3243,Z6715,Z3243,Z3243⟩⟩,⟨⟨Z922,Z4614,Z922,Z922⟩,⟨(R Z1760 u106 106),(R (R Z5412 u60 60) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2576 49),Z6018,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3566,(R Z6856 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,(R Z7157 u64 64),(R u65 Z125 65)⟩,⟨Z1114,Z5102,Z1114,Z1114⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z5567 u106 106),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2805,Z6350,Z2805,Z2805⟩⟩,⟨⟨(R u8 Z366 8),(R Z4228 u106 106),(R (R Z7531 u99 99) u104 104),(R u8 Z366 8)⟩,⟨Z1341,Z5220,Z1341,Z1341⟩,⟨(R u45 Z2298 45),(R Z5688 u106 106),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2997 u106 106),(R (R Z6572 u99 99) u104 104),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4418,(R (R Z7772 u99 99) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5330,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z5851 u60 60) u106 106) u124 124),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3317,(R Z6747 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z967,(R Z4671 u106 106),Z967,Z967⟩,⟨Z1825,Z5438,Z1825,Z1825⟩,⟨(R Z2626 u99 99),(R Z6066 u99 99),(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3641,Z6894,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z6994,(R u65 Z25 65)⟩,⟨(R u24 Z995 24),(R (R Z4711 u60 60) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z5490 u106 106),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2681,Z6130,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z226 65),Z3881,(R (R Z7271 u64 64) u104 104),(R u65 Z226 65)⟩,⟨Z1167,Z5155,Z1167,Z1167⟩,⟨Z2144,Z5593,Z2144,Z2144⟩,⟨Z2846,Z6410,Z2846,Z2846⟩⟩,⟨⟨Z484,Z4277,(R Z7599 u99 99),Z484⟩,⟨Z1386,Z5249,Z1386,Z1386⟩,⟨(R u109 Z2326 109),Z5757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3050 u124 124),(R Z6616 u104 104),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4494,Z7818,(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5362,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2517 113),(R (R Z5872 u60 60) u124 124),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3432,Z6800,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R Z7045 u104 104),(R u1 Z42 1)⟩,⟨Z1018,Z5058,Z1018,Z1018⟩,⟨Z1925,(R (R Z5506 u60 60) u124 124),Z1925,Z1925⟩,⟨Z2750,Z6196,Z2750,Z2750⟩⟩,⟨⟨Z290,Z4152,(R Z7361 u64 64),Z290⟩,⟨(R u24 Z1205 24),Z5179,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2215,(R Z5636 u106 106),Z2215,Z2215⟩,⟨(R (R Z2891 u88 88) u104 104),Z6496,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z4335,(R Z7706 u104 104),Z550⟩,⟨Z1409,(R Z5294 u106 106),Z1409,Z1409⟩,⟨(R u109 Z2363 109),(R Z5798 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,Z6674,Z3195,Z3195⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4580 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5400 u60 60) u106 106) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5994 u99 99),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3489,(R Z6839 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3793,(R Z7099 u104 104),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),Z5086,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z5530,Z1968,Z1968⟩,⟨Z2776,(R Z6260 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z343,Z4186,Z7495,Z343⟩,⟨(R u93 Z1299 93),(R Z5201 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u12 Z2249 12),Z5652,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2964,Z6542,Z2964,Z2964⟩⟩,⟨⟨(R u12 Z574 12),Z4388,(R Z7744 u104 104),(R u12 Z574 12)⟩,⟨(R u29 Z1473 29),Z5312,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2421 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3263,(R Z6722 u99 99),Z3263,Z3263⟩⟩,⟨⟨Z927,Z4620,Z927,Z927⟩,⟨(R Z1786 u39 39),(R (R Z5416 u60 60) u124 124),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2586 49),(R Z6026 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3578,(R Z6860 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3843,Z7181,Z141⟩,⟨Z1131,Z5109,Z1131,Z1131⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5572,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2819 103),Z6364,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z406,Z4235,(R Z7539 u104 104),Z406⟩,⟨Z1348,Z5226,Z1348,Z1348⟩,⟨(R u45 Z2303 45),(R Z5692 u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3012,(R Z6580 u99 99),Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4436,(R (R Z7786 u64 64) u99 99),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z5335,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R Z2482 u104 104),Z5855,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3325,Z6757,Z3325,Z3325⟩⟩,⟨⟨Z971,(R (R Z4683 u60 60) u124 124),Z971,Z971⟩,⟨Z1829,Z5442,Z1829,Z1829⟩,⟨Z2651,Z6074,Z2651,Z2651⟩,⟨Z3651,Z6912,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3710,(R Z7009 u104 104),(R u65 Z29 65)⟩,⟨Z999,Z4716,Z999,Z999⟩,⟨(R Z1870 u104 104),Z5494,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2708 113),(R Z6138 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3885,(R Z7289 u64 64),(R u65 Z239 65)⟩,⟨Z1190,Z5160,Z1190,Z1190⟩,⟨Z2153,Z5612,Z2153,Z2153⟩,⟨(R u24 Z2853 24),(R Z6418 u104 104),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4288 u106 106),(R Z7607 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,Z5256,Z1393,Z1393⟩,⟨(R u45 Z2331 45),(R Z5768 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6628 u64 64) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z757 80),Z4510,(R Z7826 u64 64),(R u80 Z757 80)⟩,⟨(R u93 Z1594 93),Z5378,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2521 113),Z5960,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,(R Z6809 u99 99),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R Z7067 u64 64),(R u65 Z62 65)⟩,⟨Z1025,Z5069,Z1025,Z1025⟩,⟨Z1937,Z5512,Z1937,Z1937⟩,⟨Z2757,Z6208,Z2757,Z2757⟩⟩,⟨⟨(R Z294 u72 72),(R Z4164 u106 106),(R Z7375 u104 104),(R Z294 u72 72)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R (R Z5184 u60 60) u124 124),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2225,(R (R Z5640 u60 60) u124 124),Z2225,Z2225⟩,⟨(R u113 Z2921 113),Z6508,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4353,(R (R Z7711 u64 64) u104 104),Z556⟩,⟨Z1413,Z5299,Z1413,Z1413⟩,⟨Z2382,Z5802,Z2382,Z2382⟩,⟨(R Z3208 u94 94),Z6696,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z883,Z4588,Z883,Z883⟩,⟨Z1725,Z5404,Z1725,Z1725⟩,⟨(R u113 Z2553 113),Z6002,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3496,(R Z6847 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3808,(R Z7127 u64 64),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z5093,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1972 u104 104),(R Z5552 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2780,Z6272,Z2780,Z2780⟩⟩,⟨⟨(R Z347 u72 72),Z4198,Z7516,(R Z347 u72 72)⟩,⟨Z1321,Z5207,Z1321,Z1321⟩,⟨(R u12 Z2260 12),Z5670,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z2970 u60 60),Z6550,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z581 12),Z4404,Z7749,(R u12 Z581 12)⟩,⟨(R u93 Z1490 93),(R Z5320 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,(R (R (R Z5840 u60 60) u106 106) u124 124),Z2435,Z2435⟩,⟨Z3298,Z6728,Z3298,Z3298⟩⟩,⟨⟨Z933,(R Z4659 u106 106),Z933,Z933⟩,⟨(R Z1791 u39 39),Z5425,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6036,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3595,(R Z6868 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3856,(R Z7240 u104 104),(R u12 Z161 12)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5113,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u8 Z2046 8),Z5576,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u103 Z2823 103),(R Z6372 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4241 u60 60) u124 124),(R Z7543 u104 104),(R u65 Z440 65)⟩,⟨(R Z1355 u94 94),Z5231,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u109 Z2314 109),Z5697,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3023 u60 60),(R Z6592 u99 99),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4451,(R Z7798 u104 104),(R Z692 u16 16)⟩,⟨(R Z1526 u32 32),Z5342,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u49 Z2505 49),Z5859,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3331,Z6766,Z3331,Z3331⟩⟩,⟨⟨Z982,Z4691,Z982,Z982⟩,⟨Z1833,Z5449,Z1833,Z1833⟩,⟨Z2660,Z6082,Z2660,Z2660⟩,⟨Z3661,Z6925,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z6951 u104 104),(R u1 Z18 1)⟩,⟨Z988,(R (R Z4700 u60 60) u124 124),Z988,Z988⟩,⟨Z1838,(R Z5474 u106 106),Z1838,Z1838⟩,⟨Z2670,(R Z6100 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R Z190 u72 72),Z3874,(R Z7247 u64 64),(R Z190 u72 72)⟩,⟨(R u24 Z1152 24),Z5125,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2083,(R (R Z5581 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u103 Z2832 103),Z6384,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z455,Z4250,(R Z7560 u64 64),Z455⟩,⟨Z1368,Z5237,Z1368,Z1368⟩,⟨(R u109 Z2319 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3043,(R Z6602 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R u80 Z708 80),Z4463,(R Z7804 u104 104),(R u80 Z708 80)⟩,⟨(R u29 Z1567 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2510 113),Z5865,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3361,Z6774,Z3361,Z3361⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R (R Z7015 u64 64) u104 104),Z35⟩,⟨Z1004,(R (R Z4724 u60 60) u124 124),Z1004,Z1004⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5499,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,Z6156,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z261 8),Z4132,Z7325,(R u8 Z261 8)⟩,⟨(R Z1195 u88 88),(R Z5172 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2189,Z5620,Z2189,Z2189⟩,⟨Z2868,Z6430,Z2868,Z2868⟩⟩,⟨⟨Z512,Z4310,Z7690,Z512⟩,⟨Z1401,Z5275,Z1401,Z1401⟩,⟨(R u45 Z2336 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6652 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R Z4564 u106 106),(R Z7847 u64 64),(R u96 (R u80 Z813 80) 96)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5386,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨(R u49 Z2526 49),Z5976,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3460,(R Z6830 u99 99),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7087 u104 104),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),Z5078,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1947,Z5519,Z1947,Z1947⟩,⟨Z2769,Z6228,Z2769,Z2769⟩⟩,⟨⟨(R Z299 u72 72),Z4175,(R Z7391 u64 64),(R Z299 u72 72)⟩,⟨(R u29 Z1255 29),Z5189,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2239 u99 99),Z5645,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R u113 Z2939 113),Z6524,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4360 u60 60) u124 124),(R (R Z7733 u99 99) u104 104),(R Z561 u76 76)⟩,⟨Z1441,(R (R Z5304 u60 60) u124 124),Z1441,Z1441⟩,⟨(R u45 Z2395 45),(R (R Z5808 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3234 u64 64),(R Z6712 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z908,Z4608,Z908,Z908⟩,⟨Z1751,(R (R Z5409 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u113 Z2558 113),Z6012,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3531,(R Z6852 u99 99),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3818,(R Z7149 u104 104),(R u65 Z115 65)⟩,⟨(R u24 Z1107 24),(R (R Z5099 u60 60) u124 124),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u103 Z2019 103),Z5557,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,Z6288,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z360 8),Z4219,Z7524,(R u8 Z360 8)⟩,⟨Z1330,Z5216,Z1330,Z1330⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z5677 u60 60) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R Z2994 u124 124),(R Z6566 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4414,(R (R Z7769 u99 99) u104 104),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1495 93),Z5326,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5848 u106 106),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u96 Z3306 96),(R Z6739 u99 99),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩,⟨⟨Z959,(R Z4666 u106 106),Z959,Z959⟩,⟨Z1822,Z5430,Z1822,Z1822⟩,⟨(R u113 Z2612 113),Z6060,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,Z6887,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z6985,(R u65 Z22 65)⟩,⟨Z992,Z4706,Z992,Z992⟩,⟨Z1860,Z5479,Z1860,Z1860⟩,⟨(R Z2678 u124 124),Z6118,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,(R Z7265 u104 104),(R u1 Z201 1)⟩,⟨(R u24 Z1156 24),(R (R Z5135 u60 60) u124 124),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u109 Z2122 109),(R (R Z5585 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R Z6400 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u12 Z472 12),Z4262,(R Z7587 u64 64),(R u12 Z472 12)⟩,⟨Z1380,(R (R Z5244 u60 60) u124 124),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3047 u124 124),(R Z6610 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z722 u94 94),Z4478,(R (R Z7814 u64 64) u104 104),(R Z722 u94 94)⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5358,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u113 Z2514 113),(R (R Z5869 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3401,(R Z6797 u99 99),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R Z7030 u64 64),(R u1 Z39 1)⟩,⟨(R u24 Z1008 24),Z4731,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5503 u60 60) u124 124),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2743,Z6172,Z2743,Z2743⟩⟩,⟨⟨Z281,Z4139,Z7348,Z281⟩,⟨(R Z1199 u88 88),(R Z5176 u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2209,(R Z5633 u106 106),Z2209,Z2209⟩,⟨(R Z2888 u88 88),Z6440,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u12 Z519 12),Z4331,(R Z7698 u99 99),(R u12 Z519 12)⟩,⟨Z1406,(R (R Z5282 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u109 Z2357 109),(R (R Z5787 u60 60) u124 124),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z6664,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4576,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5397 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z5988,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3465,Z6834,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3769,Z7092,(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),Z5083,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1956,Z5526,Z1956,Z1956⟩,⟨Z2773,Z6244,Z2773,Z2773⟩⟩,⟨⟨Z340,(R (R Z4180 u60 60) u124 124),(R Z7492 u99 99),Z340⟩,⟨(R u93 Z1287 93),Z5194,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2243,Z5649,Z2243,Z2243⟩,⟨Z2953,(R Z6536 u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z568 12),Z4374,(R Z7741 u104 104),(R u12 Z568 12)⟩,⟨(R u29 Z1468 29),Z5309,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2411 109),Z5812,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3244,Z6718,Z3244,Z3244⟩⟩,⟨⟨Z923,Z4615,Z923,Z923⟩,⟨Z1761,Z5413,Z1761,Z1761⟩,⟨(R u49 Z2577 49),Z6020,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3572,(R Z6857 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R Z7162 u64 64),(R u65 Z126 65)⟩,⟨Z1120,Z5103,Z1120,Z1120⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z5568 u106 106),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨(R Z2810 u39 39),Z6352,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4231,(R Z7532 u99 99),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1342,Z5221,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R Z5689 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z6574 u99 99),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4419,(R (R (R Z7775 u64 64) u99 99) u104 104),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5331,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u80 Z2474 80),(R Z5852 u106 106),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3318,Z6748,Z3318,Z3318⟩⟩,⟨⟨Z968,(R Z4672 u106 106),Z968,Z968⟩,⟨Z1826,Z5439,Z1826,Z1826⟩,⟨Z2628,(R Z6068 u99 99),Z2628,Z2628⟩,⟨Z3642,(R Z6900 u64 64),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R Z7000 u64 64),(R u65 Z26 65)⟩,⟨(R u24 Z996 24),(R (R Z4712 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R (R Z5491 u60 60) u106 106) u124 124),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u49 Z2682 49),Z6132,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7274,(R u65 Z227 65)⟩,⟨Z1174,Z5156,Z1174,Z1174⟩,⟨Z2150,(R (R Z5595 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u24 Z2847 24),Z6412,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z491,Z4278,(R (R Z7604 u64 64) u99 99),Z491⟩,⟨Z1388,(R Z5251 u106 106),Z1388,Z1388⟩,⟨(R u109 Z2328 109),(R (R Z5758 u60 60) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3051,(R Z6620 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4504 u60 60) u124 124),Z7819,(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5373,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),Z5902,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3434,Z6801,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7054,(R u1 Z43 1)⟩,⟨Z1019,Z5063,Z1019,Z1019⟩,⟨Z1931,(R (R Z5507 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2754,(R Z6200 u99 99),Z2754,Z2754⟩⟩,⟨⟨Z291,Z4155,(R (R Z7369 u64 64) u99 99),Z291⟩,⟨(R u24 (R u8 Z1207 8) 24),(R (R Z5180 u60 60) u124 124),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2218,(R Z5637 u106 106),Z2218,Z2218⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6500 u99 99),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z551,Z4336,(R Z7707 u104 104),Z551⟩,⟨Z1410,(R (R (R Z5295 u60 60) u106 106) u124 124),Z1410,Z1410⟩,⟨(R u109 Z2364 109),(R (R (R Z5799 u60 60) u106 106) u124 124),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3205,Z6676,Z3205,Z3205⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4583,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5401 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5996 u99 99),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3491,(R Z6840 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3794,(R Z7106 u64 64),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),Z5087,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1969,Z5531,Z1969,Z1969⟩,⟨Z2777,(R Z6264 u104 104),Z2777,Z2777⟩⟩,⟨⟨(R u103 Z344 103),Z4187,(R Z7500 u64 64),(R u103 Z344 103)⟩,⟨Z1304,Z5203,Z1304,Z1304⟩,⟨(R u12 Z2251 12),Z5663,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2965,Z6544,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z575 12),(R Z4395 u106 106),(R Z7745 u104 104),(R u12 Z575 12)⟩,⟨(R u29 Z1476 29),Z5314,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5816,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3292,(R Z6723 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z930,(R Z4651 u106 106),Z930,Z930⟩,⟨(R Z1787 u39 39),Z5417,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6028 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3589,(R (R Z6862 u64 64) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3847,Z7183,(R u12 Z150 12)⟩,⟨Z1140,Z5110,Z1140,Z1140⟩,⟨(R u8 Z2043 8),Z5573,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2820,(R Z6366 u99 99),Z2820,Z2820⟩⟩,⟨⟨(R u1 Z408 1),Z4236,(R Z7540 u104 104),(R u1 Z408 1)⟩,⟨Z1349,(R Z5228 u106 106),Z1349,Z1349⟩,⟨(R u45 Z2306 45),Z5693,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3015,(R Z6582 u99 99),Z3015,Z3015⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4443 u106 106),(R (R Z7795 u64 64) u99 99),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R (R Z5337 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2490 49),Z5856,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3326,Z6759,Z3326,Z3326⟩⟩,⟨⟨Z979,(R (R Z4684 u60 60) u124 124),Z979,Z979⟩,⟨Z1830,Z5444,Z1830,Z1830⟩,⟨(R Z2652 u60 60),Z6076,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3653,(R Z6916 u64 64),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3712,(R Z7010 u104 104),(R u65 Z30 65)⟩,⟨(R u24 Z1000 24),Z4719,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1871,Z5495,Z1871,Z1871⟩,⟨(R u113 Z2713 113),Z6146,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z244,Z4122,(R Z7291 u64 64),Z244⟩,⟨Z1191,Z5161,Z1191,Z1191⟩,⟨Z2156,Z5613,Z2156,Z2156⟩,⟨(R u24 Z2856 24),(R Z6420 u104 104),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4296,(R (R Z7611 u64 64) u104 104),(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,Z5257,Z1394,Z1394⟩,⟨(R u45 Z2332 45),(R Z5770 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6632,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u80 Z758 80),Z4511,(R Z7832 u64 64),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R (R Z5379 u60 60) u124 124),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2522,Z5962,Z2522,Z2522⟩,⟨Z3454,(R Z6810 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z7082,(R u65 Z63 65)⟩,⟨Z1029,(R (R Z5070 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1940,(R Z5514 u106 106),Z1940,Z1940⟩,⟨Z2762,Z6210,Z2762,Z2762⟩⟩,⟨⟨(R Z295 u72 72),Z4167,(R (R Z7376 u64 64) u104 104),(R Z295 u72 72)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z5185,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2234,Z5641,Z2234,Z2234⟩,⟨(R u113 Z2927 113),Z6510,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4354,Z7712,Z557⟩,⟨(R u12 Z1416 12),(R (R Z5300 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2383 45),Z5803,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3209 u94 94),(R Z6700 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z904,(R Z4595 u106 106),Z904,Z904⟩,⟨Z1735,(R (R Z5405 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u113 Z2554 113),Z6004,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3498,(R (R Z6848 u99 99) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3810,(R Z7136 u64 64),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),(R Z5095 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1973 u104 104),Z5553,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2781,Z6276,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z354 8),Z4200,Z7517,(R u8 Z354 8)⟩,⟨Z1322,Z5208,Z1322,Z1322⟩,⟨Z2273,(R Z5673 u106 106),Z2273,Z2273⟩,⟨(R Z2972 u60 60),Z6552,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z585 12),Z4408,Z7752,(R u12 Z585 12)⟩,⟨(R u93 Z1491 93),Z5321,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2456 u64 64),(R Z5841 u106 106),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u96 Z3299 96),Z6729,(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩,⟨⟨Z934,(R Z4660 u106 106),Z934,Z934⟩,⟨Z1818,Z5426,Z1818,Z1818⟩,⟨(R u49 Z2591 49),Z6046,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3602,(R Z6873 u64 64),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z177,Z3861,Z7241,Z177⟩,⟨(R Z1146 u94 94),Z5114,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u8 Z2048 8),Z5577,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u103 Z2827 103),Z6376,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4243 u60 60) u124 124),(R Z7544 u104 104),(R u65 Z441 65)⟩,⟨(R Z1356 u94 94),(R (R Z5232 u60 60) u124 124),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u109 Z2315 109),Z5698,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3037,(R Z6596 u99 99),Z3037,Z3037⟩⟩,⟨⟨(R Z693 u16 16),Z4452,(R Z7800 u104 104),(R Z693 u16 16)⟩,⟨Z1553,Z5343,Z1553,Z1553⟩,⟨(R u113 Z2506 113),(R (R Z5860 u60 60) u124 124),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3333,Z6768,Z3333,Z3333⟩⟩,⟨⟨Z983,Z4692,Z983,Z983⟩,⟨Z1834,(R (R Z5451 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2661,Z6084,Z2661,Z2661⟩,⟨Z3665,Z6927,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z6963 u104 104),(R u65 Z19 65)⟩,⟨Z989,Z4702,Z989,Z989⟩,⟨Z1840,Z5475,Z1840,Z1840⟩,⟨Z2673,Z6113,Z2673,Z2673⟩⟩,⟨⟨(R Z191 u76 76),Z3875,Z7250,(R Z191 u76 76)⟩,⟨(R u24 Z1153 24),Z5128,(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u45 Z2084 45),Z5582,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2833 103),Z6392,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z459,Z4251,(R Z7580 u104 104),Z459⟩,⟨Z1369,Z5238,Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z5703,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3044,(R Z6604 u104 104),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z710 80),Z4466,(R (R Z7807 u64 64) u104 104),(R u80 Z710 80)⟩,⟨(R u29 Z1568 29),Z5353,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2511 113),(R (R Z5866 u60 60) u124 124),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3368,(R Z6778 u64 64),Z3368,Z3368⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,Z7017,(R u1 Z36 1)⟩,⟨Z1005,(R (R Z4727 u60 60) u124 124),Z1005,Z1005⟩,⟨(R u109 Z1905 109),(R (R Z5500 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6160,Z2734,Z2734⟩⟩,⟨⟨(R u8 Z262 8),Z4134,(R Z7331 u64 64),(R u8 Z262 8)⟩,⟨(R Z1196 u88 88),(R Z5173 u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2197,Z5621,Z2197,Z2197⟩,⟨Z2871,Z6432,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z513 12),Z4312,Z7692,(R u12 Z513 12)⟩,⟨Z1402,(R Z5278 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2337 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,Z6654,Z3158,Z3158⟩⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4566,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1659,(R (R Z5387 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u49 Z2527 49),Z5978,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3462,(R Z6831 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7088,(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z5079,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1948,Z5520,Z1948,Z1948⟩,⟨Z2770,(R Z6230 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z300,Z4176,(R Z7394 u64 64),Z300⟩,⟨(R u29 Z1267 29),(R (R Z5190 u60 60) u124 124),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2240 u99 99),Z5646,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z2942,Z6528,Z2942,Z2942⟩⟩,⟨⟨(R Z562 u76 76),Z4364,(R Z7734 u99 99),(R Z562 u76 76)⟩,⟨(R u96 Z1444 96),Z5305,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u45 Z2398 45),Z5809,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R Z3235 u64 64),Z6713,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z920,(R (R Z4611 u60 60) u124 124),Z920,Z920⟩,⟨Z1754,Z5410,Z1754,Z1754⟩,⟨Z2574,Z6014,Z2574,Z2574⟩,⟨Z3540,(R Z6854 u99 99),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3820,(R (R Z7151 u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R u24 Z1108 24),Z5100,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2023 103),Z5558,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2796,(R Z6290 u64 64),Z2796,Z2796⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4220,Z7525,(R u24 (R u8 Z363 8) 24)⟩,⟨Z1335,Z5218,Z1335,Z1335⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z5678,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R (R Z2995 u106 106) u124 124),(R Z6568 u64 64),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4415,(R (R Z7770 u99 99) u104 104),(R (R u12 Z591 12) u16 16)⟩,⟨(R u93 Z1496 93),Z5327,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5849 u106 106),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u96 Z3310 96),(R Z6740 u104 104),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩,⟨⟨Z960,(R Z4667 u106 106),Z960,Z960⟩,⟨Z1823,Z5433,Z1823,Z1823⟩,⟨(R u113 Z2614 113),Z6062,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,Z6890,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z6987,(R u65 Z23 65)⟩,⟨Z993,Z4707,Z993,Z993⟩,⟨Z1864,Z5480,Z1864,Z1864⟩,⟨(R Z2679 u124 124),Z6120,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z218,Z3879,(R Z7267 u104 104),Z218⟩,⟨(R u24 Z1158 24),Z5136,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2128 109),Z5586,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2843,Z6406,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z475 12),Z4273,(R Z7589 u104 104),(R u12 Z475 12)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R u109 Z2324 109),Z5707,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3048 u124 124),(R Z6612 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z724,(R Z4487 u106 106),(R (R Z7816 u64 64) u104 104),Z724⟩,⟨(R u96 (R u93 Z1582 93) 96),(R (R Z5360 u60 60) u124 124),(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u113 Z2515 113),(R (R Z5870 u60 60) u124 124),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3403,(R Z6798 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,Z7039,(R u1 Z40 1)⟩,⟨Z1009,Z4732,Z1009,Z1009⟩,⟨(R u109 Z1917 109),Z5504,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2748,Z6180,Z2748,Z2748⟩⟩,⟨⟨Z282,Z4143,Z7350,Z282⟩,⟨Z1200,(R Z5177 u106 106),Z1200,Z1200⟩,⟨Z2211,(R Z5634 u106 106),Z2211,Z2211⟩,⟨(R (R Z2889 u88 88) u104 104),Z6444,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u12 Z522 12),Z4332,(R (R Z7704 u64 64) u99 99),(R u12 Z522 12)⟩,⟨Z1407,Z5283,Z1407,Z1407⟩,⟨(R u109 Z2358 109),Z5788,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3182 u64 64),Z6668,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4578 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5398 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z5990,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3467,Z6835,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3771,Z7093,Z88⟩,⟨(R Z1041 u88 88),Z5084,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1957,Z5527,Z1957,Z1957⟩,⟨Z2774,Z6252,Z2774,Z2774⟩⟩,⟨⟨(R u103 Z341 103),Z4183,(R Z7493 u104 104),(R u103 Z341 103)⟩,⟨(R u93 Z1292 93),Z5198,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2244,(R (R Z5650 u60 60) u124 124),Z2244,Z2244⟩,⟨Z2956,(R Z6538 u104 104),Z2956,Z2956⟩⟩,⟨⟨(R u12 Z569 12),Z4384,(R Z7742 u104 104),(R u12 Z569 12)⟩,⟨(R u29 Z1471 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5813,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3260,Z6720,Z3260,Z3260⟩⟩,⟨⟨Z924,Z4616,Z924,Z924⟩,⟨(R Z1762 u106 106),Z5414,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2578 49),Z6022,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3574,(R Z6858 u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,Z7177,(R u65 Z128 65)⟩,⟨Z1127,Z5106,Z1127,Z1127⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R (R Z5569 u60 60) u106 106) u124 124),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2816 103),Z6360,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4232,(R Z7533 u99 99),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1343,Z5222,Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R (R (R Z5690 u60 60) u106 106) u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2999,(R Z6576 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4420,(R Z7776 u99 99),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1505 29),(R Z5333 u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u80 Z2477 80),Z5853,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3319,Z6753,Z3319,Z3319⟩⟩,⟨⟨Z969,Z4679,Z969,Z969⟩,⟨Z1827,(R (R Z5440 u60 60) u124 124),Z1827,Z1827⟩,⟨(R Z2649 u60 60),(R Z6070 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3644,(R Z6909 u104 104),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3707,(R (R Z7001 u99 99) u104 104),(R u65 Z27 65)⟩,⟨Z997,Z4714,Z997,Z997⟩,⟨(R Z1868 u99 99),(R Z5492 u106 106),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u49 Z2693 49),(R Z6134 u99 99),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R Z7277 u64 64),(R u65 Z232 65)⟩,⟨Z1186,(R Z5158 u106 106),Z1186,Z1186⟩,⟨Z2151,Z5597,Z2151,Z2151⟩,⟨(R u24 Z2850 24),(R Z6414 u99 99),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z502,Z4280,(R Z7605 u104 104),Z502⟩,⟨Z1390,Z5253,Z1390,Z1390⟩,⟨Z2329,Z5759,Z2329,Z2329⟩,⟨Z3105,(R Z6624 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),Z4507,(R Z7822 u64 64),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),(R Z5375 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2519 113),Z5954,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3437,(R Z6805 u64 64),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7055,(R u1 Z44 1)⟩,⟨Z1023,Z5064,Z1023,Z1023⟩,⟨Z1935,Z5508,Z1935,Z1935⟩,⟨Z2755,(R Z6202 u104 104),Z2755,Z2755⟩⟩,⟨⟨Z292,Z4156,(R Z7370 u104 104),Z292⟩,⟨(R u24 Z1208 24),Z5182,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2219,Z5638,Z2219,Z2219⟩,⟨Z2893,(R Z6502 u104 104),Z2893,Z2893⟩⟩,⟨⟨Z554,(R Z4343 u106 106),(R Z7709 u104 104),Z554⟩,⟨Z1411,(R Z5296 u106 106),Z1411,Z1411⟩,⟨(R u109 Z2365 109),(R Z5800 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3206 u94 94),Z6680,(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4584,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1712,(R Z5402 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2551 113),(R Z5998 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3493,Z6841,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3797,(R Z7120 u104 104),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),Z5088,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1970,Z5542,Z1970,Z1970⟩,⟨Z2778,Z6268,Z2778,Z2778⟩⟩,⟨⟨(R u103 Z345 103),Z4188,Z7512,(R u103 Z345 103)⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨(R u12 Z2255 12),(R Z5665 u106 106),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2968 u60 60),Z6546,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4399,(R (R Z7747 u64 64) u104 104),(R u12 Z579 12)⟩,⟨(R u29 Z1483 29),Z5317,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5838 u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3293,Z6724,Z3293,Z3293⟩⟩,⟨⟨Z931,(R Z4655 u106 106),Z931,Z931⟩,⟨(R Z1788 u39 39),Z5421,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),Z6030,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3591,Z6863,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),Z3848,(R Z7187 u64 64),(R u12 (R u8 Z158 8) 12)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5111,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2044,(R (R Z5574 u60 60) u124 124),Z2044,Z2044⟩,⟨(R u103 Z2821 103),(R Z6368 u99 99),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z429,Z4239,(R Z7541 u104 104),Z429⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨(R u45 Z2312 45),Z5694,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3016,(R Z6584 u99 99),Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4444 u106 106),(R (R Z7796 u64 64) u99 99),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z5338,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2492 49),(R (R Z5857 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3327,Z6760,Z3327,Z3327⟩⟩,⟨⟨Z980,Z4687,Z980,Z980⟩,⟨Z1831,Z5445,Z1831,Z1831⟩,⟨(R Z2653 u60 60),Z6078,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3654,Z6921,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R Z7011 u104 104),(R u65 Z31 65)⟩,⟨(R u24 Z1001 24),Z4720,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u45 Z1879 45),(R (R Z5496 u60 60) u124 124),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),Z6148,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z247,Z4123,(R Z7312 u104 104),Z247⟩,⟨Z1192,(R (R Z5162 u60 60) u124 124),Z1192,Z1192⟩,⟨Z2157,(R (R Z5614 u60 60) u124 124),Z2157,Z2157⟩,⟨(R u24 Z2859 24),Z6424,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4302 u60 60) u124 124),(R Z7617 u64 64),(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,Z5268,Z1395,Z1395⟩,⟨(R u45 Z2333 45),(R (R (R Z5771 u60 60) u106 106) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6636,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z776,Z4555,Z7833,Z776⟩,⟨(R u96 (R u80 Z1638 80) 96),Z5380,(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u49 Z2523 49),Z5966,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,Z6811,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3760,Z7084,(R u65 Z64 65)⟩,⟨Z1030,Z5073,Z1030,Z1030⟩,⟨Z1943,Z5515,Z1943,Z1943⟩,⟨Z2763,Z6212,Z2763,Z2763⟩⟩,⟨⟨(R Z296 u72 72),Z4171,Z7381,(R Z296 u72 72)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z5186,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨(R Z2236 u99 99),Z5642,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R u113 Z2928 113),Z6512,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z558,Z4355,Z7714,Z558⟩,⟨(R u12 Z1421 12),Z5301,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2385 45),(R (R Z5804 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3211,Z6704,Z3211,Z3211⟩⟩,⟨⟨Z905,(R Z4596 u106 106),Z905,Z905⟩,⟨Z1736,Z5406,Z1736,Z1736⟩,⟨(R u113 Z2555 113),Z6006,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3500,(R Z6849 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3811,(R (R Z7144 u64 64) u99 99),(R u1 Z102 1)⟩,⟨Z1091,Z5096,Z1091,Z1091⟩,⟨(R Z1974 u104 104),Z5554,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2782,Z6280,Z2782,Z2782⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4208,(R Z7521 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1323,Z5209,Z1323,Z1323⟩,⟨(R (R Z2290 u76 76) u106 106),Z5674,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z2979,Z6556,Z2979,Z2979⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4410 u60 60) u124 124),(R Z7753 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1492 93),Z5322,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2457 u16 16),(R Z5842 u106 106),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u96 Z3300 96),(R Z6730 u64 64),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩,⟨⟨Z936,(R (R (R Z4662 u60 60) u106 106) u124 124),Z936,Z936⟩,⟨Z1819,Z5427,Z1819,Z1819⟩,⟨(R u113 Z2602 113),Z6048,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3613,(R Z6877 u64 64),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z183,Z3866,Z7243,Z183⟩,⟨(R (R Z1147 u88 88) u94 94),Z5122,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u8 Z2049 8),(R (R Z5578 u60 60) u124 124),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u103 Z2829 103),Z6378,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4244 u60 60) u124 124),(R (R Z7545 u64 64) u104 104),(R u65 Z446 65)⟩,⟨(R Z1358 u94 94),Z5233,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2316 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3038,(R (R Z6598 u64 64) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4458 u60 60) u124 124),(R Z7801 u104 104),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R Z5345 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R (R Z5861 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3335,(R Z6770 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z984,Z4696,Z984,Z984⟩,⟨Z1835,Z5452,Z1835,Z1835⟩,⟨Z2664,Z6086,Z2664,Z2664⟩,⟨Z3666,Z6930,Z3666,Z3666⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39838 ok39838)
