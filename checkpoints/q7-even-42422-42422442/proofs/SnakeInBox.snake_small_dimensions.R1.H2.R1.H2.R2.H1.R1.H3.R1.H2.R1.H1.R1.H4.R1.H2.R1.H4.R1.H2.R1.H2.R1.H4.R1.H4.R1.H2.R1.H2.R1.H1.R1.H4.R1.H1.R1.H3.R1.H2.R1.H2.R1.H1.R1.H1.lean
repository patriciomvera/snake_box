import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s23047 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139650191573046) (lf 57349) (lf 57349)) (node (lf 57728186064937) (lf 138004279394352) (lf 57728186064937) (lf 57728186064937)) (lf 130306155323533) (lf 69826975162423)) (node (node (lf 92918464454789) (lf 117661166649416) (lf 92918464454789) (lf 92918464454789)) (node (lf 12282388627) (lf 1130537662727225452) (lf 12282388627) (lf 12282388627)) (lf 52232641372183) (lf 3350935)) (node (node (lf 44531361898505) (lf 10403037198) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564851) (lf 101166076067876) (lf 1564851) (lf 1564851)) (lf 8523603999) (lf 3211591)) (node (node (lf 10478164998020038606868) (lf 11141341222) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 954875284611965060) (lf 1153030369411907652) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040911015) (lf 3408255))) (node (node (node (lf 1409392645) (lf 7379454319987958022172) (lf 1409392645) (lf 1409392645)) (node (lf 1044936279962468488) (lf 1130534360702631992) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 7449862215) (lf 9372058511608756486326)) (node (node (lf 24740957888523) (lf 1130504670667014152) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702591025301) (lf 9127198728) (lf 134702591025301) (lf 134702591025301)) (lf 15101239497) (lf 3277079)) (node (node (lf 10134659219) (lf 1130533258372415502) (lf 10134659219) (lf 10134659219)) (node (lf 4094074909) (lf 114361557975096) (lf 4094074909) (lf 4094074909)) (lf 942183) (lf 3473755)) (node (node (lf 10773348923201055662084) (lf 15973179502) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 57729259987013) (lf 15638012073) (lf 6715317483540607893520))) (node (node (node (lf 1105927) (lf 7822194198753371848744) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 1130538759554515012) (lf 130303739125925) (lf 130303739125925)) (lf 114912724066449) (lf 2105577)) (node (node (lf 112709673787525) (lf 1130481581190922252) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104730988573316399126) (lf 1153035862943596552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 1826971) (lf 3309861)) (node (node (lf 117110136283269) (lf 891797948303196180) (lf 117110136283269) (lf 117110136283269)) (node (lf 8523341855) (lf 135253889826896) (lf 8523341855) (lf 8523341855)) (lf 7315693637) (lf 3309929)) (node (node (lf 1026919682631049348) (lf 1071946881670430756) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 13490512009) (lf 1067481769849749676) (lf 7527172381168909221904))) (node (node (node (lf 11208351879) (lf 7822230229749414133804) (lf 11208351879) (lf 11208351879)) (node (lf 104465014505614) (lf 1130531063778312272) (lf 104465014505614) (lf 104465014505614)) (lf 16309182611) (lf 9445881521099734106302)) (node (node (lf 2080497675) (lf 1130512367516958732) (lf 2080497675) (lf 2080497675)) (node (lf 101717107974313) (lf 108861181181966) (lf 101717107974313) (lf 101717107974313)) (lf 761885) (lf 3178809)) (node (node (lf 118208171532423) (lf 85222217875478) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115624304824) (lf 140748494602276) (lf 106115624304824) (lf 106115624304824)) (lf 7449944167) (lf 3252619)) (node (node (lf 31338833174565) (lf 1071947981182058534) (lf 31338833174565) (lf 31338833174565)) (lf 13758980235) (lf 9224480056519836713138) (lf 112161460944936)))) (node (node (node (node (lf 1106053) (lf 1638472) (lf 1106053) (lf 1106053)) (node (lf 92919941079177) (lf 138005084799024) (lf 92919941079177) (lf 92919941079177)) (lf 8117504253868195217548) (lf 13798700558169410289718)) (node (node (lf 756683911430455428) (lf 1130480481410842632) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 31339638464533) (lf 1108016360619688046) (lf 31339638464533) (lf 31339638464533)) (lf 12618104422856248672278) (lf 3514795)) (node (node (lf 44533509398541) (lf 85221681004558) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466539) (lf 17181212708) (lf 1466539) (lf 1466539)) (lf 14967038111) (lf 3457357)) (node (node (lf 990878240020267148) (lf 12349300792) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 1153049061915164752) (lf 1630279) (lf 1630279)) (lf 9076870068535266164902) (lf 85771570872336))) (node (node (node (lf 4630683653) (lf 98966515908636) (lf 4630683653) (lf 4630683653)) (node (lf 11611234443) (lf 891820488761327684) (lf 11611234443) (lf 11611234443)) (lf 12322920488879407054862) (lf 16577896633)) (node (node (lf 42334217707533) (lf 1130512367248523272) (lf 42334217707533) (lf 42334217707533)) (node (lf 9002857885867424759972) (lf 114358336749576) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123159665344712) (lf 3473693)) (node (node (lf 7748434236364146507923) (lf 1107970730014720014) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499741) (lf 108864805060676) (lf 499741) (lf 499741)) (lf 1925349) (lf 3490145)) (node (node (lf 95119098552453) (lf 16510050422) (lf 95119098552453) (lf 95119098552453)) (lf 57729259986953) (lf 15906726059) (lf 6346436645261274316816))) (node (node (node (lf 4764803079) (lf 7379517376979811090472) (lf 4764803079) (lf 4764803079)) (node (lf 846771849111306380) (lf 1130517868967493702) (lf 846771849111306380) (lf 846771849111306380)) (lf 1008921229187940496) (lf 1153056760913526968)) (node (node (lf 95118293049477) (lf 1130485979237498892) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010591510958326464662) (lf 9395634188) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056395) (lf 3227943)) (node (node (lf 954862087049461892) (lf 1044920335634071572) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 17114341567) (lf 17181769832) (lf 17114341567) (lf 17114341567)) (lf 6778560549) (lf 3244397)) (node (node (lf 1324114368224616454) (lf 137999849750566) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 114912455598217) (lf 1957999) (lf 92369446043676))) (node (node (node (lf 13356032135) (lf 7822338316140471222316) (lf 13356032135) (lf 13356032135)) (node (lf 130854635749518) (lf 1098992668690514000) (lf 130854635749518) (lf 130854635749518)) (lf 64327135043605) (lf 17249067233)) (node (node (lf 9731956875) (lf 1130531059214909452) (lf 9731956875) (lf 9731956875)) (node (lf 106115288703145) (lf 17181032462) (lf 106115288703145) (lf 106115288703145)) (lf 14832803997) (lf 3350935)) (node (node (lf 963870386419851410) (lf 1130511268676403222) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 46734412161093) (lf 1044926379994775590) (lf 46734412161093) (lf 46734412161093)) (lf 7986864231) (lf 3449251)) (node (node (lf 26940786663433) (lf 1107976778201088038) (lf 26940786663433) (lf 26940786663433)) (lf 44535388872717) (lf 7852433461) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 139651667968076) (lf 1204359) (lf 1204359)) (node (lf 128104447402121) (lf 891813891691561016) (lf 128104447402121) (lf 128104447402121)) (lf 8707854109071898083468) (lf 16577880247)) (node (node (lf 900812294115631238) (lf 10402988040) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716973740197) (lf 140754334679156) (lf 101716973740197) (lf 101716973740197)) (lf 14430036119) (lf 3227913)) (node (node (lf 114908697059465) (lf 882790748645785614) (lf 114908697059465) (lf 114908697059465)) (node (lf 2056363) (lf 127554489745446) (lf 2056363) (lf 2056363)) (lf 1585320401457348688) (lf 3457359)) (node (node (lf 10551960982613777399830) (lf 13288824902) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 12027736550504451858438) (lf 13282128667113555558440) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 116558702215196) (lf 11074084997) (lf 11074084997)) (node (lf 1417261) (lf 1044942876092203076) (lf 1417261) (lf 1417261)) (lf 6510223437) (lf 2023657)) (node (node (lf 86321394720907) (lf 1130531058946473992) (lf 86321394720907) (lf 86321394720907)) (node (lf 9002857885867424645268) (lf 738665108900970504) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1827037) (lf 3408159)) (node (node (lf 46732801187861) (lf 738675560972320788) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058221) (lf 17181474884) (lf 12685058221) (lf 12685058221)) (lf 1990891) (lf 3195235)) (node (node (lf 125905424130181) (lf 747687708499165220) (lf 125905424130181) (lf 125905424130181)) (lf 57729796874249) (lf 7315742797) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (node (lf 8707709974640019669132) (lf 1071965573368102982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1008921229187940496) (lf 208914994790492)) (node (node (lf 6346382602072256233604) (lf 1130494775330652172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651826838) (lf 17181016076) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321741) (lf 3457325)) (node (node (lf 30238650327059) (lf 1098963531162615828) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564831) (lf 135256305746036) (lf 1564831) (lf 1564831)) (lf 15638241445) (lf 3285391)) (node (node (lf 11342766215) (lf 1130511269750145062) (lf 11342766215) (lf 11342766215)) (lf 15638077641) (lf 17114718439) (lf 105563585773596))) (node (node (node (lf 9740205138888510980100) (lf 100067638165556) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 35737416572945) (lf 140754334384208) (lf 35737416572945) (lf 35737416572945)) (lf 16443416773) (lf 141304291655872)) (node (node (lf 10671480971) (lf 1130534357749841932) (lf 10671480971) (lf 10671480971)) (node (lf 516157) (lf 135249863294996) (lf 516157) (lf 516157)) (lf 794719) (lf 3522881)) (node (node (lf 237595) (lf 1044920335768289302) (lf 237595) (lf 237595)) (node (lf 11953940561512800755716) (lf 1044936275599491120) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7986798631) (lf 3391869)) (node (node (lf 57727112241161) (lf 138001057775664) (lf 57727112241161) (lf 57727112241161)) (lf 100344827939109294114947084) (lf 16443547861) (lf 1409068)))) (node (node (node (node (lf 872488965) (lf 139652339056726) (lf 872488965) (lf 872488965)) (node (lf 128105521160329) (lf 1044936279022436408) (lf 128105521160329) (lf 128105521160329)) (lf 7449747471) (lf 16577781975)) (node (node (lf 9597722763) (lf 1130494775062216712) (lf 9597722763) (lf 9597722763)) (node (lf 103916265447589) (lf 78074452492296) (lf 103916265447589) (lf 103916265447589)) (lf 14430150857) (lf 3244301)) (node (node (lf 114358941237388) (lf 936833944174329870) (lf 114358941237388) (lf 114358941237388)) (node (lf 4362575917) (lf 13959299120) (lf 4362575917) (lf 4362575917)) (lf 17248821457) (lf 3424599)) (node (node (lf 999903581552459918) (lf 15570526312) (lf 999903581552459918) (lf 999903581552459918)) (lf 1035945575462789254) (lf 15638257865) (lf 139647641436176))) (node (node (node (lf 13221601413) (lf 112160789856286) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416805) (lf 1130534361507938372) (lf 59926672416805) (lf 59926672416805)) (lf 6510223377) (lf 17248985273)) (node (node (lf 112710479093899) (lf 1130537656016338952) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424767508503) (lf 1044909887320358920) (lf 65424767508503) (lf 65424767508503)) (lf 1810587) (lf 3178789)) (node (node (lf 117110136283283) (lf 137998641790996) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 17181491270) (lf 4362592287) (lf 4362592287)) (lf 7852597349) (lf 3178857)) (node (node (lf 810742502202318980) (lf 891802896575283236) (lf 810742502202318980) (lf 810742502202318980)) (lf 110514274869385) (lf 130307900154029) (lf 7527046280379342618640))) (node (node (node (lf 10134560903) (lf 116559507521576) (lf 10134560903) (lf 10134560903)) (node (lf 16040419471) (lf 1130538759688732742) (lf 16040419471) (lf 16040419471)) (lf 16309199059) (lf 2089087)) (node (node (lf 7527046286980775231620) (lf 1130504670935449612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737953558569) (lf 7674674273965792755724) (lf 35737953558569) (lf 35737953558569)) (lf 761941) (lf 3309873)) (node (node (lf 100615985488019) (lf 16845553686) (lf 100615985488019) (lf 100615985488019)) (node (lf 1441187619047702584) (lf 6789149506826970382372) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443547845) (lf 3309941)) (node (node (lf 15503515783) (lf 1130517866820010022) (lf 15503515783) (lf 15503515783)) (lf 8560226109437932765320) (lf 7986896979) (lf 100066161770526))) (node (node (node (lf 9740205152083120300036) (lf 117659824472116) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11289920813158069854226) (lf 1130537662458789992) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 9003002017000365523092) (lf 3219847)) (node (node (lf 9346855575561) (lf 1130538755796418572) (lf 9346855575561) (lf 9346855575561)) (node (lf 1548467) (lf 135249997512726) (lf 1548467) (lf 1548467)) (lf 8523604055) (lf 3227973)) (node (node (lf 1286299) (lf 1130537656955863062) (lf 1286299) (lf 1286299)) (node (lf 112713432342661) (lf 140751447654448) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 3506557)) (node (node (lf 31338833158153) (lf 138001997414448) (lf 31338833158153) (lf 31338833158153)) (lf 121510062301381) (lf 1103514964915290292) (lf 105565330604086))))) (node (node (node (node (node (lf 90119) (lf 116561118134336) (lf 90119) (lf 90119)) (node (lf 57727649128457) (lf 138004547862576) (lf 57727649128457) (lf 57727649128457)) (lf 130305886822541) (lf 69826975031351)) (node (node (lf 110510650499205) (lf 117661435084876) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308953267) (lf 140754334613612) (lf 16308953267) (lf 16308953267)) (lf 65426780905495) (lf 3416479)) (node (node (lf 44533509398543) (lf 738675560569667598) (lf 44533509398543) (lf 44533509398543)) (node (lf 1564843) (lf 114360215797796) (lf 1564843) (lf 1564843)) (lf 17114603743) (lf 3293511)) (node (node (lf 10478164998020038606860) (lf 16845684774) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1026932878649892996) (lf 1153049061109858372) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577781959) (lf 3441023))) (node (node (node (lf 2483134469) (lf 92369446043676) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962452104) (lf 1130537659237564472) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 6375923727) (lf 17249001717)) (node (node (lf 42333143932939) (lf 882790748243132424) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 101164197019656) (lf 103915996881045) (lf 103915996881045)) (lf 1843413) (lf 3326231)) (node (node (lf 12013707411) (lf 1071941932995690510) (lf 12013707411) (lf 12013707411)) (node (lf 499765) (lf 127555697705016) (lf 499765) (lf 499765)) (lf 942187) (lf 3318163)) (node (node (lf 10773348927599102173188) (lf 16846274670) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 40136939708425) (lf 1049465172316979368) (lf 7379400270195359711248))) (node (node (node (lf 1006706695) (lf 94569274638376) (lf 1006706695) (lf 1006706695)) (node (lf 103915460010125) (lf 140750642962500) (lf 103915460010125) (lf 103915460010125)) (lf 123709085556881) (lf 17248886969)) (node (node (lf 95118293082253) (lf 698139315498287116) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957927) (lf 1153049057083326472) (lf 101717107957927) (lf 101717107957927)) (lf 1728715) (lf 3326245)) (node (node (lf 810733704834072708) (lf 1130512368053829652) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12953575607) (lf 17181573200) (lf 12953575607) (lf 12953575607)) (lf 7315693605) (lf 3342697)) (node (node (lf 1368103) (lf 1098968479434702884) (lf 1368103) (lf 1368103)) (lf 128106595147913) (lf 130307833036972) (lf 109960827043856))) (node (node (node (lf 13355835527) (lf 98967589650476) (lf 13355835527) (lf 13355835527)) (node (lf 130854635782310) (lf 1130533262801600592) (lf 130854635782310) (lf 130854635782310)) (lf 1744981) (lf 9445881521099733975230)) (node (node (lf 2080497671) (lf 936833944040112140) (lf 2080497671) (lf 2080497671)) (node (lf 12416639157) (lf 114358739402766) (lf 12416639157) (lf 12416639157)) (lf 15101305037) (lf 3211577)) (node (node (lf 118209782210711) (lf 137998776008726) (lf 118209782210711) (lf 118209782210711)) (node (lf 1153027620231151800) (lf 8560118002699601379364) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7986815079) (lf 3277175)) (node (node (lf 22542605918217) (lf 1130534359494672422) (lf 22542605918217) (lf 22542605918217)) (lf 128656552321162) (lf 2007157) (lf 1376296)))) (node (node (node (node (lf 1138821) (lf 116561923440716) (lf 1138821) (lf 1138821)) (node (lf 128104447402149) (lf 138005219033136) (lf 128104447402149) (lf 128104447402149)) (lf 8707800064226900869260) (lf 13798732086115580952630)) (node (node (lf 900799099506311300) (lf 698136016694919176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64325255864357) (lf 1130538762373087342) (lf 64325255864357) (lf 64325255864357)) (lf 14430134471) (lf 3547567)) (node (node (lf 44533509398537) (lf 137998239137806) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466523) (lf 11140464678) (lf 1466523) (lf 1466523)) (lf 17114587295) (lf 3490125)) (node (node (lf 990895282651873428) (lf 16845832248) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5839069255) (lf 1153052360450097232) (lf 5839069255) (lf 5839069255)) (lf 1908841) (lf 92368640737296))) (node (node (node (lf 4630814725) (lf 105563585773596) (lf 4630814725) (lf 4630814725)) (node (lf 15772000427) (lf 1130512371275055172) (lf 15772000427) (lf 15772000427)) (lf 12322920488879407022094) (lf 17249001705)) (node (node (lf 42333143932933) (lf 936833943771676680) (lf 42333143932933) (lf 42333143932933)) (node (lf 9002857885867424759956) (lf 127552476479496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 778333) (lf 3490077)) (node (node (lf 1220629) (lf 1130538755930636302) (lf 1220629) (lf 1220629)) (node (lf 12953559221) (lf 114362363281476) (lf 12953559221) (lf 12953559221)) (lf 1990885) (lf 3514795)) (node (node (lf 125905692598437) (lf 16846340214) (lf 125905692598437) (lf 125905692598437)) (lf 57729796874309) (lf 16040943819) (lf 6715371526736136437776))) (node (node (node (lf 1543626759) (lf 105564391079976) (lf 1543626759) (lf 1543626759)) (node (lf 1062952877763674276) (lf 1044943975603830854) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 114912656949392) (lf 2089211)) (node (node (lf 112710479093893) (lf 10403020812) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925158) (lf 114358605185036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1663131) (lf 3260711)) (node (node (lf 7822230220957683957892) (lf 1130531059751780372) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564855) (lf 135255768875116) (lf 1564855) (lf 1564855)) (lf 15906709733) (lf 3309933)) (node (node (lf 10847144912192706764806) (lf 828753601303609382) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 15638012101) (lf 8523735147) (lf 94568469331996))) (node (node (node (lf 7305658333200028598407) (lf 7896125292435443646508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176328683662) (lf 1130537660848177232) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 12544308438262509879316) (lf 17249067201)) (node (node (lf 87420906365063) (lf 1062934733606715404) (lf 87420906365063) (lf 87420906365063)) (node (lf 12953526453) (lf 140747018207246) (lf 12953526453) (lf 12953526453)) (lf 14832738461) (lf 3375425)) (node (node (lf 963870385950048390) (lf 891797948437413910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 55531042086981) (lf 8560118003799113007142) (lf 55531042086981) (lf 55531042086981)) (lf 7449927751) (lf 3187075)) (node (node (lf 57727649128487) (lf 1130538757541249062) (lf 57727649128487) (lf 57727649128487)) (lf 59928820162573) (lf 13724904574675183108148) (lf 112161729380396)))) (node (node (node (node (lf 1204363) (lf 1736788) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 1130512370469748792) (lf 101716168319113) (lf 101716168319113)) (lf 5436432399) (lf 17114783975)) (node (node (lf 900812294115631236) (lf 16845438984) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 101716973740181) (lf 76974940848136) (lf 101716973740181) (lf 101716973740181)) (lf 16577650839) (lf 3293449)) (node (node (lf 114908697043081) (lf 1130511268139532302) (lf 114908697043081) (lf 114908697043081)) (node (lf 2056347) (lf 135251071254566) (lf 2056347) (lf 2056347)) (lf 193520556818512) (lf 3342675)) (node (node (lf 10551960982613777399822) (lf 16845946950) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 126458200129735) (lf 13282128667113555558440) (lf 112159850332176))) (node (node (node (lf 13221568645) (lf 139648446742556) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416811) (lf 1130531062973005892) (lf 59926672416811) (lf 59926672416811)) (lf 5436448785) (lf 2023609)) (node (node (lf 95117487743115) (lf 1130533257969762312) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 1153011673687425032) (lf 1499191) (lf 1499191)) (lf 1810643) (lf 3440927)) (node (node (lf 10182981059645083369476) (lf 747682760227078164) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12685058205) (lf 114362497499206) (lf 12685058205) (lf 12685058205)) (lf 133056612319460) (lf 3228003)) (node (node (lf 99517413499013) (lf 90170355744804) (lf 99517413499013) (lf 99517413499013)) (lf 114912455614661) (lf 7315693645) (lf 9371702673355143708688))) (node (node (node (lf 4764917767) (lf 9371846801737359360040) (lf 4764917767) (lf 4764917767)) (node (lf 1062952877763625100) (lf 1130534361642156102) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 5839167571) (lf 208914994659388)) (node (node (lf 7526974222789667537028) (lf 85221546786828) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653868811560468630) (lf 7674584201973245181964) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 794717) (lf 3178801)) (node (node (lf 47830836371475) (lf 1130537656821645332) (lf 47830836371475) (lf 47830836371475)) (node (lf 2089151) (lf 17181868148) (lf 2089151) (lf 2089151)) (lf 16443613413) (lf 3482023)) (node (node (lf 15503532199) (lf 891803996086911014) (lf 15503532199) (lf 15503532199)) (lf 14027399305) (lf 139654017663206) (lf 112160655638556))) (node (node (node (lf 79791760605864921497911300) (lf 109963242962996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1369121227708629008) (lf 1130533264412213352) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 14295802005) (lf 3162371)) (node (node (lf 10671480967) (lf 1098963530625744908) (lf 10671480967) (lf 10671480967)) (node (lf 516139) (lf 17181081620) (lf 516139) (lf 516139)) (lf 8523620447) (lf 3547567)) (node (node (lf 253979) (lf 1130531059885998102) (lf 253979) (lf 253979)) (node (lf 11953940565910847266820) (lf 140750776483888) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 6912794663) (lf 3416479)) (node (node (lf 31339370061861) (lf 107762541953072) (lf 31339370061861) (lf 31339370061861)) (lf 114912724082885) (lf 16443547829) (lf 139649520484396)))) (node (node (node (node (lf 1409359877) (lf 1835104) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 1130531062167699512) (lf 828755251310133384) (lf 828755251310133384)) (lf 7449698375) (lf 16577781943)) (node (node (lf 13624254603) (lf 85221278351368) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 1152999579059339272) (lf 103916265447573) (lf 103916265447573)) (lf 1761493) (lf 3293453)) (node (node (lf 114358941237384) (lf 1130517865209397262) (lf 114358941237384) (lf 114358941237384)) (node (lf 4362575901) (lf 15570108464) (lf 4362575901) (lf 4362575901)) (lf 1153045214564942032) (lf 3359067)) (node (node (lf 8191210140077751713934) (lf 16846225512) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 126458200121478) (lf 15638257833) (lf 5829873768000938803216))) (node (node (node (lf 11074183301) (lf 139648580960286) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 1098986071620747332) (lf 59926672416781) (lf 59926672416781)) (lf 53331750395977) (lf 2007273)) (node (node (lf 112711552835723) (lf 1130538755527983112) (lf 112711552835723) (lf 112711552835723)) (node (lf 65424633258007) (lf 140746615554056) (lf 65424633258007) (lf 65424633258007)) (lf 1827027) (lf 3195173)) (node (node (lf 99516339626117) (lf 1130504671472320532) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 127557308317776) (lf 8523358271) (lf 8523358271)) (lf 7047258181) (lf 3211625)) (node (node (lf 1026919682631073957) (lf 1130512369127571492) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 14027399367) (lf 130307497500845) (lf 7379517363785671557136))) (node (node (node (lf 11208302727) (lf 123156577386536) (lf 11208302727) (lf 11208302727)) (node (lf 12819161231) (lf 140750777180230) (lf 12819161231) (lf 12819161231)) (lf 14295916691) (lf 1720444884563509310)) (node (node (lf 7527046286980976582788) (lf 882790748511567884) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 35737953542185) (lf 8707800028486463782924) (lf 35737953542185) (lf 35737953542185)) (lf 6241820701) (lf 3326257)) (node (node (lf 118208171532435) (lf 738675561106538518) (lf 118208171532435) (lf 118208171532435)) (node (lf 1441187619047702576) (lf 8560036937906308562980) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16443547813) (lf 3342709)) (node (node (lf 1035927981128999046) (lf 1044926383417786406) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 630859) (lf 16577896691) (lf 1294366))) (node (node (node (lf 92918464454791) (lf 139650057355316) (lf 92918464454791) (lf 92918464454791)) (node (lf 12282405043) (lf 1130538761970434152) (lf 12282405043) (lf 12282405043)) (lf 1761367) (lf 3293443)) (node (node (lf 26939175854093) (lf 140754333827084) (lf 26939175854093) (lf 26939175854093)) (node (lf 1548459) (lf 1153035863883120662) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3293509)) (node (node (lf 1302683) (lf 1130538756467507222) (lf 1302683) (lf 1302683)) (node (lf 125908377247941) (lf 140753058463792) (lf 125908377247941) (lf 125908377247941)) (lf 15638257831) (lf 3539325)) (node (node (lf 57728185999397) (lf 114359611818032) (lf 57728185999397) (lf 57728185999397)) (lf 130306155323589) (lf 2023543) (lf 112162400469046))))) (node (node (node (node (node (lf 155659) (lf 1572928) (lf 155659) (lf 155659)) (node (lf 57728185999369) (lf 130852286480432) (lf 57728185999369) (lf 57728185999369)) (lf 130306960629901) (lf 13798732086116386390102)) (node (node (lf 110512261111941) (lf 138005219033115) (lf 110512261111941) (lf 110512261111941)) (node (lf 16308920467) (lf 1099009161364930670) (lf 16308920467) (lf 16308920467)) (lf 12618104422856248672326) (lf 3449251)) (node (node (lf 26939175837705) (lf 747682759824424974) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564827) (lf 127554355527716) (lf 1564827) (lf 1564827)) (lf 15101321375) (lf 3342663)) (node (node (lf 85837127663780156267462668) (lf 1269808) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1026937276696404100) (lf 1153035867104346182) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577781927) (lf 3506559))) (node (node (node (lf 4630618117) (lf 6641602571436743295004) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1130538758749208632) (lf 1400875) (lf 1400875)) (lf 7449665551) (lf 16577896681)) (node (node (lf 24740957921293) (lf 1130511267736879112) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702322458773) (lf 107761266884616) (lf 134702322458773) (lf 134702322458773)) (lf 1745097) (lf 3375389)) (node (node (lf 12013723795) (lf 1130534357884059662) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 135252279214136) (lf 4094009373) (lf 4094009373)) (lf 1594336947366314084) (lf 3375457)) (node (node (lf 10773348927599370608644) (lf 16846323828) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 57729796874311) (lf 7449976939) (lf 85771570872336))) (node (node (node (lf 1543577607) (lf 7379508369780556333096) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884133) (lf 140754334285892) (lf 130304812884133) (lf 130304812884133)) (lf 123709085524113) (lf 2105529)) (node (node (lf 112710479126669) (lf 1130484879725854732) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107859607) (lf 78074720927756) (lf 101717107859607) (lf 101717107859607)) (lf 2056403) (lf 3162407)) (node (node (lf 954848892909928580) (lf 936833944576983060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581247) (lf 130857453863016) (lf 1581247) (lf 1581247)) (lf 7852564549) (lf 3178861)) (node (node (lf 1324087979945549830) (lf 1107975678689460260) (lf 1324087979945549830) (lf 1324087979945549830)) (lf 14027399365) (lf 1067481769849749676) (lf 112159850332176))) (node (node (node (lf 11208417415) (lf 7527172396562072010796) (lf 11208417415) (lf 11208417415)) (node (lf 130853293572238) (lf 1071971070926241872) (lf 130853293572238) (lf 130853293572238)) (lf 46734814781461) (lf 9445881521099197104318)) (node (node (lf 9961376916589078724614) (lf 1130517865075179532) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953526455) (lf 129751902421006) (lf 12953526455) (lf 12953526455)) (lf 15101304989) (lf 3359035)) (node (node (lf 819742003734659206) (lf 1130504671606538262) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140750441922748) (lf 1153049058962374692) (lf 140750441922748) (lf 140750441922748)) (lf 7047274567) (lf 3309943)) (node (node (lf 57727112241189) (lf 1098969578946330662) (lf 57727112241189) (lf 57727112241189)) (lf 1679437) (lf 7852679253) (lf 139649252048936)))) (node (node (node (node (lf 1204357) (lf 117661435084876) (lf 1204357) (lf 1204357)) (node (lf 101716168335497) (lf 882806692436803640) (lf 101716168335497) (lf 101716168335497)) (lf 8707854109071898132620) (lf 17114783987)) (node (node (lf 7379454313395251101828) (lf 1130481580922486792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864341) (lf 140754334629998) (lf 64325255864341) (lf 64325255864341)) (lf 14967038151) (lf 3178761)) (node (node (lf 79724190736521) (lf 828747553117241358) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056371) (lf 101166210285606) (lf 2056371) (lf 2056371)) (lf 1843297) (lf 3539277)) (node (node (lf 990895282651873420) (lf 13154607172) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 6912925767) (lf 1153055658985029712) (lf 6912925767) (lf 6912925767)) (lf 1621353597059760200) (lf 94567664025616))) (node (node (node (lf 9463472261) (lf 109961632350236) (lf 9463472261) (lf 9463472261)) (node (lf 1400971) (lf 936856485035114564) (lf 1400971) (lf 1400971)) (lf 1712209) (lf 2105591)) (node (node (lf 42334217805837) (lf 1130517864806744072) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002839869819446395028) (lf 135249057988616) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761939) (lf 3522845)) (node (node (lf 29139004465171) (lf 1130485979774369812) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953559213) (lf 127556503011396) (lf 12953559213) (lf 12953559213)) (lf 1925351) (lf 3539297)) (node (node (lf 99517145063557) (lf 2097307) (lf 99517145063557) (lf 99517145063557)) (lf 44535120437257) (lf 9224444023324234301610) (lf 7379454313390888255504))) (node (node (node (lf 2617368583) (lf 7527172394363048755240) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 1130531063107223622) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 123159329734800) (lf 2056435)) (node (node (lf 112711552835717) (lf 738675560435449868) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076653869361651925142) (lf 129751768203276) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9224371956932425629850) (lf 3309863)) (node (node (lf 954862087519248516) (lf 1130533258775068692) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292319) (lf 17181802604) (lf 12819292319) (lf 12819292319)) (lf 16443580645) (lf 3342701)) (node (node (lf 1324114369164140550) (lf 1130504672680280102) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 13490495625) (lf 1648386740300103782) (lf 98966515908636))) (node (node (node (lf 1122313) (lf 112161729380396) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 1107999867945271376) (lf 35737416605737) (lf 35737416605737)) (lf 14295916741) (lf 141304358772929)) (node (node (lf 9731956871) (lf 1130533258238197772) (lf 9731956871) (lf 9731956871)) (node (lf 12416622761) (lf 1153035863346249742) (lf 12416622761) (lf 12416622761)) (lf 1826911) (lf 3408193)) (node (node (lf 963870386419851398) (lf 1130512368188047382) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 46734412128261) (lf 1153035864956862502) (lf 46734412128261) (lf 46734412128261)) (lf 7449927719) (lf 3219847)) (node (node (lf 31338833174537) (lf 140754334040102) (lf 31338833174537) (lf 31338833174537)) (lf 59928551661581) (lf 16443662549) (lf 116559775957036)))) (node (node (node (node (lf 80273610948740) (lf 139652204838996) (lf 80273610948740) (lf 80273610948740)) (node (lf 128105521160357) (lf 936849887965347896) (lf 128105521160357) (lf 128105521160357)) (lf 7449747527) (lf 17114783959)) (node (node (lf 1006739467) (lf 738675560167014408) (lf 1006739467) (lf 1006739467)) (node (lf 134702591025331) (lf 7674476113383164837896) (lf 134702591025331) (lf 134702591025331)) (lf 9076798001593970114710) (lf 3326217)) (node (node (lf 79724123619464) (lf 891797947900542990) (lf 79724123619464) (lf 79724123619464)) (node (lf 9224227824150015983770) (lf 17181229094) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 193520556802128) (lf 3424597)) (node (node (lf 855771350710796430) (lf 13959913552) (lf 855771350710796430) (lf 855771350710796430)) (lf 117661167575174) (lf 1621353597059530792) (lf 116557896908816))) (node (node (node (lf 10000375941) (lf 6346436652957855711262) (lf 10000375941) (lf 10000375941)) (node (lf 59926403964941) (lf 1130533261996294212) (lf 59926403964941) (lf 59926403964941)) (lf 6510223433) (lf 17248985321)) (node (node (lf 112709673787531) (lf 1071941932593037320) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772698647) (lf 747672308155727880) (lf 31339772698647) (lf 31339772698647)) (lf 1810635) (lf 3473695)) (node (node (lf 99516339626131) (lf 1130494775867523092) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992669) (lf 127556637229126) (lf 12684992669) (lf 12684992669)) (lf 1876069) (lf 3309923)) (node (node (lf 125906229502117) (lf 828752501791981604) (lf 125906229502117) (lf 125906229502117)) (lf 13490512069) (lf 7315497005) (lf 6641602564839673528336))) (node (node (node (lf 4765048839) (lf 7822338313941447966760) (lf 4765048839) (lf 4765048839)) (node (lf 11476983951) (lf 1098987171132375110) (lf 11476983951) (lf 11476983951)) (lf 12470512451469814947858) (lf 208914457788476)) (node (node (lf 7527046280383705464964) (lf 137998104920076) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1515577) (lf 936825693676109836) (lf 1515577) (lf 1515577)) (lf 6510321693) (lf 3211569)) (node (node (lf 47832447049751) (lf 1130538756333289492) (lf 47832447049751) (lf 47832447049751)) (node (lf 17114325151) (lf 17181884534) (lf 17114325151) (lf 17114325151)) (lf 15906676933) (lf 3178869)) (node (node (lf 12282290311) (lf 1130512369261789222) (lf 12282290311) (lf 12282290311)) (lf 128107132035209) (lf 1990771) (lf 117658213859356))) (node (node (node (lf 9740205152082650513412) (lf 112162266251316) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474381414416) (lf 1071984265065775208) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 16443416725) (lf 3187075)) (node (node (lf 711647915559436422) (lf 1130537656284774412) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11584834534455200006170) (lf 10066722838) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6510338079) (lf 3178821)) (node (node (lf 221203) (lf 1130533258909286422) (lf 221203) (lf 221203)) (node (lf 11953940565911115702276) (lf 1044949469739221040) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040927463) (lf 3441021)) (node (node (lf 26940786647049) (lf 138001863180336) (lf 26940786647049) (lf 26940786647049)) (lf 114912724082829) (lf 16443416757) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 2080894) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 1130533261190987832) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 5033746447) (lf 16577650871)) (node (node (lf 7453250302387237781643) (lf 137997836484616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 90169080578056) (lf 101716973625493) (lf 101716973625493)) (lf 1843415) (lf 3162383)) (node (node (lf 114358941221000) (lf 1044920335231418382) (lf 114358941221000) (lf 114358941221000)) (node (lf 532541) (lf 16509747248) (lf 532541) (lf 532541)) (lf 843877) (lf 3391835)) (node (node (lf 1351717) (lf 15838961772) (lf 1351717) (lf 1351717)) (lf 1646665) (lf 15638241481) (lf 6198808649475800924176))) (node (node (node (lf 13221666949) (lf 7379472340983537303592) (lf 13221666949) (lf 13221666949)) (node (lf 59926403915789) (lf 1130537660042870852) (lf 59926403915789) (lf 59926403915789)) (lf 53331750395921) (lf 16443580601)) (node (node (lf 86321394720901) (lf 140754333794312) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633159703) (lf 1153029265873731592) (lf 65424633159703) (lf 65424633159703)) (lf 1827019) (lf 3227941)) (node (node (lf 117108525670533) (lf 882790749048438804) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 129756331606096) (lf 4228309023) (lf 4228309023)) (lf 7047258149) (lf 3228009)) (node (node (lf 1026915284316102788) (lf 1044925283906158628) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 128107132035271) (lf 130307833233612) (lf 7379562399781945344016))) (node (node (node (lf 13355786375) (lf 139649252048936) (lf 13355786375) (lf 13355786375)) (node (lf 16040583335) (lf 140754334302278) (lf 16040583335) (lf 16040583335)) (lf 16309215443) (lf 1720444884026638398)) (node (node (lf 1171471) (lf 1130511268005314572) (lf 1171471) (lf 1171471)) (node (lf 1405154423445291048) (lf 1153035863212032012) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 761933) (lf 3195187)) (node (node (lf 118209782145171) (lf 747682760361295894) (lf 118209782145171) (lf 118209782145171)) (node (lf 1441187619047669808) (lf 828752495148138532) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15369543845) (lf 3162487)) (node (node (lf 1384489) (lf 1130531060959739942) (lf 1384489) (lf 1384489)) (lf 876619) (lf 16443662515) (lf 105564391079976))) (node (node (node (lf 110510650499207) (lf 116561118134336) (lf 110510650499207) (lf 110510650499207)) (node (lf 12148170899) (lf 140754334580840) (lf 12148170899) (lf 12148170899)) (lf 47834326425623) (lf 3318163)) (node (node (lf 44531361898509) (lf 698140415144149006) (lf 44531361898509) (lf 44531361898509)) (node (lf 1548443) (lf 91270471270436) (lf 1548443) (lf 1548443)) (lf 1040479) (lf 3342661)) (node (node (lf 1269907) (lf 140754333909014) (lf 1269907) (lf 1269907)) (node (lf 117111747289221) (lf 8560226100085774745656) (lf 117111747289221) (lf 117111747289221)) (lf 16577847527) (lf 3359103)) (node (node (lf 57727112224777) (lf 138002668585008) (lf 57727112224777) (lf 57727112224777)) (lf 114912724033677) (lf 69826975260759) (lf 117659958689846))))) (node (node (node (node (node (lf 1161938600137375748) (lf 139650862661696) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 101716168335525) (lf 138004682096688) (lf 101716168335525) (lf 101716168335525)) (lf 8707854109071898132676) (lf 13798732086116386258998)) (node (node (lf 110512261177481) (lf 698134917183275016) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 1130537662861443182) (lf 1482805) (lf 1482805)) (lf 12617996332616565440534) (lf 3482023)) (node (node (lf 44531361882121) (lf 1130494775464869902) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056383) (lf 135250937036836) (lf 2056383) (lf 2056383)) (lf 17114587351) (lf 3375437)) (node (node (lf 846763051944411276) (lf 2056240) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276964839556) (lf 1153049061244076102) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15503777959) (lf 3539327))) (node (node (node (lf 2483200005) (lf 7527046286976412385308) (lf 2483200005) (lf 2483200005)) (node (lf 1417387) (lf 140754334187576) (lf 1417387) (lf 1417387)) (lf 12322920488879407054918) (lf 2023669)) (node (node (lf 42333143965709) (lf 891797947497889800) (lf 42333143965709) (lf 42333143965709)) (node (lf 6936804533563976614036) (lf 108860778528776) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1843401) (lf 3391773)) (node (node (lf 14161207443) (lf 1098963530759962638) (lf 14161207443) (lf 14161207443)) (node (lf 499757) (lf 17181376568) (lf 499757) (lf 499757)) (lf 1892581) (lf 3408225)) (node (node (lf 99517413531813) (lf 16509747227) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453641) (lf 16040960235) (lf 7379409277394614468624))) (node (node (node (lf 2617319431) (lf 7527082322370501181480) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 936857584546742342) (lf 130303739076749) (lf 130303739076749)) (lf 123159329734856) (lf 1908921)) (node (node (lf 112711552868493) (lf 698140415009931276) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 90169349013516) (lf 135802102669479) (lf 135802102669479)) (lf 1728667) (lf 3211559)) (node (node (lf 954862087519248530) (lf 1130517865612050452) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575583) (lf 135255500439656) (lf 12953575583) (lf 12953575583)) (lf 7852564517) (lf 3195245)) (node (node (lf 1324114369164148775) (lf 91269867372582) (lf 1324114369164148775) (lf 1324114369164148775)) (lf 128107132035269) (lf 130307430383788) (lf 86871887822876))) (node (node (node (lf 13355901063) (lf 109962706092076) (lf 13355901063) (lf 13355901063)) (node (lf 130854635782286) (lf 1130534362313244752) (lf 130854635782286) (lf 130854635782286)) (lf 64327135158293) (lf 9408965512754617893054)) (node (node (lf 87420906365067) (lf 1044920335097200652) (lf 87420906365067) (lf 87420906365067)) (node (lf 12416639145) (lf 135249460641806) (lf 12416639145) (lf 12416639145)) (lf 14832804045) (lf 3391803)) (node (node (lf 963857191810515078) (lf 882790749182656534) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 828753594659766310) (lf 1613893) (lf 1613893)) (lf 7047274535) (lf 3342711)) (node (node (lf 31339370061863) (lf 1130537658029604902) (lf 31339370061863) (lf 31339370061863)) (lf 59928820162629) (lf 7852679221) (lf 98967589650476)))) (node (node (node (node (lf 1138823) (lf 1671244) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 1130511270958104632) (lf 128105521160359) (lf 128105521160359)) (lf 8707854107422429315212) (lf 16577880279)) (node (node (lf 900812293645844612) (lf 1130485978969063432) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 64324987297813) (lf 1130538762775740532) (lf 64324987297813) (lf 64324987297813)) (lf 16577650887) (lf 3211529)) (node (node (lf 114908697059469) (lf 1130504671069667342) (lf 114908697059469) (lf 114908697059469)) (node (lf 1400987) (lf 114360350015526) (lf 1400987) (lf 1400987)) (lf 193520556818524) (lf 3359055)) (node (node (lf 8117414155484147122316) (lf 16845930564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 5839052807) (lf 1153056758496673872) (lf 5839052807) (lf 5839052807)) (lf 1621353597059760168) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 7822338307344378200092) (lf 10000343173) (lf 10000343173)) (node (lf 1925291) (lf 1130517868833275972) (lf 1925291) (lf 1925291)) (lf 5436448841) (lf 17249001657)) (node (node (lf 81000834017446539126980612) (lf 1044920334828765192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9002857884217955877012) (lf 17180983304) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 12765570287955020955674) (lf 3359007)) (node (node (lf 29139004465157) (lf 16845537300) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953559197) (lf 135253084520516) (lf 12953559197) (lf 12953559197)) (lf 1990887) (lf 3162467)) (node (node (lf 125906229469349) (lf 2097403) (lf 125906229469349) (lf 125906229469349)) (lf 57729259970569) (lf 1941613) (lf 7527028265980833103888))) (node (node (node (lf 4764852231) (lf 7822320299542938452008) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 1130533262130511942) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 123159329702032) (lf 2056427)) (node (node (lf 112711552966797) (lf 747682759690207244) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 135249326424076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510321749) (lf 3326247)) (node (node (lf 1237015) (lf 1130534358286712852) (lf 1237015) (lf 1237015)) (node (lf 17114325175) (lf 135255903092846) (lf 17114325175) (lf 17114325175)) (lf 15638241477) (lf 3162479)) (node (node (lf 12282306727) (lf 882796796832153638) (lf 12282306727) (lf 12282306727)) (lf 128106595131529) (lf 17114718443) (lf 100066027552796))) (node (node (node (lf 9740061023700435124228) (lf 7896026217641687826484) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737416605713) (lf 1130538760359821392) (lf 35737416605713) (lf 35737416605713)) (lf 14832804037) (lf 17248821441)) (node (node (lf 10671497359) (lf 1071941932861472780) (lf 10671497359) (lf 10671497359)) (node (lf 864792845495992488) (lf 114359142055956) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510338135) (lf 3506497)) (node (node (lf 1269787) (lf 936833944711200790) (lf 1269787) (lf 1269787)) (node (lf 11953940565911115726917) (lf 936849882931986480) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 7986798663) (lf 3375485)) (node (node (lf 57728185999399) (lf 101165472088112) (lf 57728185999399) (lf 57728185999399)) (lf 100344827939109294114947140) (lf 16443662517) (lf 117659287601196)))) (node (node (node (node (lf 1089541) (lf 1753174) (lf 1089541) (lf 1089541)) (node (lf 128104447385737) (lf 1130517868027969592) (lf 128104447385737) (lf 128104447385737)) (lf 5436399631) (lf 17114783927)) (node (node (lf 5033271307) (lf 747682759421771784) (lf 5033271307) (lf 5033271307)) (node (lf 99517816152213) (lf 1152998479547695112) (lf 99517816152213) (lf 99517816152213)) (lf 15101255893) (lf 3195149)) (node (node (lf 936828446616682632) (lf 1130512367651176462) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4362575925) (lf 13288128560) (lf 4362575925) (lf 4362575925)) (lf 15101305041) (lf 3539285)) (node (node (lf 999903581552459926) (lf 16846028880) (lf 999903581552459926) (lf 999903581552459926)) (lf 126457260597382) (lf 1621353596925313064) (lf 1179664))) (node (node (node (lf 11074117765) (lf 7527046288075924013086) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1071964473856475204) (lf 26941055082509) (lf 26941055082509)) (lf 5436416017) (lf 2105589)) (node (node (lf 95118293049483) (lf 1130534357481406472) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424767508519) (lf 828737101985349640) (lf 65424767508519) (lf 65424767508519)) (lf 2056413) (lf 3490079)) (node (node (lf 117108525670547) (lf 85222083657748) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592311) (lf 135253218738246) (lf 4362592311) (lf 4362592311)) (lf 7315726437) (lf 3342691)) (node (node (lf 125906229436549) (lf 882795697320525860) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147973) (lf 13429720636300764741676) (lf 7379472327789397770256))) (node (node (node (lf 9597689991) (lf 112161460944936) (lf 9597689991) (lf 9597689991)) (node (lf 16040419495) (lf 1130537660177088582) (lf 16040419495) (lf 16040419495)) (lf 14430150867) (lf 1711431637323710524)) (node (node (lf 7527046286980976582794) (lf 828747552983023628) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737953558581) (lf 140746883989516) (lf 35737953558581) (lf 35737953558581)) (lf 6241820749) (lf 3244337)) (node (node (lf 10256777044238822162438) (lf 140754333892628) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11806208975238779568176) (lf 747687701318516772) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676901) (lf 3195253)) (node (node (lf 15503646887) (lf 936839992360697894) (lf 15503646887) (lf 15503646887)) (lf 15638012041) (lf 7986913395) (lf 1277980))) (node (node (node (lf 9740205152083120300038) (lf 116560312827956) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3691421747) (lf 1130534363923857512) (lf 3691421747) (lf 3691421747)) (lf 134704470204565) (lf 3195139)) (node (node (lf 1187857) (lf 1107970729880502284) (lf 1187857) (lf 1187857)) (node (lf 1564861) (lf 114359276273686) (lf 1564861) (lf 1564861)) (lf 778327) (lf 3195205)) (node (node (lf 221195) (lf 1130534358420930582) (lf 221195) (lf 221195)) (node (lf 117111747322053) (lf 1062963868517138480) (lf 117111747322053) (lf 117111747322053)) (lf 16577798375) (lf 3473789)) (node (node (lf 57727649128485) (lf 108862053597232) (lf 57727649128485) (lf 57727649128485)) (lf 112713566560397) (lf 134705544077493) (lf 1474612)))) (node (node (node (node (lf 4630585349) (lf 86871887822876) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 1071957876786708536) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7449698319) (lf 140204310421687)) (node (node (lf 1155085) (lf 828747552714588168) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 91268592222216) (lf 134702591025317) (lf 134702591025317)) (lf 1761481) (lf 3277077)) (node (node (lf 1543675923) (lf 1130531059349127182) (lf 1543675923) (lf 1543675923)) (node (lf 4094074925) (lf 2097200) (lf 4094074925) (lf 4094074925)) (lf 876647) (lf 3440987)) (node (node (lf 10773348927599370633253) (lf 16846258284) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 44535120453701) (lf 15638241449) (lf 6641530507245635469328))) (node (node (node (lf 13221798021) (lf 7527046293573482151976) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 1107993270875504708) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 53331750363153) (lf 2007225)) (node (node (lf 95117487743109) (lf 698136016963354636) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855638) (lf 1153030365385375752) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 2056415) (lf 3260709)) (node (node (lf 117110136348821) (lf 1130511268542185492) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 134154378182736) (lf 8523341879) (lf 8523341879)) (lf 7852630117) (lf 3260777)) (node (node (lf 1026919682362613892) (lf 1062939682415673380) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 114912455614601) (lf 130307833233580) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 7527082324569524437036) (lf 10134610055) (lf 10134610055)) (node (lf 16040386703) (lf 1044949473161969744) (lf 16040386703) (lf 16040386703)) (lf 14430134419) (lf 141304358953199)) (node (node (lf 2080514063) (lf 891797947766325260) (lf 2080514063) (lf 2080514063)) (node (lf 106115288719541) (lf 9529851918) (lf 106115288719541) (lf 106115288719541)) (lf 6241755165) (lf 3424567)) (node (node (lf 100615985488007) (lf 1130494776001740822) (lf 100615985488007) (lf 100615985488007)) (node (lf 1441187618913452080) (lf 1044925280483147812) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1892455) (lf 3211639)) (node (node (lf 26940786663461) (lf 1130533259983028262) (lf 26940786663461) (lf 26940786663461)) (lf 15772262603) (lf 16577880275) (lf 109962437656616))) (node (node (node (lf 110512261111943) (lf 112163608428616) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308936883) (lf 1130534364192292972) (lf 16308936883) (lf 16308936883)) (lf 65426781003799) (lf 3326211)) (node (node (lf 26939175854089) (lf 1130485979371716622) (lf 26939175854089) (lf 26939175854089)) (node (lf 2056381) (lf 11006246948) (lf 2056381) (lf 2056381)) (lf 778271) (lf 3162439)) (node (node (lf 1269899) (lf 11007123492) (lf 1269899) (lf 1269899)) (node (lf 1026937276964864197) (lf 1153035866164822072) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911047) (lf 3383707)) (node (node (lf 31339370061833) (lf 127553751547952) (lf 31339370061833) (lf 31339370061833)) (lf 121510062301325) (lf 69826975260727) (lf 1490998))))))
set_option maxRecDepth 524288 in
private def p23047 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f9e0338be6993701a45f347698ace326a38fc0f900e51c6625787190ed21c7a665c2c517bd33262b38ca8998f018c1cd4cc58a76330e2b08590998304140394cbf8a7231aa648c585192132f65e78c6a98c31a5463085909977318434a4cb9988601ba350c0510d4132de2bc805d072d32d62ba85a28e8f1db43a34cb38a8a11a42f5469d8ed61a72658c23b0a820fb464f46c58d8a09ca657c02f011d32262a78c888eb71b3c2f586e90eb532b6281851a995708ec1f680ae991311cc64446e58efe1b9417a4ca983d20722653c0cf028932962a5807899470ad46454ca18af20f0c1cb4c3789d20622362cc370d89326e15a81ca992700e464d429b8e06324c304429385360a4c18a4c9f8b4a16da64ec2bd18ee322c642cc850e05326e20183829933169c2e98c978c1a14ca64ac6e90ecd1cc63b687310a49324e39187648cfb19f437d475d8ed61d72628c0470ae315c462840798b4e170203bc077000201e2648c2c703b5323e00f8372991b08c42e04c3f8d4e1ac237bc22f0629182e61f86f68c0f182c2908606991300f46444c8b8ae6072a609c57b182532261e58384988b0ad46228076990f1ce42c84c2186aa142c0cb47438e861b3a370c2b5051a1b846104c858e461b32641c70318ff31fc2c64c81897a101a63fc7230e8131f60348bee98f7176c2ac85328ee31564238877098f30af461047438dd21d0c2c74ad3803a00645694c778ade120c1c84c7598d601243a080750d271c8c3494c7380b2023a168c58300ba0e62167c2cf06020b42638c02d021a3172637c2b703de072c61c859482cb0034004816498db00240b34c218ace01440e546a1823e0ad40e581570d961d443504c0f84320f5c04842b180c60e5a156c2b105f20ab25efc06917bd05b629286050e621db43af416982da00440b44ba78c2e303a368c33909ea30822e3c1210285170e00980b9174d14a62e385290b8508fe26e80a9184e16d411f87770ea61b42635c5650b2531a62ae81c098cf02640684c6586960b22631c12102cd3186374874298bf008c11e81a098bb026406a412782f6049c2664c5b826e316a3c1c34517d10afe15f86df8f061da436f4c5b89d2062a0c6c1790319316604c80d298af05fc0bc80d298ab11642f047578eda1d5a629c09901e908a6114801498a30adc0e54c4f868a0d82626c0550721312e13d831498930bf41878248988f16042994c458396310e378868c988301cc35dc6bb187f1db434747618e7a1b5e3b086d6987b164461dc1c918731bc439c4c378ed61b4a61ac22704c11c563b487148ee30f3401983848bbf14cc32685df09991a0e3b886830e4e143a328c4d30ca11bfe3b586fe960b30d461b8b1103be2c1261bc1f703d62bf261acaff163607945854c33856e2122618c059011530be0ff878a985b14ec1d5837098570a2429e802703451b8616e86c50ed61b82614c1210289036e28583550cc9035e06b800b01b53086610850e984f0c9c2da8654984b0c7426984ef18471444610c35b0cf31ca439586ee832f05ec0cb44898912053634286b2828f051c006814c812700c42ad829f042606fa048c0930012024233bc03d070116ae00386790ced0f8e2d583e2983f192c30686630976178260ec5111837197460cc77d0e49305e1a98666982b154410585a298270b1410781da982314f40d04c0f869e1982606c5610b29302e13d82ca962f04840b546678c96199a57ac105008a2c5c6058af4962f04140248b169817302c0238041020e2fe45874c0b820a041c58c8587008230261dd8396980f00fc00a4c059802164a3a7c76b0e9d19f633e87589807249449184cc98032fec39d4bff8aba00fc1c14bfd8e461bea5fdc76d0d752fe624883bb07292fde1de8bf58af20e5a361c49107760e62340c6810d8502760bf809c97e715fc5f6c58704c51abe5f686ae8d6b172413346878d0e1ad25f8c5a70ba52fbe2c383968d1313943444bed8efe1c925f5c13d026e00525f4c22704cd2f665ec851097cf161c1cd4bd782f22f5a5f2c32f06c9115e22b847897c71be434cc7610d311c3e3bf870e8d3f1d4434f47498ec21d225f0c76d0ded2f7e2c381da97bb00042a085b717b70dc43a487610df11c4635387268d0f1a1c3884bd997361c9a342c6850e312f5e275832f03192f5637d87230d812f4e1968bba8d5713ac35546618c9619825e8c593179f1bdc3b6873a979b05ec0bf80f497972f145e4c5a70b7d2f1e11382628a6314bc29885d2978b149c29485d297870d7c3bc4bc1813e16bc5dd4bbf865a0d82169c2d3061209aa5dec0cb03192eee113824e97731b143b586f497532ea41ac4bb78dda1a9e3b986a6976b069c1988248833303cc0cc4127824e065a5d9c45309112ec606681b304a12ebe13d8bad844e0cc418a4bab82e213840c04ba997361bb25d3c18d03120ccc0a44ba589c2194a5d1c55907092e8635c86f18ed61b12345c68b0de11cbe27e865c8ceb19d43978524973f048400a4b9d82f606625cdc7730ee12e663758b978efe1aba35bc7850e561ada3bec77f0ef90ba61748b9586560d825c9c33104951aae0bc80cf0d130cd40c6435f8d121aaa1aec4f10a21062e0bc818a85e30d7c178835c972305c426a831b030114560b984f506720642289c3df080d12ae28a84ab0a2516b62d6830f0999) (ReplayFast.packedGroup 6 0xd245f24ddd8b6a13740568ddb87e21c243bb8c269bb303bc1334dd7978a32d26eac50501de2e72354c7090d51374e018808e8dd31ba43bc4dd181860632622c03d188906e601d81b89b9f053c2fd82cc9b9b073c1304dcb8aa206ea6e4c4e50319371e03383949b8b152469d4dc38aa2370601881bc9b7f07cc69d4dbd808603fc0374d399a721aec03b4475824200d423a4b9f80be2e7a6ddc10b00ed36e62b981c89b6f34ec0828c409b6b070406781469b6700740828c411af92bd603a8af500ed36c62b38d149b5f01cc349874118d536b628186629b57018c6494da98aa2168a677c46919dd369e00f87509b4b1a4c3a08d409b47159c2c94da18086367e34686f10821367615a81c49b370ec42ca4d678aba359a6ccc4910735365e34980729b2b07d42a3828f00de1aec0d14cd18a9233426c9c5091739364610581be9b1f046c06b4d8d8aba00fc6914d8b80ca0b140ed4d898076156c15281be9b0f10c440d4d8580720e02675c3b519d5360e00f8d8180e61a4c3a08c849aff14f46354d7d8a7a34ea6bdc55d007e0e1a6bcccf500ed35de0398cf58d2633d26bac565075200746b9c53d091935c600f80749adf01a41cd849f072d35b629e8561180a34ea661c53d198535ae630871f8032010c38f4ccb840e332a6b4c491076a1daa6b3c03f070935965e78370891b3184039448b891a122c26641338266068a5f3c49117cd358e1d98cde9ac314ec6ac4d5f8aba0f1466f4d5d8a920dc40d083e5046231726adc54f078e337a23bc03d08ed337e01c8cde9ab30dcc1b884d708a6355e1f884af8e1212ba6aac23704e5354e2a38d3a9aa30a740df4d4d851635326a7c54906e135162bc8d449a9b151c0d1469f84f60b32099c69f0265352e2b681c89a9301cc6a3cc43039135161de82b084870a641214d4380b6023a6a0c3a50b2134fe1f4884c97a32f441b84d3d80ae04340454d3b804608dc0d04d3980520a240d14d378922339269ac27b06960b323b0c2730ec21652699c527072d34c61988bba9a5f15440de4d2d8b0e3362695c6fd0d02068a121c243037134a62b38d169a4f00c41264d25980a3042691c1db037e0b0c0de4d218aba06fa68fc55d03793476615853d18091afe5fd873b0b1d1a7e34f86be9a3700cc1e7808c88eb11d40a44d19866613ac0c54d17805614f42c8873b17c22fec1b881a107ca08c46384d158a7a164a668c02b06e6068c2318cd09873159c61c44118ace07c40e4440b881612d42084d138ae60154688c6f1039132f629d8cbd18dd343e39d8be1086630b267ec53b19f934361f285bc9a1709ec1534d0985063152683c22f0a652f8e2a08095004a08ec0578be306e134161f38c2c9a0714c43104c838a6e320a680c2fb031933fe29b858c99fb1bec637476980a21da267dc73b0b1930e661c8c9c99f32f8439d859499ef0d542858b9c99eb1d042ca4cf3827204a2678c5390b2531be0128c6e99df15141b94ced979e0dba675c473070933a6019854f07052d8e1a8819496bb0cbc0c54b5984fa04a23bfc77f16c62d640f58b5c8b2f130c20445958b2e14742ca4ce78e7216325d1c53904a511de23b8ba299cb01741ca4ce3842215ec2d14cd78a16066a664c3e1013926ee4dc89bb09990b4e1a582d29953152c2d14c3998723212651cc850a7600a439d8be106e5327602685670391321629d859098ff1ce42c74c75990a322a637c3e9185931162aa8382983b02c400a4bbd8a0a2e725adc3e9004a14ec5e88c2c8eff1dfc5af81e716b51dfe0f7820116ad1dce29d8c6a8edb14dc2c7476b8b0e0e623b1c4d50a1d1d4e2b38c6e8ea30ea463a473783da311239ac56719ad1cce29b8c7e8e57159c60e45718ace15c211fc327047d16b632785ac8e53010c6644723808e32a2390c05519391c7602a8ca2830305c40c0419382e6064a379c4eb1779060e0b88182830b05c40c2419182e606420ccc35103311ab637986ac8e171cac39446e98e561c2a33fc6e90cfd1b6e37486da8d2b1ba434a467b8e4619ea381c7230e051a6e391869a8e131d4c38446738ee619ca17ac77305e91b763bf86dc8e371d443b142798eda09e234bc76d0d2d001e3b580068a4b1cdc29247138e6a1492373c7330a4912be39084ae8dbb1c6c25746738e3a12ba22ac71308a90bd637382f484f31b7413c40078ce6001a33dc67b000d19fe33f8006986f05e461b4ce18afe0e4a645c055191531563268c5498bf150c62f4c2b83f630aa5dfc345177d2fe60338bf88d87019c3614c158af63052344c1790d1104a60be81288bc319342f046638c96198a332c64b0cc9061e0bc8186831305e40c4418f82f2063a0cdc17b033506560bd8194974b0ca45d24c1380ca304a06dc64b01b5337e1fe8382999f0c2418182ca84a7159c66781ca849b093417d825299bb161c66dc3c1072d33661dc839699af07ac61e4cd580ba324e2bf839685a30f0424782d0975f155464942c386962eba12bc20d00b6160412b825d0585334e2c085d299a30a1c0a44c9580b6083464846cf8dd21b3a63fc2010b211da60f787688587076c1618314983b07ac2ca41578bae120c15e81568df731fc37d4c178a0e305a370c4f318391a8e0f786e082af055c3048c950d4515c60f78571199f30e42c945c389d6170a666c5d70c121d8c3a8873f0b1d)) (q (ReplayFast.packedGroup 6 0x11922b5c1ff002e36f2232c06d07ca0454225427584ea082c10789b484eb025c2ba810505fa0c3c127817d02fe097c0ed8275180e372c60a82e3073a2434506836787da2f8a13ac647136903d617e830f049e132c25c840d022e2c0c1f587b8812f0bf4187824f0996130418284b90616131c2d682630db2077407a81f5040607fc1b38097138229d413a8a1e86cf0c2c26388cd11ce235c13ac5510af6324423240978972132c70d84c1098e16b4187830504c61b640ee80f503ea080c0ff8275081e099c00b82fd049e04141b38999012e0fb47128d451451025e11d87b9012e191c5064097847605ec41b8179104e05bc2a08cb10e961d3434d8bfd0db6025c1ba436786ce28c42a08cb107da0e8c5ed43678ad608ec2d2857b06ce26d450685510a8232c429987450baa19d21b3c57b0616131c6098c9106ce1544232c533037617821b3c4c10712131c24a89b712b627141f6848310d509d618584c7007e26f413a89b481eb1b640ee830f060a098c25c84c10996131c2d68e1b061632ac07a83671c1e07dc0f988af113e09d62bd854f192214cc31e85e081eb32ac443823b05fa0c3c1278e1b060a099c4d08017099605bc0bc84b902fe05ec20788a30a8232c41f6874b0e9a209c41b869b17fa1b6c1ba80f5012f136c06e80f7015e09d404b8339063613fc0c986b10d4e19cc232818099570bf4187824f1c360c1413384cb097200cc018840f11d62f740888e2510d92f760bf817b061e0c1407a826690c311a414788608db30c3c18282671c360bf4127817f02f61b645ee80171956384444380330062236c47588cd0a8209cc0d08e3397f61b52708c23b04e61b543a38bfb1962317c707ce0f007e00cc44a4e0f914600c44db4cab899612e447788b5047600cc2078a3707da20fc04087b88db30c3c182826304ce386c00b86d911d638cc2a181a10d7a1b5c139830f060a384413346d9861e0c1413182671c360bf412784cb02fa12e40bf817b180e103c36c8bdd81ee03d236cc03b02fe05f4603801717ba32ac7078e35047609cc36c8e378d2601ba162c967141a059616281649c6b236c1d18e389c1f05fc0be8c0700e61a3c3488be10dae09cc11d88db1186150467788f31c1e18ec4734cab91de28dc11d83ed107e082c53a83af0ec12f760bf817d180e000c71a80770d1e1a445f086970dae2f744778cab146d2f76022804917ba09cc11d88db11be15042c383710d8638925eec5a5118e259c11d83ed17b938d6024839d1c7238dc71a8a509c730e7471a88de9c6f08ec13986d50e8e32c45148e358b0e0ac2719c0170996130425c84c711d623340828e3304e61b643498af500de0e740248e349bf313d46fc4e35856226ea719c55f0b0e15ec4dc89bd009214dc1d4848c9c6332ec0394e2f81f609ca70ac3ed107d26fe24782cc91d726fc70a88ea937f08dc11d89be9c5b0c3c18282609c572f3407b8d489c53310c0394e2786720d62712ce2507d60f9c46d4e2591c60fb451648979c4a077c0fa88969c4b26c40f488949c47388c0fb81eb1361388e4de81df13b5147e28f858e9c4304445e64e1f8c6a198a70ecd110d71386e0be817f0029386602485651b01385e0fb8d249c2b08e44664e0f82fa05fc7078203110e384e01880149c1f05fc0be85611c1e0052708c0f71799383e0bf817d180e236c00b8031110e0ebc2c887410d2605fc0bd80771b7a03dc07a88be9b1b161c0348d8c83770a7c0dd4e0b815a060a354c43109a202b40c186a91c152ea62698ba90ca938360ad8161002937d61528df49c1713441f84e09869a14240b181969c0f0d340af81949c0b135405287118e22143a701c43909e2380626a80a50e2214426ffc0df0872064c35784aa9bfb156423b83851bf7032c0c74df9832637de357850e814b0c9405281828817113c205471785f60bdc0e887169beb156c0e04df386a609a630a85070cc50996134830304c9309e2688bd9184d37c60e782ce9bdf135c6ab4ded839e333c1314deb8a0619a46f4c3530cc9062606281888eeb117c09447158e2a1dd2656c3410a021972416c12b105919b63368cac8d6b037435a436385d60d8a6f3c6170cc537960628bd69bc7137461343f187b60fc238ac71508d537860ea8c648e2719ec3894ddf8676196a6eec3230bd2194a6edc5550709375634780708dbf1b7c32d4879866a21e2681c45b025121ee0f18b688e2f03b413046ad8d5a1c5a43cc4e51ba121de0d382a8905b178c155482980c200521b2c3490cd60d923bbc57d1a051c361a182e506c11c261a182e506c51c1e1a88dd48caf160c1c941858cde0614257c32d07dd0616337818488cf04fc0c54185830a0cac1f74445868a099a0c2c443030a203a1afc32f0cde0fba18fc6030cb506161ed835f0fe210b426e85b5064e0c7c43d84fd088a20a40b880ad07e21c1c38687090dba1ab43bb81850cae119c2518876888b1fc42da84dd07b612ba18fc3db088a10b4416831f10e7128c409482d8b6a1374257c42d09ca0cbc0c6809f1bb50fbe1a2836486bf377c1a485030cda198c3f88443088a10b430a84a3101e0f6c1af8ddd10610d7e1ed84d7063e21cc414887906d205c42da84f708a612bc1f7431f89ae0c7c2da85e90cae1ddc3bc870906be0fbc6f083691059378618f84d7015a04c40c24ddf8cda) (q (ReplayFast.packedGroup 6 0x238c34d8b02916b059c1ce89850006271445a83af0752254446688db11be00742aa83fb188a0dfc0dd88c308e22f8c45f88f3008636524a8c95117db080c26584c10972131c4dd8a510a7a35f42b086be916b27144c28887116a22542b0853d03ee1afc6be49c582ce0e74187817d060a05fc60389c511460e844538a898376099a4e2c17f02fa301c1ce83af075228a44a8cbf703770c3c1828bed0561059e4c2817d02fe224410181bb180e254400c8105138a059c544804900e61a4c3a08bee99573314646c42512212fbe4d08cc51319059e4e28167061e0c141dd8bed072d2f7602180450d8623f2544c01902fe05f4603820314a228a466287410d262bd24e2c16703762714448898512a2000c0bf817d180e287c29d85a7020a00642ab820301ea32ac2b389d304be245438f868f0d222f8436b837104e60f946464a1f81ea28a24e2c891130a06ec4a881050032080c0248d7692a3261400189511b9525be2aa89c48377059c4c288910406162c00181bb0032041450f896f077621445f7821e943f15940248d6b00e61a4c3a08591190a14d429c89b713860f141fd847106fd06ee4c28203119a14f400e81bb1aea254607b8bcd17c506ee4c2820301ea23bc5ee856101ee164465d8e0e82cf26144488203000636bc0b38d831b96233429e801d1c1e1a4c3a085910abe158c50f895082cf26144488a890376132c25c817f02fa2a2460384090006155c44889851b5e080c0b385a70b8208c470a86910dae09cc4c24167930a22446d78167151326144488daf1c2225fa4b7c2030996130425c84c7137636cc6b68047008618f45284967945235ac4db41bb803236bc101858b02fa05fc6038967145228b420a8417146e244412f81ba92cf00644b38e19148d259e00c8c6f0dfa1a5457a40a18142001a0b3ce11040605f40bf8c0712de28dc60680190e761d045f0869300de059c4b3496f8032080c544873b0e822f843498c6f00de059c4b74a89998a32142af8563143e2a224b3c17d02fe256c4b78c0718de259a70ac0190e3e01cc023804502ce257412f88fc9c23080c34dc2370d35383e03980451c1d372e1018d8302fa05fc2ab8c07002a236c00b803b1186372c0378e0f82ce231a6e5c68f0d262f843a08cef198a321447988ef0ac6159c2d388f7119e176c6234d8382fa05fc46f8d750aca01246038d8311b536be085810511c535d646688df1ad701246ba4cab803232143a0869318bf01cc024899097ef0c3c182826697c703fc08288be94b7015439a4a1f891e0e6a4f2c1f71af927161fd807892a3080c47b89c51b6635b40238043151227a412f8928921b24342c0857d13d12436544858513c123ae0248390915f05f40bc803b0289225e2d38c4690db07944d9486b8aaa20da0b3c17d02f612440b348698a7614f44f9803f1365218e2b1859290c306cc124485f8aaa0f1441bc3fb0705209e3068e1f0bc11ee64fb841513f51d1632389ee8007000c4c246d982120fa43dc400380062672037c04500dd025e04a80fb015d000e17e830f049e386c04b800311221d14019898d0972132c019840f04761b623a6c991074226623a5c0810f7204244ca4745802e221c0198031005e236c47588cd0e8a239c31d88c3119a236c17e84b90616131c47982af08f221823a2c54103ee30443608bfb17fa1cec68288e307a6324c46f86d5874231aa1f5c39d0b2903d62bf8c088007232c04b8e1b002e0bf4187824f020a000c07a83eb00921b5436d891d04be276c0f48573039238ac36383a317f628c462f803f13791b6e024853704060ea46d746d58092041400b86d50db628c401f89bd03ea317c71b86c08db704141d183668dab14dc10183a90aca35aa1f5c01707d6041411d8a4b04061b6c36a82728db714dc265817d098212e4263817f17c22fec62f89bb180e28a41f683af06e10fae11d84cb097215fc1cb839d0766103c1f586db04be1b640ddca31139e080c0dd46db8476244436cc3ed10d90fae08283671462080c67a871e81eb000c082823b1c3603d41f58e2514be00fc1018b030d3735f431ac6bd0bab1b5c13940f5899612e42068105047601b417e830f049e03d20ddc0470ace38aa08ec39d076236ac52540f5823a1ee2001c105012e386c00b80f50a8607d469d86c10d2618d42ea81f50a8634ec36086930d7a1a64082823b002e1a6c1ce806f0006010c05783eb03751a6e0fa85431a761b0434986bd0d32041411d8db70e3e000c05783eb1c4a246452383b71b5518d607a8e1b17ee18d231ec91504be274a31ac1f50a8634ec3608693020a005c2d685d5809201ba2d6c64114b506ee48c8dab148d03d611d8e1b05fa0c3c127817d02fe03d40dd85ad180e00ec0d682150c7612e4265840f02f2131c23c85d510be209c43485e9026225422eac3ed141a28ec49e828d10c516b6036856b8c8e086a232c37104eb182c03941bb81ea08ec03682fd061e093c0dd8897108506ee11d8e1b05fa0c3c12784cb02fa12e4263817f180e00ec2a88dcb081e09d423281bb08f2210c0f489cf126627941f6846910d1119611d89cb141a07a470a427584760bf418582d503fe0aac41f863507da290a07ac23b05fa0c3c127827503fe210c04b820b04be09d4082823b00da386c00b890301ea02542b5868f0d2e02bc1f689b7078e) (ReplayFast.packedGroup 6 0x1b143a2889b112a1b140f9889e8e8b1d144d9864711691d160fc81f50e8919f633e8cb2942b1b1444849898aae091c0de474b8db21d2c2128a648d8b28540ee86c50af60f5c65446c593021b144c481e7130928563628989133208044c249cb8802315a4a2cbcd021a000a477c003005a386a362c6c510db002401680028d8b1b1470d805b0c8e388c4ff886d138d1b160ee8557037a091c001805b0c8e1b12099c547051e04ca432c647055507160f482b51b7a310c0e2484180720ff462b483f822600b4046483d82fa05fc0348014906f15240158c410341209610280769043078c03941518d3a1bc40e280e502a2001a3dbc501032504761d3811c8f6b14dc0f885908f5f25446c08a2c8f53138419486548f472e641ac474d93fe0ea44fb474b8832105c52846d98996130425c84c71232300c20a89148d8b26144cc81eb13010e5e1cb89c70406276a1cbc1e903e227fa144ccbb0e6508460ff89ca82cf1b146a540838006261446580fb020a240402b88908007020c0b383d3000502162dc85328007059c0be817f1c26000c0b38083029626344c281670106000c0a5808503ba084446583e5004a25fc11b8dc50d7a1a6404b828886d300ac2a487b71b890a2671089008423000c0b38e1b0106052c0428081089506ee4e084251205052e2aa8033079220da042c28905fa0c3c0b38211006209240a58085010626141b488cb131a08dc4f286bd0dae0f4c41e874d192606ec717890086d300c44bf428982ce0844018814b130a07dc4bf42118106059c1e9808e82972664042c08302ce000c18782fd0a960f542d1852d1c3600c412485be8107059c00184cb097235d42048083010a08440a58a5e8423059c0be817f1c26021447189850f5e020c108825f123203ec0b38d75145a000c2d384cb0972102418782fd02f2131c1248c45160607dc70d883f005e1ea441e83690b8221042a984788423059c3d78d75010a238c26584b908122614187817d05fa05fc10682090492311400a8b03142a0bf40bc830b005e02044a282a70e960a2441280a70f69021626584b902ce1ebc6ba8409130a0c3c0be82fd02f205fc4658109072e08441048249002a020404287a30db20eac5f7878c8db328c44de82370db11ede5ea8370872f26141cb8003099612e40b38d750812020c0a588cb02120c3c0be82fd02fe005401882490f6e208463786fd0d0227944bf4821806205e45f78ad30f5220f23dbc3ab17de2b4c42143978006132c25c81671aea1024041814b130a232c187817d05fa05fc51883e9002a00c412489bd046e1faa0a5c5a70a9616f2041c1670f5e35d44c2817d02f21edc04181dd041a08244108397119a239c47788db11ae00ac29e83ab198a1cec5f08bfb06e6068c6158463050e230c017814a872f26140b387af1aea1edc04181dd041220841cb886519721f02432c4cb130a059c3d784b91aea10243db808305fa0c3c104824903ba20841cb88651c350e5e0be817f0b0e005404283969043238c5168a6514be2c0c6e285610a761afa041c99502ce05f40bf8e13130a059c3d787b719ba132c25c8d7508120c3c17e82491c36005c0178be30b0e20840848a430db2020c1cb4a43946226dc5698a431c662792410c8e711b60eac4104be3899612e4204886495a728c40fb89b690cb2f8c56983e90db2020c432839f0756292a569cad31451337669f8cdd188934fe0188e1a99bb34fc66e87c0904305e446688e711de230c2a481f70ac2328c662873b17f60f040d18131104134fe1c48be3197308dc20a89c0988b238c11b8b0297df311446d47b782ce0f5c3d7857b02ce084465480028f5f22ac71687b702ce1ebc4c883b91b551ebe4c28167132a2fbc17e830f0492355426584b90812232c4c6899907561eba3e0c4cb098212e426388df046e26ea3dbc2fd061e2fbc124899502ce261400184cb097232e44558d551aea10243d783a5073e28c23d7ce23021205e470d87a90f46020469f898c8f471f043d180ad0f6d1ea604280830f3a1ebc05687a89aeb05f40bf80330029355600182fd061e2fbc1248bc899730e2446788cd1972239c5e48be29973077c61dc57300aa0e9461d8db0988b08dc4db4bf7882e24425f7c17f02fa384c0b34be397c6237a5e4c54b17912f8e20a88ee95a7105451b489f8c8e227a542c0731886352a521cd55136d26b60238cb91a95059e0b389ad1331050e0be817900760a740a14a1983fe2862482c9e113a610944824a0d8032007c46d49ad8c8226b24e2ca55150a109449349b5916a235c5088a0d136a01242a48db6916b07d40ff89b491570c3c1828262914f0b8c15548a3803a00644664887807637d231ac5750ba516b631a83a30b5a292a31aca310c82290a0b3c003061e05f417e817f02ce18d4443888b180e09244b7488b873a324c44583af0752287a445c8a70742228a443c0030c6a169c0b3839d130a0c3c0be82fd02fe25442aa8c07049222d44438895115608dc01181f71afa0e9435e88a70d3236ac445809707ca171245ac17f02fa059c4a88c070c6a0e744c2820307620ea44718ad31606291c6be8dab0d8224643498dbc8c6b059c0be817f116a18d4603895192a20ebc1d88a2c92a322ac1d588a28c6b22d40b3898512a2221c44a88ab046e07dc6be81090c69254610183b11b5e)))) (q (q (ReplayFast.packedGroup 6 0x1d0434e8390872f01c44ce817902fe27dc0248397014201cc347869317c22fec3a086810d2203644348c6a8d230f94200840313f630b44f9468180e226741188247182226ca050c17902fe02821cbc049133a05e40bf80f7072e005c00f80d3080627ca1cbc0f700e226740bc817f072e034c4e580d107ca100c4fd8231048e27cc61689b30dfa16ae3408c10872f03dc2b2809f00e205bc0bc8039006e21a44f989b3072e035c1188c110d721b0437f8bfd07220dc41ed84f7086635821cbc03913e61594038899d080227ec6878c8480d7001c4ce806b01ee0e5c4fb8a0500921a4400b85aa8d2328144e587b88b57159404f8071133a05bc0bc8039006e27cc4d9841513f6100406b823118221ae436086ff17fa16aa1cbc0f7133a132c26084b9098e03fc08583970d22300c53289cb00122f32348c56500e226740bc86910b5a315c06b8017007200dc11889b70a7a3492348c5650092027c038816f003e331439d873917c21bfc2d5c3910842106c6b0439780e226740bc8a51148e10044e5884101ae005c01b8a29046226e46628c01182101ae0038071115616ac1cb8a510ac201ac66280778e821a4c03b406b80e226740be817f145200e400a806b008235ca1cbc09f00e226740b7817902fe01242b280730d1e1a343498be117f61bfc3a083910d221b6434e8a37072e100c608823101b11a7627b85650a76350434e83708db313dc2b2809f00e205bc01c8037146e270429d8d4f1a821a761ed8d588d2301c44ce8425082a33146b58691007200dc4b346918b5a05e40bf814301a603640878629848e2c0a2d6c401080628b22d5c99d02fa05fc00b801f003a0e5c03584251052050a035c4cb02f2130425c84c702fe26ec0358a28872f05e40bf8a3700d627020a1c17902fe244403589028143005c050411d821e2f32050c01f003a27cc4d9806b8806091c06c400780e226740018083001201043a2800700c2028408e806b119e274c4f08019082a01cc4eb86930e82217c362406b80e2000c0038061014226743a2811d0286017c02080830ace0e5c00c88d311be231c0358a5b0e6e14e446b862911e50e5e0018041010601c421141438006010404188e713b629d400c8a84823b000c004874d023a24dc525411d87520e5a050c745000600244ce80a1023a1d3445a839714950476003800300c21d14020808300e204740a188df13a60064211cd9f00e5050e0388083000601043a2800700c2028408e8009119601c400c80730d1a1a4c37887410aca1044038899d10be32144e7411d8286292a050c0070e8a01c408e800300be018402080ed0142292c4e98423082102860018041010602840a1c8e713b600642b98d488143000c020808300da05e42118411138e233c4ae8db3003226c43d887a500e60884346869102861b5c4998273023e0282211c0030082020c366869300e60064465411d823a297c1d48a4680d7239c46388cf11ee0ea439040078e8a001c0358a4b122a27dc03888df133a0e5c38f868d0de232744e986910dae155c00180090106108a20ec1d10f590e5e1d88a47073a0ebc1088a2880d72674003874500060104004808300e201ac1d48e2d072e0064039868d0d221a4c37f86d70e8216ac20e86d91246217c655441d8082019447e8c77125215944ce855700e217242d3841d188e16b46a045ab800601944ce85570012020c0388417084a10744b0842383a206f41188272883b01044ce855718ee107421181c3121a01c44ce8a2d14ca29b42d38c7b197e29a2211c1c3121a00244ce885f146e28fc2d385d30c1a311a20ec0710ee50e5e2b283a900e226740b788bf072e1a3c3468be10dfe0e4420e8423082e238c42f8a0d1ac2236a072c53b06e101ae00180410012020c038899d13fe239c00c893700e61a34378806b12e201944ed85730e4501ae48e88e70006020c003874500da053c035899d001224dc2128a750082155c072823103a206f2072c99d0b4e025400c8071113601ca003c745000601040418071133a0c3c182817b1892228c3a680730d1e1a345fd86ff0f82098403281d1000e27fc4de88e7123a25c46db8237012a16ac28e883502a60e42003c0830006010403888a300e61a3434e86ff0aca0e444938903119a256c04a80e502a6001a493c08300e235aa3e0ca4b13ee1f0460889b88e9b312400180090e9a249c1d48937916a0e9c52f49279496237c1d883af148e28a44b78bec916b0ea41d1885f146122be1d9886a913f27fc1d789f28e8b0c140018063061e01a413046c593b6278466289ce8bb70ecc10845ad8a72176c49343978e3e232a108c3fb17fd01c64ce81dd042228541cb8745112a000c03481dd042228543a28557112a000c00481bd04621b140df829d072e0184020808300e2080c4a488e7123a006c04a8a4b0aae109420b8a7514be169c2de83e507f602bc2d686971ba901c61088a15072e07743a28895000601842ab8009037a08c436281bf053a0104041874d13ee242449b88d3012a109400d8a0500e2169c44dc68f0d2e343405747458e8a27fc0fe89b28e8b080c0fa89bc8d8b1b14102820313dd1b1650c89fe84231d1436288910af6191c44d8211138d226e0f481ed13dd1d163a281dd112a000c004854b037e191c17e830b0c760aac65484a5115d225601b89888e8b) (q (ReplayFast.packedGroup 6 0x366677828f1a55028608989ca8107001c4484071805615240d04007933a02840388007010615ec1ce854b0b46074470d4083933a001c0b288aa80e3020c03889908107028470d80a1061e0c1441e869080e3001c03880190036020c5068c891185020e4ce800700e2007400f8083136e0f2c5d74083933a0284038801f02f205fc12385ab01b101c602480a1000e01c44ce817902fe020c0b7820f023a10044e5810f01b203dc1188247037620dc0a1420f82de0e2405088ab0e9605f40bf882882df020c4c2899d000e152c03885a70b7a16fc2008231048e05bc4ce840308020124038820f04be0b1441b8bf714590b160858422841f2674201840107ca0124038820f0216275c2d68db91772353a107c04900e620dc34689cf0de236e20b7c0491606042c039868d0de2105c481825f1b7226c2041c003133a001c050816f041e017c030854b0aea169c299804900e2020c039868d0dfe1bc42e98db912ba31dc30689e8841f0c3c18282610a9615d42d385330616131c10785e10bde364462485be841f152c2ba8c9882df05bc003820f0996130425c84c7058a300c20b83d114c90b1620a842507a22462107c00300c222aa0b7c04900e2020c039868d0de2000c003806d133a0594107816f0106000c08b841d072d083e4ce800702ca0124038808300e61a3437889850142152c08e82c5072e15ec0248073182a06ec3478bfb0712168c10789b51a9a18ec4e24397871236e448242c58092020c039868d0de2000c0b7c0611342352c4c041658a96169c2ba85330ba61304182830b098e209a08ec3c710d502861878305014204741334143991a28da08ec00900062f3405f80c10a522672050c0070012000c4ce854b0b4e16f406685be80ef1e3c098878880d70ef42b58ca8800f01b44ce830f060a001c035839d175e227c4cc83a907620ebc4a885ad145201dc004888b151101de038899d02f205fc41e80d9139e08c41238567136e1c8c00e8ba1182101ae4cc800700da26740bc817f00d6028403b8017003e007400d883d0b5a059406c86810c5101de050806b000e01dc31e8143023a18f41c4883d0072287c5164143800e01ac05080770c7a01c40a1883d007200d401b89f302de03dc07f8bcd1221050e003806b014201dc31e8071133a05f40bf8143180e1a0458189fb13ae14f41624143939e050c02389f3122203fc1cb80728d0315546b1463d933a16b40388009008201a40318c570d0203dc4578073139e3684488407780d60c3c18280770c7a1a4603182608d0327ec34089d68c7b01dc0508007023b04744eb80470c7904761878305023a098231ec5670c791a0648c80ff1c521ca231ec071061e0c1471582608b8303fc03943978d1a1a4c378874108221b12162c0470e69050e03680dd179a050c07b810f0ac2275c02387ae80ef0284035800700ee26142e080f70b0e01a403880ff072e1d043498075179a0b122e0c06904be03d44fd842381fe246203bc07100d620f4003803700ee01a4050806d133a05e4211868f17c22fec34e85c104be03d45818c110462363a2e0c069061e0c1413380dd072d108e03b858700d201cc02182c504be0e5e6628142858b010c5ee89188287132c26084b9098e300c08e8a648143001c03880a10012050c6bc416f82f626dc49e853d146e15842c8873b0e822fec3498c2b00de0b120a1c17b01ee042c0808c5312110286050806b000e01c44ce817d02fe20f40b783e5080617041cb842300e61a3c3468be10de21a4461689cf0e5200540318142884705f40bf804100290e5e00380a102de1704035883d00e2108c1cb45c1933a05e40bf80f7021603443408bd50d21108e4ce840307ca01c4347869317c21d046168db1139d05be035883d0142001c038817902fe036462b823101ee05bc60886c10d260e5e0398047130105be62b80f7133a05fc0bc80d9048e20f403889b1008e108a050c06b000e01b4038899d02f205fc00b801f003a006c050883d0216059420180d904621d820b2c9b7127a155c44a824703820a74110406b800e2674035839702ca005c00f801d003605bc2d5c403131905be0bc817f01b2091c4db89310aaa11cc1c3416580e226740bc817f02ca17040b780f701a6272c068869d0462091c37e85ab160505be2e0816500e2267431e804900e61a3c5f0816f0d3b0f9407285ac82df01c402480730d1e2fec5f0899d013e05e40bf80d90462091c608816f1606217c4db463d80e226740bc817f148e10044e5810f01b224541188247008626e403986bb182117060b28071021617043478c5e8b83042c04f8071133a132c0bc84c10972131c0bf8be117f617044c68c2d07ca03641188247182205bc4dd45c1821601c44ce84cb02f2130425c84c702fe1554201838701b211c41188247182226ec4e180490aca14e46d2807282cb26742d38071007200dc31e816507ca17045f080e5145216b44db810b1ad518f601b8071046217045fd8c1112fd17062e0868f00e917060248047008618f20b2c037006a00e404f807102f205ec06b80f70b821a3c0398049008e011451489411372274c4b5853b1a72059450845c180e226745fd869d127a26dc29e81a30b820a3c2a98a3a8d3b2f84038853b02de25044dc8d3919de284431f8a5482df01c40b780490aca01cc34686930dfe) (ReplayFast.packedGroup 6 0xcf44614b95883a2f0432a4b69807e34825afc00d002202225adc037006a0a9a5abc1011541233e2e788ce964730a45344afd855600ec1544af5805e086a569c00f001203522d5c33f0b561a92280c5010682064255ac3410b551ede1a087b693ef0d444fb4ab389ce103c261847895630d445ca49f793ee03cc54ec05903292a261958c4e950b12ec0cd4a75845a02e46644a6d8b92037413245bf82be37822a9c5530b7d06de0db82ac8f0f1e1c32e4a69854e28c40de4a658aae16fa52fc27b0be617bc0eb46f78c9e1bda52ac77d14aa17246564a55867a05cc5cb877d0f6e0aec06e86e5044a099a528c15f02b20052525c1db148f01941304a43867a237a15dc33f0a0218f415d819091e719344794a3f806a00dc15641db84ce09842c081da9477238c045494989d60ccc4a4490386320d6a005c8c7066605e427586f30016240c45749b5869a26d24bfc50106822e5c3be897e946f0d3c6f34a31854e156c1554a2d81ae2b32514c0570111289e2738406943f14240b1819a943307ec5b449cb93962a8c58681f11645276e2ba89da942b2edc1ac49c388a22d0a244c45309f6122243dc9c316be21ec55c49c3938607c40fe8b5694231d2439e49c39562079455a4927866206cc4e143c786520f1a22ec45d0c1e17bc49348db8ba6193c46d4a0d958607dc55948db8b4e236a502c2eb177d1ade1a086b693ff09ec16448e380b2238a4fdc19700be2e724fbc08913de00bc0c349f38976065a4f7c02d011127a64f088a1040222c24f0c89d13e2081450049db8aee199a4ebc02d011504fe274813e93a7289c53e82051179260627d8341063e05544c049cf939e07e40f68afc939f2a7c0f08a9c9397272c0f781ed1555272e5888205153d0a5e14b8314938f09ec30b82ca938b01640b549c3805a092235bc22704c22f1c06e85c90d6e1eda4e0c26704c2160402d81da937b00bc15646b78d6e32b24ddc617098126e61a88bac936f0324124472f8b921cba4dac61d02c60b32300c5ff0c0219d467349ad84f6259c161864d135926ce13e8121054d26c618e8652935b09ec161834b0c9e075a4d0c723055926762f981af055926664a083c6932b0d4c2e882630b0b1614469499186360f1a4c6c63716851e1e466878693131bac4c2cb9711bd260635b819092ff18f46e7819092e31bb41ad49618676258235accad0d6a1eda4b7cbc3083925ae2d78d308457193c115831492cf0cc40da85f3055125863b7877b12bb16ac466495b80ae0232484c0cf121125460da85f3055924c6270865482fb05f413e8bac8dd303cc49843f19bc61ba41f84949827637ea4a2c135027600524a0cbb706b524f65cc819287e313742da83f0926f00d4653493386120bec154493181e20052494c197024e05aa493c27f0bc119f633e877292470aa4155803b0379247613f85ef183d246630a8c16922b18b4469491184fa0052486c5f30c912426275818e920b0744079826488cf13ac19984670de6062c0cc800b120704d400a490184c6099c47ec06103b523de0c6818b006a317211fc26f047d23ce13f8314917f22fc15748db8662236a477c039070d239e009816a91c7015c1cb48df81be13fc0c948db8496235e148831491a7142c1aa8666919f1744299469189d21a421f8c0a908660fc2466c68b06b1232e19c8192847f0c746f1823f0ef60bcc345835a918f0ccc23348c382aa13ec0c8413f866204fc067818e8c2306bc11140a589c202920ebc5330c22075c16548bf8612094245ac29704a1186e2f287308c23184430d8532915f0ccc0c548ab834e088a453c2270495228e0fa8db6913f00d46da489b87aa338a448c1e91359071602381c48f6b159c3da488b863a2ea243bc4f11bfd1aa619286a890db07dc6d9486b874a32f2434c5651a81218e1d58b5a8b870eac61c400b8016170a32dc5f50cb516b62ac85ac9083158467f48358a72218a050c547014101be00d806e86cf03ec1b3482d80322bd2414c33110ed209e0fb8d6c8f8307f46b547b9809a072234ec3250d3918f6280863c863f0cfc18f441d86521072129c05d04a51ebe0158d4e8f5b01546dc478f89b237723b9c02919dd1dae19a8dd088cf13a4233474d807a33aa121c03704851d2e0338d688e8b07ac64e473780a631da394c34717791bce0bc86f2833305ec0cc430b8aae0c2a391c03f1a3d1c8610b8dc28e3f0f3c67446d980d21daa362c03f18d11a7626f8e0a8d23062c0c6809917d51a0609e818e8cb709ec09f88a68c7b0d0432d4629865213843538b9b030220b45d244f9839e319218fc4f9063d1736281834f0cc516b61bf84eb1bf916ae2808b970efa064415c865a878f137c1e345a389e6143a2b5c6170599152e2778762891312240c844cb8a1e306432d44c786963732260c50b06aa198a25cc30905f2069c125442384c6099c04c8828883b13840c1441189d606321e3c0a703050ef63098c96872f0d5466b430b806e091c0e043058b4a1732162c0470821094e1df883e841f155c12281bc83772f845fd8cd082df0f3c65b4165805615241b9414380b22c5a06cc57f0ba5028614781a281070ad412940078a9200ac06c40038106000c02e88ee8007001c4488003014226444ca8417128a2402050c30f060a0472001c86d133a0c3c18280a10006047602d805704c1))) (q (ReplayFast.packedGroup 6 0x25b429c828d0bae1d6c64546cb8ed21b2c38d88710906285e52b86a3128521c615b86a110de18242f3895281eb05a410b81c7042608240ee80f510e1262e2ae874c90e3265c4c589ab12b2260c1d585630ed2263c37887710e72269429c858e81eb01741048311060e03d413144938de214ec63f41c18ce219220b4c1c7073a35641048213038e085c0ee839d006205a44388d671862124c23981c090e3263c1d0899282d30e740188307061a34fc1658143186205a40e08871142e0e941d58a2a942f29241d08a2e90e312fc183811117390706690839d00620c4417f830d0aba359c1c1877108c60aac0e080c7049e16bc0a58871074a29bc6888a171a8227644a38a6b056e175c0e5828d0eb521c617f830d05560c1c1658a1313aa29644a18a57056e0a344384d3f8c5a26ba688c5370a72347c535814b15011b4e13986d30dae1bc439e87ad0b1e14e44f34217842e266a0e3c2130412085c0ee8d3f0de2071c50d89dd1a2225cc6a78a4d078234c41cc4d4f838e085c0ee8d3f0de208243d689dc9a2301446ce41c79a7e1bc410981dd1a2235742b38d4f12ca35544bd82b7038d355616887ad12d9353e2b38051039134460ee82090b2a1cec5f08d110abe159c6aa8d209a2334fc6a78d5d03ba34426aec209130535662488dc69aab0c34183820904260b44165864f0c9a34e429989d10ab6279c3b989350922050a6a7c2091a6e264c02a89829a93284c02a89cc9a83276402a8a489a6f0f0469b4d3f842e077439c8595133534e6327864d0aba14ca698c311060e34ae2bf82629a4b1ccc6788a809a4315942b389d4942f28740a58a169a3f14ec29c8a3c974315cc0ef87b9174201c2686c055187933ce11c81a099df1d0c3a2404d809a1cd2046c05b0062082404645178a2e122a36ac53b0da933ae146867c8b2f139c2cb8478987b159c61e4c23867213d46114ce9865a2e52673c0df08723262377c6ef19c71c2c3b145478a0a0d1c0cb41a5804e151c0d2483f87a620fa35dc23903ea1aea02cc059195d33063dc80970d321b22658c01903d23302410c01d1041313602381e900e52f6e2b98c4c961b0fb40128bdb19612a8e5808b0d03c62a8a66ec02b0349335e16c87e28877335c3e1843b0f89335e21f843d10fd19861a98660983738243d049c789aa1e9238ac78f0bd21c5232dc3210301170e34582f088c30b8c4e3430f83d6170a17ec3330cb5028601380a0850b0a142304003861e000c2d782fd049d05460158d5c8097012c0a8415780aa055a157c333128a24441574a15863628525e1c4f31836143a1ccc4910731194e1938652942b28540c14b1988e6289a1c3c559070d2b8e23882aa95732f0c6f1439980ce0e62357c6af0a212a662c38532832713d435286a7172e1c9c0c981030a2123be20188ee917f2ae458c8a9902162b8a1c0c8bf070132ae2798c22995332ac23c49e9808e1d4a43dc87b0532280444e81f113911b8619d86e093c327a44f04b1b947e3162480c30904f62402534c00d04fa04e45344b0b88b632a2550caa1163607c458549e993d207fc1018a1a99a325140c54ccf8636060a56dc239046e2b6a2a6c54d0aa20aa236fc03d05590b0619f86df058120be26a84d1099e20ba45fc03f117d132e27984ca997b0ccc4888945055532e6275840699572ffc15640c181820052654c27d19e531162ab8dc096af1c8c23c4b19957203fc0818aa8958b17dc154411b810e046a549c55506fd23be2aa88ee8c3f0d3c30f8c4481f32b145498acb01f22aa2549c0fd02022a4a56fc05d00620232357c6af03212b165718ac5020e2a6255ccadf16ae2c6246bc4f51bee064214cc29911ad22fe1988039007a22fa55bcca9157207bc55b4ca983e207b45b84827904e2c0a4ffc05f00c227fa653c33302f232764888314882303142084c9989ea0ce464bc5110d5e064a646c099005a035263dc1eb0f5931263d1819291cf003c47346b58efa2e5c113834b0d6930fe5d48c3f118524c619486a717361074498809f189131de3c08cac8d7701d435d81a0936f0b9c0e78ccf098d2676176899c835306a44db4c6f96be2712634c031011131960aa82be92130cd44844bc1865a0d145e0468189d20cd406486809807063c6c482488d0f1a1c6014bcd86962f3227cc28109f1317e18e86548bbf160c2ef44f985ce13e25dbc49f08a10fbe19783ee97572edc5d54c578aae16f2333c6170ccd3156335870887ef139c26683f708f131262d7824c819b03341244bdd972e2f724c4c3411311311614182ca8d6f073c1a586b69857073c1a58bc68f0f0cec3c3446188c2178256bc62d18552a5e54b8abb15ae041c5bc4c2b8c6e178254bca97185531062278b42952f04240858a9695db2bb45bc80ff158130ae56e81051581307e00980d298332e5c3be86b493330c6c4cc4c1797522f0c3c74c07942216da466cbb91199300e1ed8433085130060d480cd04992fde17382ca97df15e42994a1f869a287a5f6c5a104412f8e263830909f12ee61948bb8857f0cfc30182bf063d2f761a088de97ab075413045ed8bda31525e6cb970efa25fc18486b49783089c5ca87810d621ad25dcc6a717362eac1468ba48be317c42f688ce976f0a3c5d24ba98642136c098818097330cdc1ac4b95865213843538b9b17291ad61a086b49187) (q (ReplayFast.packedGroup 6 0x29042b08ccc82ef159c023858f0e721bc40e582b317f205dc4b482bd148114961c4864f0c9a156c31f89eb0a6621c450789d10abe1c6228ec1cd07120e7428e8d1f0c6e291228ec0f516d2359c2fa8a8e842b07340d8839d01ea22c44528b691ace085429c85f5117108560e688a50aba27ac44c84bf096e193c26483130bbe22ec0d888b1073a359c2318d390abe03d45b4828708e222e42eb85eb0eae1cec2c781eb113907360e689eb0c9a193c6988532839b082c1d7839d0ab6155c29d8307061a34cc020806700d201744478899116622e42b380d9116e16940e688bb0c660b240bb41cd8bae0af429286cf0399082e0d8899a838f0c44264830d098a0444089809d002a32bc63981288363154449641778c9a192c0e3416997be26fc36c40f582ee03d41ce8c7d115903d6456870502d2147407a8177041607742c389eb0aae06ac0d882150bf2266c2ca87410d26256415bc045056d17e607b84c9096e17e408280ff0d86101c4728c5d123517e636189fc842b05dc07a82070416077410a8a010dfa27c210ac17713d606c40d580690b0e1c1407a820703ba36642fc86fd12ca011410a8594904b2f3c3b94705931e05a628e816902ee15744f587051491147607a816902ee082c0ee851d0ab627ac52689f90b8b042c6bc451d81ea05dc103820b03ba14742e288ad0b0e27ac69c853517ce29ec2c8873b0e822f843498695141e27d4085882494f7280451989730216007c1f3804508c9299653c8a3314f6252c511c5d719d522b60b489928d2b007c68245c582d205dc2e2855d13d6264a2e2c8ad0a3a03d40bb820703ba17142ab8a1d1406349408586948b8b22b428e80f502d205dc0ee864f13d6295c5158cf1003e218c39d88e117c230b41f285c5149d27ae327864d153122b60b481770416193c3268a4d14e6161c4f5451d81ea05dc103820b0c9e19342af8d390a3a22b44f58a72915b07740bb820b040e03d42af8d390a3a193c3268563115a042c4f389eb8aae14ca4f3c6fd143922b60b4864f09920c4c25f84b713f2282c50185570bbd14760ee851d141e28cc4fa810b0dfb165434ac7410d26209228ec51d003e0f9c1b886fd17c21a5439d85951b76280207ac16902ee082c07a81dd0c9e193445888a90b0e01a469c85330a6a155c2ad81af1172165439d8be11166229426484b7181222b420383e710ea17a41b7416981ea05a4449493f8b621cc2382c177040e0bfc18683c50e09237646e8d668e0b1c146b348dd88e62b8a382c47108e60aac5f7416982d217e60bb820b133505a60bb816903a634e20b4c3a9009205dc10381dd13ce05a44f88a0f144617e40d681a70daa085600f873b0e822f8434980e500e60f9407b810501fe236462e890e82d307740b482148bf3156c32685f908c611d636a82a5979e19ea10ac9e7147a27d41d485650092077410a87050e061a543a08075105a1ccc00d88dd146a24fc152830a842b279c51e855b02ee27d41d48565009207744f5896914ca237410a87410d2601d400d893f054a11d210ac64f0e66085451a4a658752193400c8105105a1b6c3498a350e82303444b8a3893d71cdc3138a4093cf263c0ee83a9009232fc3a08693056d05de0bb8982931718cc4f54935897e157425b864f09920c4c2ef89eb0762042c31f83b51316279c49a883500361d04349806f00e6257c0208a6482ef05dc07a889294cb12441ca49ed87421dca10ac24714c905de10a89ed0de21ce40bb83a9042a07742ca4a098b1e366c547467b8a760ebc647417793da1bc439c86cd0d2608542b3867b03ba18fc0bb858f008e14dc29c8a8f1412295c54083b119620ed45d788f482ef19ec31f89ed0de21ce410a856702ed171612385c482ef347c0bb4bb393fa1d146a58bb297df25ec3624bb394ce29246d5891a92f700fc18882ff12f52a3e29b8539150229ac2ed8a56942f164465d8c4c93db0b1410a497b9abe217c12742158cf608544cd496d846234e42ae8047140215fc53b896d11d2358c530810b02cd25b669c857f14ee08c40238a01020a059a33dc96d0cf6266a4aac55112a925e663a8bda92db15442cd89558c9e1934299492d8c9e19345f7467b81ea162c110417783ba163a0bac17502ee19ea438c64f09920c4c25f84b71482177c515486f8032006c462475b9a261ce238cc74318a11b2e1f68370892727644e889d50bb6277a168c0470ae10366327864b01b1071e2c181c6856f0ebc6b84217808e193c326864b1a7214cc29a8217056e071c041897a856f193432582b6842f19343258217056f071c53d42178c9a192c1d78a41038f123c31041698a76369a0abcbb309ae1c6207ac1dd0412084c0e3821702d203d41ce82d102ae34e46b3877108e60adc50989d5142e25b215bc2d102ae1dc41d28d110afa3484316858f0e721bc415b89cd144235246a542b793da015438e8d4b12ed055e6908157074225a44e88a0f0ed21bc439c86271a3e163a0abcd21092503d60b48217038e0e74109820903ba03d46908157056e124e50989d512da28ac2498768856f0e844c74157897e131424a8d670ee2118c2398157144a27ac4bd89550d462a3a0abc2ff061a0aac690830705920adc4e68965142624ec511811f02ad0ade69082b712be275449a89e70572120c146886e856f0adc3658979125a) (ReplayFast.packedGroup 6 0x29820dcc05900be101c07a81b904eb0f9c42b41b98aca00ec02f8177194611a4535863714e1016602f84070c9e016462b8a6280b3017c20380590bfa17e45394059807601640bb886b0daa20941eb40598c6e18ec53e886b150603d444a88fa8077017c203817701ea00ec365805907d21c1202cc6cb01ea176c01d805f080e05dc38c80f51b1209d41b5846302ee01642c4829d0aae06e45398231140621a439d873d17c21b5c1b7843304e5016607a8d8907ae09d41b58463054a129402c42a5854a22cc23a8a72854b05dc07a889511120a9447443d781ea2a0444a88f486d714ec2a28a7884eb118c07a8d890e560f5c1b58275112a151454043d782ee03d41eb87de84eb05dc07a836b112a22cc5018049003e323c08582748e5705dc07a871987ce1c16252884c854b0a9465f403b80761b2e02f89968ceb009436545fd8c9e315a01dc5db00be101c33a83e707d217f401d45f98aa2193c32685f88dfb105453f45fd81ea1544327864d06d622542fcc41514fe0db62ba853286d7154432785bd11d902c620a88f080770fa41f380f502ee17e401d884f06d60db402c80b111d2222402486d50e82343c6cb40b181ea1bf202cc0f502ee016437e88d911d21c64464403b87ce0fa42fc80f51b1200ec02f838902ee0f642fe80b1185205145af870511b223d447488c90a8a1c660298083082a1bec468825f11e11c1607a8895021a105c49040b187d20f9c07a803b0162022402b86fb0dfb22544cf46fb882e2302058c0f51b1200ec05845fd807603d425b81b9028e05243b58b5e8bf303d46c4805f071205dc2c4829d0aae06e454088ed0bfa0f642fc80c3028d19d602f840701ea1f82058c2ff096e01f465e80b10319176e33a85db0c8a255a33ac05f128e12dc262846308f218ec31f894b1276159433a8863118919d629d817701ea22544a6893907ce33b439945db80be101c4a385db0cea18dc4ab467580be251c1c4817701ea193c32682ff061a254c15585fd037e00c429983d9082a15d44a745db81ea0bfc25b830d098a155c2ad8a31129a254c23c83e710aa17a442342b79166080c50141758b96186c42c4157856611ec0a1405f8e0a0f4c37d85db13c20adc33a853900be055c38286fd07a622f20abc56502ee164c39c86ff0e762f843a0898f00921a4c0ab801f02e91bf638283d3056e19d429c86fb00be05dc316888514821bf445d86d50e761ce43a08be10dfe1a4c0ab47058cea1bec02f817701ea26bc428862d0dfb28941008986856f1bf44d241578aca007c64782b711d60dc422984f707b6055a37ec05f0c4e26aa37dc05f0c6626aa2fec84f0bd221122fcc031053a2d7c0a445718a76175c2c6873b17c219ec1b7893f11650b2e58688e883db0b2c0f68c3287db01542b8430581ea1f8a02fc67500be15bc0bb80f50c9e17f451c853b060a29fc44a85570b7a17e447843058a7615bc0bb80f50c96163439d87390dfe1cdc4bb83ed116e0c1450345fd8ade05dc327864b0ba616042fe87390df6274429d858c8df715bc0bb872b0b1a14ec4fa45fd8bb605dc07a86f10dfe1cdc2fe853b1a3e27444b4863f18f61eb41f68ab68bfb05dc37f87370de215bc2fe8c7b058a227407a83ed12c517f60bb80f513a2257c1f688990092272400f858d0e761d045f08693040601cc428837101ee129c1f2844c87db00c41e98c72860b2f842b7820311d6007c42e83710bfa24fa02fc5db00be149c33a83050ade17ec0bb80f507da347c324858d0e762f842c48a91148a27b44ab4589807635421f6c3890bb6017c2938675060a17ec2e485890ade05dc07a864f1b1218fc52289570a7600a42c6873b0e722f8437f83710e6e0f944be85bd00ca2a0c1f688fb107e274c3a888bc860b192c28c86710c8a0c1233ac5db13350c1617f830706c1017e327864d0a66176c2ad85570a6a15bc0bb82ff096e0c145398a351502163439d873917c21bfc4f68737084a25344ba89210076048402f8015013223b4012837308c60634614430582ee0c1424f8808860b16942ad85350ade17ec2ed8177060a29e42eb8a7d0c8a286c532803b0cea1cc438046758e6e10944b9891f00be04843748c62860b16942b7858d0e721bfc3a786750bae1bec2fe83048df7220447583d3117117e61f280250df60dc22edc3d10aa203d41888307196a3054131452586220bfc29241cd8b3214ca0bbc5db02ee03d45b4839d1ace32242fc4177839a05dc4c988930746263a203c0f5099212dc2048895080d17e617f830d0bea21922edc99b039a176c1d488928bb705dc4c945258226093a10ac415124907360e6830700ae016c1888260839b0e7407a8dd282ef0e740bb821501ea00c402e808e82ef07340d88177146614760d8855d13d6277407a8723140207a44b64177839a0e741d8851d02ee080c0f8852518fa2742292c55d092727ac4e44177871203d432784c9062612fc25b81770e4615745b48d3917fe359c11889eb0bbe0a1c2af857f07ca118c249852514ce2a2c2388a870bae17ac3aa86f118f22fe44bb45259a72157c2c7804717fe0f9407a872304621cec39c87470de2327c1c48bb3097e12dc32784c9062615742ef85db169631e45fc89748927124c4f185a5180e1db20bbc0f5145e149451e817713a22f7c03486d90566324c23d848f1472))))) (q (q (q (ReplayFast.packedGroup 6 0x214202cc03b01ea13242d7842d17fe1c8c25b840d018e05dc02c805f025327e4034c415140d017e08587c280b300ec69c85810aea359c26485af085a2ffc58c81771336260c49789870a6e006c049403b80be00ec2c38d6e807701a402f81b1007601640bb8129146628044ee801f0a820f9c08582b706e104a629b812902d22742094c05900d200ec0bb869517c21cec3da8129040a273467f8563131504a60bb803b00d2016467c869480d3017c0d8803b00b205dc0948a3514e6007c29d806913be280c049c1f10ace042c50b406982521934327805f012629fc2bf85330ab62a0401d8a35003e06c4539805902ee097c0348a031242042c02180730d261d0441a8b4b0c66279a049c129146a017c0d88a730a7605dc07a864b0ac2024c4ef89eb0ab62a040348c8510a2217439d8c9b093205d2049c129146a017c0d88a730a7600ec0bb80470e6a280a034c06900be06c401d8a01140607c42ab849280d3017c0d8803b00b210b420382030bfa29ca01dc05900760c4417f80690aa206c445487210252093c1528a5306d6024a034c03b00d2264a049c419122d01a602c842d080e01a404985fd116504a602c842d080e17f206cc1eb02121d82034c069012700c407a805d0782023a000cd05000230f2034c09300b210b4203817701ea193c32688b1116e229429b857f07ce14cc2ad88b901b233fc39d873917c21d74682836f0002186c291806911321cd444e40698afe2f7c03482b3073611ec24786091175036645885670ac6226445d80691922278442b40938126227402c8093114a0f9c45885610a6e17242d7842d080e05dc07a8311060e0c342628b0d1112215c06c8263006e27840318ccb1922108c31f8129117622e414e85710bd221d206cc5c906220c1c1334093812600c42e480f5060e27ac5e381bc812f21045088c9e812701742938cda80b300ec0bb80f5132e01642d78093012e03645268a33116215044c38253059606e206cc0f50aa206c445483d50e4232d4292808d14a5025e049803b012e293406c864314b9036601d80d90b32255206cc55102ee03d4327864d0a66284c183830d0aee15ec52c81ed13a9025e10580938076024c04b8a2b01b228e204bc093132e025c01d89930372036445b41b9877e33544d140978076025c0dc864514b906e601d8a13040a0c1204bc093132e01640bb80f5012e18fc06c8a87003e14dc32581b913c6159c0f880470f6a1cec39c8be10de20eec31980e50396214c54585b10c0106e65ef82b3058e2a2c2b185d70b1a1ce43ae83bb0c1211ec36c416983e2011c61e40978126265c02c853701b20eec2c5817701ea0c1c1868a21040a025c3618169059225dc4f188490572085a04bc5870b06278c1688a8a811b00c42e480f506220c1c046895b04d5024e4cb805f06220c1c1dd85c918fa098a02fc03b1325016601d817701ea017c5158a4f112a155c47089f9004a071c5268275115200c40df8287012e08045098093053a295c02c8942812f03d444a88e1004a071c526809714a605dc662873b17c206e204bc0f504ea22a46228231112a238401281c7149a14ec4fc81770bfa0f9407286f917c21a6439d8097122e097c4ea81eb1b4509d607a889511c200940e38a4d13f205dc327864b0406041413a8cc514a617f466983e513aa039415bc60b189909d607a889511c205dc3a086931059071e4fc80f5112a23842ab81770c9e19340e388a904ea27542bd853284eb0414327864b03d2011c626868d0de2352c31a8a52838f03d4188830707aa226c65a826280bf05dc07a864f0c9a06c402f8a3314e622542ab88e913d614cc500802513ba157c0f388b1006201741df81c715bd079e0f48105008e351c626405f80be079c4f5855718fa0efc15b41e7930e07ac4c141b981ca0f942fe405f82ee03d41dd885080b314ec3b9867d17c2148467d403b8d96193c32581b90c6a016407a803b07ce0fa402f8a73112a23a202fc1b900b200ec1f480f504ea017c44a86fa80bf06e402c803b07d20db201dc1b900b200ec02f8407071205dc07a847507ae280443f83d900ae31a40868a7d03ce23a223ac05f080e17f40dc838902ee03d418882ff0c960f5c13a809f049e11d40188bc5037911d61ec887e87af193c18883070c96174c2c0826086db00ec13a84170aca05dc07a892107ae242c2c08203040222344878c951b1624ac47f8c830e6d09d601d80f504be0db423a89c9040609d444c4475807603d40f881eb113a09d602b827486db23540f588d083cf105c1b6891f04be27740f3864514350f5e48f890b03d6241a1b6c56519f90dae02b80f504e906e620a805f00b2101c0bb864f0c9a17f453f83e7037229dc2a881cd10fd06e602c841500be101c2fe8a7f07ce0e240bb80f50b1621fc20b83d9124a00c40dc8527037a015c07a831105fe09d412741b98b16017c1c48177080e21fc1ec803b01ea12fc2628a07040207ac51089e31b16325424a89771516120c441405980be28bc02c81b914661544152c64f0c9a0db213ac10d18d106e602f8a2f0076105420b8a391226097c4e881eb13e900ee01d898e80b3105451c403b80be101c0bb80f50c9e193402c81b90aa200ec1f381cd109900ee0dc803b00be03d431d812b096e131423c8a6b08d221620dcc05900be101c07a81b904ea) (q (ReplayFast.packedGroup 6 0x12fe171897e896f0d446ec44a18a1205da0b4c31b02d1124e20a8b4089130d0c244448f81860922244c2df0d3d108e1758a8883c7078c58441e18efe07840f981f703be2daa0f0c42303c2286223ac63b07b111c6341865488d708f411b8b7688d31504586446180760922211cb6703ca2dc2206c68711bd101e0778a1e87d32af41f48abe82ef03bc0bb43e987422b0a192c3250476060a1b0c32f06c10b361a4861705ca0b3417c8c5487af135418d8c228417082c06d4375867a0554244436d81de33da1b5c91501b50da6320863109810c4633c8358861b12c423c406986aa09a202fc06900bd0c1e1ec84a8860b139c23c42ff8076348a168cba90d5a11aa165c0df15c90b1e19582c6831313ac0c442c984f60d3c2b542c784f60b7c15542b784f60b7c1a182c8854b10c4613429f868e0d8a13ac2ed034e0ab20f1caaf03c62c52135c9cf1545094e2da86a8842f1c9c5cd878e842b0d3c230420b8c56234a0f8c3471b2507b61a28c34839b150c67941c7847201c20dfc62301b506e6258818a836313d419e86ae82ef0d445ce417595721a720b4c33b06b1059e4b787a88253130c513410788d20dd207ac5430d7503662d385a904cd02c602d8cae812f0fa41b440918a8219d2046c41715cd01a60fb805f03f62dba02fcb7d03e62dd202cc03f007620f46c6403b81ea00ec5b482ff061a017c02c83c511b9017e02f805980b2265a02fc03b00be193c326855d188e1914546817701ea00ec5b4829f007e217c1e2864517fe0f94034872304622a445418539012d01a601d8d3900be15ec4cd405f80b200ec07a872312f6017c3238a6080bf18cc02c80f500761c8c4bd8a6f16d20a7c53585d713b227f414381770a7207ac6d1873b0e721d5c2f584631ace0ed46898a4880b300ec07a8723007e10b402c83cd17fe023c0488057018e046202cc0590076157407a806900be162404680b10a3a00ec69c855f02ee03d45278a4d128622542bd801b11c227e40f389d48163023407a803b00be2da414f80691a72157c39182310162295c29c810713f2080c2c785d50e7902c601d855d13d6162c046805f01ea2da40dc80b1126a2722058c03b1a7203d45b4808d0aba27ac2c581b9020e12fc25b864f09920c4c2ef805f053e01a402c855f02ee011c0f880730d261d04504408d81ea00ec03480590e4608c42ae8177116622a444a81b113d6222444e88b101b2226202fc069007634e42ae805f038e22a202fc069007634e402f85871325017e083806901ea00ec39182311a72017c28e8a4d13f2284c4ea857503fe011c0b38a5280bf041c0348059007634e42af817701ea162c4f0808d112a017c47089f913aa00640f3405f8b16041c01d8d390abe03d439182310aba05dc32784c9062612fc25b85df0afe017c0ba80b113e2079c4e640b181621d844e440b1808e1d4c50581671515023607a803b0e4608c469c8a4f1406277c2bf804702ce29fa034c08d020e012401d8d3900d2193c326855d188e15ec02c817701ea02c44f08129082a29fc44a88f10b2a006471840b18c9e00ec326855d00d2311c322841515190236327803b0c9a15740df8069807634e404680b1140215d403440b182ee00ec69c808d016201642af80f502d215d42be8a7313ba22540ba81e711d105a60f6803b0aba03d40bb864f0c9a07a420a8a77039a2142058c8b10aea05a2046c08d02d2162c01d805901ea2da40bb8049037233d40838073003202c444a86fc820f016407a810b020e280c44a88d483db10544f1408d8b16016401d8d3901ea2da40bb857d011a01240dc81ed13be272444a810b02ea35da0f6c0f500762da42c581b9009234e42be805903e2261c0bb810b03da31320f8c58b007615740bb80f5003605d444a8b4b129a1d4c2c48a1c83db05dc67a4175807615740bb80f5003221bc2c4805e811b00ec69c857d00b2157c07a8b690e4608c40bb88b3113a226445d889503d6015444487530212228414f86d280b300ec69c855d00b202340e381751151071e188830713d634aa0bac17700b205d404688b10a6e22740e38a5b1131071e02c808d00761574327864d037f311c0b4408d81ea00ec39185af06220bfc127808d06d60f5a046c0f500761c8c2d7831105fe093c046836b037d023607a803b0e4616bc18882ff049e071c0468a52838f03d401d872307722b7c0638bfe811b16bc07a803b0e460c4417f824f007602341dc80f5007e106448b8057021a0222046c0f500761c8c5ff80c7011905d607a803b0e4616bc18882ff049e016469c81b10aea05d41e7871f018e02420dfc417042905d64548169882a22da02fc8e911a223e44f488d880b300ec69c805f0b0201641e580f516d205a40df81b910b610e40df803b1a7203d45b480590796017c2c081b90e4616bc18882ff02ea093a0dfc0f500761c8c2d7831105fe093c69c805f0b0201641e58a0113ba042c0f48174837301b41888313060e2784101887a82d3129c02c405f807601641da83cb0b5e03d4391831105fe093c02f810b02ea080c0b4417581ea00ec39187b1018e35ec42b84a10862216a0b4ca4d0253105453b405f807601641da812880b301b42d7842d007603d45b4855d0e4605dc18884c906260bfc18384b7061a2ffc6b3840d163211c406382ab00b206c44f5805f10f6) (ReplayFast.packedGroup 6 0x2b3a035c04b168e008c5978549003a011c0028b3703be1c64567800f15ce35145a0810b091a119441b8b4f07ca0f9c1188ca51695003e07f800e8097008c0358b2e804700740238005166e077c0118b470a7a159c0258d4b0e8a2d3c5738dab073a0ecc0498b408097007436386f117f6072c4f281cd073a2b3c5d78b4a8047001459b83b70a9e15e402381df00462b9c6a28dab16822d3c0858d4b0d9a1d341cc869315e201bc57c4023800a2cdc1db8579003a0e6457c81c50c8e2c92007c005166e077c2a4800f039a01c45a58231004601ac5a38ca500962d3c5a083ad08d901ae0ef8567075e0862025c06d000a2cdc0ce81c30af201aa011c3e5080211945a0400f808e26a44d586b90d821bc43498d4b039217045a7855f073a0eb45a0809b0726122c28b83ff088d001e01581df1b8a025402586b8800b06740078007073a0014556801d074e0e8c5a08b2f1ab6153c56781050c8e2ab40e1821b196a22445a74005800e003c2b9805503be0014597802b073e2d040118c0f164a07243638bfb1a9a055a002c007073a003c2b981df00661c7c2a7838507ca118c08980f70ee232245a88af1004e028435c86bd0de21a643dc8ae7021a2b3c11b80af000a04ca089c00f0a9e001c1ce8033070a118c0ef8c310ee2322457c8b5115e2009c08f8132800f003c0ce8151155a044c5a083d5000e2cbc0a58d5b1696093411d8866800f003c0a88aad02262d041ea80230712077c00382b482a315cc00e81a1168205440f38ace834315cc02a81df0216351c2d44151803a003c0ef8d5b165e152468986b90dea07340d087af169608c41f28528801f2d1c0a88b470ae6077c1ce83a9074a0e845568b41165e008c00780330116279402b86b915ce1bc43dc400f968e2b3c0a8839d07520e845568b2f004600b41fe808b001e2b4c6c284e9066a11cc0c5421983961bc416241cb8a7a321a0a8c53d03be3432089c1df022630ec5a341218eb621a2089c1df082e2b9c02b8113159e00b4689810d0d721bd40a88b2f079e2ebc68d8b4b0432150c0e68239164a009c0cf8af1051611dc5a8411383be15cc02a8e1d1aa6055a011c57303be044c0888acf15ce08dc01187b919822e8436383e5165e2fec38f8c11168d001e0908af1000e055e31d8b50824315cc02a81210d8e1c040e5815717b50b3e65b8c31056b2cdc6078af90a92077c0e189a7164a0b3c38e82b50d8e25e43dd8be117f611f424081650f5e071c6df84330d591236085846d8b52310c31a43f98ac2042c1d88415091a2cdc0228be715f10fd65a783c107a6124c59b43e395e2048439d409b81360fd41f1438387060e141fc83f308da13323b0c47311dd0036006800902d51d4e0188d4280bf017c581446b88d62b52041c05101051cc61718730848300ec12041278a16049a14fc32b053d1d460bd89b8820f00a4083474f808e32c231ac0470c69004e006801285930b8c16440b1841a02c2147c54919b9069614781a48b9b19a42e64747877e335239ec9fb12511cde0238d9e8e670cd4601408383de020a398c34b14bd0e0654983808e570ccc668430186022402394c2e313591c6601188a2853300ec14c45e18506178238ac3390a4109a61a4866b04d10c46188850e8e0b0d4c18a448f866a123a37ec27718c91bee0288d4b169e31e45a246f989be28521ebc6a70e4e0d7207ec31b067213d41eb835b01fa24f236cc33b1955199628186648bd317a4122469b92621ac211ec2e10d3508ee11d823d158d1b4e26989b08d971edc5368cac848b114c12246bb8d4e2e6c5dc8bab16011abe33480688d5b135c1ed8d56847b08e4564423b847a08ec57f46a98dd233da34fc4350f851a6e0e78c0a8d2b10e43cb468d8a1a361c407429b84ce225c13040d385720a6a007c00f0012034a30ec61d136d06463d181908ce7137c0538a1489b31364339451b8a0a146a343c4d306b91a0e1a880ef0329184e30985d10cc1132e1a884ca8a8f0cbc2728dc90a8e062a2fec4ef0bf919f627787270bf9004e0098011197919e64e2800d1861151e2a3852f0e5119d6279864d899e1a0c3c7456b844e09845dd856b0491136e5cb8514899714145de8b9f032d0b4619d84ca848b136c09882d08483090412283148c6b07a46a54465803e0eb402384648c5708ec057452f813200d45cf42f7973a0bdc0c641d78a5a0b8c13d852f0a4e075a2e6c6170b99170602185c08c17018c1ca46018e8a310c6de45fd899e143a093c64b06aa049a28dc4e30886146a241c4f50d5d01d603a8cbb10690a6e39b8483053517e60878c5c8bd70e9c6dd41f98ace011c0fc801d00ea14f463045df8222256a1b9c05d19b10dc61b88def06e511c626984f308e106ee22984d90e290486090802f0375176e34585d585ae2e622bec03d0af916a602388208b4f042c3e045418a8200ac11c8e168b1b044c4eb458381f615da2bec473029115ee0178c3086bb10e41ae419386720c6c26a81830d4e064c4b8417f8696089c13d82c302fa05fc0018b5b002a27fc5ea42a786120bec153457783ee1a6a060c0b5018115c605e8c1c8ad7155c44b455b801a31b22a8caa10a8a2aac0f48b108a8b080c0f58a9e8a4b0b545e6452384e20bc2290c26f120509e613c86e48a3b14445ee8724899313542d1867902d11316077835117d1))) (q (ReplayFast.packedGroup 6 0x159c088844b07ca1004567802517a100ce0118b4700322cbc29d8120805b2c740118b4700322cbc29d873500a2012a003c007160e00c40118b470ace0064597853b0b221cec39c8be10de202445678b1d0e8a34f4573402780322cbc0118b470ace14ec3ad85908037112c5a04019803600b40138019079a2ab200cc01b003200b66448b46803300cc589803d168200640168b370b4e2c7201ec3c5004d00ce39b8033007a009c1ce801b0aba0a7458e874f159e00fc1bb889e807f006c2398d7a807b2c74013839d164a08142c5806d003600f4567803f162608842b381f90e9e2c1c3498d89008d00fe013839d005a2cdc024886d00330064583403d804e0e7400d803f005a00f201fc58b00da2c94589822103f22c1c6c48b510a72020c0268af90a5e2b9a01ecb37007a2d3c013825f15ce105c1e28b4080332c74101802d166e01242b28027073a006c4d4855d007e2c9401e8b4f00d62b3c00c81050db601cc5a58693112e1d046788b51110e177412e824080d72cdc1018565004e0e7400d83c50ec22d045a582890bd5011e3a08cf116a100fe1038588807b009c1e28492805b0ed4013c01b08ee2d4401680270a7200f423986771ace376c58e83e5160e2d2c11c828b033e1af45fd87490e76147c2db4033800e2c1a016cb250c8a2d52013c01b03ba009c592802d160e07f40f28aad01622c4a016c55d0b11009e0ee820503f607bc5568b070ea62c4a00dc01b1639008663e8b12803700b459b801b004e2c1c01f802115ce008c5a38af1079a1dc45a8804716820e9401940478bbe0444109820918622c9458986a315f100ce0118b47004e2c1c01f801b00422b9c02b83cd00861dc45a88539005a2cdc2b280330b21010e0ee808e8067009c583801b079a00845738057007e1ce4047801b004e2c1c0168b3703ba08246898b12805b006c0138b0700422b9c0118b4715e20dcc2c38b1303d60dcc2c38b130772157c02b803f0c16023c23d849104262be43508b248037009c583802115ce008c5a38af1135226ac556801b005a010c59b8033073a0ec46b38bff168211bc1f9848b0c1500ce5898aad168e00cc5568b13008e2d1c101806a80872ab40168b13008e008c5a3820315e2006c1d4804300d72d040858d768087008c5a38af10036009c583806b16961b6c082804280d700fc42f40338ace011c01f873503ce14dc5678b4b0806091c2fc402d80462d1c578801b004e2c1c0198b4b005a2cdc36d810b020a2d04021cd5f159d00b60118b4700de2d3c2b08033169614dc101802115ce161c021806b0b222d043a08693005901be010825f15cd01ae1d982b08067008c5a38203004e2c1c01986930e8201ac6cd8b4080d70fac108403380462d1c0138b07007e025c016c203076236ea013c02115ce008c5a38af1004e001429e81f7162600b4556806f16961554019873b17f627946088acf046200e420185f900f22d041fc8b4e80672ab45a381f700d600cc59b406b800a2c4c5a381f700d501be556800516262d1c0fb8027039a2fec39d8033166e01ae2c380431a2a158402cc25f169d010e1ce82b080670ea46bf402d800a2c4c5a381f7005a2fec39d803300d62cda019c0611a5900b60fb89e51822073456782311696100c63840218066008455683b9079200b2010c033073a00845838023168e07dc5788027008603fc2e0886d00b21a3c3498acf16962fec3a0855508063044118807919862d3a035c53d0aca163a02cc023168e008458381f715e2009c0e686c10d260014589806f0f822be43a58b36806700845838023168e2bc401380051626160c567803318fa2cda019c56503ee14f45d78b4b0d7e0732010c0dd15e2157402c802100362b3c556803301362cdc20b8b410792337a019c55d007e26a401940598aba00fc4d4806b155a0254019c20900b6016401982fe812b01ac556855d01ba008c5a38b130e8a1b1c34b809b166e105c5a083c902962ffc66f8b4b07ca2b3c07d80950c55026e1b9857f04c901ae011806b168d00ce59b8581006501ae101806b073a026c59b83b30b8a2d0204dc0ff007e1b6c20b8b4b012f217c5a0406b8406180458980ff17fe31f459b86db082e2d2c1fd8b40806710945a7402d966e105c5a040238c822d52007c49115f1001e58e8005800a2cdc0038aad001e2cbc0b78b4700462b9c01680f7021a15dc567402d801e2cbc0038aad000a2cdc01983b900ba022a011c007155a001459b800f165e05bc5a3802316820ee40ef87450b06040c3648acf0dae2ebc13982391695008e0038aad000a2cdc0078b2f02de2d1c2b3853d03be008c6778ae68047001c5568005166e003c597803307720174088808a801f001c556800f15ce00b45a08111004500b60078ae7000e2ab40028b3703be00b45a78dab073a0f0c04b8b471a522b3a016c00f15ce001c5568005166e077c2b6806b012e2b3c016810d1a2e2d1c1e182ce80d7001459b8007155a01741ce83ab17ea2d1a011c00f15ce00ac0038aad000a2cdc0ef8d450e8e2d1c0118c110d721bc437d804b9a6e2be2011c231047208dc5a58acf08023232007c007155a001459b805d001e2d041878ca1168d003e0038aad01ba001459b81c30e8e0992003c005166e00740118b2f00962d1c2bc806b075a2d043618d4515f22b9c00780ff000e) (q (ReplayFast.packedGroup 6 0xcd40d441fb862e17520c5c3350966117c021818b0192052204dc4f5013614420fccbb71685006e355850d089a006a0f8c31d0db107be2848351173a065c0ad86e883d715d413241e787420fb20f2c1d505a5077e09a8260839b135467341cb877a19820e4c60d119d071e39683170bb5071618e8bb91c4d006e338801a83070c840c141b98a0637a42e480df09fe10320d1c339063a26241ad41a19802001a0cfc1a7172501e62728078833b16dc3a486e683271c9c3968bb90b8505be0be82c302d505963228bbe82af19141b040b997ae1bcc62d80b914a2025a084c4d30a3903f60c980fd01f6042464c4151865e0d920a6c66b095d052e5ca8726823f0d24335836281330b7c08f404b977609242b58283048100d62728dc9031600d41a6804b01322ef20a2c66f095d04d6092806502d504ce1a08173172e1df415d86e4823f0cac13d8629023d048e27086a50ede0c943d4412189be0d0437c85ab199d047e35887810c7a14042fd814f0911044e30c860f0a65044618d815509f60642075c3470a1203ac0f8410f866a030c0c7410d8a1238340cd41058e4a10d428840ff868221da075c52f032d039622f815b026a2d62058c70b0d0d02be19a8186814303ac073801481372614392409786a21ba40ca409581260d342748195173a056425e857100a6023a049c0eb1c0d0246269850e811f2fac61b408d995a10643db408389f60554461814d090d01e619a8689016e062c06484ca80e719a406d407189721d42037c27b136901b618e8e2680d70cac62540618dd2066a02ec05d17060e8c5c3405d875e0ea45c04059869637b2029c5711a020272028cadb08d5013601a8c1f0289012e2828a51032d01261798235046625040c14047801a31ca021c335031900fe0778264806707dc6028032807b04344f7403784121d4a019c1f7034500ae12081bc80530c5c36c40278b5e059a012c3330821008e3348b4c8043134c5ec878e803710e45a1401986a61992007c1b31221001e07980f1002a294427c4005844200c410e4001963a00140118b4700322cbc00083af155a0e8459b805d073a00fa002c023168e0064597800107422cdc1ce80210a761d0c0118b4700322cbc00083af155a0eac5a083a1166e001458380310e8e01741ce800709222be437d8b130412023a003c023168e00645978001075e2ab41d08b37073a3392002c001073a00645978023168e0eac5a083a1166e0ebc556805d0b1a2b3c58e8023168e0064597800107422cdc1ce853b1a76001411b86bd16261b5c2c38e2f05622b9a000cb1d00362c4c01e8001155a0064597801f004e1d0434985c115ce01840038023004a2d041ec810b0b0e003a012c01b162600f40008aad00322cbc00f80270e821a4c2e08ae700c2008c5a3873b17c203941f28bfb135226ac0128091038e2b3c5838099021e314c01b83510dd2316406a8255066a0c5409281230372065a012c42d00362c4c01e8001155a0064597801f004e1d0434985c115ce008c5a3873b17c2039433d87390dfe001c4d3825f169e158401284d7003e012447580730842106c22981051aad003e0398045001e0e6a013c03d004616545a3401b80022ab400c8b2f003e008c5a3853b01262d04003801b004b0eec59b401b807a009a000c007003600045a58b1d004a2c4c0028b070062008c5a38567007a0064597886300660c3c5678b3715ce043404c830b048e01746388c67080a1caa000c023168e00945898567007a001c00c8b2f0a76164439d873917c2344c59b83bf00022d02012c00700462d1c0128565008d0096012803d000e00645978023168e14ec5e883e500862d041f3886316962b3c1e08b37082e2b9c68b8c71048e2c1a012c00700322cbc012802b159e2c1c1048895169600a41f3801a805300f400c8b2f00462d1c29d8025159e00ac5838209112a2d2c2c8873b17c200a45788d8916a2001c1b7861b0b4a0f041e98b4f166e2d0412f808c80870f4c003403d807a010c556403d804600f45a3404380862d2c00383f5163a07740118b47135226ac10181eb03ee08045568b13160e2c94018820f04ad010e0ee8023168e00645978b1d040607ac0fb8201155a2c4c5838b2500862b3c1b3846900b22b9a021c007135226ac1218257169e010c023c3c1166d010e003841500370f4c5a0400780462d1c0038aad003600f61018b1c803700f458e87410d261ce4378801b166e00645978007155a007c0118b470b822b9c1588587058a2c4a00dc019165e001c556801f00462d1c02486d50e761d045f0869301ca01cc1f280f71a1e006a01ec019165e008c5a3853b18d6164c59b802180462d1c2b38020800f001c589805b008e32bc5788043007a2cdc0118b4700322cbc36a873b17c21dcc5a8863716a9011e58e804300462d1c01e8b370aca001c5898019165e08241068b07164a011c36a8d1d07c5011e1048b0715f2014c0118b470aca00645978541005614ec4d386d50e761ce45f08bfb0dfe1ebc0b289e500e20e441f283db08a62b3c11884f718e202341b8404380462d1c0218b0703ee2c72021c0071626016c0188042807f07dc0218031160d00f60038020805b0a043ba400780462d1c00381eb1639001e00c8b2f00462d1c0038c3915cd001e0038b4b00462d1c00c8b2f0a7600b459b80331682) (ReplayFast.packedGroup 6 0x2014481831904da08ec3f1861d0ffd063e11b87f0806f08a4392872d0d1608d428682270d6a091c061818f006e127c22342478fae20143ff8ab502d1090e62f88048483006c11ec4f509a214443938b9b041d08d640e82290e4a1c9c5cd8234846f1a743eb4235868a3064113820e845313d4268868d0a2100de5cb877d18321b2c12d8117093e00da10fca550e49075619a80c3177616f419a82270186041a0c7c227091d04f609e813701d203b400a404b869605e419a82270186012c5f4402d869613a45cb877d18321b2c17d822d03aa2fac016818e82ff0b8c0bf415782ae2f9210ec22f0ba5084e196870c836f17dc0a081b6841f378c3f8420d887a1e5a085c3350215044619e81108057155c015420588721a7a057c439015d07f6151821280d70d0c035411f8036205a02bc32b023d00f602b803c83f3089c26341f1869608f20ebc34b03ad07be19486ba83230ce40c8417f866205fa0f4c17908cd061e269831d062102ae26a831b0621028e20e87a90156028c2d885b30e2500b6016857082770ccc09d81868317134c0f84165973a0c0c10282f68037006c2578165003505260c58550816f00c40f4405b834e22ac0f4821d00b632f405b814883d300bc1538926838b07f45b041b3939636a41354147840607d45b2410b9212033c0a3404180822de2081cb7917162b744138b8882032bb4080810b02062a6a0c5cc69160905762588c80805b057401640f58356087a00ec01d01e905b640987f7182e1f5a064c0850191058e49887d682c32e5c39287628293069c4998bb4828f09242c48107849e155c124404196da07a4560401b80361efc020849f0a1a051a020c49b00361efc020849f020e246422e88cf0be606d411383310a1a10e42278b03029216ec12541498c2a1964143823108f605240008b3f1656175c14786b90eba18142b18641167503f6671878481930cc45d8401b803603f424f80c88037006c020c50d0ce1006e325810706a605f407e801b08ba2464467833109361914020895112ce16ec49b82368193143434f8c4080830a1c23d850d0936127c06484510876052431686370c8a19042558b3f165600045908b3b0e4e175c2b186a702c21d543ac87570dfe1d745fe873b0082182459982b909222bda0b0ccb317221e920a4c37f0ab20e0207ec49b01f9051e21c8c4081fb05240a384d501fa041c1988161172a1c9c2d1883a82c3117411384d50662246446781b502c216ec128809f07ae333a0b0c4d501fa0d7439386a7132220e20a4c14709aa0d7439386a7199e027c1138107066221840f741478036051c41884cf02c1051e0838331044e051c0f781b30199051e00d882f02c2006c417835d0e4a1c3c2788439020e1434226814908ba246446785350be6051c59f4107893e041a0b0cce7103d056e16d8522828f11ec32c861519ee234c00080dd0b92175c214842b07ba15bc0b64107820e1e44083869f0036041c0a389c709ea1444396868b0e4e1a9c64c8161062e07ec71382db02b603743d0861d0f3905860ad879e828f006c0838147138e13c428887270d4e056e5c8849b00ed051e4e3879f0f3613c4288872d0d1607ec60d4107893610e4286801b046211ec2278b430ce2196430a800102b60f943208637028e2cec59f8aef0a72158c2eb86050ebe2f845fd8107034a2cac6b38b0282b7143400d844f168619c430a80010cb208c423d86410c6e19140a38b3b167e2c8457785630bae0a34302875f17f61d5c0d28cb316062ffc59541498ce22d0a080cb7915d6040455d40d38e4e1cb434581c48193143421d89c28177083c05d801480ef01dc3ca40af88621f12021c64b044e1c1200dc49b015e010c00d86ab0a1a1134283865908f61854000849f0d3e2bdc5a186370c82191459f8b3b1642175c2b186050ebe1d9c3b2871b17c21b3c381873f0ed22c3c63e84951666062c0208235165502be0a780430a1a02bc355844d0192127c248869f0af607e2064c50d0d56113400d86150002010c19a81870192127c248869f1b0a30c45a18aef15522ccc59586370c8a0e8c59f8a23164102be00d861500860cd40bc850d00d20d540ad820d02c2127c1b486450d3e113c05780d3027608a4109824881a71244469816102c6056c1aa857d0292034c11381a903b502be10680ae83f319dc5998aa9165612ac1d187250f7a136c3d340438936010a0f3c4f5192d010e00d86150cb20cd4286847b093e010c24886ab000210e42248b43166618dc320856f167e2cec2eb86050ebe1d9438d8be10e061cfc0208b2b0cee36140c3404187421b544f6839111d607745778041195e2aa2069c25f1666000459d8b2116562c3c29d81e68087127c00d86150cb2143423d804318fa1aac000843908922c3c5a18af7057a1904322860716762c843b386cf0ed1010e24f801b0086033c6c2850d093e112421c861503f22bdc5958b33000218dc32086450ade2cfc59d8b210bae0e8406940438a0e1854021849484770cec392895d0e59006e00d879680df0b8c037423988321442021c4b3008508de18488b4810b16ec042420f841e005211ac3350b5a0e0210dc6370c8a0aaa10cc6230c5e0aaa109c03b052d083605b820c842316642ce853280c30d44030405d80ba0fa2107c229199108360648e0c840b12d404e41a9844e)))) (q (q (ReplayFast.packedGroup 6 0x12a200fc1dd07ca03441ce85a116921e5c21c8b43078a0f4c1dd8b31155e007c59c40d18a1a113c1028b42819b2e740ca8ae90a12239c00680d115a203ec3cb400f801626bc100835102f6089c1988bad02fa085407880f30dd2003c066421586a2292c0ca4201963e2c9c3f181f3840207cc0ff8b4916121c8455741c589de134c287872d0d161c943be884b04820bc41378842807f03bc1a8803f04c215d410e4147838a051c50641c596f6071455d420b818204320d9c30905f605b20b7c30905f62bf20b6c54d124501ae2ba8bc91bae174c1e883cb0a25002e286816d04f60b8c2df800b00d619c42858cf7042a097c056406b85c609ec1a8817b06561bdc39882c715fa0aa4614803b00d606520b6c26d0a160db467b819902da0bb4321821b02921f8a0b6c26d06d209b4119816d046633dc078850b033207a4610835104ba05bc0d686a9173e244415682ab04120bec131865f050a233a0b7ccf70442097c1b5416d8c960db4610850b033205bc67b835104361f8c0b6820b13b6173c0d98265011106ce13581b31a5e084422e800c82df0d440bd801b02dd08ce2f985ef0c4608ca136c6450a1a2a24338426598d226f212ec2ed133a18440178c2884b72bf4591425987b2191431b89a084af1fa418f87f2835b06b44de42438c521f5a05ec1db017a0c2457e415f82be090a128c16300da2b2a05ec0bd03b5090e1708be282bf073c263815f05c2056411682430029086664d821904c90936269868d031b14440c68726846f0c2413d8236848706b457a82a684831eac18f87b283bf0c240ef4233919e234a10dc25f0b0a23f210cc2610a622f142bf8d06839703bc1a8817b044e0cc426280c711e615aa06cc0d90aa506e6113833110c104361168cc881cb0d4407289490dd229d408641af8a56149c31041ab841e203a0d1cb570559067e1958c54803f14ec36a801f1ac906765cb818f91861ffa0c6c6a702d5054e19c831d09ea05cc26985fd0da2061c46b87250e4e09b40aa815317360b7436980e70dc617941198278830b0d1c1b04179835e2b120b6c9cb03c2238c634416b831e203a075c03709d62d74075818c82cf1294404413b8a7e0672050c0a1027504960ac8b0a810304e410d4059839e0d2c17386170c3e26dc6f8805917ee233c07480ed024a167c00a808104410516112826082330d340498195028a046208dc441023505962208379081105160ac80c0824312b424341118a5a17440e540d7861209fc14d40ad869e199a054c7c905b61f32053c27105b20d5a03cc8c3102d00d63e8880302621fd200cc81b101e00640a285290fe216d40538797015200d43ed807909ca0cbc47b82ca814f1fc42da8185167a129c217880880f3035c566806d80da02a405387ca80db1e24056878c806b151c51640238936205a00cc81b101e00d42e68035100a01b4011887900321f6c281835513f6065c0bd864b0d5e05ac2518125175a05b200cc06d0032008e3f885290b6a008a00cc7ff10f21f5c1a985030cd237cc00c8663102e173c4618111077a1a6c0d58cd680db01b4407407182f20cd4021406d8f2e01b42e687fe80db192c03687db066e08fc3f880790fae029c339816719ae0b5c2d780710fed01b619b8669037100d640e806d101e201440d80350ffe04843cb823f0fe20cd40b280790fb50596402823f0fe20c7426e89610486068c2d7822704e2092c3f181a702ca290a090c0350ffe0c7443c820f12c2067a01ac1210f2e08fc3f88335006a1f6c0d186b704e21f8a090c31d067621e4107876f0ef61a2c1ac82d50e0e2f343ed406d903a0484407880510361f5c19d81750fe201b43cb899113321a94138877d0fc61cbc615406d80da067e38387da80db1f5c0ba87f1100a01b40bf87f680db1ad435b86eb0fc60b6c0364121901e207409088050f2e1f5c3ff833b047e029c33987f102ce335c16b82270b5e067c3fb412182421c1c40d4121901e1f6c09087db103a1ffc4c08816824308643ff881d09ba20143eb831d02ea04844b087f1013e25ac12142199036125c0b64165972e1bac0fd87f682770ccc32583550a1630844fd8cf711ce00344888ca7128a096406d821911a50286610809319ee05642b8813b0141039e2698c5e817b08b400a409586561c22009c33315fa004c65e8571014206342588164811f024c04a80e70d22023c5f582f9017a15c45288d02847b172402c423786aa077c1cb40a3871e0e34051420798420d540bd864b044e03bc1034235865a3152029c0ef02ee024c34184b1097a0564029872a83f30cc411384610ea106a60d4800703f108a628787270d4e0f1a103ca4702dd07b60778347065a089c5df878303da08342988bc5112e081c453420d81de292c34141b580fa045a024c33b02460c744b0813300921ea2091c6eb0246240a0bfc729062605fa01bc037101d055e1a2815682c71fac3c98e010fa500de01b816307e21e5a0b1c01b0fe101ae0358255056d00de25087db006e083412040378d1a08f426880370d1a13d428887271232173c0ea822908ba233c0da8162845324642e781d5093605b201bc4f509a208d401b801b041a1444396868b0452201c3cc87150fe508a627a8511003608da01bc81d045208d401b8236848f0b545e687e8846f1c945cb87b701ba1cb434583410fe2) (q (ReplayFast.packedGroup 6 0x7e002801f00620106322804480630014286803100820494354804d8ce20112020c50d000a00c427385f500820be417d804d008a19c43548995024e116c09c83df133a2b5c299404d842a1ba422d813903450106002850d0062011433880410d51011625280d0808309f404040318bea0df40a08a3f094a113c2cb402f86fa050451f8ab2803f0bac5584013920a007c2e9400f806e205a005c31f0ffd0026269818c800f001c3f94005800a002c004835102f6089c19888f301de13142b580bf0e5200dc10382610b02174c327822b02fa04d404b4009800a03bc1a8800904c2002c01b800f05da057c0e8802f003a06540ef8012805f00dc07784b709e20d44130858102f617cc2f785330c9e0934199819503be0c52007c0050012003c005801d89e20932007c35100a60832004c2fb06120014077800b006e143400482ed001e05bc155801d014230a41cb401d85da2a24077815f0d1a00dc27883510a1a0934338819500262d0c0a181d117da111a007c2ed0be617bc683801f010e12a2004c00506da001400482eb00161a3401b84f1045a03bc1a8850d043214a4126867102ee2d0c5a68ae916722c7c2588447009e1cac457839d00fa0a74557801d16110026005800905f60c2407780370366248c00780a104b60e5a007ca89006e13c4286824d0ce2014c0d78648801313c42f18009054209340bb84b1115d002654484f10d1a134c288872717361b4c4024007984e2042002c00b015e0024176835109e200bc0028227034e2ed45c9811d13ae168426985110e4e2e6c003827500b60132003c5af0bc61942002c02f001600dc278850d089a02bc00482ed06a200c408e8005035a001c007803386a2098426383970412050c156400780120bb4017800b015e13c40188005035a0d4408e850d089a001c007c0f118e232f4128400780120d440178031023a0bb400580af006e13c400281ad011616842868267098e1ddc01981c0800b00242f185f30bde134c28887250efa00140078233119e036a002c2ed098e073c0f880070c4a001201ec7970fe2380c3eb40318016002417680af006e13c4018802f05f60c24155822d0a1a12a4255807f0e4e25141214031845e178c2f985ef0e62134c68385110e4a1df400782330221003e0058037102e003c12b402f801600dc004850d089a0bb4018801f198e00bc2d084a8806700241a882e8805f00dc286802e8063002c286844d117e1e5a017c2231af60c1a00fc1d30b36088200bc2270429003e01b881709de134c28887271736194a004c00b006e1434254800b006e002417180af050e14341ce800f089a007c0798a2918d2005c581802f0c8a18cc3238b79171e2e245c685630a7200ca017c50d001602bc004844d0c722d0a00fcc6f16c5003e0058037001202bc1a8817b0a1a003c07880f3089a18fc00f8911005e0a6402a82af18b207e45a189970c860a4c12c402f8a1a02bc226822704aa03543228041152e1e2a00fc2e3001a00bc14c80550c8e005c1ce83d90072191400f825f020500be00b839d04aa191c00fc6450c662b045c78b89171a010457d804500e9003e00482e3001600dc286844d001e0854113822d01aa007a007c351001a0652004c00b006e1434254800b015e00dc1a8850d001203c4079844d09e200bc5148911001e32f462c81f90fc6058c0368ad9152a07fc56a400f8bde0e1c007805508e900be00580090a1a113407980af005e00f463480b7160614a402887f0805f002c2868009089a02bc01b8351005e05bc51f803100aa0f643208ac116f22dfc54b8c2e80ab2fcc66340319af61b7a017c00b0a1a02bc226898c801f08bc12a821113961f8a004c3510012003c54e8088801f002c1a880b7006200bc15384f11382003c6854009801602bc01b83510a1a0024226805500ce098464d80690c82143422680af07b235ec02f87e280d304045608b79185e2dfa033c227045a06cc49980d51af603e41ec878b1936272a02ac5f30bde0e1c02a8261193611d202ac227045a08bc0de80d5042203e402f878a8013002c286844d001228fc00fc0f90f2d002600580370a1a13c422680af06a205ec26988170a221c943be80090e5209ec39886f7001f0ccc12640098bde00241a8800d03b60e5c18482fb044e08bc10c825716b6036410883d900a235ec581400b801e142c0bb800b001e13041a8891d01b6233c31880691376142c58f8cf7184207a40cc8b4904be003412e80890a8a1f8a007c00b02f61434007872904f601bc17181d70b7e0e6c59c801f01de1a0c0bb8159096212f4060810d14a20594254401f85c62c9c15980d1073a007c0ee81cf03e2168458a8627169201545d18b52803f1f8c0f98b1e801f002c14f800f05aa0bb400f80250396019c01fc4a102ee1a0c58f80bb1692304c01f40bb840607dc5578b09008e3114391844102b9019e41187dd09921f9200fc00f05da0b54005829f01a2019c00f8b1f0666039427589f7115e205c557829d161207d40e24067873a0bb44d7835102f608c41138bad02fa006c14c8293052a2c245798b53034a1ae436086f117fa1dcc59883790dd2025c05d8c6f00ce04d40f18b390f5a2c5200fc00b001e0bb41a88b1f019a1f8c32380f3163e0d440bd8b49029207dc12a82991611003e005800f0a1a007c07784a10236) (ReplayFast.packedGroup 6 0x1e040e1814505e9003602e8177097a12c4341800d01261c340ac8a5105f603041be84b71796103a010c7d709de207419d8038801f03bc08c4007801e0124010800709ea19ac1f780510a221c9c35387d719d205aa007c00f103a00840008025065e013c386802a804b0084003880f004a2f043eb402b85aa001c40e87f70dfa1ffa010c80500021fdc4078037102e001c18b84f5000601442688007062e0ce427a81e70a220374392872d172e1a2c28a8e27029e0b5416d87ff17c61f8a00ec0010fed004e4c087fe80230b6c3f14009930200ec0048246800f1f6c01587db00021fdc009817709621dac276836d00a2012401880070a220044047802080271f6c00087f7100a007418b8013006e13142e487d709e2014428887250e4e1c3c3538b9b030204b4407881707b6109c5d285e701450086028802100a2017a010c0211015018628580ac80bf008461387ec8057055c015805d86da084c0f64017902e201440e80170ffd016e1908727119a1cb202bc41f01c6038436e867f08fe176422a4055865e03aa029c0af003101463468018809f0cbc627404989a60062023c321099e04c4017c4f5005d011601f887c808713d4084403b89e600ea020c0b10ef100ce3b787790e1600cc288403f842e17f201dc33b0621000e16b800280731354055850f17721c9a019cb970efa023200fc01f0be2234a00fc5f1037d006e1bd88ce802f09dc16b82be802b2acc36281ee80171c943be800a80231c94393877d17360c7c00d400986720c6427a850f06220024292872480130c6427a850f04761ffa002c4390135000e0aa8190800300040bf800100120cc411380050022000c269868d09e214443928727172e005406181d500e22ed429685cf0601005601b803900290046002801f0a1a00ec338800100120cc411380c7001a2ed412781070b72005c09f84eb121200440858733128a03b4254845d022600cc0424017800200241988227018e093c2d78bb5007600143ed8017100a1ffc01f82d9111500fe3e487e506362584073401f801e007c3ed403b940a000200acb950fa90026000817f0002047c2778005001202bc26980148073063c3ed40158fb614440ce87248013000450280050d561f6c4028797039a1f5a001c64b06a605f419880c70012000c02140098662089c063800d0372093c0838009002900ce32481d903d500c601b84f1101a0a943f74011801a3464062894501da0042000c005050e0004211800f101e1f6c40287f1041e05d40a9876f0fae204c5cb82fd031d00ae40780258fae05d43f84001800200c401584d3100a339c0128796806300ac0008de50062205c26987970066204c17e84a50ffe20240aa843f036100ce2fe80ff0e4a20745cb819f031d00c60008de5005613d41348797103a1a54084402b800a1f6a000c0050056134c3ed87f10fae2014193833902462e5c28a814f0062207416487ff00f213d430a80010dde0ae471340318672048c02487ff069609ec25f402b800a015c26987db0fe21f5c40e832701321ffc40e87db09ea1f5c1a2816101fa1edc6568419043e144200fc7ff1302207200dc7fb1bc61fa200bc339067a1fe2008c4410369003611680e907c202d404e400981da035a002c0050012006c01b835102f60cc411388f3001a03bc10384c504c215ac2c080bf0166236c113835104c217d4008882903a22442008c17b0e520d4411382610b0217d40ed8a4b17e200440308b93097612c40fe84a51951003601b817b0e520cc411385f506a2005c07880f3003e0a64124800d0d020aba006cc590282003401c819709760c3200fc0f301e2007c3408cbc803f0cc41138b1b10c200c200bc17b0e52007c1768016803f00dc0bd87290bea00aa00dc0090396001400d83510bea05ec394801f008200c6198822706a205ec01580f101e61ba464e8b0b007626ca015c22706a2065410a81df1051007e273837d0282115c23c800d13e5004e26a84d10fa500260048005118e0072004c00906da004c32380050012004c171849b094a0bb400f80470d05007e002800900260b8c1a8849b01de129428684230ce217d400f82ed02f600c4216802b028e10d43ef402b89ce0a4414e802b0e4604a423c4031800a002400982e306a2126c0778219094a1434211867105da00c40198b8515822de45c483a904061f7a019c3fd00ba00fc3ef4031801203bc08a401f89ce0df40a0800d150a11e2009c0050012126c01280ef0bea0d44286801f009e004c1cb823711ce00c401980db123a233c0bc899d0e2e2c5a019c50b0c960d442fa80ef003e126c273817b008a0054040845b02720bec1fb84a508f226741c18033022d011638b890502f2233c32f85ec8063292c17d81b314d202f415589c500ca04ac4e584d3104613c4194802f8e220602009c3510bea03bc00f804f0936139c2118671005e004c184827d03be09840cd81d1097a0054060809c80270d442fa80ef003e013c24d80130272129415682ab05f609841338c150089004e07780130e2e00c2009c35102f61bdc15582a903fa08b400a807b0025013e077827b024a16fc018c20b002900be01784b706120bec018402f80d6011200fc4e706fa05040db816f005e11e422c829a8013007c01b80af102e13bc00488c7000901163bb86488063248c0b681af1219))) (q (ReplayFast.packedGroup 6 0xe52004c0030cde00243ed8013102e000c1af87d7003a005c251881308a617a404187f7012a1ffa004c013102e000c1af87d70946002440985e90fed001e01387da800b207400280030026001c2fd85cd09461ffc3ed881706ea204a002c81d00320d540bd80130c96000400782270006129c3348073000a001c67086130a5616ec3188cf704be03cc0788021003e003451d40218662032464e401f803203d425385cd00422da400f4021800216ec125832d05de07843f140198006004c00086690a36205c03984a709c63384010866d0032005c5b940218006004c00083550b9a138c285864b00420fcc39e402180060d543348dad0c62004c0398001094e338428d85cd0a16065c33c801f80422a94555801f154d006e00d80171665001e33480068043008c59680211669008e01180251651009e06f8796804b0ebc404402387522022010c3a31011007e1d08808803b129c001401b886e202200cc03d1009005e1c58808802b2ed40d3809f004e2e4a009c49d0005003e3838002801b275c693400b866e029a004c66f053d00060008018800b19a4002800786a636b2002c1c91bd5000e40d800180020074005800700120014279800d02e21354190850f0e4a000c19f827717861b942e48225096e1f6a001c0030fb2005c25087fc801b002400f800a8013001c007800d068213d400487cf09a6143c5e18df906461c9411d85c901ba04cc3e882250889003627a817309aa0c84023802f0a1e04bc096800d0e49003e00384f50006006c26a80470a1e1c944008815172e230c018400780160014279800702e2135428787250e4e1a9c5d4865b025e04b400680030fb6005c2038816801b1df45cb87b70a0232b402b863c800f002c00380030a1a00540098035001e1284220800d0951007e00480030f8e005c25087d4802700540098004802b001401084d30049002e00f8023002a00a426984f30016143a00ac01f001200cc01684d506420b9401484f30a1e1c9c3538b9b0306196c04f812b006e11c45d2806d0b5e178c3cb8e05002a1faa014c01f006600b401b8029004500de08f832d0296152a01ac009103d00ce00f80030a1a0132016c0090fad00a600184ef0f3238143f9401f8012134c00f84f30a1e1c9c39686a70d1600a419081830cb62ea404f807708e22ee405285af02d21fb45e980348053002400f86751061007e00d801f09e2047c00484d50a1e1c9c353865b175201dc70287ec804b0cec18b800905a200ec5e185fb05aa08f40544021801220aa00fc003003d006e004801a803f007c40a401385ca134c279850f179a1c92008c02b1671002600480130042007400887fe8043002407b869509a6002400284f3100a004c02185110fb6002c02a881680270014000800901ee004c19d801d004a00f401086ed1736062c3c7843f02ce204a009c01d001203dc34a8009000a201400980430fb60154014803f102d00a619780b8804b1aac009c00509e6000400480f70092014c288872d0d16009437087f70b9200a40098c2b00790096024800509e6002407b80530a221c9c5cd81ab044e012400284f3001203dc02985110e4a0d2c40282e5183206143ed40219206013c1ad4013867600943f140098f2e002400987db0942205a009c4d3002600dc004800509e61e5c00087f7102e0c5c01084990ffe202401681048027004c0024021867613cc16b823b0f0e08e4624401389a613cc00087f7102600cc3c740098f2e00843ed8797000a001c2758045006e004c01c831d09a6002201bc797006e2012022c797000a001c275803709a601143b5831d0096204a022c001008a1fd2004c0090b45013e18b87e6809717f4004c0090e4901063c788128063126c40c401f80962ea200dc0031065001640e800380021fdc001836d0009000e269801b062e001467b80030f2e13c4701868704521fc4393819300b6203c5cd8271066e19543f187ff0b5e0682008c1c70d0d00163ed801b09ea000c069809080071f5c002836d0006008c3ed84f50c9a204a001c00500360c5c27787db0672000c3ff80590022061a002c041004601040028031003600f43cb84d3062e143427787f1047e203c00f8695184a144419b87270ffe2e6c30b80611a12195446785af06f6013a020c797102601043c7403180a2047c277800500360c5c28684d30f2e017448480cf0d2a14443938b9b0caa16bc239803080bb047c26984ef00a61444396868b03f61ffc0d4815b0fc5014608f803f807e204a002c01b0fb6134c19c80050f2d013e00f80310196013c09b86a8809f0c1425284c3089e32e200dc01b1009012e353867c807b1e5c13787f08073043c09e804a8037007413488170cd600e40038de500361f5a01cc151029a00f201bcde5000d00c6252840a804b0c5c16d827106ad006e1b6828708f600941728ba7146e185c11a8709059a173c25d84b105f2156c2e38031006e17c42f6801b08f100de23d850d102609142f185e10c9208442544031901e094c3f840258fb61ffc61f833d02aa230c40986b30d0a1294012880880570e546e38063032900962778435071604842414021803a0db400bc021000e062409581bb1bca11ec341814f1026023c00b402180420c8c27780070fae05c42f48683029e03bc1a88805103a204c00687ff04ee0cfc18f86030582) (q (ReplayFast.packedGroup 3 0x1df45cd87d7063e07a440b87f7092e0102005c00d0f2e0024402800f0ffe00041f286ab044e1f5c00881fb00161fda008c4fd06761bac376877d0d4e2e6c6ef865d0bfe15a42e5801280170024402831d001600543f1400f800e3824003834d0006205c0068797001e129c00b801080272e943d480a50275003e40b8007069a000c25385190056006a006c00f000f004c00184a7000621cc40b80170fb613fc004880508a6020c3ff800d000e037446586b10d662e6c3428485090e17ec0a78b390c8a34d43c787f6800f00143ed84ff02e6000c0008ae1000e110c59984130832136463b400d8c16371c670865703ca) (ReplayFast.packedGroup 1 0x2800d0f2e003c3ff8009100a0cec00180070a0a00041f2800b0fe2148437586ed0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23047 : (runProg 6 (evenMask 217) (s23047,get4 s23047 0) p23047).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h62 h64 h76 h80 h87 h88 h103 h108 h120 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u17 := (R (R (R (R Z4105 u12 12) u56 56) u76 76) u120 120)
  have u81 := (R (R (R (R Z4106 u12 12) u56 56) u76 76) u120 120)
  have u33 := (R (R (R (R Z4107 u12 12) u56 56) u76 76) u120 120)
  have u97 := (R (R (R (R Z4108 u12 12) u56 56) u76 76) u120 120)
  have good : Claims4 f s23047 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5001 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1007,(R Z6472 u88 88),Z1007,Z1007⟩,Z1966,Z3017⟩,⟨⟨Z179,(R (R Z5775 u56 56) u120 120),Z179,Z179⟩,⟨(R u93 Z1292 93),Z6680,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2207,Z3328⟩,⟨⟨Z360,(R (R Z6110 u16 16) u80 80),Z360,Z360⟩,⟨(R u93 Z1489 93),(R (R Z7400 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2398 45),Z3644⟩,⟨⟨(R Z694 u16 16),(R (R Z6298 u16 16) u80 80),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1760 u97 97),(R Z7740 u64 64),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2614 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5078,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1040 u88 88),Z6520,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u39 Z1994 39),Z3051⟩,⟨⟨Z255,Z5988,Z255,Z255⟩,⟨Z1349,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1349,Z1349⟩,(R u108 Z2279 108),Z3427⟩,⟨⟨(R u65 Z434 65),Z6152,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1506 29),(R (R Z7436 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2496 49),Z3738⟩,⟨⟨(R Z906 u17 17),(R (R Z6334 u16 16) u80 80),(R Z906 u17 17),(R Z906 u17 17)⟩,Z1821,(R u124 Z2674 124),Z4756⟩⟩,⟨⟨⟨Z88,Z5320,Z88,Z88⟩,⟨Z1128,Z6564,Z1128,Z1128⟩,Z2069,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z286,Z6032,Z286,Z286⟩,⟨Z1386,(R Z6862 u64 64),Z1386,Z1386⟩,(R u109 Z2321 109),Z3495⟩,⟨⟨Z505,Z6198,Z505,Z505⟩,⟨(R u29 Z1569 29),(R (R Z7466 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2528 49),Z3799⟩,⟨⟨(R Z934 u81 81),Z6386,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u108 Z1853 108),(R Z2783 u120 120),Z4859⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5436,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u87 Z1195 87) u88 88),Z6608,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u109 Z2128 109),Z3259⟩,⟨⟨(R u39 Z315 39),Z6068,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1441,(R (R Z7073 u16 16) u80 80),Z1441,Z1441⟩,(R u62 (R u45 Z2339 45) 62),Z3581⟩,⟨⟨Z556,(R Z6246 u88 88),Z556,Z556⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z7511 u64 64) u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2576 49),Z3854⟩,⟨⟨Z991,Z6434,Z991,Z991⟩,(R u109 Z1906 109),Z2942,(R (R Z4943 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5017 u12 12) u56 56) u76 76) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1018,(R Z6484 u88 88),Z1018,Z1018⟩,Z1972,(R Z3023 u60 60)⟩,⟨⟨(R Z188 u76 76),Z5956,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1321,Z6694,Z1321,Z1321⟩,(R Z2212 u44 44),Z3337⟩,⟨⟨Z369,(R Z6122 u88 88),Z369,Z369⟩,⟨(R u93 Z1493 93),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2421 109),Z3675⟩,⟨⟨(R Z719 u80 80),(R (R Z6306 u16 16) u80 80),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1765,(R Z7807 u64 64),Z1765,Z1765⟩,Z2626,(R (R Z4733 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5123 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1076 93),Z6534,(R u93 Z1076 93),(R u93 Z1076 93)⟩,(R u39 Z2001 39),(R u124 Z3082 124)⟩,⟨⟨Z263,Z5996,Z263,Z263⟩,⟨Z1355,(R (R Z6785 u16 16) u80 80),Z1355,Z1355⟩,(R u108 (R Z2290 u76 76) 108),Z3455⟩,⟨⟨Z455,Z6162,Z455,Z455⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z7444 u16 16) u80 80),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u113 Z2507 113),Z3762⟩,⟨⟨Z921,(R (R Z6342 u16 16) u80 80),Z921,Z921⟩,Z1828,(R u113 Z2714 113),Z4784⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5353,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1142 u88 88),Z6572,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R Z2078 u103 103),(R u124 Z3100 124)⟩,⟨⟨Z290,Z6040,Z290,Z290⟩,⟨Z1407,(R (R (R Z6934 u16 16) u80 80) u88 88),Z1407,Z1407⟩,(R u109 Z2325 109),Z3501⟩,⟨⟨(R Z509 u76 76),Z6210,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1583 93),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2532 49),Z3813⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R Z6404 u88 88),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z1857,Z2787,(R (R Z4905 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5474,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z6618,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2156,(R u124 Z3296 124)⟩,⟨⟨(R u87 Z329 87),Z6080,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1450,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1450,Z1450⟩,(R u109 Z2362 109),Z3613⟩,⟨⟨(R Z561 u76 76),Z6256,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1723,(R Z7572 u88 88),Z1723,Z1723⟩,(R u49 Z2586 49),Z3861⟩,⟨⟨Z995,Z6442,Z995,Z995⟩,Z1937,(R u62 Z2965 62),(R (R Z4954 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5028 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1025,Z6498,Z1025,Z1025⟩,Z1976,(R u124 Z3029 124)⟩,⟨⟨(R Z192 u76 76),(R (R Z5970 u16 16) u80 80),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1335,(R Z6708 u64 64),Z1335,Z1335⟩,(R u108 Z2224 108),Z3353⟩,⟨⟨Z386,Z6130,Z386,Z386⟩,⟨(R u93 Z1497 93),(R (R Z7417 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2459 u16 16) u64 64),Z3684⟩,⟨⟨(R Z747 u16 16),(R (R Z6314 u16 16) u80 80),(R Z747 u16 16),(R Z747 u16 16)⟩,(R Z1789 u33 33),(R Z2651 u56 56),(R (R Z4740 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5174 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1095,Z6546,Z1095,Z1095⟩,(R u39 Z2032 39),(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z275,Z6008,Z275,Z275⟩,⟨Z1359,(R Z6794 u88 88),Z1359,Z1359⟩,(R u109 Z2313 109),Z3462⟩,⟨⟨Z478,Z6178,Z478,Z478⟩,⟨(R u93 Z1531 93),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2515 113),Z3767⟩,⟨⟨Z925,Z6350,Z925,Z925⟩,Z1837,(R u62 Z2742 62),(R (R Z4795 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5378 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1146,Z6586,Z1146,Z1146⟩,(R Z2082 u120 120),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨Z294,Z6052,Z294,Z294⟩,⟨Z1411,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1411,Z1411⟩,(R u45 Z2331 45),Z3531⟩,⟨⟨Z524,Z6222,Z524,Z524⟩,⟨(R u93 (R u87 Z1593 87) 93),(R (R Z7486 u16 16) u80 80),(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨(R u87 Z968 87),Z6412,(R u87 Z968 87),(R u87 Z968 87)⟩,(R u108 Z1861 108),(R u87 Z2831 87),(R (R Z4910 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5594 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1218,(R Z6628 u64 64),Z1218,Z1218⟩,(R u108 Z2176 108),(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u87 Z340 87),Z6088,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1468 29),(R (R Z7200 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3619⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z6270,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1735 u33 33),(R Z7637 u88 88),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2590 49),Z3874⟩,⟨⟨Z999,(R Z6452 u88 88),Z999,Z999⟩,Z1948,(R u124 Z2986 124),(R (R (R (R Z4962 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5046 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1035,Z6510,Z1035,Z1035⟩,(R u39 Z1987 39),(R u124 Z3033 124)⟩,⟨⟨(R u65 Z221 65),Z5980,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1344,(R (R Z6733 u16 16) u80 80),Z1344,Z1344⟩,(R u108 Z2270 108),Z3375⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6138,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1502 29),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u108 Z2478 108),Z3719⟩,⟨⟨(R Z774 u80 80),(R (R Z6326 u16 16) u80 80),(R Z774 u80 80),(R Z774 u80 80)⟩,(R Z1815 u97 97),(R u124 Z2662 124),(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5281 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z6556,Z1108,Z1108⟩,(R u39 Z2039 39),(R u124 Z3091 124)⟩,⟨⟨Z282,Z6020,Z282,Z282⟩,⟨Z1370,(R Z6823 u88 88),Z1370,Z1370⟩,(R u109 Z2317 109),Z3488⟩,⟨⟨Z495,(R Z6188 u88 88),Z495,Z495⟩,⟨(R u29 Z1556 29),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2524 49),Z3793⟩,⟨⟨(R Z930 u81 81),Z6366,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1848,Z2770,Z4804⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5399 u56 56) u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1190 87),Z6596,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u109 Z2115 109),Z3211⟩,⟨⟨Z298,Z6060,Z298,Z298⟩,⟨Z1418,Z6984,Z1418,Z1418⟩,(R u62 (R u45 Z2335 45) 62),Z3550⟩,⟨⟨Z550,(R (R Z6236 u16 16) u80 80),Z550,Z550⟩,⟨(R (R Z1629 u16 16) u64 64),Z7490,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2556 113),Z3848⟩,⟨⟨(R u87 Z981 87),Z6420,(R u87 Z981 87),(R u87 Z981 87)⟩,Z1867,(R u49 Z2907 49),(R (R Z4925 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z5639 u56 56) u120 120),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1278 u17 17),Z6664,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2187,Z3320⟩,⟨⟨Z354,Z6096,Z354,Z354⟩,⟨(R u93 Z1485 93),(R (R Z7305 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2394 45),Z3635⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z6284,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1751,(R (R Z7666 u64 64) u88 88),Z1751,Z1751⟩,(R u113 Z2604 113),Z3878⟩,⟨⟨Z1003,(R Z6460 u88 88),Z1003,Z1003⟩,Z1961,(R Z2997 u126 126),(R (R Z4991 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5005 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1008,(R Z6476 u88 88),Z1008,Z1008⟩,Z1969,Z3018⟩,⟨⟨Z180,(R (R Z5803 u56 56) u120 120),Z180,Z180⟩,⟨(R u93 Z1293 93),(R Z6688 u64 64),(R u93 Z1293 93),(R u93 Z1293 93)⟩,Z2209,Z3331⟩,⟨⟨Z363,Z6114,Z363,Z363⟩,⟨(R u93 Z1490 93),(R (R Z7403 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2411 109),Z3649⟩,⟨⟨(R Z695 u16 16),(R (R Z6300 u16 16) u80 80),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1761 u97 97),(R Z7758 u64 64),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2615 113),Z3883⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5084 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1041 u88 88),Z6524,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u39 Z1995 39),(R u124 Z3079 124)⟩,⟨⟨Z256,Z5990,Z256,Z256⟩,⟨Z1350,(R (R Z6782 u16 16) u80 80),Z1350,Z1350⟩,(R u124 (R u108 Z2280 108) 124),Z3430⟩,⟨⟨(R u65 Z440 65),Z6154,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z7438 u16 16) u80 80),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R u49 Z2499 49),Z3756⟩,⟨⟨(R Z907 u17 17),(R (R Z6336 u16 16) u80 80),(R Z907 u17 17),(R Z907 u17 17)⟩,Z1822,(R Z2677 u120 120),Z4758⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5323 u56 56) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1138,(R Z6566 u64 64),Z1138,Z1138⟩,Z2071,(R u124 Z3096 124)⟩,⟨⟨Z287,Z6034,Z287,Z287⟩,⟨Z1388,(R Z6873 u64 64),Z1388,Z1388⟩,(R u109 Z2322 109),Z3496⟩,⟨⟨(R Z506 u76 76),Z6200,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1580 93),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2529 49),Z3800⟩,⟨⟨Z936,Z6390,Z936,Z936⟩,Z1854,(R (R Z2784 u120 120) u126 126),(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5439 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u87 Z1196 87) u88 88),Z6612,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2136,Z3260⟩,⟨⟨(R u39 Z318 39),Z6070,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u124 Z1443 124),(R (R Z7074 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2357 109),Z3582⟩,⟨⟨Z557,(R Z6248 u88 88),Z557,Z557⟩,⟨(R Z1655 u80 80),Z7516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2577 49),Z3855⟩,⟨⟨Z992,Z6436,Z992,Z992⟩,(R (R Z1920 u97 97) u103 103),Z2946,(R (R (R (R Z4948 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5022 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1019,(R Z6488 u88 88),Z1019,Z1019⟩,Z1973,(R Z3024 u60 60)⟩,⟨⟨(R Z189 u76 76),Z5958,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1322,Z6696,Z1322,Z1322⟩,(R u108 Z2217 108),Z3339⟩,⟨⟨Z372,(R Z6124 u88 88),Z372,Z372⟩,⟨(R u93 Z1494 93),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2424 109),Z3677⟩,⟨⟨(R Z720 u80 80),(R (R Z6308 u16 16) u80 80),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u39 Z1770 39),(R Z7814 u64 64),(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2628,(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5144 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1077 93),Z6536,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u39 Z2002 39),(R u124 Z3083 124)⟩,⟨⟨Z265,Z5998,Z265,Z265⟩,⟨Z1356,(R (R Z6787 u16 16) u80 80),Z1356,Z1356⟩,(R u45 Z2297 45),Z3456⟩,⟨⟨Z459,Z6164,Z459,Z459⟩,⟨(R u93 Z1527 93),(R (R Z7445 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2508 113),Z3763⟩,⟨⟨Z922,(R (R Z6344 u16 16) u80 80),Z922,Z922⟩,Z1830,(R u113 Z2719 113),Z4787⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5369 u56 56) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1143 u88 88),Z6578,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R Z2079 u103 103) u120 120),(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z291,(R (R Z6042 u16 16) u80 80),Z291,Z291⟩,⟨Z1408,(R (R Z6938 u16 16) u80 80),Z1408,Z1408⟩,(R u109 Z2326 109),Z3503⟩,⟨⟨Z510,Z6212,Z510,Z510⟩,⟨(R u93 (R u87 Z1590 87) 93),(R (R Z7481 u16 16) u80 80),(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,(R u113 Z2549 113),Z3816⟩,⟨⟨(R Z960 u17 17),Z6406,(R Z960 u17 17),(R Z960 u17 17)⟩,(R u108 Z1858 108),(R u39 Z2801 39),(R (R Z4906 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,Z5475,Z139,Z139⟩,⟨(R u87 Z1200 87),Z6620,(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R Z2159 u44 44),(R u124 Z3297 124)⟩,⟨⟨Z331,Z6082,Z331,Z331⟩,⟨(R u124 Z1452 124),(R (R Z7117 u64 64) u88 88),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2364 109),Z3614⟩,⟨⟨(R Z562 u76 76),Z6258,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1729,Z7582,Z1729,Z1729⟩,(R u49 Z2587 49),Z3866⟩,⟨⟨Z996,Z6444,Z996,Z996⟩,Z1940,(R Z2970 u60 60),(R (R Z4957 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5038 u12 12) u56 56) u76 76) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,Z6500,Z1029,Z1029⟩,(R u39 Z1981 39),(R u124 Z3030 124)⟩,⟨⟨(R Z193 u76 76),(R (R Z5972 u16 16) u80 80),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1336,(R (R Z6716 u16 16) u80 80),Z1336,Z1336⟩,(R u108 Z2225 108),Z3357⟩,⟨⟨Z392,Z6132,Z392,Z392⟩,⟨(R u93 Z1498 93),(R (R Z7421 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3706⟩,⟨⟨(R Z748 u16 16),(R (R Z6316 u16 16) u80 80),(R Z748 u16 16),(R Z748 u16 16)⟩,(R (R Z1812 u97 97) u103 103),(R Z2652 u60 60),(R (R Z4742 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5189 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1099,Z6548,Z1099,Z1099⟩,(R u39 Z2034 39),(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨Z276,Z6012,Z276,Z276⟩,⟨Z1360,(R Z6805 u64 64),Z1360,Z1360⟩,(R u109 Z2314 109),Z3463⟩,⟨⟨(R Z483 u12 12),Z6182,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1532 93),(R (R Z7453 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3769⟩,⟨⟨Z926,(R Z6354 u88 88),Z926,Z926⟩,Z1845,(R u62 Z2751 62),Z4798⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5381,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1147 u88 88),Z6588,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2084 45),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z295,(R Z6054 u88 88),Z295,Z295⟩,⟨Z1412,Z6951,Z1412,Z1412⟩,(R u62 (R u45 Z2332 45) 62),Z3545⟩,⟨⟨Z525,Z6224,Z525,Z525⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨(R u87 Z969 87),Z6414,(R u87 Z969 87),(R u87 Z969 87)⟩,(R u108 Z1862 108),(R (R Z2834 u103 103) u120 120),(R (R Z4912 u12 12) u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z5613 u56 56) u120 120),Z164,Z164⟩,⟨(R (R Z1224 u23 23) u56 56),Z6656,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,(R u108 Z2177 108),Z3317⟩,⟨⟨(R u87 Z343 87),Z6090,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1474 29),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2385 45),Z3620⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6272,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1736 u33 33),(R (R Z7659 u64 64) u88 88),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2591 49),Z3875⟩,⟨⟨Z1000,(R Z6454 u88 88),Z1000,Z1000⟩,Z1951,(R u124 Z2987 124),(R (R Z4965 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5047 u12 12) u56 56) u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z6512,(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u39 Z1989 39),(R u124 Z3034 124)⟩,⟨⟨(R u65 Z227 65),(R Z5982 u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R Z6747 u64 64),Z1345,Z1345⟩,(R u124 (R u108 Z2271 108) 124),Z3378⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6140,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1503 29),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R Z2485 u80 80),Z3733⟩,⟨⟨Z776,(R (R Z6328 u16 16) u80 80),Z776,Z776⟩,(R (R Z1817 u97 97) u103 103),(R u124 Z2663 124),Z4751⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5309 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1111,Z6558,Z1111,Z1111⟩,Z2041,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z283,Z6024,Z283,Z283⟩,⟨Z1376,(R (R Z6828 u64 64) u88 88),Z1376,Z1376⟩,(R u109 Z2318 109),Z3489⟩,⟨⟨Z502,Z6192,Z502,Z502⟩,⟨(R u29 Z1557 29),(R (R Z7462 u16 16) u80 80),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2525 49),Z3794⟩,⟨⟨(R Z931 u81 81),Z6368,(R Z931 u81 81),(R Z931 u81 81)⟩,(R u108 Z1849 108),Z2779,Z4839⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5408 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1191 87),(R Z6598 u64 64),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u109 Z2116 109),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z299,Z6062,Z299,Z299⟩,⟨Z1424,Z7011,Z1424,Z1424⟩,(R u45 Z2336 45),Z3551⟩,⟨⟨Z551,Z6238,Z551,Z551⟩,⟨(R (R Z1630 u16 16) u64 64),Z7495,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2557 113),Z3849⟩,⟨⟨(R Z986 u81 81),Z6426,(R Z986 u81 81),(R Z986 u81 81)⟩,(R u45 (R u39 Z1873 39) 45),(R u113 Z2921 113),(R (R (R (R Z4933 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨Z173,(R (R Z5649 u56 56) u120 120),Z173,Z173⟩,⟨(R u93 Z1281 93),Z6668,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2189,Z3325⟩,⟨⟨Z356,(R Z6100 u64 64),Z356,Z356⟩,⟨(R u93 Z1486 93),(R Z7376 u64 64),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3639⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z6288,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1755,(R (R Z7677 u64 64) u88 88),Z1755,Z1755⟩,(R u113 Z2605 113),Z3879⟩,⟨⟨Z1004,(R Z6462 u88 88),Z1004,Z1004⟩,Z1962,Z2999,(R (R Z4993 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z5008 u12 12) u56 56) u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1009,(R Z6478 u88 88),Z1009,Z1009⟩,Z1970,(R Z3020 u60 60)⟩,⟨⟨Z183,Z5946,Z183,Z183⟩,⟨(R u93 Z1299 93),Z6690,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2210 u44 44),Z3333⟩,⟨⟨Z365,Z6118,Z365,Z365⟩,⟨(R u93 Z1491 93),(R (R Z7405 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2412 109),Z3651⟩,⟨⟨Z696,(R (R (R Z6302 u16 16) u80 80) u88 88),Z696,Z696⟩,⟨(R Z1762 u97 97),(R Z7775 u64 64),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2616 113),Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5089,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,Z6528,Z1042,Z1042⟩,(R u39 Z1996 39),(R u124 Z3080 124)⟩,⟨⟨Z261,Z5992,Z261,Z261⟩,⟨Z1353,(R (R Z6783 u16 16) u80 80),Z1353,Z1353⟩,(R u124 (R u108 Z2282 108) 124),Z3451⟩,⟨⟨(R u65 Z446 65),Z6156,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),(R (R Z7442 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3758⟩,⟨⟨(R Z908 u17 17),(R (R Z6340 u16 16) u80 80),(R Z908 u17 17),(R Z908 u17 17)⟩,Z1824,(R u49 Z2682 49),(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5342,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1139,(R Z6568 u64 64),Z1139,Z1139⟩,Z2074,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z288,Z6036,Z288,Z288⟩,⟨Z1394,(R (R Z6886 u16 16) u80 80),Z1394,Z1394⟩,(R u109 Z2323 109),Z3498⟩,⟨⟨(R Z507 u76 76),Z6202,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 (R u87 Z1581 87) 93),(R (R Z7475 u16 16) u80 80),(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,(R u49 Z2530 49),Z3810⟩,⟨⟨(R (R Z957 u17 17) u23 23),Z6394,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,(R u108 Z1855 108),(R Z2785 u126 126),(R (R Z4872 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5464,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z6614,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,Z2145,Z3261⟩,⟨⟨(R Z321 u23 23),Z6072,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u124 Z1446 124),(R (R Z7077 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u109 Z2359 109),Z3589⟩,⟨⟨(R Z559 u76 76),Z6252,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7556 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2578 49),Z3856⟩,⟨⟨Z993,Z6438,Z993,Z993⟩,Z1924,(R u62 Z2952 62),(R (R Z4951 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5023 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,Z6494,Z1023,Z1023⟩,Z1974,(R u124 Z3026 124)⟩,⟨⟨Z190,Z5960,Z190,Z190⟩,⟨Z1323,(R Z6700 u64 64),Z1323,Z1323⟩,(R u108 Z2220 108),Z3351⟩,⟨⟨Z380,Z6126,Z380,Z380⟩,⟨(R u93 Z1495 93),(R (R Z7412 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2435,Z3679⟩,⟨⟨(R Z721 u80 80),(R (R Z6310 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u39 Z1782 39),(R Z7816 u64 64),(R u39 Z1782 39),(R u39 Z1782 39)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5153 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z6538,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,Z2030,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z267,Z6000,Z267,Z267⟩,⟨Z1357,(R (R Z6791 u16 16) u80 80),Z1357,Z1357⟩,(R u45 Z2298 45),Z3458⟩,⟨⟨Z465,Z6172,Z465,Z465⟩,⟨(R u93 Z1528 93),(R (R Z7447 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2511 113),Z3764⟩,⟨⟨Z923,(R (R (R Z6346 u16 16) u64 64) u80 80),Z923,Z923⟩,Z1831,Z2731,Z4789⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5373,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1144 u88 88),Z6580,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R Z2080 u103 103) u120 120),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z292,Z6046,Z292,Z292⟩,⟨Z1409,(R (R Z6941 u16 16) u80 80),Z1409,Z1409⟩,(R u109 Z2328 109),Z3505⟩,⟨⟨(R Z511 u76 76),Z6216,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1591 93),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2550 113),Z3817⟩,⟨⟨(R (R Z962 u17 17) u23 23),Z6408,(R (R Z962 u17 17) u23 23),(R (R Z962 u17 17) u23 23)⟩,(R u108 Z1859 108),(R (R Z2809 u23 23) u56 56),(R (R Z4908 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5477 u56 56) u120 120),Z141,Z141⟩,⟨Z1212,Z6622,Z1212,Z1212⟩,(R u108 Z2164 108),Z3300⟩,⟨⟨(R u87 Z332 87),Z6084,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u124 Z1454 124),(R Z7151 u64 64),(R u124 Z1454 124),(R u124 Z1454 124)⟩,Z2382,Z3615⟩,⟨⟨(R Z563 u76 76),Z6260,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1730,(R Z7611 u64 64),Z1730,Z1730⟩,(R u49 Z2588 49),Z3868⟩,⟨⟨Z997,(R Z6448 u64 64),Z997,Z997⟩,Z1943,(R u124 Z2975 124),(R (R Z4959 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5041 u12 12) u76 76),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1030,Z6502,Z1030,Z1030⟩,(R u39 Z1983 39),(R u124 Z3031 124)⟩,⟨⟨(R u1 Z195 1),Z5974,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1337,Z6723,Z1337,Z1337⟩,Z2241,Z3359⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6134,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u93 Z1499 93),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3710⟩,⟨⟨(R Z771 u80 80),(R (R Z6318 u16 16) u80 80),(R Z771 u80 80),(R Z771 u80 80)⟩,(R (R Z1813 u97 97) u103 103),(R (R Z2653 u56 56) u60 60),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5193,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z6552,Z1105,Z1105⟩,(R u39 Z2035 39),(R u124 Z3089 124)⟩,⟨⟨Z277,Z6014,Z277,Z277⟩,⟨Z1368,(R Z6806 u88 88),Z1368,Z1368⟩,(R u109 Z2315 109),Z3464⟩,⟨⟨Z491,Z6184,Z491,Z491⟩,⟨(R u93 Z1534 93),(R (R Z7455 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2522,Z3773⟩,⟨⟨Z927,Z6358,Z927,Z927⟩,(R u108 Z1846 108),(R u62 Z2754 62),Z4800⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5383,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1186 87),Z6590,(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R Z2107 u33 33),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z296,(R Z6056 u88 88),Z296,Z296⟩,⟨Z1413,(R Z6974 u88 88),Z1413,Z1413⟩,(R u45 Z2333 45),Z3546⟩,⟨⟨Z531,Z6228,Z531,Z531⟩,⟨(R u93 Z1595 93),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2554 113),Z3842⟩,⟨⟨(R u87 Z979 87),Z6416,(R u87 Z979 87),(R u87 Z979 87)⟩,Z1863,Z2893,(R (R Z4915 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5621 u56 56) u120 120),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1225 u23 23) u56 56),Z6658,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,(R u108 Z2178 108),Z3318⟩,⟨⟨(R Z348 u103 103),Z6092,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2386 45),Z3632⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z6276,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R Z1737 u33 33),(R Z7661 u88 88),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u113 Z2602 113),Z3876⟩,⟨⟨Z1001,(R Z6456 u88 88),Z1001,Z1001⟩,Z1954,(R u124 Z2988 124),(R (R Z4980 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5053 u12 12) u56 56) u76 76) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),Z6516,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u39 Z1990 39),(R u124 Z3035 124)⟩,⟨⟨Z244,(R Z5984 u88 88),Z244,Z244⟩,⟨Z1347,(R (R Z6779 u16 16) u80 80),Z1347,Z1347⟩,(R u124 (R u108 Z2274 108) 124),Z3382⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6146,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u49 Z2490 49),Z3735⟩,⟨⟨Z883,(R (R Z6330 u16 16) u80 80),Z883,Z883⟩,Z1818,(R u124 Z2668 124),Z4752⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5317,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z6560,Z1114,Z1114⟩,Z2045,(R u124 Z3093 124)⟩,⟨⟨Z284,(R Z6028 u64 64),Z284,Z284⟩,⟨Z1380,(R Z6847 u64 64),Z1380,Z1380⟩,(R u109 Z2319 109),Z3491⟩,⟨⟨Z503,Z6194,Z503,Z503⟩,⟨(R u29 Z1565 29),(R (R Z7463 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2526 49),Z3795⟩,⟨⟨(R Z932 u81 81),Z6378,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1850,(R (R Z2781 u120 120) u126 126),Z4849⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5414 u56 56) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1192 87),(R Z6600 u64 64),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u109 Z2121 109),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z300,Z6064,Z300,Z300⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z7015 u64 64),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u62 (R u45 Z2337 45) 62),Z3555⟩,⟨⟨Z554,Z6242,Z554,Z554⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z7501 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2558 113),Z3850⟩,⟨⟨Z989,Z6428,Z989,Z989⟩,(R u45 (R u39 Z1885 39) 45),(R u113 Z2928 113),(R (R Z4941 u12 12) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z5734 u56 56) u120 120),Z174,Z174⟩,⟨(R u93 Z1286 93),(R Z6672 u64 64),(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2204,Z3326⟩,⟨⟨Z357,Z6106,Z357,Z357⟩,⟨(R u93 Z1487 93),(R (R Z7398 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3641⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6292 u64 64),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1756,Z7706,Z1756,Z1756⟩,(R u113 Z2612 113),Z3880⟩,⟨⟨Z1005,(R Z6464 u88 88),Z1005,Z1005⟩,Z1963,Z3011,(R (R Z4996 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5011 u12 12) u76 76),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1017,(R Z6480 u88 88),Z1017,Z1017⟩,Z1971,(R Z3022 u60 60)⟩,⟨⟨Z186,Z5954,Z186,Z186⟩,⟨Z1307,Z6692,Z1307,Z1307⟩,(R Z2211 u44 44),Z3335⟩,⟨⟨Z366,Z6120,Z366,Z366⟩,⟨(R u93 Z1492 93),(R (R Z7409 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2420 109),Z3671⟩,⟨⟨(R Z718 u80 80),(R (R (R Z6304 u16 16) u80 80) u88 88),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1763 u97 97),(R Z7786 u64 64),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2617 113),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5093,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 (R u87 Z1070 87) 93),(R Z6532 u64 64),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,(R u39 Z1998 39),(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨Z262,Z5994,Z262,Z262⟩,⟨Z1354,(R (R Z6784 u16 16) u80 80),Z1354,Z1354⟩,(R u124 (R u108 Z2285 108) 124),Z3452⟩,⟨⟨(R u65 Z447 65),Z6158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u113 Z2506 113),Z3759⟩,⟨⟨Z920,(R (R Z6341 u16 16) u80 80),Z920,Z920⟩,Z1825,(R u113 Z2708 113),Z4774⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5343,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,Z6570,Z1140,Z1140⟩,(R (R Z2077 u103 103) u120 120),(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z289,Z6038,Z289,Z289⟩,⟨Z1395,(R (R Z6932 u16 16) u80 80),Z1395,Z1395⟩,(R u109 Z2324 109),Z3500⟩,⟨⟨(R Z508 u76 76),Z6204,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1582 93),(R (R Z7477 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2531 49),Z3811⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R Z6402 u88 88),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,Z1856,(R (R Z2786 u120 120) u126 126),(R (R Z4904 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5469 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z6616,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,Z2146,Z3263⟩,⟨⟨Z328,Z6078,Z328,Z328⟩,⟨(R u124 Z1448 124),(R (R Z7080 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u109 Z2360 109),Z3591⟩,⟨⟨(R Z560 u76 76),Z6254,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1712,(R Z7567 u88 88),Z1712,Z1712⟩,(R u49 Z2579 49),Z3857⟩,⟨⟨Z994,Z6440,Z994,Z994⟩,Z1936,(R u62 Z2953 62),(R (R Z4953 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z5025 u12 12) u56 56) u76 76) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1024,Z6496,Z1024,Z1024⟩,Z1975,(R u124 Z3028 124)⟩,⟨⟨(R Z191 u76 76),Z5968,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1327,Z6704,Z1327,Z1327⟩,(R u108 Z2223 108),Z3352⟩,⟨⟨Z383,Z6128,Z383,Z383⟩,⟨(R u93 Z1496 93),(R (R Z7415 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3680⟩,⟨⟨Z722,(R (R Z6312 u16 16) u80 80),Z722,Z722⟩,⟨(R u39 Z1783 39),(R Z7817 u64 64),(R u39 Z1783 39),(R u39 Z1783 39)⟩,(R (R Z2650 u56 56) u60 60),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5158,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z6540,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,(R u39 Z2031 39),(R u124 Z3085 124)⟩,⟨⟨Z270,Z6006,Z270,Z270⟩,⟨Z1358,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1358,Z1358⟩,(R (R u45 Z2312 45) u61 61),Z3460⟩,⟨⟨Z476,(R (R Z6176 u16 16) u80 80),Z476,Z476⟩,⟨(R u93 Z1529 93),(R (R Z7451 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2512 113),Z3765⟩,⟨⟨Z924,(R (R (R Z6348 u16 16) u64 64) u80 80),Z924,Z924⟩,Z1834,Z2734,Z4790⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5375,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z6584,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R Z2081 u103 103) u120 120),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z293,Z6050,Z293,Z293⟩,⟨Z1410,(R (R Z6944 u16 16) u80 80),Z1410,Z1410⟩,(R u45 Z2330 45),Z3506⟩,⟨⟨Z512,Z6220,Z512,Z512⟩,⟨(R u93 Z1592 93),(R (R Z7484 u16 16) u80 80),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2551 113),Z3818⟩,⟨⟨(R u87 Z967 87),Z6410,(R u87 Z967 87),(R u87 Z967 87)⟩,Z1860,(R u87 Z2828 87),(R (R Z4909 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5592,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1215,Z6624,Z1215,Z1215⟩,(R u108 Z2173 108),(R u124 Z3309 124)⟩,⟨⟨(R u87 Z334 87),Z6086,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R Z1460 u76 76),(R (R Z7194 u16 16) u80 80),(R Z1460 u76 76),(R Z1460 u76 76)⟩,(R u45 Z2383 45),Z3618⟩,⟨⟨Z618,Z6262,Z618,Z618⟩,⟨(R Z1733 u33 33),(R Z7635 u88 88),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R u49 Z2589 49),Z3873⟩,⟨⟨Z998,(R Z6450 u88 88),Z998,Z998⟩,Z1945,(R u124 Z2976 124),(R (R Z4960 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R (R Z5043 u12 12) u56 56) u76 76) u120 120),Z35,Z35⟩,⟨Z1031,Z6504,Z1031,Z1031⟩,(R u39 Z1984 39),(R u124 Z3032 124)⟩,⟨⟨(R u1 Z201 1),Z5978,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1341,(R Z6730 u64 64),Z1341,Z1341⟩,(R u108 Z2269 108),Z3373⟩,⟨⟨(R Z402 u88 88),Z6136,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1501 29),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u108 Z2472 108),Z3715⟩,⟨⟨(R Z773 u80 80),(R (R Z6320 u16 16) u80 80),(R Z773 u80 80),(R Z773 u80 80)⟩,(R (R Z1814 u97 97) u103 103),(R (R Z2654 u56 56) u60 60),(R (R (R (R Z4747 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5213,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z6554,Z1107,Z1107⟩,(R u39 Z2037 39),(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z281,Z6016,Z281,Z281⟩,⟨Z1369,(R Z6818 u88 88),Z1369,Z1369⟩,(R u109 Z2316 109),Z3465⟩,⟨⟨Z492,(R Z6186 u88 88),Z492,Z492⟩,⟨(R u29 Z1554 29),(R (R Z7459 u16 16) u80 80),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49),Z3774⟩,⟨⟨Z929,Z6362,Z929,Z929⟩,Z1847,(R Z2757 u56 56),Z4803⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5386 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1187 87),Z6592,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 Z2110 109),(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z297,Z6058,Z297,Z297⟩,⟨Z1414,(R (R Z6981 u64 64) u88 88),Z1414,Z1414⟩,(R u45 Z2334 45),Z3547⟩,⟨⟨(R Z536 u12 12),(R Z6232 u64 64),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1627 u16 16),(R Z7489 u88 88),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2555 113),Z3843⟩,⟨⟨(R u87 Z980 87),Z6418,(R u87 Z980 87),(R u87 Z980 87)⟩,(R u108 Z1864 108),(R u49 Z2895 49),(R (R (R (R Z4917 u12 12) u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5634 u56 56) u120 120),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u29 Z1255 29),Z6660,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2182,Z3319⟩,⟨⟨Z353,Z6094,Z353,Z353⟩,⟨(R u93 Z1484 93),(R (R Z7299 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 (R u39 Z2393 39) 45),Z3633⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z6280,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1749,(R Z7662 u88 88),Z1749,Z1749⟩,(R u113 Z2603 113),Z3877⟩,⟨⟨Z1002,(R Z6458 u88 88),Z1002,Z1002⟩,Z1957,Z2992,(R (R (R (R Z4987 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5069 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z6518,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u39 Z1993 39),Z3038⟩,⟨⟨Z247,Z5986,Z247,Z247⟩,⟨Z1348,(R (R Z6780 u16 16) u80 80),Z1348,Z1348⟩,(R u124 (R u108 Z2276 108) 124),Z3417⟩,⟨⟨(R u1 Z408 1),Z6148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1505 29),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2495 49),Z3737⟩,⟨⟨(R Z905 u17 17),(R (R Z6332 u16 16) u80 80),(R Z905 u17 17),(R Z905 u17 17)⟩,Z1819,(R u124 Z2669 124),Z4755⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z6562,Z1119,Z1119⟩,Z2048,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z285,Z6030,Z285,Z285⟩,⟨Z1383,(R Z6855 u64 64),Z1383,Z1383⟩,(R u109 Z2320 109),Z3493⟩,⟨⟨Z504,Z6196,Z504,Z504⟩,⟨(R u29 Z1566 29),(R (R Z7465 u16 16) u80 80),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2527 49),Z3797⟩,⟨⟨(R Z933 u81 81),Z6382,(R Z933 u81 81),(R Z933 u81 81)⟩,Z1851,(R (R Z2782 u120 120) u126 126),(R (R Z4855 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5434,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1193 87),Z6606,(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u109 Z2122 109),Z3242⟩,⟨⟨(R u39 Z309 39),Z6066,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1440,(R (R (R Z7070 u16 16) u80 80) u88 88),Z1440,Z1440⟩,(R u45 Z2338 45),Z3575⟩,⟨⟨Z555,Z6244,Z555,Z555⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z7506 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2575,Z3852⟩,⟨⟨Z990,Z6432,Z990,Z990⟩,(R u109 Z1905 109),(R u113 Z2933 113),(R (R Z4942 u12 12) u76 76)⟩⟩,⟨⟨⟨Z177,(R (R Z5757 u56 56) u120 120),Z177,Z177⟩,⟨(R u93 Z1287 93),Z6676,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2205,Z3327⟩,⟨⟨Z359,Z6108,Z359,Z359⟩,⟨(R u93 Z1488 93),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 (R u39 Z2397 39) 45),Z3642⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z6294 u16 16) u80 80),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1759 u97 97),(R Z7711 u64 64),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u113 Z2613 113),Z3881⟩,⟨⟨Z1006,(R Z6470 u88 88),Z1006,Z1006⟩,Z1965,Z3012,(R (R (R (R Z4998 u12 12) u56 56) u76 76) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23047 ok23047)
