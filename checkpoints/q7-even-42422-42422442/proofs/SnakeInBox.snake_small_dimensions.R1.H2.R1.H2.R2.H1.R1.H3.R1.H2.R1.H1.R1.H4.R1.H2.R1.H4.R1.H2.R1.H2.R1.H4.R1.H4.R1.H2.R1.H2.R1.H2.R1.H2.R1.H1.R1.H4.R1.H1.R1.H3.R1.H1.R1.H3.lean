import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s24642 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962102112286) (lf 57349) (lf 57349)) (node (lf 127555698213000) (lf 8264961094718503436332) (lf 127555698213000) (lf 127555698213000)) (node (lf 1044945627757707400) (lf 738665111048454152) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856913457)) (node (node (lf 13355901063) (lf 123151745450051) (lf 13355901063) (lf 13355901063)) (node (lf 16308953267) (lf 8265042165009354391606) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 1153056754604359702) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 860217)) (node (node (lf 1204243) (lf 963875883037933632) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 140754333794312) (lf 12953526455) (lf 12953526455)) (node (lf 140752589668572) (lf 1099008059235991600) (lf 140752589668572) (lf 140752589668572)) (lf 3162407)) (node (node (lf 101165338640532) (lf 7379562404179991855128) (lf 101165338640532) (lf 101165338640532)) (node (lf 140750441906360) (lf 138001863180336) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040911015) (lf 9076897093423981297774) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 1335431) (lf 1080958479508570156) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 1144008871808499756) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947084) (lf 8707745983091911983112) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140753663525096)) (node (node (lf 10268844169) (lf 900803498022076440) (lf 10268844169) (lf 10268844169)) (node (lf 103916265447589) (lf 918839882737614912) (lf 103916265447589) (lf 103916265447589)) (node (lf 696393) (lf 882795692287361060) (lf 696393) (lf 696393)) (lf 141304358953151)) (node (node (lf 810731505810817156) (lf 123154966773844) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1548459) (lf 1130512367651176462) (lf 1548459) (lf 1548459)) (node (lf 1925351) (lf 140749837041720) (lf 1925351) (lf 1925351)) (lf 3424565)) (node (node (lf 6510092313) (lf 1008889885857841176) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115943859833552900) (lf 1130534360702631992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16040960235) (lf 3359103))) (node (node (node (lf 2483200005) (lf 1080962877555081268) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 8265006131814288850990) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845455) (lf 738667310071709708) (lf 16040845455) (lf 16040845455)) (lf 134706416615604)) (node (node (lf 112709673787531) (lf 123154966773790) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424767508503) (lf 1144024264971288648) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 140748628820006) (lf 1827027) (lf 1827027)) (lf 3162371)) (node (node (lf 118209782145171) (lf 83568521101336) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559213) (lf 1130504671606538262) (lf 12953559213) (lf 12953559213)) (node (lf 7315693637) (lf 1098986069003206724) (lf 7315693637) (lf 7315693637)) (lf 3293509)) (node (node (lf 12148056197) (lf 98961684070430) (lf 12148056197) (lf 12148056197)) (node (lf 13490512007) (lf 1130537660177088582) (lf 13490512007) (lf 13490512007)) (lf 130307497500845) (lf 105564056191040))) (node (node (node (lf 2617319431) (lf 1008913531800387648) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 8265006135112823734324) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 9003074038853966594068) (lf 14430134419) (lf 14430134419)) (lf 140204310192311)) (node (node (lf 1215997190170861578) (lf 1008901983707070510) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 9076653869361651925142) (lf 8855446079352376918102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810637) (lf 107757508788272) (lf 1810637) (lf 1810637)) (lf 3162383)) (node (node (lf 3825410071) (lf 7379481339386699038744) (lf 3825410071) (lf 3825410071)) (node (lf 12953575607) (lf 1130533259848810532) (lf 12953575607) (lf 12953575607)) (node (lf 1892455) (lf 1099008059235991632) (lf 1892455) (lf 1892455)) (lf 3277145)) (node (node (lf 100617059360903) (lf 117653516222494) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436416069) (lf 1130537662727225452) (lf 5436416069) (lf 5436416069)) (lf 132507192090799) (lf 783715955561054232)))) (node (node (node (node (lf 548869) (lf 123156241842206) (lf 548869) (lf 548869)) (node (lf 11745468587) (lf 900814489111822380) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 747672310303211528) (lf 15772262603) (lf 15772262603)) (lf 62129722499121)) (node (node (lf 9740205143286557491204) (lf 1008923970718318659) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 31339638579237) (lf 1008906378532257846) (lf 31339638579237) (lf 31339638579237)) (node (lf 1108007568553853078) (lf 882795691481890852) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056427)) (node (node (lf 14161191059) (lf 918844284810657864) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703129) (lf 1130531059214909452) (lf 106115288703129) (lf 106115288703129)) (node (lf 876645) (lf 140753461166128) (lf 876645) (lf 876645)) (lf 3309863)) (node (node (lf 12684796045) (lf 8265006119719660945432) (lf 12684796045) (lf 12684796045)) (node (lf 680003) (lf 129749620228123) (lf 680003) (lf 680003)) (lf 1908841) (lf 3252619))) (node (node (node (lf 1597579) (lf 819750800632234030) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307651620) (lf 9372026947921477763116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886822541) (lf 8560181037701221892104) (lf 130305886822541) (lf 130305886822541)) (lf 16443662515)) (node (node (lf 7379382255801213173892) (lf 1008889889079164952) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 134702591025301) (lf 1008911876090396736) (lf 134702591025301) (lf 134702591025301)) (node (lf 794649) (lf 1062939679261327396) (lf 794649) (lf 794649)) (lf 9445881521099197104318)) (node (node (lf 47830836387863) (lf 1080981567977685078) (lf 47830836387863) (lf 47830836387863)) (node (lf 2056383) (lf 1130537656418992142) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 1153051259327840312) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 303139) (lf 9371909843336049639448) (lf 303139) (lf 303139)) (node (lf 918844288368394372) (lf 1130512371275055172) (lf 918844288368394372) (lf 918844288368394372)) (lf 1941613) (lf 3473791))) (node (node (node (lf 10000343173) (lf 900819991971561526) (lf 10000343173) (lf 10000343173)) (node (lf 61026049777679) (lf 8855337970971087274030) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 8707691942095406694412) (lf 130856783528078) (lf 130856783528078)) (lf 8523800691)) (node (node (lf 112709673787525) (lf 810742500590780460) (lf 112709673787525) (lf 112709673787525)) (node (lf 93696104703966975552176150) (lf 9372026963314640552008) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056403) (lf 9003074048749571244070) (lf 2056403) (lf 2056403)) (lf 3227907)) (node (node (lf 963870386017198226) (lf 6641602569237720039448) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1548461) (lf 1130531059885998102) (lf 1548461) (lf 1548461)) (node (lf 6778560549) (lf 9076861041537218084932) (lf 6778560549) (lf 6778560549)) (lf 3227975)) (node (node (lf 125906229502117) (lf 1008906378532012062) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 138004547862608) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1067481769849749676) (lf 112159850332195))) (node (node (node (lf 4764852231) (lf 963880284506996808) (lf 4764852231) (lf 4764852231)) (node (lf 62126769446957) (lf 9371846808334429126708) (lf 62126769446957) (lf 62126769446957)) (node (lf 64327135043605) (lf 7305658333195195957270) (lf 64327135043605) (lf 64327135043605)) (lf 1112522164304265398)) (node (node (lf 96216999387271) (lf 98965710864436) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515577) (lf 1130493675550572552) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 1098987168514752560) (lf 6376054815) (lf 6376054815)) (lf 3162391)) (node (node (lf 1677893641) (lf 7527082313574408159256) (lf 1677893641) (lf 1677893641)) (node (lf 17114325175) (lf 137999849750566) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 140753863868496) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 11208532105) (lf 1080987063388209182) (lf 11208532105) (lf 11208532105)) (node (lf 4899512329) (lf 1130537662861443182) (lf 4899512329) (lf 4899512329)) (lf 140203907735727) (lf 900809545872900120)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810742501865848876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772016811) (lf 9371846803936382615596) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1062924286098276360) (lf 1679437) (lf 1679437)) (lf 13577312604388730732592)) (node (node (lf 1188989885655097348) (lf 1144037463741677664) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 64325255864357) (lf 9371909859828724056118) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839167513) (lf 1062939679261065252) (lf 5839167513) (lf 5839167513)) (lf 208914457788476)) (node (node (lf 10182981044251920580612) (lf 1080973871396290632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 499763) (lf 1130537656284774412) (lf 499763) (lf 499763)) (node (lf 843843) (lf 7305793459875714990136) (lf 843843) (lf 843843)) (lf 3359023)) (node (node (lf 14765490324) (lf 7896107267041817853976) (lf 14765490324) (lf 14765490324)) (node (lf 1728707) (lf 138005084799024) (lf 1728707) (lf 1728707)) (lf 15638257865) (lf 3219847))) (node (node (node (lf 1089541) (lf 1080959579020197934) (lf 1089541) (lf 1089541)) (node (lf 130303739076749) (lf 8264952088618760306734) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1071931485487497224) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2007157)) (node (node (lf 9597722763) (lf 95667175669790) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759956) (lf 8855401031261475225664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 761883) (lf 140748494864420) (lf 761883) (lf 761883)) (lf 141304358772929)) (node (node (lf 84023517438318590189256710) (lf 1144046256412147824) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1126004373065187498) (lf 1130511268542185492) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1990819) (lf 891820483728162884) (lf 1990819) (lf 1990819)) (lf 3375425)) (node (node (lf 1400995) (lf 94563637493790) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 1130534361507938372) (lf 1630279) (lf 1630279)) (lf 7315497005) (lf 107212585435160))) (node (node (node (lf 11074117765) (lf 1008913531129298998) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 1080959575597416494) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843418185) (lf 738668409583337486) (lf 62127843418185) (lf 62127843418185)) (lf 8523800631)) (node (node (lf 11610988677) (lf 94567664353324) (lf 11610988677) (lf 11610988677)) (node (lf 135802102669463) (lf 8265105227498765598796) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 9076897053841562697766) (lf 6510321749) (lf 6510321749)) (lf 3547567)) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 1253401) (lf 1253401)) (node (lf 4362592287) (lf 1130538756467507222) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 1071965570347958342) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 10846928735012479320070) (lf 105558753935390) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 17181925456) (lf 57729259987013) (lf 57729259987013)) (lf 69826572574767) (lf 123156242235488))) (node (node (node (lf 9597689991) (lf 1080973874818842696) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154990) (lf 8855446060660679245876) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 5839052823) (lf 828744800177422358) (lf 5839052823) (lf 5839052823)) (lf 974965)) (node (node (lf 11745222791) (lf 900819990696493110) (lf 11745222791) (lf 11745222791)) (node (lf 4362543159) (lf 1130511267736879112) (lf 4362543159) (lf 4362543159)) (node (lf 17114603743) (lf 130849266335792) (lf 17114603743) (lf 17114603743)) (lf 3211553)) (node (node (lf 466969) (lf 9371756720948718764056) (lf 466969) (lf 466969)) (node (lf 4362543153) (lf 137999850012710) (lf 4362543153) (lf 4362543153)) (node (lf 7986798631) (lf 1153051262549065832) (lf 7986798631) (lf 7986798631)) (lf 3178857)) (node (node (lf 15637733513) (lf 8855220876281263800364) (lf 15637733513) (lf 15637733513)) (node (lf 57729796874249) (lf 140754334679156) (lf 57729796874249) (lf 57729796874249)) (lf 16040911023) (lf 1008889885857701912)))) (node (node (node (node (lf 1335429) (lf 918828892922937388) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 8855355984270085161004) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928820162573) (lf 9002839845076273135624) (lf 59928820162573) (lf 59928820162573)) (lf 141303419347177)) (node (node (lf 13490004103) (lf 783709907710230552) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025196665124454420) (lf 900825484228100160) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 712729) (lf 140748494602276) (lf 712729) (lf 712729)) (lf 1720444884563509310)) (node (node (lf 12147925139) (lf 1008918476381487180) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 1130494775464869902) (lf 417835) (lf 417835)) (node (lf 1925349) (lf 891813886658396216) (lf 1925349) (lf 1925349)) (lf 3244337)) (node (node (lf 86441664369572064459407374) (lf 918817892505059352) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681115943860034904130) (lf 1130512370469748792) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16175145161) (lf 3441021))) (node (node (node (lf 4630585349) (lf 98966985932852) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 8264961095818015064110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681615) (lf 9076861008551869251592) (lf 16040681615) (lf 16040681615)) (lf 7852433461)) (node (node (lf 909820592747806859) (lf 109960827043870) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1499191) (lf 8265060189303468556360) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 1153051257985663012) (lf 1827037) (lf 1827037)) (lf 141304291655872)) (node (node (lf 118207768879251) (lf 819738698689265688) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074925) (lf 1130534358286712852) (lf 4094074925) (lf 4094074925)) (node (lf 7852597349) (lf 1153030369411907652) (lf 7852597349) (lf 7852597349)) (lf 3178821)) (node (node (lf 10773348927598900822020) (lf 95663149137950) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 138001997496390) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 130307900154029) (lf 94567664214060))) (node (node (node (lf 13221798021) (lf 900827140743299136) (lf 13221798021) (lf 13221798021)) (node (lf 855780147877691534) (lf 7379517383576880857140) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513271053890756684) (lf 9076861011850404134926) (lf 1513271053890756684) (lf 1513271053890756684)) (lf 140204310421687)) (node (node (lf 7527046280383705464964) (lf 864786795630952494) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802505322663) (lf 1008923970718318676) (lf 135802505322663) (lf 135802505322663)) (node (lf 761941) (lf 101160438923312) (lf 761941) (lf 761941)) (lf 3260681)) (node (node (lf 3825410071) (lf 8855211858086892765208) (lf 3825410071) (lf 3825410071)) (node (lf 8523341879) (lf 1130511269615927332) (lf 8523341879) (lf 8523341879)) (node (lf 16443547845) (lf 9076861042636729712710) (lf 16443547845) (lf 16443547845)) (lf 3293521)) (node (node (lf 12282355879) (lf 112155823800350) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453641) (lf 1130538761970434152) (lf 44535120453641) (lf 44535120453641)) (lf 13503584177088541573166) (lf 131954482741360))) (node (node (node (lf 10134610055) (lf 1008918477656555596) (lf 10134610055) (lf 10134610055)) (node (lf 12282405043) (lf 7896071254737473241142) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 140747555340310) (lf 118211661586583) (lf 118211661586583)) (lf 974905)) (node (node (lf 79724123619464) (lf 1008906381753581622) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543129) (lf 1130533257969762312) (lf 4362543129) (lf 4362543129)) (node (lf 1843297) (lf 1062977062656868400) (lf 1843297) (lf 1843297)) (lf 3227941)) (node (node (lf 101715094462601) (lf 7896026202248525037592) (lf 101715094462601) (lf 101715094462601)) (node (lf 1153027620231151800) (lf 1130537658029604902) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257863) (lf 1153052362329145452) (lf 15638257863) (lf 15638257863)) (lf 3342697)) (node (node (lf 15637880969) (lf 7084369473998944649260) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 639585919246123016) (lf 128106595147913) (lf 128106595147913)) (lf 62129856946281) (lf 95668450738206))))) (node (node (node (node (node (lf 90117) (lf 109964249595934) (lf 90117) (lf 90117)) (node (lf 127555698196616) (lf 864785692092792876) (lf 127555698196616) (lf 127555698196616)) (node (lf 127556839325832) (lf 9002749773083725561864) (lf 127556839325832) (lf 127556839325832)) (lf 62129856716849)) (node (node (lf 13356032135) (lf 123158389325908) (lf 13356032135) (lf 13356032135)) (node (lf 16308920467) (lf 8855337975369133785142) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 747687701318516772) (lf 999917328870719638) (lf 999917328870719638)) (lf 1693418338862825528)) (node (node (lf 1543675923) (lf 1008911879311720512) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719513) (lf 1130493675819008012) (lf 106115288719513) (lf 106115288719513)) (node (lf 17181712606) (lf 1108015258624950320) (lf 17181712606) (lf 17181712606)) (lf 3211559)) (node (node (lf 101165338640520) (lf 7527136356769936703512) (lf 101165338640520) (lf 101165338640520)) (node (lf 565315) (lf 138001997414448) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1153055660998295662) (lf 16577781959) (lf 16577781959)) (lf 3342703))) (node (node (node (lf 1597575) (lf 1144008874291871788) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 8265105209906579554348) (lf 33538393350157) (lf 33538393350157)) (node (lf 112713566560397) (lf 9002893888271801679880) (lf 112713566560397) (lf 112713566560397)) (lf 1990771)) (node (node (lf 110511187435657) (lf 918817896531591192) (lf 110511187435657) (lf 110511187435657)) (node (lf 103916265447573) (lf 7896125303430559924288) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704851481) (lf 891802891542118436) (lf 5704851481) (lf 5704851481)) (lf 9445881521099734106334)) (node (node (lf 1237015) (lf 131951059927124) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 137998239399950) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 9003056044246666379320) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 158333969612824) (lf 1080947480969510936) (lf 158333969612824) (lf 158333969612824)) (node (lf 125907840344261) (lf 1130537659237564472) (lf 125907840344261) (lf 125907840344261)) (lf 15906726059) (lf 3383707))) (node (node (node (lf 4630683653) (lf 1144013272338382900) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 7527172397661583638574) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783528134) (lf 76971183046668) (lf 130856783528134) (lf 130856783528134)) (lf 134706416615604)) (node (node (lf 11610988683) (lf 131951059927070) (lf 11610988683) (lf 11610988683)) (node (lf 65424633159703) (lf 8265105225299742343240) (lf 65424633159703) (lf 65424633159703)) (node (lf 1827019) (lf 882796791798988838) (lf 1827019) (lf 1827019)) (lf 3187075)) (node (node (lf 118209782145159) (lf 963853888912605208) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581245) (lf 1130511268676403222) (lf 1581245) (lf 1581245)) (node (lf 7315693605) (lf 1107993268392165444) (lf 7315693605) (lf 7315693605)) (lf 3342661)) (node (node (lf 15369412773) (lf 1008905279020367902) (lf 15369412773) (lf 15369412773)) (node (lf 127008023060679) (lf 1130538759688732742) (lf 127008023060679) (lf 127008023060679)) (lf 1080994218402152652) (lf 107215269789760))) (node (node (node (lf 4764803079) (lf 1080969474624847936) (lf 4764803079) (lf 4764803079)) (node (lf 35737416622125) (lf 900818887158333492) (lf 35737416622125) (lf 35737416622125)) (node (lf 7852433477) (lf 9076861015148939018260) (lf 7852433477) (lf 7852433477)) (lf 1144050111280365782)) (node (node (lf 1215997190170861574) (lf 1080959577745129518) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 9076626847213796245654) (lf 9371954913417183887446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 1062957271447273520) (lf 8523620447) (lf 8523620447)) (lf 3244303)) (node (node (lf 1677893641) (lf 783709903683698712) (lf 1677893641) (lf 1677893641)) (node (lf 12953575599) (lf 1130534359360454692) (lf 12953575599) (lf 12953575599)) (node (lf 7449944167) (lf 1108015258624950352) (lf 7449944167) (lf 7449944167)) (lf 3359067)) (node (node (lf 127005875364007) (lf 123151745450014) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874309) (lf 1108015258624950299) (lf 57729796874309) (lf 57729796874309)) (lf 16175194343) (lf 819744752580083736)))) (node (node (node (node (lf 90119) (lf 123158389325854) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 7896107278036934131756) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 882780298319101960) (lf 13758980235) (lf 13758980235)) (lf 62129454063665)) (node (node (lf 1188989884648439812) (lf 1008923977362178134) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864371) (lf 1080963973643927606) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798001593970114710) (lf 891802890870849572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 208914994790492)) (node (node (lf 945853788350218387) (lf 109960827142216) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12416622745) (lf 1130533258238197772) (lf 12416622745) (lf 12416622745)) (node (lf 827459) (lf 1108019656671526960) (lf 827459) (lf 827459)) (lf 3326247)) (node (node (lf 14832279693) (lf 9371810764144247308312) (lf 14832279693) (lf 14832279693)) (node (lf 1614019) (lf 138004547862576) (lf 1614019) (lf 1614019)) (lf 7584161865) (lf 3424633))) (node (node (node (lf 1335443) (lf 864786796906020910) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 7379508373079091216430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464516) (lf 9002902895471056437256) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577880275)) (node (node (lf 1138699) (lf 1080947483117223960) (lf 1138699) (lf 1138699)) (node (lf 134702322458773) (lf 1080969471202066496) (lf 134702322458773) (lf 134702322458773)) (node (lf 598041) (lf 1071946878650286116) (lf 598041) (lf 598041)) (lf 9408965512754617893054)) (node (node (lf 47832447000599) (lf 1144031962760986710) (lf 47832447000599) (lf 47832447000599)) (node (lf 1466539) (lf 1130538755930636302) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 9003083065844430651448) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 319523) (lf 8855446045267516456984) (lf 319523) (lf 319523)) (node (lf 8412634141899923931268) (lf 138001863278660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7584194637) (lf 3506559))) (node (node (node (lf 11074084997) (lf 900819985864613942) (lf 11074084997) (lf 11074084997)) (node (lf 91276186993368266130636814) (lf 9371846805035894243374) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783495310) (lf 1062926485121794060) (lf 130856783495310) (lf 130856783495310)) (lf 7986896951)) (node (node (lf 11611021453) (lf 864785696119324716) (lf 11611021453) (lf 11611021453)) (node (lf 93696104730989123407757334) (lf 963882476215369804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 9076861025044543668262) (lf 2056395) (lf 2056395)) (lf 3350935)) (node (node (lf 7896026202252887867526) (lf 6715389545532692463640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 1130533258909286422) (lf 1564735) (lf 1564735)) (node (lf 15906709733) (lf 9003083072441500418116) (lf 15906709733) (lf 15906709733)) (lf 3293511)) (node (node (lf 125906229436549) (lf 1080963973643681822) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 138004682096720) (lf 1646665) (lf 1646665)) (lf 1080994217999302828) (lf 112161125957708))) (node (node (node (lf 2617434119) (lf 1008916278633300040) (lf 2617434119) (lf 2617434119)) (node (lf 1369129474381430828) (lf 8265060178308352278580) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726246480931749908) (lf 1098960780235505686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1144050110474928310)) (node (node (lf 9731956871) (lf 963869285968166964) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558581) (lf 1130494775062216712) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 140750776483888) (lf 8523603999) (lf 8523603999)) (lf 3277079)) (node (node (lf 3825410069) (lf 810731501447970840) (lf 3825410069) (lf 3825410069)) (node (lf 17114325167) (lf 1130504672680280102) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 140753998102608) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 15637733541) (lf 1144037459110920222) (lf 15637733541) (lf 15637733541)) (node (lf 57729259970569) (lf 1130538762373087342) (lf 57729259970569) (lf 57729259970569)) (lf 16175194287) (lf 900827138058944536)))) (node (node (node (node (lf 1106053) (lf 819749701120606252) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 918828887621337132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 1071931485487235080) (lf 44535388921869) (lf 44535388921869)) (lf 132507192107241)) (node (node (lf 84122371432583) (lf 1144046257687216240) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987297813) (lf 8855446061760190873654) (lf 64324987297813) (lf 64324987297813)) (node (lf 794711) (lf 1071946878650023972) (lf 794711) (lf 794711)) (lf 1711431637323710524)) (node (node (lf 83418980840614172431630340) (lf 1144024266179592264) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499739) (lf 1130538755796418572) (lf 499739) (lf 499739)) (node (lf 876579) (lf 882806687403638840) (lf 876579) (lf 876579)) (lf 3457327)) (node (node (lf 14765490316) (lf 8265042148516679974936) (lf 14765490316) (lf 14765490316)) (node (lf 1613893) (lf 138005219033136) (lf 1613893) (lf 1613893)) (lf 132506789388489) (lf 3375485))) (node (node (node (lf 872488965) (lf 1144009973803499566) (lf 872488965) (lf 872488965)) (node (lf 846771849111306380) (lf 7084369475098456277038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097415308) (lf 1098953083654373384) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 958549)) (node (node (lf 11476770955) (lf 98965710602270) (lf 11476770955) (lf 11476770955)) (node (lf 9002839869819446395028) (lf 9371909865326282195008) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 778267) (lf 8707908128071660404772) (lf 778267) (lf 778267)) (lf 141303419248833)) (node (node (lf 84023517546404981246148614) (lf 774702701744472088) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4362575925) (lf 1130512368053829652) (lf 4362575925) (lf 4362575925)) (node (lf 8929278100447367282850) (lf 8560181070686570725444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 1466531) (lf 963864884028997662) (lf 1466531) (lf 1466531)) (node (lf 12027736550504451858498) (lf 1130537660042870852) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 110016382146554406048989228) (lf 10939924510))) (node (node (node (lf 13221601413) (lf 1144014371850010678) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 8265105211006091182126) (lf 131403384971407) (lf 131403384971407)) (node (lf 62128917192781) (lf 1153012773601722382) (lf 62128917192781) (lf 62128917192781)) (lf 7986667575)) (node (node (lf 13758472325) (lf 963864887921655852) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 8855446073854818779212) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 1153055656166457382) (lf 6510321741) (lf 6510321741)) (lf 3178761)) (node (node (lf 31337759301653) (lf 774702704428941336) (lf 31337759301653) (lf 31337759301653)) (node (lf 8523358271) (lf 140754333909014) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 1098987168514834502) (lf 16443613413) (lf 16443613413)) (lf 3490125)) (node (node (lf 10847144912193109418018) (lf 1008911876090232862) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 1130533264412213352) (lf 40136939708425) (lf 40136939708425)) (lf 13503584177088541573222) (lf 123154966773827))) (node (node (node (lf 10134560903) (lf 1144024267454660680) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154988) (lf 9371954894725486215220) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 7986667543) (lf 8707691947592964833302) (lf 7986667543) (lf 7986667543)) (lf 7986913337)) (node (node (lf 783705509597364358) (lf 918834389206007862) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 3825655833) (lf 1130512367248523272) (lf 3825655833) (lf 3825655833)) (node (lf 1827031) (lf 134148203872304) (lf 1827031) (lf 1827031)) (lf 3244321)) (node (node (lf 3825410057) (lf 7379517368183718068248) (lf 3825410057) (lf 3825410057)) (node (lf 11806208975238779568176) (lf 1130531060959739942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6912794663) (lf 1153056760107286632) (lf 6912794663) (lf 6912794663)) (lf 3211625)) (node (node (lf 12416491657) (lf 7379508371979579588652) (lf 12416491657) (lf 12416491657)) (node (lf 7047028745) (lf 140754334695542) (lf 7047028745) (lf 7047028745)) (lf 17114718383) (lf 1008913529116033048)))) (node (node (node (node (lf 1597573) (lf 94563637682220) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 9371864818334892130348) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551661581) (lf 7305793433487435923464) (lf 59928551661581) (lf 59928551661581)) (lf 132507124990184)) (node (node (lf 84122371432581) (lf 810731505474502680) (lf 84122371432581) (lf 84122371432581)) (node (lf 93091568025198314593222676) (lf 7896107289032050409536) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510256201) (lf 828752496758816804) (lf 6510256201) (lf 6510256201)) (lf 1720444884026638398)) (node (node (lf 10268876933) (lf 1080976070419546188) (lf 10268876933) (lf 10268876933)) (node (lf 11584834534455200006170) (lf 137998239137806) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1990885) (lf 9002902921859335503928) (lf 1990885) (lf 1990885)) (lf 3309873)) (node (node (lf 4362330137) (lf 8265060162915189489688) (lf 4362330137) (lf 4362330137)) (node (lf 97926090784102505085681668) (lf 138001057972280) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080992019110461640) (lf 3473789))) (node (node (node (lf 1409392645) (lf 98961684193332) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763625100) (lf 9371765740242601426990) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845511) (lf 1153051256106614792) (lf 16040845511) (lf 16040845511)) (lf 16443654372)) (node (node (lf 1155085) (lf 112159850332190) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 8855355999663247949896) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810643) (lf 1153055656032239652) (lf 1810643) (lf 1810643)) (lf 1157564758318907584)) (node (node (lf 100615582834823) (lf 864774695634059288) (lf 100615582834823) (lf 100615582834823)) (node (lf 499765) (lf 1130538756333289492) (lf 499765) (lf 499765)) (node (lf 7047258181) (lf 1044942872669454404) (lf 7047258181) (lf 7047258181)) (lf 3195205)) (node (node (lf 12148121765) (lf 1008901980485435422) (lf 12148121765) (lf 12148121765)) (node (lf 12027736550504384708614) (lf 1130531063107223622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132507057823949) (lf 95668451541038))) (node (node (node (lf 1105927) (lf 918839888039215168) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260774) (lf 8264961099116549947444) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513271053890756680) (lf 1153052356020912142) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 135805995245751)) (node (node (lf 1171471) (lf 900815592649981998) (lf 1171471) (lf 1171471)) (node (lf 135801968320663) (lf 1080987063388209236) (lf 135801968320663) (lf 135801968320663)) (node (lf 761933) (lf 1098979471933243440) (lf 761933) (lf 761933)) (lf 3293449)) (node (node (lf 204823) (lf 9371720692151699734552) (lf 204823) (lf 204823)) (node (lf 4228243487) (lf 1130512369127571492) (lf 4228243487) (lf 4228243487)) (node (lf 16443547813) (lf 1062977062656868432) (lf 16443547813) (lf 16443547813)) (lf 3342673)) (node (node (lf 11745419399) (lf 963882476215304222) (lf 11745419399) (lf 11745419399)) (node (lf 7047028807) (lf 140754334580840) (lf 7047028807) (lf 7047028807)) (lf 13503584177088541540398) (lf 139648916652158))) (node (node (node (lf 11208351879) (lf 1008918479804039244) (lf 11208351879) (lf 11208351879)) (node (lf 12148170899) (lf 8265006136212335362102) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068487) (lf 1153049058022850582) (lf 135804653068487) (lf 135804653068487)) (lf 958569)) (node (node (lf 9731948684) (lf 1080963975791640630) (lf 9731948684) (lf 9731948684)) (node (lf 106115288719541) (lf 1130534357481406472) (lf 106115288719541) (lf 106115288719541)) (node (lf 794719) (lf 1071984262045827120) (lf 794719) (lf 794719)) (lf 3260709)) (node (node (lf 101715094446217) (lf 8264961083723387158552) (lf 101715094446217) (lf 101715094446217)) (node (lf 1153027620231151800) (lf 1130538757541249062) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638257831) (lf 9076897092324469669996) (lf 15638257831) (lf 15638257831)) (lf 3244397)) (node (node (lf 101166211170440) (lf 7379517379178834346028) (lf 101166211170440) (lf 101166211170440)) (node (lf 128106595131529) (lf 6124994647185017716744) (lf 128106595131529) (lf 128106595131529)) (lf 62129856946257) (lf 98966985670686))))) (node (node (node (node (node (lf 155653) (lf 112161125400606) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8265006130714777223212) (lf 1400875) (lf 1400875)) (node (lf 127556839309448) (lf 747672308155727880) (lf 127556839309448) (lf 127556839309448)) (lf 62129722695761)) (node (node (lf 1122313) (lf 131948912214083) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 9371846809433940754486) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 747687703466000420) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2089211)) (node (node (lf 10134659219) (lf 1080969473349779520) (lf 10134659219) (lf 10134659219)) (node (lf 12416639129) (lf 1130512367516958732) (lf 12416639129) (lf 12416639129)) (node (lf 17181712604) (lf 140753326932016) (lf 17181712604) (lf 17181712604)) (lf 3227943)) (node (node (lf 101165338624136) (lf 864774696976515096) (lf 101165338624136) (lf 101165338624136)) (node (lf 581699) (lf 16844980272) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1153056760509939822) (lf 16577781927) (lf 16577781927)) (lf 3457393))) (node (node (node (lf 1204363) (lf 1144008871808360492) (lf 1204363) (lf 1204363)) (node (lf 59926672416781) (lf 8855446056262632734764) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 1153029265873731592) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691)) (node (node (lf 13490069641) (lf 83572548075544) (lf 13490069641) (lf 13490069641)) (node (lf 101716973625493) (lf 8265060184905422045248) (lf 101716973625493) (lf 101716973625493)) (node (lf 696345) (lf 9002902910864219226148) (lf 696345) (lf 696345)) (lf 9445881521099734106302)) (node (node (lf 17044108140563) (lf 139647641436244) (lf 17044108140563) (lf 17044108140563)) (node (lf 1564851) (lf 1130531059349127182) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 9003074058645175894072) (lf 1892547) (lf 1892547)) (lf 3408183)) (node (node (lf 158336117096472) (lf 1143997876692221976) (lf 158336117096472) (lf 158336117096472)) (node (lf 112713432342661) (lf 1130538758749208632) (lf 112713432342661) (lf 112713432342661)) (lf 16040943787) (lf 3408255))) (node (node (node (lf 4630814725) (lf 1144013269854871604) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 900815588623450158) (lf 61026184060943) (lf 61026184060943)) (node (lf 122059348295822) (lf 7231952416195958210572) (lf 122059348295822) (lf 122059348295822)) (lf 16443539636)) (node (node (lf 13758472331) (lf 139647641436190) (lf 13758472331) (lf 13758472331)) (node (lf 93696104730989123407855654) (lf 8855446071655795523656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056415) (lf 891803991053746214) (lf 2056415) (lf 2056415)) (lf 3195139)) (node (node (lf 819738705199775878) (lf 1008889885857398808) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058221) (lf 1130512368188047382) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 140750642348100) (lf 7852564549) (lf 7852564549)) (lf 3162439)) (node (node (lf 15369281669) (lf 918834384642424862) (lf 15369281669) (lf 15369281669)) (node (lf 15503909063) (lf 140754334302278) (lf 15503909063) (lf 15503909063)) (lf 1080994218402152620) (lf 109962102702152))) (node (node (node (lf 1543626759) (lf 918844288233209928) (lf 1543626759) (lf 1543626759)) (node (lf 62125695688749) (lf 8265042163909842763828) (lf 62125695688749) (lf 62125695688749)) (node (lf 5704818709) (lf 738672805482364950) (lf 5704818709) (lf 5704818709)) (lf 1144050111280365750)) (node (node (lf 96216999387275) (lf 864790094165835828) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651826838) (lf 9372026976508780085344) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 1098986069003108400) (lf 6510338079) (lf 6510338079)) (lf 3195157)) (node (node (lf 204821) (lf 8264925054926368129048) (lf 204821) (lf 204821)) (node (lf 17114341567) (lf 1130537657895387172) (lf 17114341567) (lf 17114341567)) (node (lf 7986815079) (lf 140753326932048) (lf 7986815079) (lf 7986815079)) (lf 3473755)) (node (node (lf 8486322024707295297670) (lf 131948912214046) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1130538762238869612) (lf 44535120437257) (lf 44535120437257)) (lf 132507192058031) (lf 864780748853870616)))) (node (node (node (node (lf 155655) (lf 139648916504606) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 8265042159511796252716) (lf 15772000427) (lf 15772000427)) (node (lf 1925323) (lf 891787497708060680) (lf 1925323) (lf 1925323)) (lf 13577312605488510992464)) (node (node (lf 9740205143286557491204) (lf 1080987066810892384) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286629) (lf 8265105215404137693238) (lf 33538930286629) (lf 33538930286629)) (node (lf 6510272597) (lf 90165322580004) (lf 6510272597) (lf 6510272597)) (lf 208914994790460)) (node (node (lf 1220629) (lf 963880281084444744) (lf 1220629) (lf 1220629)) (node (lf 12953526425) (lf 1130534357749841932) (lf 12953526425) (lf 12953526425)) (node (lf 827427) (lf 140753863868464) (lf 827427) (lf 827427)) (lf 3375405)) (node (node (lf 12617678988) (lf 7527172385566955733016) (lf 12617678988) (lf 12617678988)) (node (lf 1630403) (lf 138004682096688) (lf 1630403) (lf 1630403)) (lf 13282160193960349040712) (lf 3449251))) (node (node (node (lf 1597587) (lf 900815593925050414) (lf 1597587) (lf 1597587)) (node (lf 90673421238057828838834188) (lf 7527082325669036064814) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990904631520952460) (lf 1044909887320621064) (lf 990904631520952460) (lf 990904631520952460)) (lf 16577880243)) (node (node (lf 1006739467) (lf 1143997877900525592) (lf 1006739467) (lf 1006739467)) (node (lf 6936804533563976614036) (lf 1144019866924777536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12691792315561036808216) (lf 1098968476817162276) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 141304358904033)) (node (node (lf 47832447049751) (lf 1080987065535823968) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056371) (lf 140754333843470) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 9076897063737167347768) (lf 1925283) (lf 1925283)) (lf 3522875)) (node (node (lf 1351843) (lf 9371954879332323426328) (lf 1351843) (lf 1351843)) (node (lf 1026930679425286276) (lf 1130531062973005892) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 7584194605) (lf 3539327))) (node (node (node (lf 13221568645) (lf 900827140072210486) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122169894) (lf 8265060175009817395246) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770662473870) (lf 9003074034455920082956) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8523800679)) (node (node (lf 13758505101) (lf 900814493138354220) (lf 13758505101) (lf 13758505101)) (node (lf 101717107859607) (lf 1008918473160163404) (lf 101717107859607) (lf 101717107859607)) (node (lf 1126021967398977738) (lf 1153051258119880742) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3449251)) (node (node (lf 963870386017198214) (lf 7084324427007554584600) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4362592311) (lf 1130534358420930582) (lf 4362592311) (lf 4362592311)) (node (lf 16443580645) (lf 1044943972181082182) (lf 16443580645) (lf 16443580645)) (lf 3342663)) (node (node (lf 8412526040113556504708) (lf 900825483422728222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120453701) (lf 138005084799056) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 10939924564))) (node (node (node (lf 4764917767) (lf 1008916274136809539) (lf 4764917767) (lf 4764917767)) (node (lf 11216124835161333678124) (lf 1008905279020630068) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1761367) (lf 140747555078166) (lf 1761367) (lf 1761367)) (lf 9372058511608756486326)) (node (node (lf 11745239183) (lf 1008905282241953844) (lf 11745239183) (lf 11745239183)) (node (lf 31339772813337) (lf 137997836484616) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 127550328799280) (lf 15101321431) (lf 15101321431)) (lf 3359007)) (node (node (lf 3825410057) (lf 8264952076524132401176) (lf 3825410057) (lf 3825410057)) (node (lf 1581121) (lf 1130511269750145062) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 8781713156148537688168) (lf 7449927719) (lf 7449927719)) (lf 3162467)) (node (node (lf 12416508041) (lf 7379481350381815316524) (lf 12416508041) (lf 12416508041)) (node (lf 7047094345) (lf 140754334629998) (lf 7047094345) (lf 7047094345)) (lf 17114718443) (lf 83568521404440)))) (node (node (node (node (lf 1138821) (lf 864785697394393132) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 1098953083654111240) (lf 59928820162629) (lf 59928820162629)) (lf 141303419363565)) (node (node (lf 9731907719) (lf 83572547633176) (lf 9731907719) (lf 9731907719)) (node (lf 93091568025198314593337380) (lf 9371954895824997842998) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272537) (lf 1098968476816900132) (lf 6510272537) (lf 6510272537)) (lf 2089087)) (node (node (lf 10268876947) (lf 112159850397772) (lf 10268876947) (lf 10268876947)) (node (lf 516147) (lf 1130485979371716622) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 8707746009480191049784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178801)) (node (node (lf 120958896734348) (lf 8855337958876459368472) (lf 120958896734348) (lf 120958896734348)) (node (lf 46734412161093) (lf 17181925424) (lf 46734412161093) (lf 46734412161093)) (lf 16175145189) (lf 3391869))) (node (node (node (lf 1409359877) (lf 819754099167117364) (lf 1409359877) (lf 1409359877)) (node (lf 1062952877763674276) (lf 7379517380278345973806) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681671) (lf 140746615816200) (lf 16040681671) (lf 16040681671)) (lf 958517)) (node (node (lf 11476787339) (lf 100065222246430) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 8855446067257749012544) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 614427) (lf 9003074047650059616292) (lf 614427) (lf 614427)) (lf 141304291786976)) (node (node (lf 84023517546408279848181766) (lf 783709901133430808) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4362575917) (lf 1130531059751780372) (lf 4362575917) (lf 4362575917)) (node (lf 1876069) (lf 8781541999571487998020) (lf 1876069) (lf 1876069)) (lf 3522881)) (node (node (lf 1351717) (lf 1008900880973791262) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1130538759554515012) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 132507057873101) (lf 13087408158))) (node (node (node (lf 11074183301) (lf 1144021519950659638) (lf 11074183301) (lf 11074183301)) (node (lf 131404458746023) (lf 8855446057362144362542) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 140747018207246) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 69826975031351)) (node (node (lf 112711552835717) (lf 1008900884195442732) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418983) (lf 9371954907919625748556) (lf 135801968418983) (lf 135801968418983)) (node (lf 794717) (lf 882806686598234160) (lf 794717) (lf 794717)) (lf 3211529)) (node (node (lf 1677910037) (lf 7895981166252251250712) (lf 1677910037) (lf 1677910037)) (node (lf 4228309039) (lf 1130494776941264932) (lf 4228309039) (lf 4228309039)) (node (lf 15906676933) (lf 140750776565830) (lf 15906676933) (lf 15906676933)) (lf 3178833)) (node (node (lf 10847144907794593103878) (lf 109956800512030) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436416071) (lf 1130534363923857512) (lf 5436416071) (lf 5436416071)) (lf 110621361578709332567834670) (lf 123158389719136))) (node (node (node (lf 11208302727) (lf 1144024269602144328) (lf 11208302727) (lf 11208302727)) (node (lf 1466419) (lf 7379562420672666271798) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 9076626829067826954262) (lf 65426780905495) (lf 65426780905495)) (lf 974953)) (node (node (lf 79724190736521) (lf 100065222492214) (lf 79724190736521) (lf 79724190736521)) (node (lf 4362543157) (lf 137997836746760) (lf 4362543157) (lf 4362543157)) (node (lf 17114587351) (lf 135247849717808) (lf 17114587351) (lf 17114587351)) (lf 3178789)) (node (node (lf 84122774184073) (lf 7527091320773662916632) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197744825) (lf 1130533259983028262) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040927463) (lf 9003083094431732973676) (lf 16040927463) (lf 16040927463)) (lf 3228009)) (node (node (lf 15637880997) (lf 810742496564248620) (lf 15637880997) (lf 15637880997)) (node (lf 128106595147973) (lf 630578717843881992) (lf 128106595147973) (lf 128106595147973)) (lf 9372026984762366017710) (lf 1144021517937393688)))) (node (node (node (node (lf 1138823) (lf 1008900885470511148) (lf 1138823) (lf 1138823)) (node (lf 59926403964965) (lf 1008900880974118956) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947140) (lf 882780299124572168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140753663541484)) (node (node (lf 9731907717) (lf 819738704729260056) (lf 9731907717) (lf 9731907717)) (node (lf 101716973740197) (lf 8265042170506912530496) (lf 101716973740197) (lf 101716973740197)) (node (lf 794709) (lf 9002839860469435924516) (lf 794709) (lf 794709)) (lf 14093884494345342271550)) (node (node (lf 12147957909) (lf 1144026465202847820) (lf 12147957909) (lf 12147957909)) (node (lf 1564861) (lf 1130504671069667342) (lf 1564861) (lf 1564861)) (node (lf 1876163) (lf 1062950674377605176) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 6509813785) (lf 9371864807339775852568) (lf 6509813785) (lf 6509813785)) (node (lf 97926681079912863791333380) (lf 1130531062167699512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 3506557))) (node (node (node (lf 2483134469) (lf 1008905279020490804) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 7379562416274619760686) (lf 1433647) (lf 1433647)) (node (lf 14966907023) (lf 1153055654153191432) (lf 14966907023) (lf 14966907023)) (lf 134706416615604)) (node (node (lf 1206988890263601156) (lf 9664364574) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 31339772698647) (lf 9371864833728054919240) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 91264834207782) (lf 1810635) (lf 1810635)) (lf 1157564758318907584)) (node (node (lf 118207768879239) (lf 900803493189894168) (lf 118207768879239) (lf 118207768879239)) (node (lf 499757) (lf 1130494776001740822) (lf 499757) (lf 499757)) (node (lf 7047258149) (lf 1062957271447371844) (lf 7047258149) (lf 7047258149)) (lf 3227973)) (node (node (lf 11611185285) (lf 864790088797028382) (lf 11611185285) (lf 11611185285)) (node (lf 14430052551) (lf 1130533262130511942) (lf 14430052551) (lf 14430052551)) (lf 132507057823917) (lf 98966986424372))) (node (node (node (lf 1006706695) (lf 105558753960000) (lf 1006706695) (lf 1006706695)) (node (lf 1071952929991475342) (lf 7379562419573154644020) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 738671705970737172) (lf 5839167571) (lf 5839167571)) (lf 140204310323415)) (node (node (lf 25840603750411) (lf 95667175981102) (lf 25840603750411) (lf 25840603750411)) (node (lf 7010591510958326464662) (lf 1144037459110920276) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 140749836845104) (lf 15101305037) (lf 15101305037)) (lf 3326217)) (node (node (lf 31337759301641) (lf 6715398552731947221016) (lf 31337759301641) (lf 31337759301641)) (node (lf 8523341871) (lf 137999715794980) (lf 8523341871) (lf 8523341871)) (node (lf 15369543845) (lf 1071984262045827152) (lf 15369543845) (lf 15369543845)) (lf 3424597)) (node (node (lf 15503581351) (lf 1008918473160097822) (lf 15503581351) (lf 15503581351)) (node (lf 4899528713) (lf 1130534364192292972) (lf 4899528713) (lf 4899528713)) (lf 140203907735787) (lf 89620398456856))) (node (node (node (lf 13355835527) (lf 1080976071694614604) (lf 13355835527) (lf 13355835527)) (node (lf 16308936883) (lf 8855301946572114755638) (lf 16308936883) (lf 16308936883)) (node (lf 122609976533143) (lf 9076861016248450646038) (lf 122609976533143) (lf 122609976533143)) (lf 7852597305)) (node (node (lf 9731948680) (lf 900825488254632000) (lf 9731948680) (lf 9731948680)) (node (lf 12416639157) (lf 1130537656016338952) (lf 12416639157) (lf 12416639157)) (node (lf 794705) (lf 140753058463792) (lf 794705) (lf 794705)) (lf 3309861)) (node (node (lf 828746454143238280) (lf 8855256894083166552088) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140750441922748) (lf 140754334040102) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577847527) (lf 1153055660864077932) (lf 16577847527) (lf 16577847527)) (lf 3162479)) (node (node (lf 127555698213028) (lf 7527091331768779194412) (lf 127555698213028) (lf 127555698213028)) (node (lf 127556839325892) (lf 7305586267904576503816) (lf 127556839325892) (lf 127556839325892)) (lf 62129856946225) (lf 100066497314846))))) (node (node (node (node (node (lf 286725) (lf 5637693470) (lf 286725) (lf 286725)) (node (lf 3154485291) (lf 7527172396562072010796) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 7305658325498614562824) (lf 1679563) (lf 1679563)) (lf 62129722695729)) (node (node (lf 1188963496369373188) (lf 139646433132611) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1482805) (lf 8265060179407863906358) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 828752495148138532) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056435)) (node (node (lf 12013707411) (lf 1144019868133081152) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 137998105182220) (lf 12953526453) (lf 12953526453)) (node (lf 843877) (lf 1108016358136594480) (lf 843877) (lf 843877)) (lf 3260711)) (node (node (lf 253979) (lf 7896071238244798824472) (lf 253979) (lf 253979)) (node (lf 614467) (lf 138004279394352) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 1153056760912593012) (lf 15503777959) (lf 15503777959)) (lf 3482023))) (node (node (node (lf 1335435) (lf 810743601377476654) (lf 1335435) (lf 1335435)) (node (lf 59926403915789) (lf 9371954890327439704108) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 891787498379329544) (lf 121509793800333) (lf 121509793800333)) (lf 16443662547)) (node (node (lf 13490135177) (lf 963853892805378072) (lf 13490135177) (lf 13490135177)) (node (lf 134702591025317) (lf 963875879145603136) (lf 134702591025317) (lf 134702591025317)) (node (lf 794697) (lf 1044925280483409956) (lf 794697) (lf 794697)) (lf 9445881521099733975230)) (node (node (lf 30238650343447) (lf 1008923973939626070) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564843) (lf 1130534357884059662) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 9076861034940148318264) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 158336117375000) (lf 8265105198911463276568) (lf 158336117375000) (lf 158336117375000)) (node (lf 1026932878649893058) (lf 140754334187576) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 9224444023324234301610) (lf 3441023))) (node (node (node (lf 9463472261) (lf 864791194952532022) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 8265042160611307880494) (lf 61026049810471) (lf 61026049810471)) (node (lf 130855441318030) (lf 828739302619283468) (lf 130855441318030) (lf 130855441318030)) (lf 2023543)) (node (node (lf 9731940485) (lf 783720902826508332) (lf 9731940485) (lf 9731940485)) (node (lf 93696104730989123407855638) (lf 9371954905720602493000) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728715) (lf 140748629082150) (lf 1728715) (lf 1728715)) (lf 3219847)) (node (node (lf 963853893275631750) (lf 1143997876691779608) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548469) (lf 137998776270870) (lf 1548469) (lf 1548469)) (node (lf 7852564517) (lf 9003074065242245660740) (lf 7852564517) (lf 7852564517)) (lf 3211591)) (node (node (lf 99517413499013) (lf 100061195714590) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430036103) (lf 138004279394384) (lf 14430036103) (lf 14430036103)) (lf 1080994218401956012) (lf 109964250185800))) (node (node (node (lf 2617368583) (lf 109956800512067) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446959) (lf 8855337974269622157364) (lf 62126769446959) (lf 62126769446959)) (node (lf 7852433429) (lf 738672807629848598) (lf 7852433429) (lf 7852433429)) (lf 1144050111280234678)) (node (node (lf 9731956875) (lf 900818891184865332) (lf 9731956875) (lf 9731956875)) (node (lf 9076653868811560468630) (lf 1130480481410842632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 108857020432432) (lf 8523604055) (lf 8523604055)) (lf 3277077)) (node (node (lf 31337759285257) (lf 7084360455804573614104) (lf 31337759285257) (lf 31337759285257)) (node (lf 12819292335) (lf 140754334023716) (lf 12819292335) (lf 12819292335)) (node (lf 7047274567) (lf 1108016358136594512) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 12416508069) (lf 1008923970718318622) (lf 12416508069) (lf 12416508069)) (node (lf 7047028805) (lf 140754334613612) (lf 7047028805) (lf 7047028805)) (lf 17114734831) (lf 878307490654584856)))) (node (node (node (node (lf 155659) (lf 783720904101576748) (lf 155659) (lf 155659)) (node (lf 11745452171) (lf 8855337969871575646252) (lf 11745452171) (lf 11745452171)) (node (lf 1663115) (lf 74772159791112) (lf 1663115) (lf 1663115)) (lf 13577312605488510992432)) (node (node (lf 1188989885655097350) (lf 1080987068958376032) (lf 1188989885655097350) (lf 1188989885655097350)) (node (lf 31339638464533) (lf 8855401025763917086774) (lf 31339638464533) (lf 31339638464533)) (node (lf 712789) (lf 1044925280483147812) (lf 712789) (lf 712789)) (lf 208914994659388)) (node (node (lf 46732801155093) (lf 1008916277358231624) (lf 46732801155093) (lf 46732801155093)) (node (lf 864792845495992472) (lf 1098955282677194764) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 876647) (lf 140753998102576) (lf 876647) (lf 876647)) (lf 3457325)) (node (node (lf 14765162636) (lf 900803493995544600) (lf 14765162636) (lf 14765162636)) (node (lf 1663171) (lf 134148203610139) (lf 1663171) (lf 1663171)) (lf 16175145191) (lf 3187075))) (node (node (node (lf 7158066364012550996100) (lf 1008901984982138926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90673421238059478307602444) (lf 810743596075876398) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1062962225558880396) (lf 1062924286098538504) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 9224480056519836713138)) (node (node (lf 2885804043) (lf 94567664025630) (lf 2885804043) (lf 2885804043)) (node (lf 9002857885867424759972) (lf 8265105220901695832128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778333) (lf 1107975676206120996) (lf 778333) (lf 778333)) (lf 141304358904001)) (node (node (lf 84022336846697872777953286) (lf 1144037460319125600) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 2056363) (lf 1130494775867523092) (lf 2056363) (lf 2056363)) (node (lf 1990851) (lf 1153055657374416952) (lf 1990851) (lf 1990851)) (lf 3350935)) (node (node (lf 1368227) (lf 918828887084204062) (lf 1368227) (lf 1368227)) (node (lf 1026932878448541828) (lf 1130533261996294212) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 62129722466349) (lf 89620399390744))) (node (node (node (lf 10000375941) (lf 963877534855512118) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 1008901980485746734) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395977) (lf 9076861010750892507148) (lf 53331750395977) (lf 53331750395977)) (lf 8523800663)) (node (node (lf 112711552868493) (lf 918828891647868972) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 1080976068271833164) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 1153052357631524902) (lf 1810525) (lf 1810525)) (lf 3482023)) (node (node (lf 963870385950048390) (lf 7379472332187444281368) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592303) (lf 1130537656955863062) (lf 4362592303) (lf 4362592303)) (node (lf 15638241477) (lf 1062958370958999622) (lf 15638241477) (lf 15638241477)) (lf 3375437)) (node (node (lf 1368103) (lf 918839882200645662) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 138005219033168) (lf 4899528773) (lf 4899528773)) (lf 69826572574823) (lf 9664364611))) (node (node (node (lf 4765048839) (lf 1008916280780783688) (lf 4765048839) (lf 4765048839)) (node (lf 1369155862660497452) (lf 8265105214304626065460) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 7986667591) (lf 7231952421693516349462) (lf 7986667591) (lf 7986667591)) (lf 7986913385)) (node (node (lf 11745222795) (lf 864791193677463606) (lf 11745222795) (lf 11745222795)) (node (lf 3825655861) (lf 1130504670667014152) (lf 3825655861) (lf 3825655861)) (node (lf 1843423) (lf 129749620490288) (lf 1843423) (lf 1843423)) (lf 3490079)) (node (node (lf 204809) (lf 8855247886883911794712) (lf 204809) (lf 204809)) (node (lf 4362575921) (lf 1130512369261789222) (lf 4362575921) (lf 4362575921)) (node (lf 7986798663) (lf 9076861061328427384936) (lf 7986798663) (lf 7986798663)) (lf 3195235)) (node (node (lf 15637880999) (lf 8264925065921484406828) (lf 15637880999) (lf 15637880999)) (node (lf 5436416009) (lf 1130538762775740532) (lf 5436416009) (lf 5436416009)) (lf 16040943791) (lf 1008895936929988632)))) (node (node (node (node (lf 1204357) (lf 900814494413422636) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 8265060173910305767468) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 140746615554056) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363561)) (node (node (lf 10268778631) (lf 774702708455473176) (lf 10268778631) (lf 10268778631)) (node (lf 93091568025198314593337364) (lf 7527172407557188288576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 712777) (lf 1107975676205858852) (lf 712777) (lf 712777)) (lf 1720444884563640382)) (node (node (lf 99516071190675) (lf 963882480107700300) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 1130493675953225742) (lf 516139) (lf 516139)) (node (lf 1892581) (lf 9002893914660080746552) (lf 1892581) (lf 1892581)) (lf 3211569)) (node (node (lf 2080563215) (lf 9371846792941266337816) (lf 2080563215) (lf 2080563215)) (node (lf 42336097181701) (lf 1130511270958104632) (lf 42336097181701) (lf 42336097181701)) (lf 15638241481) (lf 3416479))) (node (node (node (lf 2483101701) (lf 864790095440904244) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 7896026214343152943150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13624729743) (lf 9003074032256896827400) (lf 13624729743) (lf 13624729743)) (lf 7852433461)) (node (node (lf 13624270987) (lf 105562780467230) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 9371954901322555981888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12765570287955020955674) (lf 9076861023945032040484) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 141304291786944)) (node (node (lf 100615582834835) (lf 810731499300306968) (lf 100615582834835) (lf 100615582834835)) (node (lf 532541) (lf 1130533258775068692) (lf 532541) (lf 532541)) (node (lf 7315726437) (lf 9002902928456405270596) (lf 7315726437) (lf 7315726437)) (lf 3547567)) (node (node (lf 10773348923200854310916) (lf 819750793317302302) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 140754334285892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057873069) (lf 94568939913260))) (node (node (node (lf 13221666949) (lf 900825489529700416) (lf 13221666949) (lf 13221666949)) (node (lf 131403384938639) (lf 9371954891426951331886) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513271052884082760) (lf 882783597659455502) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 140204310421719)) (node (node (lf 13758734477) (lf 1080958478233501740) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 9372026965513663807564) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241820749) (lf 891813885987192880) (lf 6241820749) (lf 6241820749)) (lf 3227913)) (node (node (lf 1677910025) (lf 8264916047727113371672) (lf 1677910025) (lf 1677910025)) (node (lf 4228309023) (lf 137999715532836) (lf 4228309023) (lf 4228309023)) (node (lf 15906676901) (lf 9003074066341757288518) (lf 15906676901) (lf 15906676901)) (lf 3244369)) (node (node (lf 10847144912192639614982) (lf 1008916274136809502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 1130537662458789992) (lf 57729796874311) (lf 57729796874311)) (lf 13503521126143666995246) (lf 131952335257712))) (node (node (node (lf 13355786375) (lf 112155823800387) (lf 13355786375) (lf 13355786375)) (node (lf 3691421747) (lf 7527136373262611120182) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164807) (lf 882787995705966614) (lf 135804116164807) (lf 135804116164807)) (lf 7986815033)) (node (node (lf 79724123619464) (lf 963870385479794742) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639449) (lf 1130531058946473992) (lf 3825639449) (lf 3825639449)) (node (lf 2089183) (lf 17180524592) (lf 2089183) (lf 2089183)) (lf 3195173)) (node (node (lf 101715094462613) (lf 819738700702728216) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115624304824) (lf 1130534359494672422) (lf 106115624304824) (lf 106115624304824)) (node (lf 16577798375) (lf 9076870070726705397868) (lf 16577798375) (lf 16577798375)) (lf 3309929)) (node (node (lf 15637717129) (lf 8264952087519248678956) (lf 15637717129) (lf 15637717129)) (node (lf 110514274869385) (lf 639585917098639368) (lf 110514274869385) (lf 110514274869385)) (lf 1974385) (lf 94568939094046)))) (node (node (node (node (lf 1204359) (lf 1008913530458210348) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1080958476085788716) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 8560172030501967134728) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140753663541480)) (node (node (lf 10268778629) (lf 864774701003046936) (lf 10268778629) (lf 10268778629)) (node (lf 101716973740181) (lf 9371846814931498893376) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510256153) (lf 7305793448880598712356) (lf 6510256153) (lf 6510256153)) (lf 141304358953199)) (node (node (lf 12147925125) (lf 117657408553044) (lf 12147925125) (lf 12147925125)) (node (lf 1548467) (lf 1130511268139532302) (lf 1548467) (lf 1548467)) (node (lf 1876131) (lf 1098979471933440056) (lf 1876131) (lf 1876131)) (lf 3391797)) (node (node (lf 6510092319) (lf 963853888913047576) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115941660810297348) (lf 1130533261190987832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939) (lf 3539325))) (node (node (node (lf 4630618117) (lf 1008913530995081268) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 864786791604420654) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040648847) (lf 1153056753664835592) (lf 16040648847) (lf 16040648847)) (lf 16443654324)) (node (node (lf 9731940491) (lf 117657408552990) (lf 9731940491) (lf 9731940491)) (node (lf 65424767508519) (lf 1008916274136907848) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 1098969576328527910) (lf 2056413) (lf 2056413)) (lf 141303352131776)) (node (node (lf 118209782161559) (lf 918817891967811608) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559221) (lf 137998776008726) (lf 12953559221) (lf 12953559221)) (node (lf 7852630117) (lf 1071964470836330564) (lf 7852630117) (lf 7852630117)) (lf 3260741)) (node (node (lf 15369347237) (lf 918833285130780702) (lf 15369347237) (lf 15369347237)) (node (lf 15503794375) (lf 1130534361642156102) (lf 15503794375) (lf 15503794375)) (lf 132507057627309) (lf 100066498052150))) (node (node (node (lf 1543577607) (lf 1008911880586788928) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664260750) (lf 864790090139303988) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 738671708118220820) (lf 16309215443) (lf 16309215443)) (lf 140204310323383)) (node (node (lf 1215997189164187654) (lf 963865987433283630) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 9076653869361651925158) (lf 1144046255204073556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843421) (lf 891820483057057840) (lf 1843421) (lf 1843421)) (lf 3244301)) (node (node (lf 1677910025) (lf 7084333434206809341976) (lf 1677910025) (lf 1677910025)) (node (lf 8523341855) (lf 1130531060825522212) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041038983332) (lf 1071986461069115472) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3211609)) (node (node (lf 12282290311) (lf 1144026463994478622) (lf 12282290311) (lf 12282290311)) (node (lf 57729259986953) (lf 1099008059235991579) (lf 57729259986953) (lf 57729259986953)) (lf 16175194347) (lf 107212584501272))) (node (node (node (lf 11208417415) (lf 1144026466477916236) (lf 11208417415) (lf 11208417415)) (node (lf 12282388627) (lf 7896107283534492270646) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1153052356557783062) (lf 135804116066455) (lf 135804116066455)) (lf 958521)) (node (node (lf 9731932296) (lf 105562780631104) (lf 9731932296) (lf 9731932296)) (node (lf 101717107974297) (lf 1130538755527983112) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101313244) (lf 1071986461069115440) (lf 15101313244) (lf 15101313244)) (lf 3326245)) (node (node (lf 84122707067016) (lf 9371765728147973521432) (lf 84122707067016) (lf 84122707067016)) (node (lf 140750441922744) (lf 138001057775664) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040911047) (lf 1153056760375722092) (lf 16040911047) (lf 16040911047)) (lf 3244399)) (node (node (lf 127554490237064) (lf 819749695819005996) (lf 127554490237064) (lf 127554490237064)) (node (lf 110514207752328) (lf 738665108900970504) (lf 110514207752328) (lf 110514207752328)) (lf 62129856913489) (lf 105564055535646))))))
set_option maxRecDepth 524288 in
private def p24642 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bac6554edb80720e7c75584651db632b41548c5e9dd710fc628824119193b860308173011e1b543c8873b0db61da438480610cf219fc6588caf195a18942a68ee705720af47708ee988fe319a773c1ab0af2075c2b68cab0c2e1a7c2cd8ee5877a198a76cced91da13b8e07680fc9dc315e41c683c90cd20fd43128ca11dba32b276fc43f01f938fe71f873a9dbb00e47554edb80723aac656854d0cd53b6633c867f195e32b476bc6251dab153431d4ed3835615c416181d69da307bc64d4ec39d86329a767c1ab0ae6075a766c69f19613b0e651856f19363b0c0f78c849d873b0c6514ecb8c2e32c2764c24103a915be031838502e619e433f808f196232bc65686dd0db615dc312872f0ed21d343848ec7190a3b2416d856f18cd3b261c286691cce11b4655856b07713b1e1c281ab0ae6075c1dc82b908da19a2761c06302de3b0a758cca300c632bc23787450f1e1b4c7584ec58d3e15cc0d583851cce199c294846d0bea0ee411e874b1d720752761c08f0dba3b06397874d1ca53afe6518ebd870a15be23883b488df0e142b7846f07713aee6eb87469c5b38b43854eb98ed21c2275bc07f190a0204651857300e630041ee805b02de397275ac7830bad002670e8770800f01fc6428081194615cc03c8c510002001c004824103aa1c2c397874d077211b4237814905a232ba759c3cb1d6305bc04745138a26143c757c24303a93ab6294863a9d570e0c2a28463073d38b6397874d1ca1130633f8cac89130e341fb8e2c890f121c26084889d5318942ac85329d4f11941cf4d9f8716367a752c05f026600140464ea3806e00cc6204ea182be11c44c84e9f8ade11d41dc4e9d8ed21b6a172c58300ee0f22171c2e3064a0b92739c04701ea39ca098c065032e04c274dc065015a004274cc1ab1d213a5e38287890dc53a5600b801302893a4e0d581d51c8e0232748c56900d6075a747c707056f1e0437542b3856e0c7c1594e8d89da13fa6efc4ef0a01191627b85e70d4505361b58dde8293053400f81488c7f101c22245cb8c8a146c31f45c78b9614642e34e8b8f361c3e3c3870e816f112c22180b701e53a262ae81cc9d0f137c27f4e85805e03141d74e8386ce0b72740c4c5088939fe39787789cfb15546e546c38d861dc20dbc1a9007a089c0db4e7b8c4a399a73cc105024139de05880f29ceb13cc2664e7381620362676c6850d7119ae31286408ccf199c291866a8bf333bc67885f919d9389618d8e250f2539c60d781e58b0a0792737c4dd1c21381e1b18e068a0b12e425e84428a07141425c85029cdb137c70847378f5a1cb618d87370e5939ae1638e698f4e1c9e3c687269ccf15f434f86649ccb0e2c2ac83ae9cc7179c35c4e6186c617d272fc1b1041600ba72ece511c66023a71ac0631c69396e15f81d69cb30d8c1bb4e5780c600dc71a4e558da61b0e36187451ca1394e2b98e51870a0eda1d3c38b074d393e33d86811a5939361c2806f0771392e13c83309c9306bc2c085329c8f366c3694e4588821332721c6350c6623a2720c08b0def1bdc71fc7910da91c663c487189c7b16340ea8e3b9b361dc23acc7690eb138e63c787149c6f38743aa4e35870a0edc0458e338e8a1e3c3694e318cde2f3a717c3f107ae2bca3aec7990f1a1d72716c04d075938ae29986870c561332714c0570759389e314863a9c4b1e8c394478b869e0dca366c6cd0f15388e19b868c9c4313543454e1f87060e721d9c385076538763c787449c3706a40db4e198b86363c2e24e1780e201dc2224e1586761a32707c6871c1d384e1c1853b07c60e72708c4ef09fd383e31384cc9c1b082405a80f29c171a1427a86610d4d382619e85b10d21381e104825e87030d94354437f87020c741bf4e0580ae0ea2363c0110d8e1b12701c47f1bf138061b586aa9bff153c1d34dfd8ec21b626fdc53d036d37e616d86fe9bef160c6fac62505a219a26f9c281066137c6082814a8d571a143554def871606b402c802e884b155421283ae8dcb1e44372477d8f1e1df23a0c7690e8137b63c886f68dff189433442ab820a015415581208d971b2c37f47618f021d826f5c407085937a60d781e49bcf04140a24de589be36326f1c5290c7937861868dc09bbf1a1427b85f30d5137760d7858703c9376e1a1837c8dbf1e2436f473f8e7e1b9e3c086e68ef71e243bd4dd98c4a18ea6ebc7910e7537562708dd38686064a6e8c7410ed21bf23afc73b0f221d7a6c7c4e11b1d1a9634286a49b9f1cec3c887729b9b18d419d868e9b9716842e24dc98412096a6e3c5770b35170610485c1037e08d26e2c5170cc91e162be86648d9f1b3c3c24dc38f421e4a6e0c34106ed36fe18683769b230c246c84dbd836206cc1984dbb841208e26dcc34d1b4536de6d483729b6b06ec1a282328e3f1e5c38f4391871e0e442664db38f8e1f140174db184ee0a5a6d7c5ad045536b61048345066136ae17a863506e61a346d4c7950e65369e1a38da5823a06426d1c277058d368618281829b3f15641d64d9d8dea366e3c787008e6b1eb41b986d18da21cd23b6c6c30eda14526ccc0970276060a389c7870e251c463d187109b2f041401747958f2e1e52376c7a30dd936563d586ef8ed61bba3d0c7a30f41364e1838d91867e0dda6c7c0d71b1b0d240c94d8b814e06126c4c40d0885) (q (ReplayFast.packedGroup 6 0x38a462f81031d92021c36a86db0f221da4362870903aa14442b68cab087e314474d8eda9d93130477582d89d6b10f426646e3871a020423f83c88983329c64281ef0897326c22584c0801f01ac0d5824103a21c1438387890f021b8c3758133001e037a225cc9b1da2329c2a6862519623b3464282d9194e15e400283cb071a3b2403b83c908fe319c0358c8d0b3617dc64d8ee91dce185c2258eb49db73b646204ecd994e07c4764cc9b18023b44653800507d23284260854f1bb11d1638287890dc61d12225c6170c323b22223c4470986112a16ccca3000a329c16c83dd1d9707e46004ec381be1b863c786e08eff1e243bf4ebf9c7209ba16ccca31936329c78280050796329c1e78ca10a9e166c16c8c850ae601bc64d8c8d06e217dc75982431d853ace0d58f00875b0e2c02983ac89e313c42804745832e038a39dc37104e10b660028ca707ba0b62394c7a30e520c6a16cc1f11801001665382d9000a1d1403e8c5100ee30040408c670106321402d8c8d02be001c04782c30daa1b6c65787910ed21cec3848ec10a0e15b476d8cab19423b2c3804745810201dc0418c0100b601f46288c851936319c0ae82bd000e3232380c5791d65001e0d58241011e391c0e8400585b2329c00281f9000d02661b286af06f9001e65382d9000a300404c8c85194615cc3a28ebf191a01e4628805b1d821c043c786d3000e022a764ccab0b3e32a2760c1ab1d913afe6008c6702ae02646338ca3190a15cc600805b08e20e1475183b89d6f1894331474582a2328c600800500b61d1409e813b02ee317c01a80890dba1cbc3a6846f073a32bc6558ecd0ccd1d166518099190a15cc600838500b6319c23883b90e8a1e3c3698151011d02660f78005800a025c03a8c9b00e6319c03881610132321464d8c67057a31444b98c8d04823c0c4b040059936328c02d8005190a3afc75b8c669d7f11c476040059946300403f8c6708e201ec6288c9b02e63afc00281310dd61e0436c808e9d7f300403f8c67193605cc02d80890dba1cbc3a68ebe876b0e141da4ec1870a3b0277fc19706e2068a760c5731e1a1fa615e8ece8e7f1cfc788465b86ca364a2cec06f1d823b3a16cc2d91802329c77f859d03f2326a2cec579071a0fe41e4859d08fe3b422cec1f918ce15e41c683f916ba326c2ce81610fd219fc33c8cad195e32c42a686250b3614cc0f886190c2e10346428c8d1956169c121821112c1167664d8c670af20e341fc83c903e2321415e806b014232343e288f105c6196c33f8cad196215342cd85331dce17dc30b859d1d6b1c2c655872f0ada090c75a4ef980de3be2760cec10e153bfe16c8c01194e07e477f4f11807e040c23281109e1f0e2c1d64f0d9d720ee2785c4c709861202784c34303193c1e1a183769e0b15dc7684f039d060d9c1958258826b1e040cb86eb02693bfe65181f11dfd3c060ea82711c7338e43804eff990a15cc03781ab1936323433c867f195e32c465686251dfe3b3c0ea82b90486399c6554eff8ae601bc7164efd88e20ee2761cecb19551ba63c786e885470e2c0298ec2853f0a8c14f83309df311bc75c8e5a9def101c2244e5b8356396a774c2bf057a3ba46574ef58d2a1992779c46d0ccd3bc60278d969ddf0e347774ed9871a153c02983f507593b1e1c282c31d3e3b3c75cceb90e953b0e21483aa9d67153c77c4eb18ae60e1415c82d11d9e319c38584710e5e1d341dc439d8ad6394216ccca705b20e72751ce33011d14360318e508a17018c23742d98a1a141c28582d9190a018477e42d985b23bd465742d99d863b6429a850b0af2166c1fa8ca10a8a3bca16ac2d505b20cc2285cec71d62328c761850b19420e2c03185351de2022c0188ea308523acc1d54ef18a0e3952285c06300721514045850b19593b0e29a850d0a0e32a429f8cad1d8637646578ef100c23bd46424ef19de21b6c3b487091dea3bdc6424ef583de19e464d4ec399463b0c763c5771d613b0e0318ca90a7e32b43b786dd0e5e1d342378caf0a171894285476f82de023a285c50b0a0e1b7436d872f0ed21d3438483b91d8e11b42388ec3190914563c8876f0a2915be00180de8a270aa4320439d994e0e742b78513195e3bd464d81ef190a06ac03085711dfb3bc436d87690e123bda77dc1ab00c2396e2b88e5a9deb144c768c679195d023e04780010121144e2bc854b1da232140308ef10daa1b7436d87910e5e1da439d87830e123bd464d8edb19420fd42cd85f70c2632ac646856d0a26090c2eb4ef987ea166a768ced11deb152c33f8ef39bb232b2770c38300720e7a762c1771be115be653839d1946018c2b78c9b03de32140d585731dc23b3c0ea82b91d6215dc65886191d8a3bd2776c5731c693b8603183850e161c04397878f0e9a1b4c1dc8499011d3b6630c8cb09d8719a416d8c66873b329c6548ec31db232140308ee119360e747784eeb9dd6090c655439d8db61da438486d50f221cec7768ef307ea32841c18039073e0e7475584651db6106c6568c5f195e310415482c3009e319c0bb8e789de701840d585791de632bc2b88ef783aa3bac77accab04863232779c06103563b6c650854f0b3632346588617195615b47574edb87063b6a778c38d01163bbe018803919420fd42a783ac9ddb01840d586db0ed21c240eb81d10ada) (ReplayFast.packedGroup 6 0x1a046434ebb86ca0df275bc4fd08b504c608181309c271054709473d8e7a115a757c15b08e2229a754c36906613a9e74b8c92995b32a43058cac801339442ff80089d471dc474fce1d0f013a6671b8456991b00fc6464e978c4a3aba2a2c545073d3a4e0eb8eb90771394e22b858d0822394a748c473192d3a3e450890d025222e2744c1a113ad39fe1a181909ca714d41d54e3d84f6042a71dc6170b35382e2bb8eb69c0b13840c74dff9d760ee239ec7570e7937ee2aa8eee9bef01dc3634ddd809a37062a78f0e9b73102c05c4daf96b61332659c4171c3d32c60398146995f373c6514cad9c76328a4c8c49309522642655c40f089132a60338e7e994714ec2c64ca18afe0f2264fc5670c16394471b845a99373ae43c84c8d882e384a5aecb5d0f01321630586091965319e05f802e98bf1acc1bf4c5189ba1402620c0df1d2e0752600c24116bb1d3478181d48fd30f841ea8c9e8fc3161c1e446c78af20f2206ec0dd0d8d1e8e0ba8c008f2f0184749478f8ad238f2260c53709811e3619e8dae8f13017473f478780c23b023b5c38b1d511da60378ec6870b0e1474f476780de1fa23b2c1a91bf506e60d481b887330e0c1cc439b87060e6a1d0c38307411d8e1758db88333061c0cc41d1835607421dcc385077107560d581d483a706ac0e943bb870a0eea3a9c3e71e191b263b586c88e5f1dac3a946dd8e5e1b723a5c7690e951d463c387508e431e34390431b8f2e0c6a395c7a30e551c8e3d187228eaf1e243ab46f38f121bca360c78f0d8112de3b284b68e571d8c25b46c98ece12da18dc72b0635004636480108d831b04008439d80d20e723c8c06f1d9d142e1ee850a8f0706b474441b78a8606da322c6850c891e060378e528ef30e2c702474586c637021c0c68507011cfe1c58dfe8c5f1a1c31742138362084a351c6850d451a9e34286a68d531a1435441cd835a07321d4c38b07510ebe1c583ae8b4f1a242d343c9871a0f22142c1b305090eae1c583aa8e1713dc3c846e38b061b8a375c3691c1517560418ddc801f0cac19382de800b001465185d500de3c046424005801e001434086750cf6326c6578cad08f711fc6fb423b81ce00ba11bc237064208ea212c4bd0891003e0078ea285cb156424442d98bd6186a048c10d0301003e04881ed18ce056c6338c851d4601ac2ea80050ad2024400783cb07ee328429d8c8d1c7a32ac2bf86750cf632bc6568cb10c4a1a7c772400f812201ac2ea838d000a15a40d58b5d1e22003c0bd8c5f02061bac646873f18a20b641618caf05ca11ec23b8437087e1334655860104860754385872f0f06175c284859f1c7a32a41f3842519410b6603581ab05b23a3c748473f80d606ac12081311d1e0752375c091009a011c3758ca10e7e3102375c091000a00c40268ca107ce3a9a007c09100d617541c680050ad206ac5ae800f058632bc172847b08ee32343758c51086e10fc2668cab0c02090c0ea870b0e5e1de43c185d70a12167c2c68ca907ce328402684248dd700140358569035609043a281d4801f01ac2ea8f11012201dc1c680051d32323438387810dd60b640998c5f02020124054800f18a210fc07380ed195600bc12187e09e230e34048846d08e60b946574f0d80863a9a780c0911e021a040024f05897212f422242a38aaa0a8a758c287024117566518091000a0f6c34086750cf6326c6578cad196207b43128c851d621752781c72f0e153c060f68c9a9dfb0ae4236814a9803012403980a9020a00bc06684e1081610c22eac0051cce32ac64681ab0ace0e1430082431c7a0754284870b0e5e1d343c183b90baa11b46004eef880e10c2757c57d1d5d38f60d582430c0238f2775ce3b0b1938b62b38e2c9dd3159c3614ee78a2e18ea004c0090b193b6e20384429da3154c31e4ea7870614ec7534ecd870a3bf2765c585059e1bfa764c2a90b950e7e1c1839e83af06ac0eb409181223232762c5671ca93abe34f866298031a5433346c58ab218ea1dbc5531bb107962b38e5081233a8c600809108da0edc65180050b1207fc0f28c6708fe3abc00241e5800a0fcc0af808f000a3abc23683b71946020c00283f30dba1cbc0f28ddd047a1e0c3bc8587000a19ec6568cb10c4a399c3328cab0d2a158c30085d50a1216320f2c1e500090ede00283f3070a159c03183b902de1b120f2c2cf1d5d024675183b7000a30041f9858903fe020c7648c67059a079439786dd1d8a317c01a8169012107960f280049d93020c00283f302be023c36e872f03cb0794757c675195d07963c181e49d4303bc01743b7800a30042c48ca308063a8c0ff8063000a159c1c283f31d42317c0b483b69d4300141f98eaf1d42319c03f82cd1be13abe03180050ace0e141f9815102ee1b1477e8c669d4700143408c9a9d3706ac7574e7f8ad23b0271fc53b0ac618042c645138c4a156428943b78d8a0eda0f2c1af000a0b3c0f28667047a17cc34a8cab0ac618042ed4e298dba39fc2c64ca79cfe1b723c8c5f31c011b1600283df1d451306303858c889738fc04642d98206055409940058896329c76584c100c206ac65382d90af20e3400283cb0d8a319c3718eef195e15c41f48ca10a9e38a462f8c8d02d23b240ea86db9c8e021a362cca705b2001426083e9194232342a7815f00c206ac1c683cb1dde))) (q (ReplayFast.packedGroup 6 0x6d46818c4f046e10bc10f841712a100466a4800d1a06004401d8c4f01ea31646b183e109fa010469380650de200fa032c0450a92375c6f681350372318c14380651cf101066a48d6307c201040f68cca8083340c65681f91add00fe1b88171034d00ee68180450a92087c70d86fd0e823c9c70f84171ac5004604e800d9a0600346ac8161196e0044018804d0092011c6a48c63189e0f3c232821f017900460068d5902c200fc6b7801107960f3c6e08d48802300440068d5902c200fc6b78cb7007615242a38d491af60fec6cf403b807e35bc65b80410156044c6a48105008a318c09a87430d9606e4147803a808300fc6b78cb71a060a1c098817502f2318c15980410a9a06e437a86fd1b361d046bf81351a920fec0f88111199635dc03785731d3504d6232839e826301cc05481f107f6332c6a4804503723a7c37a411380e604c438187470156352402281130e861b2c0dc806503e2332c03785730f223bf41dc406582ea05e403240ab87f602ac473413180e6375c6f681131a920fec05580a9037205d40208c62822701141cf846518c605d409040ab80e60fec05481f902ea0196693828f18c500fe65b8f130a7a0f6c2b38d0303da332c6b1860b1d461632006cd03001a00c4026804b0092011c6a48cb718c6313c232821f1e4e02f2006c011007e31641c680731a060194665800d07960fdc1fc8d491ade358c29d85690c1616340a98773189e375c0588f1f0ea632dc63181ad1b2d00360328ccb00e6340c054815102ea05e46318d2706e202ac6b781f7196e358c21f828f008213f46bb82430ada180c1388eb30e2e1c6c00686e50eb2044c250845a815701cc79180a880cb340c03281f11ac635bc21f860b07da186c488406583da349c1fc8f24807f004406d803f07f235bc15d8132807f01cc05481791a4e3c946818073015205e4693837102ea318c5f281f10af21b1c0fb8ccb08f211f465b806704820a3c020803f1d82141c2b681b91aee1bd437c84350dc21c6426680df00ca02b4627406589c202aa01fc7030e0a37b438c81b904e214d42fb859a8023340c63e8011189e011c01f8c5900ca08646ac8077026235bc1fc81f10d8e02a4665846d02a207e41208d27057a074409a8706826304c42b48132826308646ac8c7d007e31640328131056e04ce0998cca856f11b403b8c591a06090415d81d519421c146bb877f0c02175c28484970f1d04c610c8d5900ee31f401f8c5900ca004462780471a0604cc665824103aa1c0c3838dd7056e0aec054815105ca3524098817b1b3e393a172c7531e390aee1e58f14843331f401f8c5904460194681857318020862098c13118c5086610c8d62826707b4789403f8022313c63e803f0266088e66581ed03e23ca2099c0a70796058465b81331ab20fdc1fc8d491ade3c642b48f1e8267073c0b08cb70ae63cac74f81f90ee235bc29e858d1e36358a01fcc7d0022313c0b08cb71a0600fc69381ed03f2332c6b7806b0a7a04cc6ac848707b611c4486413382021e3c78b410187da358a01fc071008e02a40a880b118fa340c17486810cfe35bc6bd8d7f03e2153466582e300d60af401f87070e120adc3a581111aee15b46b182191ab20e34363846d02660b940808d49005e3c9c424421988e20f541dc41118aea38ea01fc1d10f22090c78b8d58802331f40088c59007e04440b0c1f303ee3ca2088c0710176340c65b8237007a087c4668f271a920134054815102c2349c0fc817b1ade318c3b284a102061bec373811082c301346cf867f1af502f62a48e1b1ba20e7a01fc0a7079631f4681803f199602f469381f303f232dc6b7803d043e14f42b487651bda1dcc2c681258c16358a05ec2e902c20af4171889c807f02ec68181ed03d2349c65b823702c2087c44b40118022029c00880ad18fa019401f8d59090e3aba01fc0bb07ee0fe46a48d6f1ac610bc1c1803f082e32343e488bb11461ce409286c08023340c05d8c7d002202f424380770152012c0248cb7046e318c10f8155112d02f663e8e8f0956125c453403b83f2349a008cd03017631f40088c63009205ec6938371032e22e445b803b01230d041bb8327047100ee6818c7d032e0dc445b803b196e2f8c4578223043202446c8878303ee35241f38d6e81230d2c1b1836106ca22c445a88c5048a0aec39b8696807702ec0da821f046e22ba008cd03015a31f403280bb020600ec04881f3196e08dc0d4821f0f7202f436f80109e5f01341d44f1587ee3c52796c4f31ded3cae09183b1090e11c46658d2705c6058415e89789e533c4c6b74f1d9e3a318a793c3e11ac53c963408d6e9e4705e47894f21823a0d1c27081909e3f011429e858d0ee6375c6f68e1f1c36104410a8e729e3b1a040bd8d269e37182c6814f199ac617fc78bc43f1aed3c566b18d4918b232b46814f138d02349a758c0451d6206e2656c56919593c4633d8d7a88671afc35a83750d5510be21784bd0865394e2b9806f04862d72657c56707ae39443a48e1d0eae1dc4729425784ae16046f44153995e3232097c10302a604ba766c06d1d9937e62c28df89e1b0c0c1bb4f0386c20de2780c60b0bfe324a071c2790559038610885328017038c00580e09dcb042c0174e999d3239422ebc2450bad02ae13580df042a02ac06c4ecf8b4a02ce05982129d8f) (q (ReplayFast.packedGroup 6 0x160402e8be500fe07bc69380af1bd207ac11e825504a232dc01b80870daa1b5c6f6871901be35ec0598287051e318c082837104d6087c6278189066218a41424125809e0e2c74240b3801a30e401b805d010e1b546f680df1af615343698e1d0372141c2a48d490b36003461c805d016502be0808d6f02a2088c62c80030b0202bc2ed800d1872017401b80870daa1b4c6f68e1d0372141c29a85491a92166c059c3f507961bc2057c2d305ae003461c8d03020235bc0f78d2702a2088c62c80030b0201745f28125066209440f58cb7006e0a440438d7b0daa1b4c0578ded1c3a0f2c05985070a9239446a483f51ab102ce0068c39006e000c2d28e1b007a08540598c4e824b0c8409b81011ade07bc693807f001a30e462c8d03035e01740928d490716153c0f58cb7051e318c02b8189005e36e41d74125801a30e40f78d2702a200e404386d51bda07ac65b828f0a92318c01e8189189d0406080800d1872316402e8d03024a352401c808b1ac6182c29d86d51bae0e7c36b8757093a116a092c00d18723164681805d0249058602983a8824b04040068c390746022c09286d70eae1b546f686810cf6349c6bd81e7196e1dfc6278d6300a615640b043a3801a30e401b85d88447003461c8c5900ba17dc3a38223074635640068c3900ba1c6c65b856707be1dbc2088e991ac50e8e1d182230f0e313c029867b1cca35ea1d1c787189e0404111838b0822108c2138d630eb60e8c0018be50876177c2668e490c4e3c423adc0830bee000c0068c3917ca1f8421d85eb08da115c26685d50eaa1d6c23c82b90dd21b7463e815f1d491e1e0808d03001a30e4019808b0daa37b42ec877f8a7a00f23b7c55d00b20eba111c00d187235241f580390a76022c36a8dd71bda0e7c6a4853b044617662ec8cb68eb31ae41b08d908447003461c8d49007206e4143863704451d1e0018d6f0c2e35fa38dc56707be00dc29e86e68dbf169410942238b9635ea001cd77000635bc36f871b196e1d1c29e856304451d1e36f800d18721ddc74e876e8e77041415281208e371c6c3698d9b1aee003461c873b199601841468d028e77000c6b785d98d02176238dc6df0e0f00343b78c388df700cc04546f19ca23562373ce2901151b962ae80591e1d1b7e0068c39000635bc365c3f11ac5088e111858c8d8300340458c388bb3079c693450f9a4e12260b9808e84471804681416188ae10441d740098ac60022001c0031ab205846bb80031ab2340c1118e531995088e6bb80031ab215ac0068c3903d6395c65b405580ae367a001c0031a0635dc0068c391ac6180c02a800100be018463e8ccb04460fbc04786d50a1e375c6f68d490bb6358c0068c3907de06bc03e838d091217646278c6301623bc202acd63001a30e41f78d771a06003461c805518c600d40b480870da6366c1468ccb0daa37b46b186030a1e35242ec85db83d632da2ecc5490226173e0f78d268a1f1b5c3ab8d6307ea115c208873e80ab358c0068c39043201540188037007232dc6a48551086f0fd47874219801a0fbc61c40559a0635dc6b18603001a30e404586d50da61b5c6eb8d9b0eae015421b8c4e80ab086402a8057196e12246a4421988ae104420b8d490a9e086221bcd771a060a3466581af000601f41c680b1009e00bc0848be503160ade21b8eb4851b15b474d40039a0635dc0068c3918b2000c69382b71b360a340f78cca8a131d5c36b42b78006349c005800d18720174369808b001a0e7461c400b801a30e401b81f5196d000e0068c391a0635dc005800302e60adc369808f073b0fbc6b142b7801a30e4122805d1d85002e0068c391a0635dc122805d0bae1b543698ded1b3638743be828d199615ec15b8d590bb2002c28785f703d632dc05780df1af50ade0b0839c851b15b43c340df85221422057c54d0b35002e6818d7717c609140068c39056e01742eb86d50da61b5c38c86e10016037c057873b1b3637b462784eb06be173c34c8ec10f4a332c0f58cb71db235242a481b9051a0a2418d45d9801a30e402e8d030bae35dc36b87570796358c3018eb68a1f176428785da856f003461c8d031aee091402e8033015a0adc2ebc00d187205cc04345098a8e06e2244c5491965121e2b580331c69102620485a688fb09e417042e58ada0184124808b0577391c0ea4169801a05a461c42b79d861b4a111c00d187207bc0b98d2684330fd41d54161801a30e41ec8d6282b7182c1eb858c82a70d846c941339c3e373c2c6403d807a087c70d4131822235fa089c043051e06e2055c46d0775019603582bd03ad010625c8484802304e4085400d801a058465b400d801a340c0da8011015603d46b18c4f046e00f410f81131ab20f5402083fb1ade14f430587650ace37b43b9858c808300340558d63002203d40da82371a06313c10f81131ab20f54026838b00ca205c63e80a10082059463187a30751044e02683f7087e37046818d631aee180c6b7861b07da283a055cd6318b2004427e80ab00ce088a055c0ab022637746b741139a060fb4305845b0eaa366c65481328157340c1e583f707f6356464f8d6e80cb048c6ac848708e20f5450540419ac6253c1f683d51ade356401dc54f0911004600680a1002231f46b1815b1a920f840088c7d001a00ec07a8c59032e029449e403b9a92) (ReplayFast.packedGroup 6 0x28ac5228a350a23088c21c44218a0601740658d8f0d6613ac1af89111212236c2e884208a1f18cc31a8a628897055c21d815708960d04135899709d60d7c4ca8d8f131a136c2d5850f0f261e8434d81970ba225cc4b083010e89143e3458633131d112e0ab843b0d66140a21dc993084f12744c743a3832e18cc3d287951c41055e0a8819b033a055c21383a2887313646e6443789be044a21ac6330d150e8e1d184df1539109e1d58423894a2afa1d5c0cb00b9055e0ce890f1bca030c0a8834909be0644027819b11fa09ac48983ab1222108c2e685d111b6381c104836301e236cc0548105020e046419885cb1c862bf40ab8b4e884709ac48984eb06be363c48484218d361e9426d85ab0f2a1a2c319890a87571acc6ef43a38692044c47e839d9172066c45042d79d1608a2169c1b504650a4e1118dcc851f1e943ca8dcc850b0ddc193823484d70d94358837c84af1364319868e84ab370c34742518d9a1e9a111cdc3032d08661b1837c834b137c73f41a38caa1a620cbc3590313194434c416d84ee1ca20b4c30d06fd04be397879c824b1e6c3a884208227032c0c94109841a170a043c1d904b1017626f8dd2807f00fc02e806f00da2fea02ec03f180e01ac5fe403f80be01840318c68807b0fe46fb400d80ba021a005c0791b2d000e005812f001a30e40018031006e00e465b8d490aa23c3a001c03d000600fc21f8d59001a30e46b183d9024a022a01ec003007e10fc6ac800d1872358c1ec8439088204940978be50daa1b4c6f68e1d0f0239446658507035e01ec0f581ef1a0632dc693803d006e06e4627828f0162318c027818b07221334084802e80170494097803f001a30e41e5811307160fd46ac800b0daa1b4c6f68e1d0f0239441da8ccb0a0e11c40d7807b03d607bc63e8d03196e349c01e80370372313c14780b100a6365c631400b879604940068c39011604bc1e5800d1872002c287413580f204146f74113801a30e46a48039025e165c1e58125007e000c220843f0872358c6ac808b1c6a1b5428385731bae37b470f8ccb082e07ac0f78c4f196e349c0dc80df02260a1c6bd8c630c82062c7074125800600fc0068125187104be01f8003001a30e4097812580c60492097c03f000604940068c39026a00c401c8d49006a318c0198c4f025e32dc2ae8169054a05b43b74169825e32dc01f8003001a2f94100807b02d105b606b81cc82d302c41c581ad005e04243b784270846391209ac00d187235bc1ef85671caa1b02098c07b04ad04be0068c391ade04bc6ac83df0ace395a097c03f087e000a092c43f1ab1040e2258eaa81bb014407f40b388d21512057c46d05723a4a01fc00d187203746a480390206316402e808b0daa375c01f80b3015e04bc1cf817718fa065c0a886d70de612740d240af8206003461c8c5900ba03746a4803901161b4c6cd80af1996049401f8103001a30e462c805d01ba352401c808b0daa37b46eb80b3015e332c28385691c3e35bc20881f5196e386c10a8d03007a313c02781a3004a03f406c403f9a4e040c0068c3918b2017406e8d490072022c36b86f3026200fc681413189fa358a097c103001a30e462c805d01ba352401c808b0da6366c0578ccb0a0e0492081c00d187203746a483e51ac50406394870d045503766b182190e0e02bc665800d187231643698d9b01ba35bc3c48d0281bb1b4c70e80b300ae02bc665854f1ac608643c084371ab102ce0578ccb001a30e462c805d00062f9463180350166349c0b38101010e1b5406e8dd718fa040c28385730ad235646b78081025e35242a783f5194210ec21a8479099a03e40298427075504be01a83e90269040e62c800d187201740578ccb18c600d40598d2702ce04c2080cc63001a30e40598d2702ce02bc665803518b2017404386d31b36049462c800d1872017463180350166349c0b38d63010e1b546eb850707de05a408040dd8da61ba46cd86d50356019415e81030a22074406e812e82d305a46b7800d1872318c01a80af199602cc6938c5900ba059c04386d31c3a1e046ac83f5030a22820b4c0b31e2504c604386d31b3604967608d028167318c0598d6f1a0602bc665800d187200d462c805d19521c2474e86cb011502ce0b4800d187200d462c805d010e02bc665800d187207d465b803518b2017436a86d31bae366c6818ec10166141c2b98d7b1ab215341ce800d187200d400181351a920fd40984101826a3522057c1011ade02bc2e740b38a8e0a4c04386f7037102be0068c3918b2340c02e8189196e00dc2eb86d70de602bc63e815d1dfd02be0068c3902da01fc0808d6f001a30e46818189196e00dc62c805d0bae1b546f680df1af615340578223000616040d780b3051e318c0828125189e08dc10f80f9112d0496092804f1a92068e2a48eb0831304040f58d6e815f04046b7822318b2000c2c08151015e31f40c48d4903de349c2ed800d1872153c02e803701660a3c2eb8c630da6015c70e8f0f07960fd475e8d58831304046b7800d1872316402e81891af6173c0068c390072175c36a8ded01be176a0c4c00d187200e462c805d02a2000c2c08223020235bc0d180890dae1bcc0c441a38a9a0f2c2cd41899a0604046b780af18fa054462c819703460dc42e740af82a204046b78223001a30e462c8d030006)))) (q (q (ReplayFast.packedGroup 6 0x18dc4ea8296844710ec5218222914307641714223849a23c40ab89cd087609ac2d68223067a2734275843b032e1e943ca82570d1a18d41a18191023a298a111c33d09d6133c111869084d70d0c26f8191141204744f98abd142213ac21c87930f42065c48689fa849b10ec4e68157049a09ac4508a11157b1ac40b449ed867e0c241bd48a1914227b42e886270f4a1e9c38f87270d9a0c3452189fb157a27cc3d1c33f0f452af619d868294870d0c48648a1861a0d0c72c426b8b5a0d0c486830d1cb2028412684f90bee05441b681a70de61b5c0478a9709be01742e381911822043408e826504d613ac2a247138ba2189a170c13f05c1189e1af84eb0d3509361a1824d0c1f283424e8a08849b16b4313830d1142139472c8a9714860d6c132820712e62af42e8869b0f521c4c367824d0c1e073c2c480a1040125ce1b283768c4f189c5fe80bb12e529161b28d9092e70cf426d8e090f361c3c52e8c01093a298c4b98a449803291c4b98a6497fb063408e8a63093a2992313c4110bee0a1c2e385cb17ca189c522863504ca3402313c2870b9610442fb85c70c6e35f42fb86270d692fee1b286b497cb0c3472c4997881e02e24c6c11d031925ce1b18d90929f136c348443b82ae273421d819d1cda108a080c20702011cde32882770e6e1a62450ca97157113c626f84f084d702ec1358a11157a0cf426d86910f361c3c52e8a4b06c60ddc1748301060e2a144018a68887710ec4a788a106862a5c4c684db04d6265c275897297c736540cc44f18d6213c24b9c5b1067a0d0c34887930f42065c40089728e1b1ca43868228953713746ef4a99821a0632341c27706b218d41778651052a1a0c16281b50b12073c0fe4a97819a375253ac65104ee1a5c3d2871f02ca0a5a0c4c4e3031129761038265045528ae2d884db0d25282e26d8e0893af101c21549d58e421e6412b49cd9cda275c24e89d4842f0c6410b8294862f0cd4134878d062e36aa49ec373062a0a5a45cc5eb01da11221cec30b030908ee050818482af055c11d88b9073a24f421b8e888e5f103c397499583c23a0a45cc157122222e22dbc5bd0b6e14ca4c7c09b01fd1bde27386f692c30d4c34c49118196173a486c3611e1923f60768258900718d4378423b82ae273411d893d1006137c4eb849f13a9200e0ab8341022622e2400c3610d970c041bb423b861a200440183411172032c05080f7031a060c03c811b022a08ea225c27705de1b02181c7a10497138c0cb415782ae0c0c225824b13021b2c42cca9d10af127454c46cb95320d2442c88570f0e123c54d813d0d95239e050817c8f8f179c30e47c589ba13fa3dcc1bb05591e762e8869a8e8f0284771472f81ce02e238ec1bb03f51c4626184308d93155478745db8d921e72125c44b0606055c1a4824b086e137c1ce87c50f8e06443dc8747021a242c19986370bb623c413b82eb0d960a5c091813d0e3a243439186530ec5176e0ab83030896092c21b839d0692137c3e287c70e8e36641ce44d79b6e1a3a125c349033e0d440c384210bb6264c4878193031a12fc267810d023a046c08a8abf066e299431c868f0f261e6437687a10e221c84397837105d62a0405080f701b6092c394829905a70814169424b86920c6413a84d706620d9c1b48a47158e092c2758699039e0664323812305c51cbe19b868f0f321c84360829b04ea09dc0da8a810466135e1938e5f0276077c16e444b82ae0ba4225872f033e135c2ed89930692064c0c68abf099e043408e8a6511b709dc31c86c089af1cbc26b84370739135e22584d704ee1ee23e4c4eb032d1ee61a4843709be064408e88e689af0c2c26b47a389be36923c7c3731b521a4226bc43705d2239c485863711ce0d246c784df03222424485810d09ae1b02097c12f08391e2606780fe8e5f0c0c397815713022a6431b830b14b91e1e26f87468eb71ab428147479bca064402780c3022a00ba397c30302ae260422582e90692363c54b8a9909ae23f4065818d021a047452e86f184ee1b0619d86f084a3194434c82510d05112e18181570d82112c4c046c18d820e7418288f0886f0d2421b46c186921b02383c5eb04b51b061818157086e1b0237bc64f0d311b063608981033e264a360c6c1060a2a02360c19f08970c1453a442190b2067c43743038682112c31383028757061c26a833b0e521e4c6e643038d821084225830307562b1a181c34109aa032c560818d021a0474534833b0c721a3c3cc872106060ddc193836104662a140da827705310c0e1748303052e09dc54246c18896108436046f1852e1c843cc868e8dd304f418686cb812e060a360c3411226189e1b28dbe8bb31ad41bf451186820862210c44b02d2108422583410bb20c0c18484eb0c4e23c4485851111cd189e065818d02f603fa2ecc6950d6a1764275835f06820ddc1b083250b96189c3c987a10d361a640cb85cd0c8e193c426884911e229fc08980cb09e612ec25e80910c5e110c2de85b7078a14ca313c50f0c4e2afc21c8a648c4f13547108dcd0b52239c06580908bb30d041bb83610bb223c408e86268bb30d0427581970f4a1e542ec811d1216189e065818c8bb30d041bb83270c6613642ec868a8bb7032c48745d98b52175e0dd82348b9f028407f4421889610842d2c30d0e89151e03d802e8a8b) (q (ReplayFast.packedGroup 6 0x14c2024e3b832238ec0c940e19b7a03841984e4186a20d344e44e3b809e0362706ce0d1cee36d271ac27d066138a628d85170cd11dee3bd86f8989f0e3c6274e158c5614ca707c0b504250a7614e83309c130a9411b4dff8cb214ca6fdc20d081137de1a480d7047137963878848929f16ac4a743c18782111a2efc5df0bc614ca6cac3470321179627984488bc30d140e4820904690f462f085e50a6509461ac8250862f16b418b42cb87a20b2a64fc5731b2931060338c40853315a464f422f853208ba562c3dd1589085e19c82168747138c1d1400987ae00220adc56702b5001e030800680ab156402a479d86ba1e726dfc4071b7d0b861b482e09217025c48540bd808a02f24c8c4a71321378e0338ec09ba313ac6e841a386b2068a6efc4dd1ddd35262be8d4881670fa476e4043808602ca515c33d1455044e1a48112870b01b41c24dab866e36aa6eecdb71c291f8633a8e4e862b155c18a408381061f823c1c0590f0537461af86989b9f076474141a389ce068a02ac3a709c201526dfcdfb08591e1e1a487869b73032c4844db38d7e05322a3c327063a08d2043c367010d097e12d825f0162151a6cfc33704ad1a96352844880af015c3644d9d89c2064a352ce7700fa110a25bc36b0bd21a921cfc1bb04050c56028823103990b2e01c853b0ace0b2c04686d50da6375c70e839f091e2b22165c567007214ec25284991bfe0e7a164c2cb062a0b22189c313096d366602b83ae9b2f01cc0828175029536567668eb900c92b0e25584a909322b0a0eaceeb03a935fe18681fa96bb01bc5ae4d7b81ea11126bbc0450a92386a5aec57316b935be2aa805308520eba6b1c60b0e35356629d8e1e9a93168434f86150be9349e0ce819b10c1340e3a186dd011d332e6ce8e1a996f0f4c0ab4cb39c82386a656c15d011d3286030808a988309242b68c40993f14dc2c64c7d953a09ba243c3d9090d31a62fe8c6384863afc1464c59871a1112627c38d088530e60528156980f03b407c48e3861607ea22bc60308ad1b6e03086db0519231e46388e31196099448248e384c6099c46b48c7918e238c13488d8980315ac71a4bfd8a52172238dc0630e352f8e21f80f89593018c1dc4ac78b423922562c06302e60232560c3cd02ad2afe29085c895730fbc0ab473d8e7a387a373c0630c0e14dc1ef85670dcd2a766f6871695070184146444d871a1132540c1d9060a0802534c5b50b7614ca533c20f04bd2996203842b00ab156402a8f0f14c7034c0ca4a59898e130c2424a4b83b20972523c0eb078e111a506c0ed0311273628b85211303172430d4189812a03f20abc189139a055c14c8e6d045d10ee72381d6824b136c0928a2a88430d7c5f14299833a067c4c0422f953a066c4c94157831227340ab8e6d10b2067c4878299141a0d4411785cb0c620cd41a3811d1212064405d80cd097212f455c85b114561e6c38788491172291a117c631141a0cd45628269084202ec06680c7157216bc21d8a65068e0474515879b0f3e1c3c368822f06e606d417482ad04f20bc4540443b941a2b1455c8631050e25cc2d78269066a28ac3cd879f0e1e1b444248373148e0ba41758a81014207640fd44219212172a14cc859033e243c506835108420a6452c8a4b158a0cd41348351087529665068ac5019a2ae42d780bb04d20cd426d85c70d221e6c3cf870f0da208bc1b981b505d223c453282911a0123c608e82b28533067c5068335121e296405d80cd1572298c2d88a2b0f361c3c4248a47053221ae25c84bd11710a660cf890f017602fc0638a63019a2ae4435819105320474532486b833e243c05d80cd1572298c2d8833514561e6c3878849148e0c7419088f090930cd4131884885330cd4515879b0e1e1e6439085b110d606440868115053200bc0da809312162a041758db094c7067c3198abe94b3173c4874a4b92122992504c0cd0b9d27ee3648dea931b154c6f185c492e7156c0e6491383b607ea485c30503be07ea14cc22d06320a62130c5f304bb0984193825c92130d1c4c648f181da17ac12f4849840e08aa3d1c5e90c1d0b8633082e08d9b0764341c00f04b5183e1b586a88a8b137c6d3450f819a063a21dc5ad1b550eae31a85b1145636ac3c987990e521c8410b422389ba3a320c4c9cd02ae10ec1118188849b17340e7836304b506261868189141e317c3074189861a062412683ab06fe1abc1a1830d121a15145328a6914b2139419e84d5032e143c12a4545823a0644270823b1226243c485890911e213942d883a2875709341868a67067e1a0c0b486950d6909361868c5f0f46299a0c4c187031205a435986b115920d7c2758339050e0d0c5f2890d0a8a0934541418993f60d0c18681890d060eac1a583768d0725cc56443ab97ca02644868a4b07562a120c4c9fb06860c344868377064a06221d5c20704ee0eaa0c4c35f067221240c487a50f4e1c7c39386cd0d0521261af84e511e2213442480a109aa37343c986ed0f421a643278a7f01fa03fc06d80eb01ce031c0cc802f02460454230810a93f70c340c38ac506fe1abc563835f09d60d0c19c8be5121a291c540824d840e1cda111c24d044618de487849d121509ae27983c70c7d088e21d8abd02ae273421d826b04460d0c26f8191023a29a4560810d121a2a1413b833905de) (ReplayFast.packedGroup 6 0x2d427b85e7029507262db8dff039208dc06581ca838f103c0e340b5868e1a141b48279066202d42f384f70d563aec0708dbd0d5e227c08c8e691d32072c777c0cb01fd39a62f384f700e2313c017489f86d2179c27b889f0d55072e73481ca8217065401784bb02153aee13c8347023a0bfc1584e9981c2179c27b83690d560d1c3428dbd0d5e227c08c8e9901da3cd473487b09d33179c27b83690d560d1c3428279066236f4070889f023202d4109852b005e01e403d82fd05b939a60ce81a1116d227e13c834705fa0ac2070c11f01c2071c3d3c4bd1b29071e2f384f70891038600d85e709ee0da4355865f0cb20d1c3428dbd01c216dc0e380d1046d03861a3811f14c60384739818c85b312744c241cb912a067c44f40e1868e179c27b83690d5609e408f86590036197c34287a701c2072c15a83b70a9a0b623d3c013002a03cc06380fe85630ac431287a694eb12744cf47a79e563a62092c5b1067a0492393c4e9025a06622c5c4510b151906297851d0c811c9605080fc86370d4c1a889ea858f3aec16343119dde09dc18d8724858f0dfc1748301061a3e4453a8a7114e6270c4b68a5b1ef6049c3288dd10f4a1e9c3ca8727058e0c4454b894f14d529d61bf82e906020c347c88a9706860df410c834b14ea39a44d68a9504ee3e4a734c4eb1ef239a44d5896513360cec7be8793129d39a63288e689f2b1e746e1894e9ef32a4c51c8f791b861e7253ac9eb13d225144dd85d114e93e4e7b28adc9f2324bc47688f911520d6432888c11cd337447348eee9f1f370c3484ebb86863aea741c5cb1ee23432094ce8302513e362ad863c9ee318d47b84f438f0607342ab842a9d073d0c7414ef1837a3bc27c5c0d10236063200fc025003e03ca70ac3911c2a13327c4c43f07f93e1e0fe81fb014e166a307c4f50c1d070618581c1013e07ea7c2c123033103c6078825c9ebf18e408686c08e6b3dbc505418f89c2046c0c746df826e1b7a0d1c73503453d4619b82eb087236a66d4878a9c8f0d24723421b8672086c14882891ea133062d68f5e849309246604f8386660a5a7c0c5ad1b55063e069818e9eff105455d4f7d8676091e3d082470966065a715c5831c553dee1ab835f15290c6e103833906353de65438f7789b637327afc6350d1929d64f589c9067618d453a4df78b7e37da777c27705da3bba7a2cdcb0b423d7a72bcf450b56395a7a2cf4514493dd62f98f6681ab06f406a4f73846616842ab85c2804f009c01080f282db0d540b64f718c6629b206ac0d504653dbe6e187c89eaf3dbc7ab8a609edf0bd41778a7a9edb0a0416f4f6b84ee0a527b4c4b908493d9e0ec83671b910a0e343828306613d9631c84d9021e1b02123c277048d3d8e1de84029ec306b40d781fc9ebf145c2fa4e6b825639aa7aec5d11a11091e328824692e707f44b982009eb70d8c3654f598af214ca7abc2f114b53d562f58a4a8dbf09fc6e7425384a61b7a7a9c30106fd25ce02589729cd70d6432a8e6b03453d46396879f0d193d3e13b87a50f4e1c7c393829702aa0b1a7a6c28f0f913d2e2a6863c951b3d2c5468a949e9719443298ae29e930cd4114422b866a08aa00ec01d0026036277ecefd1e91108e7a584ab08453d2e4d084a113253bf67478efc9e933a3c53d4f478bd63bda7a2c5b115a5087610e868c9e8704ac09389e69e8314a429086689e7f16143344997841e265a79ec1b1035e096a79acea11e693cee745868c9e7313d435545f18bde17c42994f378a42171279ac25d14ce07840174e358d0e38d2727c4f71c9e1a9471dc4bd081e38ea36fc0b50dbd2b662528ad894c713841a38a629e6718946e2863a9d6b0d1c08f8eb490f321e443d802e9e631e4c12b4f2b855a156c1584e4f89ee179c72742b3868e047c15980510319052e2068448810302040a54693867a08ac74586929e530abc19881b5040a08a2793c33d04ad091e1aa87a10e46091c3944f2386ca3c8a308c3650d5e27b22c5c58b0c213c962c186648bbb0d943578378881317742044f238d5e0c62789c5751e25265609d89949e3f0d140e38ef08d5313dc35486a70bda37fa78ec1fd0c320dfa78dc5b70b4e14ca546c64f15193c6613c82dc9e2f0d1408f80d103193c563c987a103453c4e2bb86aa9e230ef4786c4f3088538062798e009dff15dc3324efd85e626222f0c20303fa01d473845bd8b7a1782778c0d104653bbe09382c685cf048c1734ed989e60da43308ed881af035c775c4e11ddd3b7619b868e9db3179c3554ec389661a62760c6471ba1091e1238696881316d420442118422169a700ce0109053af61de83fe9d6b070415643198bce0c62758c3bd088d11de2f484769cab06cc72a4eaf83c6372220dc41b1a251c4625c87109d4b133c6d34e4781ae391a18cc4f70d51091e18c824705893a860788ea094c7047c5314ea3836a0ab274dc63b055d3a6631d82b09d27046408f802e88ef13dc20384e108ee110a747c2f905e225ea746c55b0c753a261a7835113753a16195832101c13a0e4d3812d128939fe08b802e889b0e3c226412992f62a3409489c8911f207440f8532911b223444785329caf16b450b45a7881a169a72ac27b005d393e20386a49c8f13840ca4dff8cbe37fa700c4c7088518ae2c1866888ef1a1470084cd0b0618ac23b86689c8b))) (q (q (ReplayFast.packedGroup 6 0x2de2735c4c11c4f19f45f04d499c4e39ac73f8d49047a3a645b78b6d0a76056c5b84e9996ba2ea4651860b1771352673f8d4917322e5c29d815b173539fe2b3856916dd35263448685098239fc2be85f50bee328c5d78d49176d39fe33b8bb5178614ec0ad8bce9cd71a2434381ad07161574299857d1c75393633b8b7a9c771a0433a8ba49c4f389c71cc6811731389e71386811741389e729868116d538365dd8bad07a62bda6aac53b0a722eca69cc2211c350756033824103a92a7654e82728b0315d42c081fe877701b423a83ba8b6717ec2cf82270b6507562b481d498c7180c6314ac5958a35541f08d389bbb01bc121828d1c7209b2562c3b107aa2b12217c0cd085d37061fa86e29a2700dc0454c5980660222627c5731c992fee68c83cf1a252b166a283cf1aa929d650f85b1159d29a619f80d906f1299619982690b5a37724cbc2771cd526465fd837e93030bac1b9475986be1bda39bc35f0331005600a8e7e8597018c1654727806e2b1236fc3570e4d17be18286de81df03bc4cb42118bde08422f2c03700090eae19e83aa84bf3cf412f411786b21cda00ac307002a3bbc08b8015016a13e407e86b90c2e3a6a08bce7f067e1d6430c85e5022d1f961c681af14d1045e3ac8619002a045c07580ed0262100c0a98dc1080e110c27989908eb3186c2cc8e4e8baf06843ee4495833e1f92098c4950c2e02d427c8117061608043ac8130871f0e3c62c411781fa0052008c1170021125627c80b50d72005419f830901fe054c07e80b101d6061453a85bd189e26021cfc4e309ca23121a2c083088d005624a8015073e00541a2849514ca0ddc19386190bad299624a8c4b0395227e26284cb0891178e2798482802b005444f8c4a877f161c29940159c1a0efc2f185eb0c2e185444f8015016a13e471d86b9067e0ddc20384e11c4e299437280d89c7713e410083470d72054c2ea8de91e0a00740c94e0d877e17ac30b889f080639fc0a98e0c877f227c00a8447077e072c19f85e586ee3a6410043bf802a3da40e5833f1b2a064c02785990bca101c1df45e59ed2064c2238e3b003a1794363489f860e227a754c533041a3c6a157c4e312c10366192831d055d0096012801701b139560d68e54802b125400a86171cfe3a6e0a98131040139a626284cb0885396619f8e58989f13cc6274e0d8baa080200ace0d00f6005473f83071cd218641004e69868a0c1c1bb83270bad383600a8e7f1c1a0c1c3a24e5f9d260642706ce0d002939560d8823482170d1c7498e5502153706100861b01e637a2008c4610021005627c80b50d7236b400a4a698b0e29a26d6c309189704740c24aa78442087c6254203941622ba00ac495040602d427c8aa7080e1ae46c98363002a37542708e77077e01ec1004aa789f21ae40a98dac8b6b154c75685c8893f15342a882ae892b13e405a8e5e877f18646e0842a840702d427c8599040606ec734424f849e261424a8aa6849f127c24689868407166420185990c360e341df8e7f067e0c1c3d38201040616d45348e991c6a093c7074e9986c20d8c2ea4203860e080c3b784049cff13e405a86b89cd3080c72fc3070d712786249849d13c138f6462819d1159225644a849f11792ff628d8bfc9c4f13842154dad9b5a067445688a5112e228c6d2889c9b5b22bc45e88b5118a22ec6d2c5b107451e9e0d687a6819303240174abf8a3e14b42e4401184f60042079c517157d005600a801301e529d60c28183022e053a20dc41b1a39296605280fc9303013c73f47a7835e07ea32cc3690cb23db2150c4a9054105e60bd81791dc90a862498a74853b0a8414e44bd8d0a09e4754444d90ae22da212c493093a2a9a207c76f0569071e1fe81f907fd02d60e384f70bce11342128447089212f420780b5068e032c0ca8db50362260205ac5e7016a071c212844709ee112425e8da7081e10342268ef7068e1a143d389810042147c6de8de70b921a8430d8a590b321b1a3d3c5e709ee071c3d3844893033a4c03b80fc884b13dc2f381c7068e1abc0e584251b49227e18581ca8a47148c77345bd835a0e760d9898081af16fc06b41c7838e1abc44f81cb073a1a142de439d8d5e071c44f81cb121239dc038807b0739164e2c983ae91e312a4471c49d1281227e78b83470bce13dc06580eb01ce313c0c681191d26397c0d682328b7b0dac6d685bd0376389c18588f0873b06ec47141c7816a0d1c35785e709ee071c1b586a1113e0e746cec0cd1b392606298851f1d350e764c0811d121239cc1ce498189aa039c075862b130206840cf8e69017638f23f2c19d0fc939a60d0819f1266098c49a4e3d926624fc49a89410d27081c31985b10d2526066278347031a064c07f8de71d2612ec25e84850a3e14b4221803d1301215e45782631161071e05a83470bce13dc3428dbd0d56227c1a380ed01d6039c62788571d2636540c684bb097a031c0e38443005e1b8c71e4e4f894e055a6ffc49d11792346185817c913f1abc05a889f08ee03bc0e5811d12120364023839c913f1abc1a385e71c9e24240e54857868e14a47078e348c5712a416c41c9894e215a0e3cf110c56110a0a5c49d11a1038624e89d8816b02d40e384f70bce11341b486ab1d76038432f8659068e1a146de827906621abc44f81191e6a052c0e482128297) (ReplayFast.packedGroup 6 0xca412d868517062dbc5df82bf048609c2160c32f0652096c3428399167a2ddc160847504e22a442e88a8e87331a1472d82bf0e121d2c1dd8b4d04e2090c59f4271946e193c51d4069865e0ca412d832d05ba2dfc5b58b4117322e84161847500d107465db83d3160106fe0d6832d06520b7400f82010aa2012c344868708e614cc10084c509920e34245832d06520b740e881bf073209c457f8bc307a62ed2138c68504e20afc1618b4087332bac5b783d316d907461c6832d06520b741e5859903a207cc5be84c509920e34245868517e60afc138c8550c9e213a0f9c32306521a140e9c3770d6d07465b58b4117321da45d241bf898a13241c6848b065a0ca416e8685109a21a443a8655174a2dec15e8b5082eb05d457883dd175105d61e783e915e5012e34386851dfd007e34383290d0a0cb40f481f3003e0b740258f25065a0ca416e84c50d0a1324241866682d705ac5cc404b946a012a0b5c67d1781051e1f383ed175501a61218a3680cb2e9c33b8bf2803f019400f83cb03e61b8c71d804a80cb07cc00f804b07b638e2025c01f03e607a40fb8685173a2dcc5c3804b177601bc2b9806505720afc5ec81470afa2f5414687090e9602ac3334065973a1a1c342806500d21e145ec86731d1a2f5a034cb8716e60cbc194825b17aa090c034406596e62eec2b9806f06520cb416f81470afa2f545c38b9d06460ca41bb837100c9051e23983cf1759019634282431d6617dc35b8bda809707dc5c381e916e607cc032804b16e62e745a482bd065a0ca416e832f028e10fc12d8068828f2dcc5ce8b49057a0cb419482dd065e05aa032c1f703d22dcc0f98b9d003e0f2c1978329065a1b8c5ec82df057e01940a3816b84b201a65c38b9d06460ca4034414780ca07dc0f48b7303e62e7400f83cb0dc62f6415f832d06520b7c5c3832f064610fc12d806986ee0dc4519406583ee2e1c0f48b730097090c025401f83ee007c0348065177501a600f81f702d607a474f8b7280cb007c0fb816b1b3607cc5ce81e916e62e1c0328b490d0e1a140348b250482019c6f181d11cb6158415c827117b101a60fb81e903e6007c5c38e3f071a05ac6cd8b9d16e61a2419784cb098a0ca425f81ad087e096c5ea856d0486074c03482bf1c562f62034cbd5175a2e1c2ab855b17a62f5c23185fd0c362942032c06b0ece0af41468bbb03a2012e1e18bd4803f05ac70e8d9b03e607a4194832d0e7235243b98dd7003e0b740258569195201a40358065051a2c745d08ecd087e2e62034c687098a1a142648b41162a01a45a88147168a120c037866d051a15f45a641478d12132c26284bf035a0e342c18e2b08e6155c2ad8b4316962d3c1cc8b4680d30afc77c81d3168a090c21f8b4c809707a400f816b1c3a2cf40348e7f1d9a2dba00fc1e903e61ce46a487731bae007c2b08569009639fa00fc1f302d61ce46cd801f028e32a40df817484e311fc33641bf9c3a366c14681d705721a043438685174215f4336846d08fe0ee45cc417582d6366c14681f302ea2c745d0843f1d3e2e620bac16b1b360a3470e8e5b16562fac21f87811785051e00f81e902d638740348e5116dd01a60f481f316d61ce46a487731bae01a4726404b83d20e3402586890d0e06b4239853316da156c0e18b7900862cbc0ba8e7880d30e3434484cb098a12fc0d685831c5611cc2ab855b16da2dc45ba839916f1007e0fb81e903e605ac39c8d490ee6375c6cd868909961a1c26284bf0d0a06b40008a35003e0e342c1847f0dc638ac239866d014a155c2ad81bf057201a45b68eab16f101a665481d3047a01a458f8eab165101a619183291f12186c1bb88c6803f28d400081e903e605ac39c8d490ee6375c6cd801f00de2c84034814704862efc2be8473175235646cb84111c2632345de8b05046239ca0a3ce9906460ca41bb837102e2257a034c32f0652096c2be847317521d4c7558b33178205d4155401f83d207cc74c816b0e7235243ba87191c3a007c11e837104e2182c5b8401f96de055c75d8069163201cc052801f1d5a051a75dc0a702ad257e51e80a712bd2c86654806f16413ab623683b29d3719dc5e14e99973201bc5b54d9796e201bc5dc4a3583e638ea318c6310b521a2a4aec4ff19d91ce63408b7e82d707cc0fb816b170e2dfc33e8b910ab619dc6ec8b928a7f17fc5c1857f171905ae3b8873903e607a40fb8d49173a2dcc0b58bbb1df207dc0f481f30ee2352439c816b177614fc5ae8b728a7f07dc5ec816b177607a45b986870d0a090c5ea859d05721e12239c6890d0e06b41c5855d0a650e6629f8463082a0e620b5c1f703d207cc34484cb098a12fc0d6838d1c7e2eb40b58bd91c5614d42ab855b17a62f5c2318399082a2f1a0b5c1f703d207cc1c68b9d0d121a1c194832d035a191c16f816b0a66156c3398bd68787090421f8b2482d72dcc15f832f065215fc12d8bd5048628d41e180a7146e2574239816b1692365c59a4e3f871a2dcc5ce8689065e132c34384c5065212fc19681ad0aba0fdc715853317b20b7c2bf82bf04b62f541218a349a931a2426584c5097e06b46a4838d1c7e15747158e3a9c7f38fc5b58b970ad2328c3058b9a9c7f0e3434484cb0d0e131425f81ad1d3238ac299857f1c7e19dc5da4e3f9c7e19dc5f54e998aae156c73585690cfa)) (q (ReplayFast.packedGroup 6 0xcc01f800703d600cc5c386890d0e01641c5855d1c922f5403487490eae2f1c3b7841108ad01a602c84730ac2143202cc00703d600cc03183b1175a00e402c800703d601a202cc0630da6387402c846f17b10166031800908da0ed2019c007006611cc2c280590cfa19dc3b38bee8117182c2ff8b8c80b3001c01984730b0a079c2918ba480670f7c2b38063000e079c02c8b97011600cc651408b8072074c3bb4059859601645d9808b02a2059c0ae8b3105562d0a045c3df0ace018c72e4059800e079c02c867d172d016600381e707be159c03186c300b100263438685001101662b38ca30cfa00ce2fb8482801316143314007825600cc00f8aeb000e2db400482cb16dd00261c686890996131425f81ad0cea2dec715855b00b1001e0958007006600245b784c5071606b42ae84bf0d12132c7158b7b02e619bc5bc4009803e04ac575800716d2002401940598cf62de2004cb7102e62de429c83df00c611cc02c800902b62ddc3b887770afa387474e8b7b070a022c0478b3d006a054439d8b2e84e31a1c3428f24826b0fb457a412b803e04ac019813503e719ec57e413582e6001a095c033025604d41ef80611c5904d60958d9b0ee21c2474e80330ad2001c34381f3026a11cc2ae838b0d12132c26284bf035a09c429c8bc11c5619d45f741f382e607ca138c27107e21634305853e84e31a2426584c5097e2ee45e68e2b1c6107ce6aa81f307e20fac5d541f38ad216341388b810c162eaa095c061006604ac1f883df02eb2e14654828d17962ee421f8b228257001c3438135000e00cc095817503e61ddc74e827100c2001c019812b02ea1dc41468ca917622c7c21f8e9f175109c601c8ca083e73554030828d0ad2075c15c858d0c162f3433781f30072328436a8dd70c663b820f9c6870d0a2ed43c28bb082eb05cc33d8b9082e71a1c09a412b8066001c34484cb0d0e131425f81ad0716157409581731c562e4c3378135172105ce2398061170605d40b98b9082eb14e43378b930afa2e340048b8482e7157434382a70c8504ae03080330ad2001c14681731796182c09582a7054a2fa459c8539006a16346538ca0825701841468ca9164e15741c5856903ae0ae434484cb098a12fc34281ad02ea2fac7158bbf04e21bec0478b0d062a2f7414c87711c3a313c0958b4d00f207ca138c6d31c3a3bcc627417580c20a34343866f02e907ce030831501622f746f78299020a1ddc59c8e9d006a022a0b9c033195211cc2b4806103ae001c343857d03e63b1437d8271058205cc337838f07260c547c68b1087271a1c7c68be0871f157434482a703762f8458884290b910b06019800700c23ba40f9427180c21bec15c8b2b179e2c4c305808b011e00d40a88b3b054a0c5400182990ee23874627846d02562d4403c8df083e711cc2be857f0d0e2f0c3378135178105d67c68be882e7181c14c4135854e3e32019c173000e07d400f8af716e601845c386870d0a2f1c0ba81f317aa10fc5dd859d1dda0ae401c8033006a1e145d68b09166a2f6405882c3026a2d220f9c6850ada090c14686031d661c141b6875708b613e435c8bda82eb001c0fa8b8716e62f1c344832f09961a1c2628329097e06b412c8b25113e11141c782410afe11cc2998bad0aae156c0e18bd313ae2f5c20a8635145905ce00381f5003e2bdc1608399175902ae0a88e78800f001c00f820080d3007c045803f879601a2003c3c3003e1314194832d099206b42a8884f000e163c2bb859105be00fc240832306521a140f9837901562a1453f864f17e502ae34282f1153e19445f9403f835a154442786e503e607445e24007835a154442780ab078600fc00f86890d0e11cc2998175175200e400383e51771001e5b78b8302461a1c34282710c8e198c332813f057205cc00387f50fbe3744275842084e32dbc0308bc31df61c240e9ce9d011505d6194832d02ea00e41e981d305be0e4c196832905be1a1413883b90b3221d4328884c877307cc5be4271857e2154327827087272e4c5bd85730726166423f8e5317d50e4e2cd884d05e61e5c5f982430c2e2faa0e9c17507a61a1c19183290d0a198c332846d027e0ae413881730fd616640e98b7c84e3326c62741758d0e1a145b6857304e22ed4331866508da0ae40ba87911d722b22138cb6d0ae60ca419686471df60afc16f87090e961a1442a80630c9e0ee41ec8baa81570eec1e1801f035a2bdc2a8884f15e602ac239839315e102ae575857300de2bb419783290d0a0cb42bb857505be2bfc12d8afb1cb60afc121870904e21d2c05543938726213c5798aeb10d22bfc0ba80af8ae601bc34386850cc602bc332486995e62bac15f859d15e60f3457a484f8d121a1c1c68f588f030e3471547698cfa2f323b3c55d0d0e18ea39cc67d15f919b62bc82008a4719bc2918ba287870f0c5cb847307762e742c7848383e62e9a1e1c01f0402007c57783c317320f4c5b58b7f090615d4336448396fe2dac241866d9ca62e82241c47f0c2e2e9a23fc6890d0a17d411e8b5c87871a2434381ad071a0eec5ce85511eb10eee00f858904010e661f28bc685830f2c37241bf87960fac3728ba880d31b94706403f865a0ca416e801f098a1324100804b037e15842c785750af2122c01f81f317e500fe01f8329065a0b7403482c1065e) (ReplayFast.packedGroup 6 0x143e1ea8bd080af10c402b8dea8a1b08241b3833086430d9479c42ad86560c8415645078d0a1ada064c01b0182032226bc01b018e319a260c11d0f7112260fa823689071ad40b4445786c2115a23fc4e30f39092662a82491a1111f61b18dc888e7360466882431a1504c6050813088df032c119445785f611f21ccc0ed04b90e46113821f19dd0e3e1b18378871b001c00282211709043e197810e87170f940ab43199b86282a160c30906fd09b619f8456826714ec0228132834f3e3c313418b861a3c1a087c007046900b605180fc80370b04736801b071a0e2c1ff80a5014e00b205ac337129d00b63da819d0f6100a605a831880470bec1bd401b8faa11fc237815104da21840d386f30dae220c00d802d0052008c1a18d9d10f2043c295851d071a0e2c1c78633091e222c23986b50b860e6434284f518c2351c6ab8391072a062c4378c4d014630dc0318c5888e709b4430846f068611cc405847f0f261e843578891121a1f24428447f84da21840b4846e88e7220c319826d10c211bc441801b005a00a401183431b3a21e429585250a3a14bc515888f1b7210e441f446f910612943f9446986c20d0c365445b8ca2000a136c36d10161f54693826d0fe50e1606580fa84db09b41c2886e8787382404842cb9b86189a087c7d5021e0294136886e82c70c1c1bf410f85961fcc086852b0a3a14bc1c587d502c6220c087883f068e065443d818d01960f0c2e48c2108d218ec61b419589c203340ca445785f63c0a0b1c2cb02c61fca222c4e10a1d108631983ea859709b4437838b071a0b2c3ea43eb866e135a1f1c33b1b6e10e21e9c0a303090f3613c82fb06c20b721e1c5b1103d0e161c6838b05950b3e6e18d9e8583055c136c38d04da0f341e783e707c23532136c2c1071a0e2c1c283cf07c207dc0fc83c317f61524022826d01be06e46a982870c8109b61e582c107a60e141e783e103ee0f0c1c68ce7071607c466285250a3a1be438c859b158a0b3c2fb86191aa2353c121822104d90e161c6838b070a34c41e982c1079607e466f83eb07c613f469a87c30faa180c62f87d887d70b04050838d070a0e2c16081f91a2234c41e983cb0a4a147427e81710fe61f9c62f859a87c714743e1811106fd0e161c6838b158a0e2c1ea83850c3234f430b8d3f0bee0b0467083d303ee07c41e18cc3044237721e9c3e307aa0f4c1e6838b071a0b040fc8bfb06e233821f1c38b07a60e3416083cd19be07e41b88d1087a70f3c1f0838d07a60dc467343d387c20f9c1e782c1071a35340fc8d18879b0e341c583cd1a660fb469843cd87b60f5469d43c3871a0e2c3f48004877f0d0404c43bb87ba0fcc1f48d3287730f3c1ed8c1e873314ac292851d0a5e22342d5887a87270f9c614438f8a3a14bc31d43858796149428e859a859f0e341c58d3107ce353456283cb0a3a0442160c2c1071a0e2c1678c1b07aa3072167c3e1079e309a160c3e905810b2e05183fe85830e341c583ef07ba34c2155c0471c89057602f815c854f018c01b8cb2854b14f42c6415d806e057404642198686086214cc33d0b5a1354348428d8aa619aa0e9c61b046e283a0e2c5431a7106fe29e815a82e72e9c3408bda82d7131425f895c82cf132c74040ab8d0e1a142c282cf0cc901a63388b9080b301641ec83d31755016657a83cd15e1010e5798bbf17062ef401fc06118d100ce0e588a91206066c460401f9c5e2bd41ef8bb8800f007c00381eb007e00cc2c38473008601641cc8af680b30fac1f18af480872bc45d683f1175500ce01f8033000e07ac00f8af3037e2eea01fc03f00662ee40d680070256156c01f81e703d62f1c3b48b9a807f00cc00381e703d606b4021855b02562e645dd803f175211cc2c28e9a807f06b400380430ab604ac0198059177a07ac5dd803f03ce2e6434480690822105c2e48231160901a629d80391c3e1d0c36e848880b3001c0f58033035a010c2ad812b17762e0c305801f0d12132c34384bf0b5201642158401175210544328abb1c92186a02cc03f000e00cc0d680430ab604ac5c181eb1776079c5cc84730ac213043bb8e9d195a023c5a2815102ce0aac5994043800e07ac00f80430b0e11cc20281568087010c2d48059007e00cc00381e703d62e645dd8b83015639aa021c033000e079c0d68069008615740b540ab8eee3a74244404380d2016401f800703ce05cc2ab81c503862e7c5d78b8b17c239ac3b987771bae3a740218cad011e2cdc0558b4a82e701a4019800703ce06b40b5c16b02571a24343838d077d01a6019800703d61a2434381ad17762f4c1c685870255016601f8033000e079c0f586890d0e06b42b0847300b201a45dd8bd3071a04ae2ab853280d3001c0f581e7006600fc2b08473003e06b402c80690d121a1c2b1812b0aae14cc1c68401177e21c430a8bc48257389c5cf406980661a2426584c5097e06b4034860b0aca2e0c5c98b8b071a155c71540698066001c0f58687170e2eec5e98603071a155c5638bd480b301643048605170d016602c8b97175a19f45d940598a0e00e420a873c807f00cc00381e703d6007c3448687035a2bdc5778af3071a161c01f8532806700cc00f800703d62bdc0f38aef0d0e016433e863b15f9016600381eb003e00cc57b81e715de00fe2ad873880670ec400381eb003e))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa2085c01b021504ae00d8e92815f006c2f840ab8036177a054c01b0d51023600d8ea08117006c74240678036097a032c01b0f0d012e00d85b6808f006c1e84043803614ca017c01b005d0006032800106520c8c1bb816a807f152c30c85c480630c1c2e5400182ae00fc0008b8700020fb45c2401f87e604d2000c08d0002013436481570002132c2628e1700ca00fc0468001003e013401880a9097e0c8c0c984c5099635ea018c4c5097e0c344ae401f803e05e4197832903da00c45e38bd316e608843048043087e186c5ea825b015d010e5e38bd30c12150c1108b73164a0904033826f0e2e1c546f686e10ade386a018c1ed00620fb45b8403183da05e4344832f06521a140188259113e15fc2fa85f70086011c120804a808f011c025c3ed1645011e75f8ca880870fb40954031865e0ca421f861b04b6010c018808b0c0e2f22021c0f51ced00c626584bf0862010c50c89f104862f745e584191619007e0bc8007000a2d7c1f684c90996001c26284bf16be00c46d78b610a6e0014642832f065207b45aa81d5162e10fc00f861b02ce096c1218a488063001c00283d716c214dc0ad877103da3a7c5aa401f80e2001c5b08005099612fc40b804708622c0c20c8a06800302340bc803f00ca001c025814702ba00040028c8516be2d845748b5b00c61b9c0188cae8003001c3428175003e28440ff80ab0ee61dc46f68e1d0eca000401b81e515e502ae0558bc91772181c2b382a48157182c0df82a50c9a02ac5e14175978e2f4c57b8bbb0a860f64153415d82f21a242aa85c50c2a39a20a3c179000e1a240a38555054617142fb861502ba00145748b5b1606121c5b1415d843e2c24573871b1609051e003812b02ba051c5b08bd31ac62ef20a3c15d0086014c00382210c122d7c5ad8063195d012e046803f00ca001c0d5804b02ba051c5af822117a505760038ae904422be20a3c065007e02340d5804b028e04ae1c68bc880970ec4003812b02ba001457a803700961d920aec12b000e05e40d5860b02ba01f421f861b11ae07fc2c3850701da0c046f4415d825605e40d5817502ba006c44f86890d0e39242ac81f282eb182c1f88a0f119a3b7c30d412b825606ac0038b5f178e2f4c57b86090a8600dc70d86f90e321d5c139836d02c2104422c84f919d904ae0d58179099612fc218804302562f1c5e98b090c12106450c88cf17c6186a095c1ab008612fc265843102f2001c0ba81b915f22b9c20c81d11032156409581fe8373182c1f881b883a3182c021800703720fc40f94043800e07440218b6083a3088410f8b0a8373074c5f188cc82eb0ec4003800515ea2c1c3bf804b8dea366c0ba8b71035e04ac2ac804a82eb01840ba41ab82f2001c34486870aaa17142e487e503fd05e6003832f064608cc151810e811b00fc0468bad178e05ce1f0815680972f34337804a808f006c023832d099203d405881790151057600381fe828f0fc40ab408d828e055a025cbcf01562dc201fc1ef007d010e1128b02807f0194344832f06521a14021804b007d01661f48156809715e421f861704b217d201fc007065e0c8c2628329097e1a140fc815d04b608d4025803f15f62f2c5ee816707de182440b8059141d00fe01f8007000a2dc45e48221048617f4046403f800e180c01f8aeb15d22be41218221011b27c44078058807f001c1f7803f16ea2d84121856d00d3018415d8d12807f180c26584bf00d2213c2a7859508563dfc01f4069800e205c416822104862d52025c1f9000e1a145b48b8516ae2e345768b8b0ada01841f780370b3e150c1728b1b00fa1b1c02586e3172601a404686710ca22e44439854d109d02360d581d710962a1438186490a2901a634382fd1e9601a2025c00716ae00dc03084c50992121459f804b02be0ae421d808c80b31654427403f800e2db45d78af116b22ec4110803e808701940fc80430996131422181110a9e01640ab4167800e2d8c1108bdc82bb186427f86b480872dbc3448bb903f22bcc5c180610086152c30c81110b8a2efc10a8c6280872ee45c1800716b61a2419783230d0a08d45de86090442010c30b85750bea235c0768166815f090c4f8406582ae019458083ef17a1019603280af03f22f6a057c15707da2f42032c0af174e01940258bf30ce60de45f84065974e1a145ed867d00ca3ccc5f840af82e60af40d7815d178a04ac5d3800716ce02bc58080370a9a153c5f88bb701be1bf43a080b282bb006c15e81af015e2e9c0038b670d120cbc3438323065a05745ed857b0a6615342a7854b093e2fc40e88be7172a08d4148822113e505765d3800716ce02bc580803707be14f416e8b5302ba1b546f6827103710b7615e82db00c90af615c8ba7000e2d9c0578b0106520cb45be82df05ba1b8c5e287910e123a7439340af974e0cbc2628329065a13245ca80af00e201d403b8073165a09645be8bc516a60b7412082bd0a4a2fcc2458475146d0de63438ed484e3001c5b382870522172c5f840af815e2df40f88172815f2e9c0578b5304e22f142878c9e84e30ca419681cf05ba09c40e78007098a132424286c703f902be5d380af0dc61472057cba7172a073c191832906f20cbc5e28523015e2fb412d82430a1e0dc451e4525800e1a1c3428eff0bc1148e5d3851d8cf22fca057c57d015e) (q (ReplayFast.packedGroup 6 0x840d781ad007e07fc03480a1048b140c0d9c3e507bd01a628f852d04e6171401082450596341454d82e4807f0084293851f0b3600fc05380a50a0606ca01fc3cb0a3e14b413985c5004200fc68282e500d2051606680fe80d32a6c165403f8a3e14b413985c50042149c0d78531035a009c01f8145048a0af418e83671b3a199417280031972333461d857100d106c611080268043147c010853104e610b4183863d042a009c0d8825f1a1906c628f85310c7a06c40d68021071a0dd41e882a3172110b601083411caa06bc0d68f1c87cb0f942168808886316c442d442d87be12540cd87ee88570d1c6ce4429819a3baa1f2c4950bad0f7e3ff849510bd0f5e3fc819f105d0b5e19e8a0b0b620b5a1e8c3491b79095612a875887731e643cf87210da224f21cec3470739076e17a83ea81e3076c07843918c3e1684310437d838a088463e410380720fa4081436f8832150c0db877b0b650cb61c88c4282bb13840ae42c387ba0ee215dc2ed132d08961b58224854f13ac39b408b864e022a113c5b91bf5086e113821a853b0bbc7a74147868e051a09ac0ab0269092619c8cc082f709a47c04133800e0a72054c3690151022e197808a80cf13cc7a3402b841237da013c02706fa04cc1a48019036200ac0d682330196019c3dd817b0a21019e0d881ad0466032c3dd81b1035a08cc06580670f821ebc0cd87b283670a9c3e04067836206b411980cb059639542d485bf036206b411980cb0366147c29884df0a8a064431e825f021a019c1b387fd0ff61ffc1b7868d0f321c841884067803200ac6de806717e106ce13782c30492137c2a283670322097c08681b306de1a343df87930f421f243ed41b390b620dc42384db089505ee1b18067057504ce139837c804f0df40d881ad071a009c0998503059504ce139802702660b2c0d781ad0692137c72a81910c321f043d9819b1ec207fc0bd87ae826706c40d6838c804f06b40d883411caa09cc2df838d0b5206cc11e81af10021f6c3e587bf09b60f5c01387b307a204cc30986270f4a1e5419682a30d150f5e35987d107461f321e8c13318b6090466741b3836206cc342836506610ec61b58330873b0c2c2de438d869211ba1bec021102a1fdc0cf8e6d10390de61b28e6086230bac13b8f8284df06bc0d8826e85770d8c15d42cb8f660b0e3e8819f0f8109be1b5826e857f11440ab42bd835e06c40a288fd04890a9e3d781a10fa109c613b8f6484df17a412d425989c61a6a124c1af03621c1a122c7c10f6e09a43eb4145828a203c41582691061051601f881504ce208201fc26304ca218a010c021060e06b401f831d073a008601f836106c60084414883506ca214c409825904be149c28f81af0a6206b431e814506ea3d843d382451f0e166c0528248848b3d840a281ad0c3209bc17b87e3048a1efa137cc9d19b608846924145867a06bc0d68d0d19a60b7412182cb0d19008612f803f06c60d841b285270a3e14c4332863d028a008441382ef0ca234b41ba8d868043051428f8531004218f412f803f0a620d941b085270cca06bc3288d8708e60dd430b8f60828b09640c3825f007e0d8c1b2834b1086208c419833b04ee081c39687db0f3e28ac54b887e8043008412f803f06c60d841b2852d0a4e147c29885f50cca18f40a288231066099444941458a5a147c2e28145101e20c42d6845a828b06bc32884728043097c01f836106ca149c28f85310cca18f468581af197e008401582c3057e31ac66d830d0289096612f803f06c60d841b2834b0fee1fec40687fd0ff209643fe880d0a4e147c29886650c7a1944685425984ee081c19e87b3048a1f74176826f0ca20962137c79314562a5c40242598f421c8c39482c5096609c2124c03f06c20d2c3df81870f7a1edc3d786510621091605082bc8267173412482450486314a01fc51f0a62096434283231b2618f413782a706fa1ad42fb825f00020f2c29681af035a2d945bc8b91043e08845888be1157e00fc208842917ae2ecc2b48132854f0964191837d04de364c28f82590a5a1acc2e282a70a3e14c431e825f17c10a9e28f85310c7a06b42d682a716ca08845c8426f9b26147c29882590c7a14b41378b9117e20de435985c510422f843048bcc86f3364c28f853104b218f4137868510462fc40008811103a1ad426a84e30b3237347b0879306021e840cb8812865b0c1c7b042e585ca20842d5881885cb16c42d6887c85bb34341108cba857b06bc0d68d7e857706c40d9834106610a9e31a8840854718d43de42738a5a147c6c783490b863952138c2430d39097e31a825e84df18d4408425f8c6620e212cc3431b7908962f486aa821f0ee460d4067800e0cbc08782330c2a019a0e9c4f3077a18fa096c12d05de194c1ab8da282f3272c7368a9302f2067c53e41d184c61e2a0bcc17909f2074c35a81d083a7074c55e81e59526127454541d392fa272c0f284df03a507ce2f98e0683cb25f44e58e1103a507561b18d9283a3272c0b4897d033a07420e9c19d152507462818a92837f197432b804283730ef42f141ab89ea1a8a0bcce6d152505d601b80611996075a0b5c3d708aa38dc0f241678a820f946818e1e809f02c4027800a82bb0e94069842c82b713dc20685ed0891006e33484bd0cc5002e00d800a828f006c72f41358036) (ReplayFast.packedGroup 6 0x101211cc2390aae08ca25fc4cb1e22000224fc3f307ce307224ac49d1559121e2c18577080506ae0d781aa88eb13d411244738aa2166a09ac5e709e6089432b865d026a012c2ca861a87631a1410483b080f301e46f340b7877a02da0a1c49d147d05060a18141005d11be2cc80a71ec511ae31a863314bd010625d804088b3082422c445b88be18ba15bc2b7091511661a48ef085db030c2254097841236d404b8f1f05d9025e18581bb012e244a225c13d089510b6061842c88af17ac7b34451893a12a44d242ed818600ba068c349097611846c6819101a2048203ac3cd069201d45f282ec846f126c11b444b827200ba03ac07507991126461819d11550f3644a819d093a22921cec895033a229213ec8a3033a22ea03bc19d116501d6176834902360e746d3811d0612004448484bb0972030c017813d02fa01d403b83cd09160ac4192827d13da399c282439d873a0e7e24e88dc873b0e7c176839d09aa127447489231b9a1e4c3d0871307ae24921cfc2ed077e290c24e892511d2013c47a439d916613546e687930f420e7c1eb839c873f0efc521839f118a065c45a439d917a22c445988c5073a230a176c26f033e37fa137c49d11fd02de05b813d1c0108de1378156821308cc11b854b021109c6176827088870d24260443b85422b644d34431821a0c42216c0d1005d107e559865114f10b5616a862d1e7d107626c84db1595027e2ca809f15010fae1a48f8a87cb3a2c3c643d786ca37821cec47f0713370c21c43758d5e1e8a014c36b0051060608e8180853716ac2d68a148237046c0688f0883fb1a1c6f9412f825e1db20d9c1b31b11006e71a801a83b70ac422b41b58c6a076a08bc3e512020e241eb854511d60bd41eb83890a8a23ac26f81b511ee09dc1f5838907ae045c49583e512021d6c49488bf06a21514475817b11a506d61f2890107ae0e2408b892b117e0d44342854511d6137c31a81b5125205ec4698d8f0692245c0c8891f09b604341f186c104ce09d428688de836b0e2408b875b1255045e45f83d707121514475863507ca240417a8353036a234c08b839c836b0f5c1c4854511d618d41f2890105ea137c19b8d8f0692019448b8191123e136c08684390d821e6413b872111ee0a6c0da890a822f13ac0c383d707121514475863507ca240417a8353066e234c0fe88f70f92045c3d287ad0e3e1b4410b837283fb234c1eb83890a8a23ac1f2890106a607f46d585b106e907f6469818707ca24041eb83890a8a23ac17a835304c6237c18283670bde07640fe89170756282c13a879305be1e8476041fd860a151426f818f0f8a140c2618f4303fa242c30c80d31bbd0fae6c78349122e064448f84db1ebd0f961c481a5021a0f5c2a28a43123e23ac47b863909b2112a1ebc8a7094a247a1ceca651251014602580508713249c24e891e870f095c1c1cdc304950dd67378916865b0da4330831285970ef42038f0c825f39b4097888109b2123c44484a50fe2128443682cb107a1f4c1f580a3021a05fc09e8139035a03fa189c4f706590576270815c859739b409783df0fa5057620384f303a6057426680e701d61184017409f813e17bc04b802e81a70314069802e825f0f5c1ba82cb09fa13ec26a838307120e1c09783130b560f94395874f083e02ec484841d093a206c44283bf07390f960c383e4883b221c422882506922a641f5c383071218e421c875d08d50b2e16584e507cb127440342cb82a213541c48387093a21dc165883b100e0f946e6431387060e241c3841d0ea21e6c189869086eb12741ba43e5830e176a1efc11d002224240d6813d012605fa1bac3d709c613541c48387094e219c1ba885d100e061c39587cf0f26028c6e68dad10750f5e25483d684df1a6434d86470b9a09ba097c5b1025d0f5e24e87ec87a30c14170439d90ba0dd60cf8806865b1a9c35585e70d7d04ee50582631b5104de09b813b03590b96086844485bb13b4743412f87060e1c26d812f14150b2e79087ec857b12840ab42a38c6a098c1a783ea851f1adc281427389be1402137c3bd1e163c4212fc72b1e61091605180fe80a3082418f827f046a36ec028802e837f0d9c36641b380fa1b1a0d8caa70659013e26a828f0495006600c804e835f00640df41ad8032135a064c0190191002e00c800a828f00640a34135803204d2085c0190215059e00c8e148257006409540af80321e02055c019015d02a600c80aa811b0064054406b80320232025c0190095011e00c804680cb0064032406980321daa021c019008500be00c802e807f01ac76940218d7e341200cc019004239b40d940278bce187a00cc03f00d206c43568021059600fc03481b1073a097c28f85310c7a1ab41378151004206bc00c81ad014207fc2cc86170c323c3c2178027192a340460a8cf319ca00dc20a8166804f06bc0d68027048a332465a8c371aea00dc36d42458862098c1eb41b1804239b435f40698a3e14c41ce863d0a5a06b412f806904e617146be8cbb03623432034c39d04be147c298863d02a200840d781ad0a060b2c05082bd03fd00fe28f803f00d20914298839d0c7a00840a881af035a0a8c16580a103fe097c15ec1af035a334c65d8d0d187a009c01b86db05ba360c3098d7c854701a4281424580420912034c0211cda1ae201fc0210d6e))) (q (q (ReplayFast.packedGroup 6 0x136c19b86910f3e1b441b9879b0e1e1e4c103884905ae1ca405d828912da0d1c08f818d032604647b480eb049d08664cd89571312251405a818904c62594506820b12f606f44b6886b071d06f61a8818704ee0eaa0c4c6851336255c2d884db13120cdc348879f0da21e6c387894506a236ac1b9896d05d23bf41a384bd04f23ad41b4820513423ca411585b51cca02ec67184c7072a08ba083c0eb031102d645480b5037a041c4b289ab1336251410c89ad09d616ac26d879d0f4a1e543458633134108664cd89ab037a02d426d85ab06ca25141ad818701962684319868b0f261e643908d93052a09f20dec8a9016a06f410c86b5037a02d41b18f0701da0ca413041bd92ae26ac4b2899b0b5e02d40de89ad0ba2136c19e8434837b25144b2835b030e255c19e83650d0a0d0c10389ab0b5e13dc4a787930f361ca4387827514ba0cc405d8dd31342255c19e894f0f361b3c4b282650b5e162c247899304a6269a05ac8a9016a0fa41a480cb035e36ec0de85a101da0dd205ac0b5115110d60d38944816b25944c483371356099c4cd80b50f3e1b443c584db069e0fa44c48e8f036a02544b643e9931226ac4cd89570b5e09a41f486bd0b8e34121f4cdb3128a266c4b2898912ae0cd44d583e9135a13ac7ca43e992ca255c4c486bf02763a3c37589a1091e269a1c7c3471b2a04640d6819285a71cd44d642ad9a760fa4616410f8776043a14ac33b12d909f61a0837705d2364c180896d12f618d413b829505a61ca2127c0e7005d02d64d580b51311008e19f802284670bf478c420b81da076413041e78242093a0efc20f03cd025606582fd037636d4156820b025602540ef871c8243002c09082330a2a260a119c1a10242002c11941218016048413e438381da2962194c1ed01f90c0e19a833311910b662ca85c8801723c41e682d9001617cc194842685b312a418182d886eb09740f480f685b3067c16c430380160d8c18184f904710c0e254800b060601d40e5824b1c7a11a41c1430380160c0c125819f0c550c0e0058375095208dc2958a0b093a11443c9830312ed0dd6005886b022508e635a8dda84230c1c1c741e786ce392a0dec349019636ec2e183490412032c11c41af84120e32023c367069208240658dbb047207f402580471d5d04ce07280e9005d014600380508243002c1b18f07060e002c1ba84f906c6376c35a81070b8e3c1c2e580ed0e1617cc1308211035e0ca40f381ef03da157c0b080f6820f0d8c6ed86b506860824065813307620e347848107037a04821bac00b06970d8c78380ed0bd603f40f6825c865303b47584133819604ca125c4f506e908de0768f54801708dc005849d1331002e27f800b046e06741b289d908d227141388d93137d08de1e685250952238c27f800b06ca364c27f800b095211a41ad81871e460d9426982370496171c24e896b093a092c2d5863512a609942e58d008497134c0658f071e120ba4086849d12ee200c4b5423792fa25bc19d827705de373431a86c10f2604343948f09040e032c4ac400b801608dc4ce819d13bd002e11b800b04f9012619e8386801712a411b893f09fe1354005895113320cf412b87930f42092c23489748017044c06584bb09723c244cc83290f261e843138dd10b9a191c7b480ff01ce01240058484865310e44b48283878616a421a4237850608dc28d4283833a129c11bc4d7046e12744d24237846e114c23f85d10f4a1ea43ca86cf0b56388433d860c846f08dc26b850c846f08dc28d819d094e08de29684d7046e135c29782830a5a13fc6ed834b0652256c4a3897f040e0cf450581870f261ca413b816312e10ca626b852f0a5a141427f82830a5a14bc6ed834b0652113c3c98a0b0a55113e27186ed0f42189c6e885cd0a3a191c15b844e8a5f0a0c7a984fe8507135c29684ff0a6611a4141895b128e25fc1038a0b067a061c1ad879f0e5a09dc4b889a5093614c40ab428385061416297893285070d74271828314161e4c37687a10c4e37442e68647097e109c15bc4f3077a3c447588505056d0a0e141801512a6126c61c453389ae14b411bce3d06ba138c44b8a0b0f261e8411b88a48a63029400a4383913a0e0c44b452f927236944a0452d80ea032c03a8427098f029407f42b7898e036c7c282b689af06744784253877a135c1298d891c1d0a7e767829e8a5712a424e89528a4f12744dc45258952146a291c09d01fd147e32d86b48a3b173428e8cf7148e090c6f48cc68a3b17342c7861e894f12a449a44278952129c213451b893a258a28ac19f127d130e30484c283030c240c044438616110a288c209010d04ce3a2820906c60d0409943ab85ea0eaa287c3d91801143624e89a28a0f01d4467444f889e055a1c1c3831415140650589f889ff18ac0d0819f11c5074619a81d08507256c4a5804f129104ee19b813a85030d24065818d01f6039c075812a823f0d1c08f818c846706744e742018b5628a2028c20900a10356053859901a906e622581b883bb16842ba86130be90356186820080d708242e080d503ba0a0c035405183c20cc414081e300a104ce099823289f7146c6e244cb8baa132a26bc3bd1e09132e3368473840211cc0fd44c983fe16046f440bd87d202f2141c283008513162fc84c31ab618046af44c38bfa181c6ae44c19ade) (ReplayFast.packedGroup 6 0x942124023850e0394522800b804610d40cf819d001625344c5898502420cf41d280e98c660952005c023086a067c272828701d2043c0e0835f03aa002c32786990f4a1eac3ca86ef05121b7c06d872483ab008c07481c103b6043c21a819f0b8e0f7c1ba866703aa000c55585ad140507562e383750cce000c246829b15610706011819f092903a608e819f050e23fc4658907067a0e1c47781df0849024e05c809301d203244c7802e81330484014c48d022d008e0ce828709f2070404c802300522a5c024c121054100a671e8897114a012444e402386c60bec0148022838313e400e841f0905007614381d5001611b4521801d030103960ea8098810f0c2c13c81d90bde26540e0802f01ca083c04341df868e0c2c0ef800701c5077e185834704f217bc0ef89951d6a00ba0edc86b1b4d052e1008a1a821f0bfc09b40299cb21ae2012c4f9005236ca00ec9091e42009400e814e818f127450140c58242124c22740c18782114205cc20f01ca102c06080b8817f043c1dd82c30725026e19f82108133002c23682a0802b179c223400b87fe002c04d8015013236e408b409982a60efc19f81170196135c0c689a912f2267c1e185a90745005600a841f022d005619f809902a6135c227801512aa25e4024899e8137002c1ff83e909f210ea00ac19d1351002e1ff8143002a104400580bf018a107c208800b023a242405d833f0822002c184807506b6061c04d814a818b1044005841f1bfd02fe06280bf0822002c184807506b6061c19f811d121202ec06388d70137081c04d40c780ea0f940a540bf817e0316208800b061201c205fc0750822002c22689088137282c19e85b1045900561ff8143002a026c790861106120cfc08e8071122a2474283833d070e23cc13c813f03b5026e790830900e2246c283825f07c9024e07e80fb01260322038c011023a242405f80c7035a112c049817c802b026c1ff829f02420ffc0a182591baa1384062814709e60f1c31f8071002a058a12cc07502420674455835d112d026e1ff8259058203841848011067e026c1f442c19e4222ea04dc2c106ee0c9c00a809b012600bc064872e86f700640c1435d9baa02ec1f2425987fe050c2298259053f2a5c090425982420cfc0a180751baa13840c8829f118a0d7427984070d4a173412c87a50f2a22bc19e825711790a7e19f868506ca1abc27a8381053e0dea1ccc33f0731114e0908a9700ea048419f84e10326113605d88c3115e0f96103826507ca0a62116c7930f361ca438782751d4608b21ffc3ff0286114c212845d033e045c6dc8909089a26ca22ec4d7033e250a212c3ff0849114e1ff843513b6067c551444d817606221ffc44d033e10d41a38121023a063400883ff04dd11362298435028613540908347023a063422e844d019601d2226c347023a063405d801107fe113445e8693115d11761a3811d031a00444ec88bb1b3e36e40d6879f135e024c09e86d102fa0ba40e84453886a04841ef88b688a3138421480cd13f50a2e24e89b081530a2c2148687097e16ec054444f89ae250a21ac42b1e42072a145c347051504662d6833d02310ffe06380bf035a112c04988d0874b135c4c3439f877a028c0e983ff01d6039c1cf4245877a028c1228ebd0806031c2c94143828612745174137823a242409b88e6873f0e9401741438a4a050c1cf83e9083f0c24098c13106fd0fa627c851f02d10f8624981168287050c0cf852687330c1c2ee43758c9e107a144c50114ed08a619c835b0435087613b83390e66087438f8f6a843b1cc439987290f2a087210dc2070b5a08a4144821b02010b26270811285171384164405789c2015a114c70d05163cec114433180f6111a156c331093e0ab2198c3e107da0fbc60f4329985a0f6c61343199ee234ba12ec15104b90b9e2f58398815703b427980aa853b0a7434c42d781423682080c26502010b4e07f810701910b3e05280f88593015c0ca425d893210ea055c4071e5a133422f80aa82bb13dc076825c81130f2c0444057819a101c0ae805684bb17cc77b413386920fac065818d04ba045409941a386a6068a14ac30b1b1509f61758f6a84c3063408686f084bf02ec484425d814203da129c33b034d093e24789a2849713b4139422f88ba097a115c35f06321bda105c523005d06262d88189141506ee78a8a0a831337943cd412d869e06d208cc5d1034d02d67368945023202d409683bf135a266c26d818912f61f243d287951b9a25b40dd83071b26151c31880d883130d04400412d9336046405a8957031204b44b641cf842e1cb20c4c33f02a60264169897a825b0cf40c3863514561e4c3cf87a10e4611a44bd83570f9209dc09689ad0e5a269c103824b12c9046608c88a8823f0b3c3e441198232032c2638422823326244a2899b12ae16c419b84db016a1a443c986ed0f421c8c08f811906e2098c4b2818912f6073c3e489ac839f25ec4a285e90c1e12dc4d381290c8e1b7c16480db039e09720c4c4db0d221e4c3d086ed06ce076410589ad034e37442e686471496096c06d832b05ce0a9a08cc99b12ae16c426d8989066e1a443cf86d1128a0d440c38373031226b40d385cd0232259474789450b62136c4c483370d221e4c3d08dd10c8e069c2e682e9037d08660a48c6c823f086435c41198b62)) (q (ReplayFast.packedGroup 6 0x10b46e98091097612e402583c5090102de1eb802a813f0024476892f118224841c48dd080830fac1a48191031a0bb4020409980120314476402b9cda002405b809911da230449784eb013e00ac22b891911f2136c149409f8012026446080b7125e13ac476863512060c6c17a8333125a027c48c84db0b5606d40d386010b9a09447b388f8816f02640248117026a36ca04cc0090b963dc4476800911c2240c1a7892105ea0f8c6c7804f0f26026419983eb0092045c46080b70d7224bc697811f060a23e205bc0091182061c48c892111c23b642f388f9016e05b448783a9047e0e546a541b980123a0a0bdc4e9030e1364117408b86ce0764182808b0d7234344b981df0c52165431e409f801224b4460835102f6363c46a408b8bd20dac0ec8305037e196412d865f041e027c04541b1801224820d1c009155106860048a6c833f0024476419d94ea16b42d58a12825b0bbc12340c588722482024ce6d0091026600488e1125a099c17a83e3124101d60048a8c809f00246e6843909b62b32024c009091e2482011c009058d002e4818009801601246ce8323088a013c01180090342067c062404f8392002e01183cc8013008c03a812d040202646c7800b11360804004804f08d2227204cc201013101d631580238046068c108406b880e39d2028c5eb04120d9c0fe8dc903c601440258234801304b4456806b001210ac024400980d6002c0048075022e09bc0cf848d117901ae0d881a300d606740cf81a1126d06760d881a300d600244de819d12cd06c6035800911ca067c45940c580ae250a03bc057088901ae254800900d601dc6c780c5039501de0d1821100d701ac024807702ba067c00484d5004606e40d840778012008c03580490d0a111403b8057130d01de01181c080d7008c0e58009840600240ae8048801301ac101807506821c2c2f9847d00120ec2035c06b03e6002c03b41f38046002c44d406b825a080c03580990b4a008a035c2031e4601ac0118449068613840c8810d0676008c44b82990c6a1e642348721113a36c4177889c80d70d041b281f30be611f4113806a840704b41018201042301d41f0420380463c8c10088990046080444b844907ca02ec6ea809981320e72100ca970091079e2bd82e283bf0c140ec8dcf05be25cc09f8e0a80cf03b403341db8bd60b9c076834483ab0e540ab402d85ce03b42f58447005a020a0e4c1c9092201240ce81a1152e27420e4c049152e068c0e0c48d1282068c246819f130906e649a893b05ea0a8a0d8c933033e2532024c1a3009103160d180c5033e079a062c1a3018906b61cf801708c206e20d1c9110045064e1b386828247136446d40098012048a077c33301dd063e08e81de8317109c211414381d609aa09ec143146104b60a884d6816f13cc05b412386560b52078c1b1000902fe05f81568047048c24e800b13ea008c0788f231486288402789fe8247008c24e8123001623a409e812d009e290c47a413d8246127445e8187001623a401183431246172c72185ad061a2f9446e826507ca08a405d8d251baa171a096cf231249048e0118e4f014600b407f830d0245049605085cf0e4a0dec0c2412381460dec1e940f1804600a427c8483004503866be80c78d6a00a61b2818a8047008c063802304de008c014800b09f203842d881c90146172c23584fd025a35846b48619098203fa070c0230052127455040d3865a1ae2011c19f0516067c07880e101a6002c45982f5040604ec3c987990f3e22c43d087230e421b440918125116a008c3238661055e2312092c635066a0d3413b80ef04fa0eac10f84b509fa0492091c123027e22d41a6804f0ec605ec462864708ea230a08cc13f1b4103c60cf80e101e2282c3cc8721014204f408c863505ae05fc21889c6823304f407080f10142134c24d811902ae02ec0c482d7030605fc174810d11b60e0c4db413d8016034c07080f114161e7c36887990e420cd409c813f027a06b42e58119138e18d41a6827701de09f41d5821f161d04b62e386bf1af903c6070812d0142060c174813b01e104b600580d3027204f40d689c10233126c263815681c300a40cf80e081e31d1c0a140ef869a2602069c19f13c100a650480291196067c4574029941209bc0148a090016067c45984d501a6215c09688b081a7067c2f580f101de034c2f78477116a013c46240ef831e38140778115005d00a6504800b0326068c0c3890511ca0ce426a82990f26070446c835b040e0464394890704ea09dc47788ff060a0b8401441c19412064c0d189050b5a135400588e50672070447f849b02ae0b2c01441c18b9a17cc0d389068347064c50488b683272824005819f066a22cc4618269032622c41a7820709aa0a642d6879b0f1e1c3c10d8f4917120a444c68b8e8327067c50488c3117a0a643cd870f04d22824005819f11660cd431c819301760c5a0c9c7990e42063c2708e05032603bc0868115063e0ee4188802f05d2265445a40938bde024a098c0a11501048668e822119b1039613181b480470c14450401d84c60bac0d1400b80161344269801d004610ac1ce402389ae266200ecea50017007401181cb004610ac00580c48047002c01183df13c1009602987108047002c6ff401d803a0a1c072401d87d20c24098801c8017067c011800b050e) (ReplayFast.packedGroup 6 0x7412d815100e20a640cc827a81df007412d8337026e07941a6827705d6048c10182ff0f261e643cf87210da203bc13d81870e52085c31c81c0824704dc0f280cb0692063409181c0803b0074099c3651e0d007618b82990092082c09b81e502820c5c14c801d03762a5c0ce401d82820c5c14c813703ca096c19b8133039e2444101801d0376025c790819c8267050418b829904b6139c09b81e50caa25843d287950266080c17f81bb012e10ac0ce4317826e07940a082f904f601c404b8f6f05ff10e40e0420b9222080a09bc2f908d2082c12d86bf04f6066c1138199026e0a6404b86eb05ea031200cca970031082e1058305044d082e10582bb862e096a105c20b06c208e2105c20b0602096a105c36d0d7e1bac19a829881c70aec16c40dd85fe038a04ec09d01b902e605c8a0d0192082a171c2e30bfa17ec67a432984b2282c12a42f399f217ec67d42b58af22732159c23f034609c416c417d82fa0aba080c2770201093e13881c0849711941b540c58d7203120e4c1c907de0fb41ea8c288457298c22841c986520fcc1ee8d4c834b1dbc15a85551b31058e68a8d1d082e3122039c19b051d017633380751b09006600c81c90336058c12d824b1561006600c819b04b6137c708825a80330c1c17c851f0d62054c0bc8127003208ac27d8f33033a0bcc63884370566171c1d78c73082a31ba00cc4df034a01741c7801900e603f2115c2f318ea194421b85c7029631ca0e4c2f9033606740e4824f0a3e093c3588491086e2b7c1158a1e849f124455541c98336058c281825a833b39b40e44199866a06641278437012e28242e385cb091e18d417a8acf143e06740de8d25060a05e20ccc54503310cd624781c0862f066c13d42f991860c5c19a82f911560e742788931124613647a68a4311f50e7617c88ab066a0a1c0324335812e0c5c26f8da711560be6252892285ef0bdc1048267063d0bde132826903950b8e68386091acd048e08681228563145c79b427989ba275a0a5c14b0b5a16c456b4249880a03520cfc6510549063e0c781f3068606c426c802b043e067c19d832b04ee09bc1ab81871e9a034c791831704921e4c5f28729040e0c8a0c7c19f065609c40d8417d860609c409e408b891e0b0a023c1e902fa0dc4023818f069e022a0f4c15904d60bd4128817d033310ac05a417d801605f4178832a82fb05640f9804b05d2038e13c8049023a0d1c08b80e3056204fc17181e902f9056617c800b073a0be40c982f7047e054419a827d09d60d7c0ac80950346082479387930dda066425080db14b221621cec151066a0be41ce86bf0dd6126414d439d82a20cd476c82f9072b0a6c24781a2832b0d1c0ca43938a9e155431043898cce1ae403a8c80870f1afc19c80c48703130c26286030c1635b21bdc61b1cc618821bac3370f1d0dae1f387530ebe0c421aec19b063500260048e88816b002405a416b801205aa094c00902510d3e0048f70868b00247bd43418012395a19cc0091ead0cd60048efc86670024720433180122512196c00912ad0cae00488f886470024470431f801227ba18dc00913750c660048964862f00244964311801212b2181c00914710bee0048a5a85db002454342d9801229ea16ac00915290b2e0048acc858f00244f142c380122682160c00915110abe0048a4e854b002456e42a38012288a150c00913cd0a7e0048ad085370024557429980122b82149c00915c50a3e00489dc851700244e442898012270a13ec00913a509ee00489e884df0024460426b8012262212fc0091549096e0048ab484b300244fb4255801229aa128c00912d9091e0048a6e847f00245304235801229ca119c009134d08be004897a845300244d64227801226aa10fc00911a9086e0048a00842300244da420f8012285a104c0091409080e0048a248403002450e41fd801211520f9c0091151078e0048a4c83bf002452941cf801229520e5c009148107260048ad28383002456d419380122ada0c8c00913d505060048ae4826b002456a40d3801224ba05bc00914ad027e0048a26812f002453884df00123844538405180a23d9c22b8349016d014628880b1069201447ba80cb013e045c04b8009093202d2068c6b7034a1ad204fc36703b2116428880b1028208cc1a480cb012e3d9c0688f5b088210fc245828f0c8e027a05bc2091ee636ea04cc61f0c3a103416c40438d0e1a2402140978056110c13d8096812315d40c940659cda012e02580910056166403280b68123024401580091ee20ba4182800911da240c18188d51182026449088f91c82061c3cc879f07c609dc39081ce8123024403280c48123002402481170d72024405385cb1ee20cb47ab86371a460fb468f40918012024402481170b963dc40698f570c6e306469183f11a3d02460048049022e1ae435f85f7005605441e58183027e3d5c2e58f711832024469140d5855a055a062c0090b960c6205bc009001623b446a88c1125a0d4431a8a648123023c74e87770fc21a7c6958563054a328c64e87831a2d019600488ed05ea240a020c5d5066237a2015c02b06922f940158049022e01043748064808301040158049022e378423481690dd20d9473886b501aa012e00489210942243a020c02b016e172c0248117008204546f0830d02d20c9435a845b0dd2)))) (q (q (ReplayFast.packedGroup 6 0xec05183fb191e3b1c0268c650076028c1fb8c8b07f6323c00280a7003e02d4641841100de044c33d8c99192a19d464b82d11cf5013601d80a307ee322c1fd8c8f009a0014036867b192a19d464b83b71cca3244208860502d5028e02480050076322405183f9191e1a0429d867b0cea321c64a8c9708f607b46328c830ad2030462e82a9051a324420a8605037607043ba40c182aa092a051c03b07fa071c2cb8c870cf219fc64b8dd91929021623281550369016e0b28c5c807700ec6458141000900ee00281730182322401d8c8e809311b40be84990092323c64c815f0cea19ec3408c97192a321c02d80a71d96320c74b80b5082200140428c8b00de044a042c4dd0b060fdc37f89d705fa0a3202dc049191e19d464b8499091e053c1614049893205f4247805b03060b0c051804880b705f423680dd031a016c632847119160fe45ff8085190e19fc0c2ced71929016e02d8184831b037464b86790ce2321c64a830b0b95060e24c848f0586057c5ff849902fa00d464583f51912001401c8183192e3a4433c8c65190e326400f8c8300c2022400586d701fa1d5c21f843d036217dc219418382be2ffc236805b010a060a0afc46d191e19d433d8681192e32546438ecb03fd053e0a78c6508e2322c2c18c8f08da19ec3408c95190e0c1437f414f991e057c0a78583191600d40c2c0a717fd057e371815f1915053e2368c8f0cf61a0464a8df5190d021601a8c8b010a32241fa80b395720012042c05b18ca017c01a8c8b0af2054418281030dfe325202dc03519161b8c0c280351916370464480390dc602140a8817700b6022436a8dd7016632546fc81fa806b00d40b3405b820a016c0308c8305b6053a0c2c03519160fd464480390af202140a881851bea07bc64a8c83016601840ce403582a200d4632847100d3018c0cb8e33011d00d60a8803502ee321c04780690cfe325201ac0050416018c0a88c5d006a022436986d91b361d840cc818d00d2325423381b508da199c64c869f0a1e324a0ccc06302a2317401a80890da638746328471032d01a61058085090e066464480690da638746cd8063031a3d042368196831b0ae416d818c8417018c0a88c970a161d3433c86710dba321c64a82058112172c01a82a918b9066601c806302a206640cec7430dba02220ccc0b3192a00e4031815101121b4c70e850b192e32640ce81970ad611b4753418d8f22320a089cf0102d5031670e8198812b1afc64c4073840a025417680c5001636e403980b4818b095431a82f1005602d413882ca80570d2401581130196133c1304095840a002c04a800b051e0d24065836d04aa0bd431a819b016a044c0c684cf0596043424786c1053e09d418282e101890816736820e81d3136407442039cda0b1a0fec29b0dee064a0f9c32d03cb066c10841cf958605f411941c98a9e04420e0c757031d06ee1e5858c836b0f2c18841b187963ada0cfc3cb0735023e1e5808e833b0f2c728419987960eca0cbc3cb0769063e1e581fc82af12ac0ab4181872e055a0bec49702ad059e1ee815682bf0f6c0ab415387b2055a0a0c3d502ad04e61e7815681830fb40ab401381d6004c06040438086059a09bc2b304d504b608d813c81cb128c0ab40e386b219443d08ec3025900be01784af09661a3c096879281bb126406ace6f0169034e1c084c505e613142ff860519fd02fe029843f0c3d02f60af80bd18ed02c620c841a81072444005407f847e0a6c071819280d7058c6228415188d014e20080be8017002c02980dd0066002c0a98052801706c4035800b03e501ae029811d09420a540ab400b80160544019400b80a60c1c09980d3001606c4035832b032e1e943ca84a51e4e07cc061821e8017034c035832b001603940cb406b89d609ba029c05300ca00ca029c469031d012e21c82c6805f0d6414e4025874e3c3c0128c50803f01fc0f7808303da007c09c804b01fe03f40588053005d012e00f8e6d061a0c2c02540538556014c06a401f83da020c0f78f63059a07b404181ef02ae072415684791d2a007c1d484e100d5007e00f8bc707de2bda041c2cd026e17540418383022f012408b413783de07b4201815703de07b40e4411b8052072c08d835d0631046e08d81df091e0aba08dc029039604dc00481b50636061c31a8edd0f321c843c982f502360cec0a0831f042e1ca413a827707a20c0a0a0c91100520a1c0254029823600a4143814102f900a601483188283046c180813282370c6c19180b702360d0c54b81e309b63d34400830282370c6c0e5811b03360c6208dc11b026f1364157411b850e072c17a80b71e9a0c0c18280c48187244408d802b0092242408b80c308960602096c65106b20bbc13b87a10e4604b43948697058a0c6c102824c81cb03943d241238c6a025a077c337067a0822072c7951b3e06c2038c19f0581007626380cd0489006600c813703ca007412782268033007411382bb012e0be400e8227003209ea00ec2f9003a048c0e080ef00e2073c488825b026e07941aa84d901ca080a038c14101de1afc19a80710c1e0a620a0c1410be601c20a0c1cf003a048c09b81e5003a0ba431a830d04b609ec0c3820b06aa08740e841238616025a077c30d003901c60388363047101c613d8141026e079412d811f0381007617c80ef012e) (q (ReplayFast.packedGroup 6 0x166400d81db008606cc0ad4039807212f403485a30087084c7078caa80733d0471485c9080e3b6c27080ae804f021427b801d06d21a847a08e29004e1f1c2e48577080e1384021402d9e4600741ca4009810a00747918097014e00b4504839501de002403e8039091e080201cc5cb069e02b414481a1027a00e412a817b0312104c67940ad85ea046c1318cda80fb0a8c12381df05ea01f2053c34f010a00742e580a101fe03340378f23060a166407f85e7005a0dec0798315008301040ff4097803a0202045cd6f017d021600e891101030974026c08b087500ce101848f05410076019801d001601340d183df094a09aa026c01d068e367402680b500db066c02cc4a5040501361ef801c808b095c0d1403387320072015c633040500767918ed9008a00cc032801d00560af40d0402b808a00cc0328339069e0134199805904060b040c3802b040206f410e81d105960abc222811501710166022803300ca007415e404d867601140198065003a0ce42e5834f04fa068c16c818706ae09dc0268297021a111412f806d0b9e032c0b0820919ca28ac10b8e24809b0cec4ea4033867202d41618251045e136440182e5006501161a785cb02b2054476c830f0316347c23685f70bce0ef40d88d2b1a361d542b580c4807304f41318258801b186c0698018800b01142a880a7000a00342a5854d0b2a002c6b28d691a4201340f48911007101365348022808b13bc13980059cda00342ca86bf0266152c0538005001a34742a6867f1ac100162ca86b70686152c2a8800d0b2a1ad435b82850a9e09e40a580050a32145c1bb880106f213ec042865105c5001600685510a9a16540028045009a025a022c595001a029c2a682870246347a002c5950a9a152c2a78551014e0034002804d012e0a446a08cf3008a08841b88a9c809b03646c986b6808b01146bb812101be33cc1108d608073165400c85ad0c66080200fccd50272335a006c551014e07e42a78081000a01340f7854b0a9a165c29a800d0072016461781c508c61bf43a083a1003e02c202cc059001b02b469e8c1d1986071411086f50dfa366c74e8a831a7e10fc62b8de3001a15c40728d430dc602f2056c0ad183a059c69840ad80b204e4613404d83f2153c2cb802480730164619401f814e007c2cb854b0b5607e4056401f83f2153c2a685950b2e007c026830700710136059823d003e16542cb81d5030207e42a8854b0a9a2aac4f280c10616066c02640c18246030409c80d48167165c0ea8595155629442ca801905d204ec05940d59aae0df467440c1994a32dc6014039824600e2059c437143d007e0598597030207bc0fc80a70aa2016400f800518120df4120824317f210fc61840b38b2e07e4053854b015b016461740a78b2a029c73680188113153c2ca80a701120062053c54f0a96029c2178597057e02b416e82bd059502b62cb82bf1cda05f414f40a78b2e029c05640b19cda002a056c2bf057a2452053c00b0a9e02262a5827880fb1074131813b011101be07e806f007201f421f82b50791028e6df80aa807300e46a98c33196e3502044c421159502160bc85ab0b5a27f2040c0050bca011460e4039807234dc0a98c2280730e2c01c406b82c602c4035407380e6351455c8c2480e705cc02c8c3480df058479780fe80ab0d1c02a8779081d01b60d181d504bd0186030801880d30d9c07682e70bd6299c0f08f69028d018e0f18263007d01861a085c705ee341202fc5c706823412017c6510c6a0cec017405b952e032c084404d81aa0062024c0d5045100fe039825e807718d411a403998562b046194035860a076454084730aee15d40df4029805204f2012c025157205cc6054025981e0164670401f803e07e40128c0f02ce339a012c1411572303200fc01f03f207bc01a8c05004a302c0b98c0e804b153c1d68c0f0e022fd4012843f18260dbc6088619182d00965fa854f17ee03e4056800b1882304c0e48613004900d60f78ab9197a00d402c8ab919c215e4380854f039217dc30c83ad003e33bc2a18cf10b3e15b40d48c4301e206dc0ba86f505721df409786230c96174c77a8cf4806b2ae467b401f80762ffc059801f00762ffc0b78034803f00ec5ff805f00c231946418039003e321a01cc03b17fe018464180631916161c02f8c650cfe19e464a8e03192d00d601d8bff009a323c02d8c970cf219c46438c95006a32241fa8c8b0a161d3436e8204806b00d4208803f00b6325c3388c950cf2321c01d8bff0072001404486d70eae063c2fb85cb060e025201ac0b5009a323c01d8bff006a322c1fa8c8900da319401c805b192e19c464a8679190e012404486d90ec202147648c5c807f0134647805b192e19c464a8679190e01a464583f5191200fc05a806d1d9200ec0bf406d80762ffc01c805b192e19e4643804902ee317423281b51bfa022201fc03b17fe013464783f5191200e402d8c970cf2321c20881ef0112320c36a86d30ae2375c6cd819f007e075c2328c65057231740bb810504460202034c05b192e00ec5ff850b0e9a1b7401d808f17fd016e01d8bff00b6322c024806880b70134647803b17fe0fd464481030309013633d8c950cea325c312858900761b14124403b809a016c036803b01460fec647867b0cea32542898c9680db01340b88c86809b) (ReplayFast.packedGroup 6 0x2400a8009000e002c00281f9014a166c00d8090802b0054003801905ee007c0f481f919b90056003826d0045004616f827f19610026003800b00120054008802d068607d402d800700162a5c1a083070602006401784cf0962136c6e9820f051e095417680bb067a0d6c080402f80162a5c18680b5094a001c0058a970b8e0d04183830105d20d3c34587930f321c8401881a104020b046808bdf0676085c0b6402d860e04b2008c015000e009c008802b80c205140054011801200ac2a581f5002100ae00580cb0911009e00386be802b3b8c0054009801607ec0048015046203fa00ac00700120ac42e3800b002a11ca00bc0070bb10046003800b1c3208341c6400983f6002c00487890016002421580108027001c28f837e802300242a8800b039a005c16940098aa2001c005800900220dfc35a836506ee0cfc04e81cc80230024003800b0d7e017403081e90706053401a80008013154400480070d7e1c74008808d070d004610a803f000e1afc00c800100a2136c2d5812d199a3414133824304fa08fc12981928013001c4c88f06800f002c00480070002002c54b8011002600b4017802b051e009c26d8a0b0d1608442d480cb07863c22017c0070002002c54b803b059600ec009800700020044016802f024e002c50587c90f561bbc15380db070a080201dc4a5002500be0058a9705da014c26d8f7701960bec7848283058100b60098007005a1294160402d8f261e8400980110f920162013c28b005e0a22009c011000e00040058a97016a009c009828905160cec07187930095004e0038001004e030c0058a97005a1e4c3d08012805b013c194402780160c2408e823a8027001c000801100162a5c6e8807500e2091415e4011800e00040088049054a123c00982928023001c16a8191068a061c000800b152e04d41a18011069602dc083802701fa03fc15280e70176032c138809f046a0cf42d88207060e04ac1164027801602940ab401380162a5c12282bd0549004609a84db0016373402a82810469001e2348011000e03bc00987930089004e0098007032609f43d086270b9a3744323835f03fa1bb4013826b09d612fc15b8156804f00440038013032609f40778027053603a40d1401188d2020c003826b007a001e0058007122201040168011000e0db4005801300021ae404f8135008e16c404383051a5200ec5fe8ed11a5d0106009802d000e0db40058093000100b6008800706da004c00086b9013e02dc131801f8016043c0dc40078022004c003401186da002c34a835300021ae419b80110c3e18842e685a9003e07a401687930f3e1e84368862706e608dc18d8263042200ce06584c70315007e1b686950d72002c00880250c4203f404580fe80230db434a8011006601040058001021e007a020c00b1222000408781510d7217dc07f80cd069e172c61e8d69008201ba019c011009a066c24c82a0805b0cdc3488e2309b200ac0cd82c280230db434a800100161664016818a800f06440cd822880031ae400880430002002c067842901ae391c00c803300ae0cbc003838c8067002c094814900d231e4301860b18fe31ec0ee81af03ee301a000c043000200440318033001602a409b400180c6064c021800b003210a40008f4503960bdc7ae4001801603b4008826b09c203341678dbf000208ac055807e80c7010c008806700c60064032826903e501960058b9500d2138403240678086002c008806700320bdc5ca807700d304a410c40678086004401980670022002c034832d06320b0c1318f5101520942034c00b0336080c13880a90511019e008828b033608ba032c0cd0145018e008800b00ce00ca02ec5c7068234a202ac09f141604d2029c21b14160bb2021c011016a01b401ec4a5034500e613481e48023002c48886b90072010c00c80110b8e0d040298d0504d20152008c00b014200644888143007a017417483390022032460382f7099633dc60b815319d50176005891100ba1d1c17b405d99ba0c2c0dc40558422086c04f811f0401014e16c819304fa097c39a82088087002c48886b9007213cc0218053001617ac04c88b880a711bc00580a1122201541bd861f072217241c9855700a60f1c26440558016028439f80728087282400540398d72002c0a880750cce00e42fb8d6b014230fc55c804183621424047403980ea002c35c8667122200e42e38341000500e600c80750cce343c6b580390c1602246b9403d83a6039c0d6403980ea199c68780190c06182402e8dcb000500ce0948149071100b609f82d6804f0464012c0a10015007e0508064803b006c0f3859a803700146e34015819a131a009c01d022e0026004801d1e4613dc2f3801b0c8a0c4c192831d064e004c29485190a42056c2048d890b4e18ec07581a50c320f24052840480273c8c00982e9024a07a2009c013001200541858096802b13dc00d8225001200b42148f23003a179c30d859906260c9402a801f00c601ac00a8c4b0101005601e80f50029007e012803d03f2007a009c01b0c8a186400e8f23010a00241898369064a00b427b82250bce009c05280331dee2824066819514c6004c0738079021500ce2e480f303860102013c0330456015412480a10336013200dc0850012179c27b801d004e0d1c00d80390019006e2f384f71e26))) (q (q (ReplayFast.packedGroup 4 0x1400380190002020c1a085c70d7e34146bc86011ae100060058911000e171c1a0800f0042001c00780050032002c17b81310be60002007c00b152e02d4003800f1b2204741b280d102d1003e003800b152e02d406185c70682172c1a780e0801318040d34005801e001400481ef002d003e004800503de04ca002c005002200240f78007070d0016007801b001207bc0028007001610ac1a085c703d21afc694401b801207bc009401180120764234800f000e00240f880270055003e00481eb001d0016004857b000e004400281d900350016002859a8037004452180070032006c04182f6803700240f780070d7e07ac0128151012a305c66e8037011e1b546f680df1a1a3b5c33c8d0e8023001c00880c702d200460008011002b009c0a640118012020c0f8857b000e00646f482f700f6001c00580f7019a0d042e38020801f001c00583490196363c0844009801207dc00580a503f20044003801b002a0074007838c802b0014003800b001202942cd85750a42006c050801480230024003800b004a004400281f9014a166c00d85210aea007400ac015039d007600386b506fe000200ac00703560c8435f401180120044003800b000a07e4052801c8023002401280070016005435a86bf06d200140fc80a50222006c1908010802b) (ReplayFast.packedGroup 3 0x1400c827d04be1aec0c980ef09b634140048d70801b000c0058005000e17cc0ae85c70019000e0078015000a001c0058a970682171c0098d0519f21ad41b28f07001a1a7c001866f00623402009c00700320994014802d0025003e003801905ee003a00ac001094a0802008c00706da005c008800f8d7e003c030401180220db400a401780220db400380191b660bda008c001000e006401c800706da1aec02f836d000e1aec007c00b019a1384002800719fa00642148deb19ee39f42ff8d088003000405a800f0592002a007c0070032000419685ad001e09ac134833106a207a41ba84d9058500060058a09001e)) (q (ReplayFast.packedGroup 1 0x40a880030066002a001c0070016000c2d484290681000e0018007001a1ad400480050136008a004c003001603b407d80cd0015001600385c70022) (ReplayFast.packedGroup 0 0x1cda))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24642 : (runProg 6 (evenMask 217) (s24642,get4 s24642 0) p24642).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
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
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h44 h60 h62 h64 h78 h79 h80 h84 h88 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s24642 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4214 u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5449,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1867 u104 104),(R Z6798 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2847⟩,⟨⟨(R u65 Z129 65),(R Z4655 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z5667,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R Z7397 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z406,(R Z4853 u8 8),Z406,Z406⟩,⟨(R u84 Z1444 84),(R Z6028 u64 64),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7679 u88 88),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3498⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5002,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6456 u88 88),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z7849,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4354,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R Z5493 u106 106),Z1108,Z1108⟩,⟨Z1948,Z6843,Z1948,Z1948⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u84 Z184 84),(R Z4741 u8 8),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1344,(R Z5718 u106 106),Z1344,Z1344⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z7523 u104 104),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,Z3244⟩,⟨⟨(R Z509 u106 106),(R (R Z4884 u8 8) u106 106),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨(R u93 Z1486 93),Z6136,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2511 113),(R (R Z7711 u64 64) u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3566⟩,⟨⟨(R u16 Z796 16),(R Z5037 u106 106),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1737,Z6520,Z1737,Z1737⟩,(R u113 Z2708 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4454,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,Z5537,Z1154,Z1154⟩,⟨(R u103 Z2023 103),(R Z6951 u104 104),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z277,(R (R Z4779 u8 8) u79 79),Z277,Z277⟩,⟨Z1370,(R Z5773 u106 106),Z1370,Z1370⟩,⟨(R u109 Z2318 109),(R (R Z7577 u64 64) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3317⟩,⟨⟨Z554,(R (R Z4930 u79 79) u106 106),Z554,Z554⟩,⟨(R u93 Z1528 93),Z6252,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2528 49),(R Z7745 u104 104),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3639⟩,⟨⟨(R u84 Z923 84),(R (R Z5240 u79 79) u106 106),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u103 Z1798 103),Z6592,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2779,(R Z4006 u8 8)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1199 u88 88),Z5603,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),Z7284,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3044⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4821 u8 8),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨Z1409,Z5853,Z1409,Z1409⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R Z7644 u88 88) u104 104),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3382⟩,⟨⟨(R u44 Z575 44),Z4969,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1580 93),Z6384,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2575,(R Z7809 u104 104),Z2575,Z2575⟩,Z3729⟩,⟨⟨Z979,(R (R Z5292 u79 79) u106 106),Z979,Z979⟩,⟨(R u44 Z1829 44),Z6680,(R u44 Z1829 44),(R u44 Z1829 44)⟩,Z2817,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4234 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u93 Z1070 93),(R Z5466 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z6810 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2856⟩,⟨⟨(R Z163 u8 8),Z4675,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1309,(R Z5688 u106 106),Z1309,Z1309⟩,⟨(R Z2240 u108 108),(R Z7502 u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z441 65),(R Z4859 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1451,Z6080,Z1451,Z1451⟩,⟨(R u49 Z2491 49),(R (R Z7684 u64 64) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3505⟩,⟨⟨(R u78 Z714 78),Z5007,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6473 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2628,Z3854⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4374,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1117,Z5505,Z1117,Z1117⟩,⟨Z1969,Z6850,Z1969,Z1969⟩,(R u113 Z2928 113)⟩,⟨⟨Z189,(R Z4746 u8 8),Z189,Z189⟩,⟨Z1349,(R Z5733 u106 106),Z1349,Z1349⟩,⟨(R u60 (R u44 Z2261 44) 60),(R Z7541 u104 104),(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,Z3261⟩,⟨⟨Z519,(R Z4890 u8 8),Z519,Z519⟩,⟨(R u93 Z1492 93),Z6160,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),(R Z7726 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5046,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u106 106),Z6536,(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2734,Z3884⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4474,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1167,Z5547,Z1167,Z1167⟩,⟨(R (R u103 Z2027 103) u104 104),Z6987,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u60 Z3000 60)⟩,⟨⟨Z286,(R Z4800 u8 8),Z286,Z286⟩,⟨Z1384,Z5785,Z1384,Z1384⟩,⟨(R u109 Z2323 109),Z7624,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3321⟩,⟨⟨(R Z561 u79 79),Z4953,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6272,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2532 49),Z7761,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3645⟩,⟨⟨Z927,(R Z5253 u79 79),Z927,Z927⟩,⟨Z1815,(R Z6612 u104 104),Z1815,Z1815⟩,(R Z2785 u126 126),(R Z4013 u8 8)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4568,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1216,Z5616,Z1216,Z1216⟩,⟨Z2156,Z7323,Z2156,Z2156⟩,(R Z3049 u124 124)⟩,⟨⟨Z332,(R (R Z4831 u8 8) u106 106),Z332,Z332⟩,⟨Z1413,Z5976,Z1413,Z1413⟩,⟨(R u45 Z2395 45),(R Z7657 u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3422⟩,⟨⟨(R u44 Z580 44),Z4982,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1592 93),(R Z6404 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R (R Z7816 u64 64) u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨(R u84 Z1018 84),(R Z5303 u79 79),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u44 Z1833 44),Z6692,(R u44 Z1833 44),(R u44 Z1833 44)⟩,Z2822,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1083 93),Z5472,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,(R Z6824 u88 88),Z1924,Z1924⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R Z167 u8 8) u20 20),Z4708,(R (R Z167 u8 8) u20 20),(R (R Z167 u8 8) u20 20)⟩,⟨Z1322,Z5697,Z1322,Z1322⟩,⟨(R u44 Z2246 44),(R Z7507 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨(R Z481 u14 14),(R Z4864 u8 8),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u29 Z1469 29),Z6092,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2497 49),Z7688,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3536⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5015,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6484 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u84 Z2664 84),Z3868⟩⟩,⟨⟨⟨Z35,Z4406,Z35,Z35⟩,⟨Z1140,Z5516,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z6859 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2946⟩,⟨⟨(R u65 Z221 65),(R (R Z4770 u8 8) u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1356,Z5739,Z1356,Z1356⟩,⟨(R u45 Z2301 45),(R (R Z7545 u64 64) u104 104),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3300⟩,⟨⟨Z534,(R Z4900 u8 8),Z534,Z534⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6196,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2519 113),(R Z7733 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3614⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5215 u79 79) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,Z6556,Z1765,Z1765⟩,(R u62 Z2754 62),(R Z3976 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4496,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R Z5568 u106 106),Z1187,Z1187⟩,⟨Z2042,(R Z7087 u104 104),Z2042,Z2042⟩,(R u60 Z3006 60)⟩,⟨⟨(R u78 Z290 78),(R (R Z4806 u8 8) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1396,Z5802,Z1396,Z1396⟩,⟨(R u45 Z2330 45),Z7630,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3339⟩,⟨⟨Z565,Z4957,Z565,Z565⟩,⟨(R u29 Z1556 29),Z6288,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2552 113),(R Z7772 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3675⟩,⟨⟨(R Z957 u20 20),(R (R Z5261 u79 79) u106 106),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,(R (R Z6628 u64 64) u104 104),Z1821,Z1821⟩,Z2796,(R Z4030 u8 8)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4576,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1226 u8 8) u20 20),Z5643,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R u44 Z2198 44),(R Z7345 u104 104),(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u60 (R u44 Z3055 44) 60)⟩,⟨⟨(R u103 Z345 103),(R Z4839 u8 8),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u60 Z1420 60),Z5992,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2411 109),(R (R Z7663 u88 88) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3470⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4990,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u16 Z1623 16),(R Z6420 u104 104),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2590 49),(R Z7836 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3793⟩,⟨⟨(R u84 Z1025 84),Z5427,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1837,(R Z6708 u64 64),Z1837,Z1837⟩,(R u103 Z2832 103),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4334,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1098,Z5477,Z1098,Z1098⟩,⟨Z1940,Z6836,Z1940,Z1940⟩,Z2877⟩,⟨⟨(R u84 Z177 84),(R Z4737 u8 8),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1332,(R Z5710 u106 106),Z1332,Z1332⟩,⟨(R u60 (R u44 Z2252 44) 60),(R (R Z7511 u64 64) u88 88),(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z491 78),(R Z4871 u8 8),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u29 Z1477 29),Z6120,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2507 113),(R Z7697 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3547⟩,⟨⟨Z750,(R Z5022 u106 106),Z750,Z750⟩,⟨Z1733,Z6500,Z1733,Z1733⟩,(R u84 Z2673 84),Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4442 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),Z5527,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2019 103),Z6876,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u62 Z2965 62)⟩,⟨⟨(R Z244 u77 77),(R (R Z4774 u8 8) u79 79),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1360,Z5756,Z1360,Z1360⟩,⟨(R u109 Z2313 109),(R Z7560 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z542,(R Z4925 u79 79),Z542,Z542⟩,⟨(R u29 Z1505 29),Z6220,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2524 49),(R Z7740 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3632⟩,⟨⟨(R Z907 u20 20),(R (R Z5228 u79 79) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,(R Z6572 u104 104),Z1789,Z1789⟩,Z2770,(R Z3991 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4516,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1195 u88 88),Z5588,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2054 u8 8) u39 39),Z7165,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,Z3038⟩,⟨⟨Z296,(R Z4815 u8 8),Z296,Z296⟩,⟨Z1404,(R Z5838 u106 106),Z1404,Z1404⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7635 u88 88) u104 104),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3355⟩,⟨⟨(R u16 Z571 16),Z4962,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u29 Z1566 29),Z6364,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2556 113),Z7789,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3694⟩,⟨⟨(R u84 Z967 84),(R (R Z5278 u79 79) u106 106),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1825,Z6668,Z1825,Z1825⟩,(R Z2811 u39 39),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4602,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z5657,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2230,(R (R Z7376 u64 64) u104 104),Z2230,Z2230⟩,(R u60 (R u44 Z3062 44) 60)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4844 u8 8),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u60 Z1432 60),Z6012,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2435,(R Z7673 u88 88),Z2435,Z2435⟩,Z3491⟩,⟨⟨Z599,Z4996,Z599,Z599⟩,⟨(R Z1654 u88 88),Z6440,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2604 113),(R Z7845 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3800⟩,⟨⟨(R u84 Z1035 84),Z5443,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,(R Z6740 u104 104),Z1854,Z1854⟩,Z2841,(R Z4198 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4216 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R u84 Z1041 84) u88 88),(R Z5457 u106 106),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6803,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2850⟩,⟨⟨(R u65 Z130 65),(R Z4656 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z5668,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u108 108),(R Z7489 u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4854 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1445,Z6048,Z1445,Z1445⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z7680 u88 88),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3500⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5003,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6460 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z7850 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,Z5494,Z1109,Z1109⟩,⟨Z1957,Z6845,Z1957,Z1957⟩,Z2893⟩,⟨⟨Z185,(R Z4742 u8 8),Z185,Z185⟩,⟨Z1345,Z5719,Z1345,Z1345⟩,⟨(R u44 Z2257 44),(R Z7531 u104 104),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3258⟩,⟨⟨Z512,(R (R Z4885 u8 8) u106 106),Z512,Z512⟩,⟨(R u93 Z1488 93),(R Z6140 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),Z7720,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3572⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),(R Z5038 u106 106),(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1750,Z6524,Z1750,Z1750⟩,(R u113 Z2714 113),Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4466,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z5542,Z1155,Z1155⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6974 u88 88) u104 104),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨(R u78 Z281 78),(R (R Z4780 u8 8) u79 79),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1380,Z5774,Z1380,Z1380⟩,⟨(R u109 Z2319 109),(R Z7589 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3318⟩,⟨⟨Z558,(R Z4931 u79 79),Z558,Z558⟩,⟨(R u93 (R u78 Z1529 78) 93),Z6256,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u49 Z2529 49),(R Z7746 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3641⟩,⟨⟨(R u84 Z924 84),(R Z5242 u79 79),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1799,Z6596,Z1799,Z1799⟩,(R Z2781 u126 126),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4538,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1203,(R Z5610 u106 106),Z1203,Z1203⟩,⟨(R u44 Z2150 44),Z7285,(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R Z3046 u124 124)⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4822 u8 8),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1410,Z5856,Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R Z7647 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3385⟩,⟨⟨(R u16 Z576 16),(R Z4972 u106 106),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1581 93),Z6388,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2576 49),(R Z7810 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3733⟩,⟨⟨Z980,(R (R Z5293 u79 79) u106 106),Z980,Z980⟩,⟨Z1830,Z6681,Z1830,Z1830⟩,(R u103 Z2819 103),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4236 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z5467,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),(R Z6819 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2859⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z4676,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1311,(R Z5689 u106 106),Z1311,Z1311⟩,⟨Z2241,(R Z7503 u88 88),Z2241,Z2241⟩,(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,⟨⟨(R Z455 u77 77),(R (R Z4861 u8 8) u106 106),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u84 Z1453 84),Z6084,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u49 Z2493 49),(R Z7685 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3506⟩,⟨⟨(R u78 Z715 78),Z5011,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6476 u88 88),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u60 Z2645 60),Z3860⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z5511,Z1119,Z1119⟩,⟨(R Z1971 u104 104),Z6853,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u113 Z2933 113)⟩,⟨⟨Z194,(R Z4747 u8 8),Z194,Z194⟩,⟨Z1353,(R Z5734 u106 106),Z1353,Z1353⟩,⟨(R u60 (R u44 Z2262 44) 60),(R Z7542 u104 104),(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,Z3263⟩,⟨⟨Z522,(R Z4893 u8 8),Z522,Z522⟩,⟨(R u93 Z1493 93),Z6164,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z7727,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5047,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1761,(R Z6540 u104 104),Z1761,Z1761⟩,(R u62 Z2748 62),Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4475,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1169,Z5550,Z1169,Z1169⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7011 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u60 Z3003 60)⟩,⟨⟨(R u78 Z287 78),(R Z4802 u8 8),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1385,(R Z5796 u106 106),Z1385,Z1385⟩,⟨(R u109 Z2325 109),Z7625,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3328⟩,⟨⟨Z562,Z4954,Z562,Z562⟩,⟨Z1553,Z6276,Z1553,Z1553⟩,⟨(R u113 Z2549 113),Z7763,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3649⟩,⟨⟨Z929,(R Z5254 u79 79),Z929,Z929⟩,⟨Z1818,(R Z6616 u104 104),Z1818,Z1818⟩,(R Z2786 u126 126),(R Z4014 u8 8)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4570,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1222 u8 8) u20 20),Z5620,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2161,(R Z7340 u88 88),Z2161,Z2161⟩,(R Z3050 u124 124)⟩,⟨⟨(R u103 Z333 103),(R Z4832 u8 8),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1414,Z5980,Z1414,Z1414⟩,⟨(R u45 Z2398 45),(R (R Z7659 u64 64) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3427⟩,⟨⟨(R u44 Z581 44),(R Z4984 u106 106),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1594 93),Z6408,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R (R Z7817 u64 64) u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩,⟨⟨(R u84 Z1019 84),(R Z5306 u79 79),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1834,Z6696,Z1834,Z1834⟩,(R u103 Z2823 103),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4322,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1091,(R Z5474 u106 106),Z1091,Z1091⟩,⟨Z1928,(R Z6825 u88 88),Z1928,Z1928⟩,Z2867⟩,⟨⟨Z172,Z4718,Z172,Z172⟩,⟨Z1327,Z5698,Z1327,Z1327⟩,⟨(R u60 (R u44 Z2248 44) 60),(R Z7508 u88 88),(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,(R u62 (R Z3183 u61 61) 62)⟩,⟨⟨Z483,(R Z4867 u8 8),Z483,Z483⟩,⟨(R u29 Z1471 29),Z6096,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2501 49),(R Z7689 u104 104),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3540⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5016,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1712,(R Z6488 u88 88),Z1712,Z1712⟩,Z2666,Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4418,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1142 u88 88),Z5521,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1976 u104 104),(R Z6860 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨(R u65 Z226 65),(R (R Z4771 u8 8) u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1357,Z5742,Z1357,Z1357⟩,⟨(R u45 Z2305 45),Z7552,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3310⟩,⟨⟨Z536,(R Z4922 u79 79),Z536,Z536⟩,⟨(R u29 Z1501 29),Z6200,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2521 113),Z7735,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5216 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),Z6560,(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2757,(R (R Z3982 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4510,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z5572,Z1190,Z1190⟩,⟨Z2044,(R Z7106 u64 64),Z2044,Z2044⟩,(R u60 Z3009 60)⟩,⟨⟨(R u78 Z291 78),(R Z4807 u8 8),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1400,Z5807,Z1400,Z1400⟩,⟨(R u45 Z2331 45),(R Z7631 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3351⟩,⟨⟨Z568,(R Z4959 u106 106),Z568,Z568⟩,⟨(R u29 Z1557 29),(R Z6292 u64 64),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2553 113),(R Z7773 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3677⟩,⟨⟨(R Z958 u20 20),(R Z5263 u79 79),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,Z6656,Z1822,Z1822⟩,(R Z2808 u39 39),(R Z4031 u8 8)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4586,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1227 u8 8) u20 20),Z5646,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R u44 Z2199 44),Z7348,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z347 u79 79),(R Z4840 u8 8),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨(R u60 Z1423 60),Z5996,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7664 u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3471⟩,⟨⟨(R u44 Z585 44),Z4992,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1628 u64 64),Z6428,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2591 49),(R Z7842 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3794⟩,⟨⟨(R u84 Z1029 84),Z5433,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u44 Z1838 44),(R Z6712 u64 64),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u103 Z2833 103),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4343 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1101,Z5480,Z1101,Z1101⟩,⟨Z1943,Z6839,Z1943,Z1943⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z178,(R Z4738 u8 8),Z178,Z178⟩,⟨Z1333,Z5711,Z1333,Z1333⟩,⟨(R u44 Z2253 44),(R Z7514 u104 104),(R u44 Z2253 44),(R u44 Z2253 44)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z496 78),(R Z4872 u8 8),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z6124 u88 88),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2508 113),Z7702,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3550⟩,⟨⟨(R u16 Z783 16),Z5024,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1734,(R Z6504 u104 104),Z1734,Z1734⟩,(R Z2675 u124 124),Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4443 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1147 u88 88),Z5531,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2020 103),(R Z6877 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z247,(R (R Z4775 u8 8) u79 79),Z247,Z247⟩,⟨Z1363,Z5757,Z1363,Z1363⟩,⟨(R u109 Z2314 109),(R Z7565 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3314 u126 126)⟩,⟨⟨Z546,(R Z4926 u79 79),Z546,Z546⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6228,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2525 49),(R Z7742 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3633⟩,⟨⟨(R u84 Z920 84),(R Z5230 u79 79),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1791 u39 39),Z6580,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2772,(R Z3994 u8 8)⟩⟩,⟨⟨⟨Z88,Z4518,Z88,Z88⟩,⟨(R Z1196 u88 88),Z5593,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z7169 u64 64),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3041⟩,⟨⟨Z300,(R Z4816 u8 8),Z300,Z300⟩,⟨Z1406,(R Z5843 u106 106),Z1406,Z1406⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7640 u88 88),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3357⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4965,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u29 Z1567 29),Z6368,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2557 113),(R Z7803 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3696⟩,⟨⟨(R u84 Z968 84),(R Z5279 u79 79),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u44 Z1826 44),(R Z6672 u64 64),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R Z2812 u39 39),(R Z4046 u8 8)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4604,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z5658,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2232,(R Z7387 u64 64),Z2232,Z2232⟩,(R u60 (R u44 Z3066 44) 60)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4845 u8 8),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1440,Z6016,Z1440,Z1440⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z7674 u88 88),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3493⟩,⟨⟨Z605,Z4997,Z605,Z605⟩,⟨(R Z1655 u80 80),Z6444,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2605 113),Z7846,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3813⟩,⟨⟨(R (R u84 Z1036 84) u88 88),Z5444,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1860,Z6766,Z1860,Z1860⟩,Z2843,(R Z4202 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4218 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1042,Z5459,Z1042,Z1042⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6806 u88 88),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z2852⟩,⟨⟨Z141,(R Z4659 u106 106),Z141,Z141⟩,⟨Z1304,Z5671,Z1304,Z1304⟩,⟨(R Z2238 u108 108),(R Z7493 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z434 65),(R Z4855 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1447 84),Z6068,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z7681 u64 64) u88 88),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3501⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z5005 u106 106),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6464 u88 88) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R Z7851 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4367,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1111,Z5499,Z1111,Z1111⟩,⟨Z1967,(R Z6847 u64 64),Z1967,Z1967⟩,(R u113 Z2921 113)⟩,⟨⟨(R u84 Z186 84),(R (R Z4744 u8 8) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1347,Z5720,Z1347,Z1347⟩,⟨(R u60 (R u44 Z2258 44) 60),Z7536,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,Z3259⟩,⟨⟨Z513,(R (R Z4888 u8 8) u106 106),Z513,Z513⟩,⟨(R u93 Z1489 93),Z6148,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z7724,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3574⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),(R Z5041 u106 106),(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1751,Z6528,Z1751,Z1751⟩,(R u113 Z2720 113),Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4467,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,(R Z5544 u106 106),Z1158,Z1158⟩,⟨(R (R u103 Z2025 103) u104 104),Z6982,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R u78 Z282 78),(R (R Z4783 u8 8) u79 79),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1382,Z5779,Z1382,Z1382⟩,⟨(R u109 Z2320 109),(R Z7597 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3319⟩,⟨⟨(R Z559 u79 79),(R Z4932 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u93 Z1531 93),Z6260,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3642⟩,⟨⟨(R u84 Z925 84),(R Z5249 u79 79),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u103 Z1808 103),(R Z6600 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2782 u126 126),(R Z4010 u8 8)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4556,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1205,Z5612,Z1205,Z1205⟩,⟨(R u44 Z2151 44),(R Z7308 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R Z3047 u124 124)⟩,⟨⟨Z329,(R Z4827 u8 8),Z329,Z329⟩,⟨Z1411,Z5865,Z1411,Z1411⟩,⟨(R u45 Z2386 45),(R Z7649 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3413⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4974,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1583 93),Z6392,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2577 49),(R (R Z7811 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3738⟩,⟨⟨Z988,(R (R Z5294 u79 79) u106 106),Z988,Z988⟩,⟨Z1831,Z6684,Z1831,Z1831⟩,Z2820,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4250 u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z5468,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6820 u88 88),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2861 u64 64)⟩,⟨⟨(R Z165 u20 20),Z4694,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1318,Z5693,Z1318,Z1318⟩,⟨(R u44 Z2243 44),(R (R Z7504 u88 88) u104 104),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,⟨⟨Z459,(R Z4862 u8 8),Z459,Z459⟩,⟨(R u84 Z1456 84),Z6088,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u49 Z2494 49),(R (R Z7686 u64 64) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3527⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z5012,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6480 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2651 u20 20),Z3861⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4382,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1120,Z5512,Z1120,Z1120⟩,⟨(R Z1972 u104 104),(R Z6857 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u1 Z195 1),(R Z4750 u8 8),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1354,(R Z5737 u106 106),Z1354,Z1354⟩,⟨(R u44 Z2264 44),(R Z7543 u104 104),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3298⟩,⟨⟨Z531,(R Z4894 u8 8),Z531,Z531⟩,⟨(R u93 Z1495 93),(R Z6168 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z7730,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5050,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1762 u106 106),Z6548,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u62 Z2749 62),Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4476,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1170,Z5554,Z1170,Z1170⟩,⟨(R u103 Z2029 103),Z7028,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u60 Z3004 60)⟩,⟨⟨(R u78 Z288 78),(R Z4803 u8 8),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1394,(R Z5797 u106 106),Z1394,Z1394⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z7626 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3333⟩,⟨⟨(R Z563 u79 79),Z4955,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1554 29),Z6280,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2550 113),(R Z7770 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3651⟩,⟨⟨Z934,(R Z5258 u79 79),Z934,Z934⟩,⟨Z1819,(R Z6620 u104 104),Z1819,Z1819⟩,Z2787,(R (R Z4022 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4571,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1223 u20 20),(R Z5633 u106 106),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2189,(R (R Z7342 u64 64) u88 88),Z2189,Z2189⟩,Z3051⟩,⟨⟨(R u103 Z336 103),(R Z4833 u8 8),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1416,(R Z5984 u88 88),Z1416,Z1416⟩,⟨(R u109 Z2409 109),(R (R Z7661 u88 88) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3460⟩,⟨⟨(R u16 Z582 16),Z4986,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1606,Z6412,Z1606,Z1606⟩,⟨(R u49 Z2588 49),Z7833,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩,⟨⟨(R u84 Z1023 84),Z5421,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u44 Z1835 44),(R Z6700 u64 64),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u103 Z2827 103),(R Z4095 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4326,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1095,Z5475,Z1095,Z1095⟩,⟨Z1936,(R Z6826 u88 88),Z1936,Z1936⟩,Z2868⟩,⟨⟨(R u84 Z173 84),(R (R Z4734 u8 8) u79 79),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1329,Z5701,Z1329,Z1329⟩,⟨(R u44 Z2249 44),(R Z7509 u88 88),(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3211⟩,⟨⟨(R u78 Z486 78),(R (R Z4869 u8 8) u106 106),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u29 Z1473 29),Z6108,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),Z7692,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3545⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5017,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1723,(R (R Z6492 u64 64) u88 88),Z1723,Z1723⟩,(R u84 Z2667 84),Z3874⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4422,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1143 u88 88),Z5522,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2015 103),(R (R Z6862 u64 64) u104 104),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u62 (R u60 Z2959 60) 62)⟩,⟨⟨(R u65 Z232 65),(R (R Z4772 u8 8) u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z5743,Z1358,Z1358⟩,⟨(R u45 Z2310 45),Z7558,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z537,(R Z4923 u79 79),Z537,Z537⟩,⟨(R u29 Z1502 29),Z6212,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2522,Z7737,Z2522,Z2522⟩,Z3619⟩,⟨⟨Z883,(R Z5217 u79 79),Z883,Z883⟩,⟨(R Z1787 u39 39),Z6564,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2763,(R (R Z3984 u8 8) u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4512,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1192,Z5577,Z1192,Z1192⟩,⟨(R Z2051 u39 39),(R (R Z7117 u64 64) u88 88),(R Z2051 u39 39),(R Z2051 u39 39)⟩,Z3018⟩,⟨⟨Z292,(R Z4808 u8 8),Z292,Z292⟩,⟨Z1401,Z5810,Z1401,Z1401⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7633 u88 88),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3352⟩,⟨⟨(R u44 Z569 44),Z4960,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u29 Z1564 29),Z6352,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2554 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3689⟩,⟨⟨(R Z959 u20 20),(R (R Z5270 u79 79) u106 106),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1823 44),Z6660,(R u44 Z1823 44),(R u44 Z1823 44)⟩,Z2809,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4588,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1254,Z5653,Z1254,Z1254⟩,⟨Z2209,Z7351,Z2209,Z2209⟩,(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z380,(R (R Z4842 u8 8) u106 106),Z380,Z380⟩,⟨(R u60 Z1426 60),(R Z6000 u104 104),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2420 109),(R (R Z7665 u88 88) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3488⟩,⟨⟨Z593,Z4993,Z593,Z593⟩,⟨Z1639,Z6432,Z1639,Z1639⟩,⟨(R u113 Z2602 113),Z7843,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3795⟩,⟨⟨(R u84 Z1030 84),(R Z5436 u106 106),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1847,(R Z6719 u88 88),Z1847,Z1847⟩,Z2835,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4350,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1102,(R Z5489 u106 106),Z1102,Z1102⟩,⟨Z1945,(R Z6840 u104 104),Z1945,Z1945⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨(R u84 Z179 84),(R Z4739 u8 8),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1335,Z5712,Z1335,Z1335⟩,⟨(R u60 (R u44 Z2254 44) 60),Z7519,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u78 Z497 78),(R Z4875 u8 8),(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u93 Z1484 93),Z6128,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2509 113),(R Z7707 u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3563⟩,⟨⟨(R u16 Z784 16),Z5028,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1735,Z6512,Z1735,Z1735⟩,Z2681,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4451,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1148,Z5532,Z1148,Z1148⟩,⟨(R u103 Z2021 103),(R Z6882 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z4777 u8 8) u79 79) u106 106),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1368,Z5760,Z1368,Z1368⟩,⟨(R u109 Z2315 109),(R (R Z7570 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z547,(R Z4927 u79 79),Z547,Z547⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6244,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2526 49),(R Z7743 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3635⟩,⟨⟨(R u84 Z921 84),(R Z5236 u79 79),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1796 103),Z6584,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2773,(R Z3998 u8 8)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4527 u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1197 u88 88),Z5598,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),(R Z7203 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3042⟩,⟨⟨Z314,(R (R Z4819 u8 8) u106 106),Z314,Z314⟩,⟨Z1407,(R Z5846 u106 106),Z1407,Z1407⟩,⟨(R u109 Z2357 109),(R (R Z7642 u64 64) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3359⟩,⟨⟨Z573,Z4967,Z573,Z573⟩,⟨(R u29 Z1568 29),(R Z6372 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2558 113),(R Z7804 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3710⟩,⟨⟨(R u84 Z969 84),(R Z5280 u79 79),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u44 Z1827 44),Z6676,(R u44 Z1827 44),(R u44 Z1827 44)⟩,Z2815,(R Z4054 u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4606,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z5659,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2233,Z7390,Z2233,Z2233⟩,(R u60 Z3067 60)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4849 u8 8),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨(R u84 Z1441 84),Z6020,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R (R Z7677 u64 64) u88 88),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3495⟩,⟨⟨(R Z612 u80 80),Z4998,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6448 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2612 113),(R Z7847 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3818⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5445,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6770,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2844,(R Z4206 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4227 u79 79) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u29 Z1044 29),Z5464,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6809,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2853⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z4671 u106 106),(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨Z1307,Z5675,Z1307,Z1307⟩,⟨(R Z2239 u108 108),(R Z7501 u88 88),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z440 65),(R Z4858 u8 8),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),(R Z6072 u104 104),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2490 49),(R Z7683 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3503⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5006,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6472 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R Z7852 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4370,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5502,Z1114,Z1114⟩,⟨Z1968,(R Z6848 u104 104),Z1968,Z1968⟩,(R u113 Z2927 113)⟩,⟨⟨(R u84 Z187 84),(R Z4745 u8 8),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1348,(R Z5732 u106 106),Z1348,Z1348⟩,⟨(R u60 (R u44 Z2259 44) 60),(R Z7540 u104 104),(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,Z3260⟩,⟨⟨Z518,(R Z4889 u8 8),Z518,Z518⟩,⟨(R u93 Z1490 93),Z6156,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z7725,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3575⟩,⟨⟨(R u16 (R (R Z803 u8 8) u14 14) 16),Z5042,(R u16 (R (R Z803 u8 8) u14 14) 16),(R u16 (R (R Z803 u8 8) u14 14) 16)⟩,⟨(R Z1759 u106 106),(R Z6532 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2731,Z3883⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4470,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1161,Z5546,Z1161,Z1161⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6984 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2999⟩,⟨⟨(R u78 Z284 78),(R Z4799 u8 8),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1383,Z5782,Z1383,Z1383⟩,⟨(R u109 Z2322 109),(R (R Z7611 u64 64) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3320⟩,⟨⟨(R Z560 u79 79),(R Z4936 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z6264 u104 104),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u49 Z2531 49),Z7760,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3644⟩,⟨⟨Z926,(R (R Z5251 u79 79) u106 106),Z926,Z926⟩,⟨(R u103 Z1809 103),(R Z6608 u104 104),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2784 u126 126),(R Z4012 u8 8)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4563 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1210,Z5613,Z1210,Z1210⟩,⟨(R u44 Z2152 44),(R Z7312 u104 104),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u103 Z330 103),(R Z4828 u8 8),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1412,Z5956,Z1412,Z1412⟩,⟨(R u45 Z2394 45),(R (R Z7652 u88 88) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3417⟩,⟨⟨Z579,Z4980,Z579,Z579⟩,⟨(R u93 Z1590 93),(R Z6400 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2578 49),(R Z7813 u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3739⟩,⟨⟨(R u84 Z1017 84),(R Z5298 u79 79),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1832 44),(R Z6688 u64 64),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u103 Z2821 103),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4314,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1082 93),Z5469,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6821 u88 88) u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2862 u64 64)⟩,⟨⟨(R (R Z166 u8 8) u20 20),Z4696,(R (R Z166 u8 8) u20 20),(R (R Z166 u8 8) u20 20)⟩,⟨Z1321,Z5694,Z1321,Z1321⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z7506 u88 88),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,⟨⟨Z475,(R Z4863 u8 8),Z475,Z475⟩,⟨(R Z1462 u124 124),Z6089,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u49 Z2495 49),(R (R Z7687 u64 64) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3531⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z5014 u106 106),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6481 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u84 Z2661 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4402,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,(R Z5514 u106 106),Z1121,Z1121⟩,⟨(R Z1973 u104 104),(R Z6858 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2942⟩,⟨⟨(R u1 Z206 1),(R (R Z4769 u8 8) u79 79),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1355,Z5738,Z1355,Z1355⟩,⟨(R u45 Z2297 45),(R Z7544 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3299⟩,⟨⟨Z533,(R Z4897 u8 8),Z533,Z533⟩,⟨(R u93 Z1497 93),Z6184,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2518 113),(R Z7731 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5213 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u106 106),Z6552,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2750,(R Z3974 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4492,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,(R Z5567 u106 106),Z1186,Z1186⟩,⟨Z2041,Z7029,Z2041,Z2041⟩,(R u60 Z3005 60)⟩,⟨⟨Z289,(R Z4804 u8 8),Z289,Z289⟩,⟨Z1395,(R Z5798 u106 106),Z1395,Z1395⟩,⟨Z2329,(R Z7629 u64 64),Z2329,Z2329⟩,Z3335⟩,⟨⟨(R Z564 u79 79),Z4956,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1555 29),Z6284,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2551 113),(R Z7771 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩,⟨⟨Z936,(R Z5259 u79 79),Z936,Z936⟩,⟨(R u44 Z1820 44),(R Z6624 u104 104),(R u44 Z1820 44),(R u44 Z1820 44)⟩,Z2792,(R (R Z4023 u8 8) u106 106)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4572,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z5638,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u44 Z2197 44),Z7343,(R u44 Z2197 44),(R u44 Z2197 44)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u103 Z342 103),(R Z4838 u8 8),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u60 Z1417 60),Z5988,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7662 u88 88) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3465⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4987,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u16 Z1620 16),Z6416,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u49 Z2589 49),Z7835,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩,⟨⟨(R u84 Z1024 84),Z5426,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u44 Z1836 44),Z6704,(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u103 Z2829 103),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4330,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1096,Z5476,Z1096,Z1096⟩,⟨Z1937,(R (R Z6828 u64 64) u88 88),Z1937,Z1937⟩,Z2871⟩,⟨⟨(R u84 Z175 84),(R Z4736 u8 8),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1330,Z5708,Z1330,Z1330⟩,⟨(R u60 (R u44 Z2250 44) 60),(R Z7510 u88 88),(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z488,(R Z4870 u8 8),Z488,Z488⟩,⟨(R u29 Z1474 29),Z6116,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2506 113),Z7694,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3546⟩,⟨⟨(R u16 Z729 16),Z5020,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1725,Z6496,Z1725,Z1725⟩,(R u84 Z2670 84),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4426,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),Z5526,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2016 103),Z6875,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u65 Z233 65),(R (R Z4773 u8 8) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,Z5746,Z1359,Z1359⟩,⟨(R (R u45 Z2312 45) u61 61),Z7559,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z541,(R Z4924 u79 79),Z541,Z541⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6216,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2523 49),Z7738,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3620⟩,⟨⟨(R Z906 u20 20),(R Z5223 u79 79),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6568 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2764,(R Z3990 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4514,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,Z5580,Z1193,Z1193⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z7129 u104 104),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3037⟩,⟨⟨(R u78 Z293 78),(R Z4809 u8 8),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1403,Z5813,Z1403,Z1403⟩,⟨(R u45 Z2334 45),(R Z7634 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3353⟩,⟨⟨(R u16 Z570 16),Z4961,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1565 29),(R Z6356 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2555 113),Z7788,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3691⟩,⟨⟨(R Z960 u20 20),(R Z5272 u79 79),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1824,Z6664,Z1824,Z1824⟩,(R Z2810 u39 39),(R Z4034 u8 8)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4595 u106 106),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1255 29),Z5654,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2229,(R Z7354 u104 104),Z2229,Z2229⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4843 u8 8),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u60 Z1429 60),Z6008,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3489⟩,⟨⟨Z594,(R Z4995 u106 106),Z594,Z594⟩,⟨(R (R Z1653 u80 80) u88 88),Z6436,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z7844,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3799⟩,⟨⟨(R u84 Z1031 84),Z5438,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1848,(R Z6736 u88 88),Z1848,Z1848⟩,Z2840,(R Z4194 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z5490 u106 106),Z1107,Z1107⟩,⟨Z1946,Z6842,Z1946,Z1946⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u84 Z181 84),(R Z4740 u8 8),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1336,Z5716,Z1336,Z1336⟩,⟨(R u44 Z2255 44),Z7522,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3242⟩,⟨⟨(R u78 Z502 78),(R (R Z4883 u8 8) u106 106),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1485 93),Z6132,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2510 113),(R Z7709 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3564⟩,⟨⟨(R u16 Z787 16),(R Z5036 u106 106),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1736,Z6516,Z1736,Z1736⟩,(R u49 Z2682 49),Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,(R Z5535 u106 106),Z1152,Z1152⟩,⟨(R u103 Z2022 103),(R Z6883 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨(R u78 Z275 78),(R (R Z4778 u8 8) u79 79),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1369,(R Z5769 u106 106),Z1369,Z1369⟩,⟨(R u109 Z2316 109),(R Z7575 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z548,(R Z4928 u79 79),Z548,Z548⟩,⟨(R u93 Z1527 93),(R Z6248 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2527 49),(R Z7744 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3637⟩,⟨⟨(R u84 Z922 84),(R Z5238 u79 79),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u103 Z1797 103),Z6588,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2776,(R Z4002 u8 8)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4534,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1198 u88 88),(R Z5601 u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z7207 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3043⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4820 u8 8),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1408,(R Z5849 u106 106),Z1408,Z1408⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z7643 u88 88),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3375⟩,⟨⟨(R u44 Z574 44),Z4968,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u29 Z1569 29),Z6380,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2574,(R Z7808 u104 104),Z2574,Z2574⟩,Z3726⟩,⟨⟨(R u84 Z970 84),(R Z5284 u79 79),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1828,Z6677,Z1828,Z1828⟩,(R u103 Z2816 103),(R Z4056 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4618,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z5666,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R Z7394 u64 64),Z2235,Z2235⟩,(R u60 (R u44 Z3068 44) 60)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4852 u8 8) u106 106),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1442,Z6024,Z1442,Z1442⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z7678 u88 88),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3496⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5001,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6452 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2613 113),(R Z7848 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3821⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z5447 u106 106),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z6794 u88 88),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2846,(R Z4210 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24642 ok24642)
