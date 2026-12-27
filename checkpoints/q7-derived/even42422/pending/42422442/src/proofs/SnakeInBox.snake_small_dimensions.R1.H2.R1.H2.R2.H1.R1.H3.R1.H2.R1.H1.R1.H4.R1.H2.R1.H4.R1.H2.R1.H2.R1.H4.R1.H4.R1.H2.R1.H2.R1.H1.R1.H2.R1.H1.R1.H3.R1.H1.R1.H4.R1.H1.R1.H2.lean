import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s34563 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1153056760912593012) (lf 57349)) (node (lf 95119098552453) (lf 1134990677303214104) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 137998239137806) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 1062968268442927112) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133852209157) (lf 11678277678) (lf 40133852209157) (lf 40133852209157)) (node (lf 95119232770189) (lf 12885540928) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130504672546062372) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 140751985016844) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 963865983540813870) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702322458773) (lf 963880282695057480) (lf 134702322458773) (lf 134702322458773)) (node (lf 9003002018649834406036) (lf 1130533261190987832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056427) (lf 9076626829067826954262) (lf 2056427) (lf 2056427))) (node (node (lf 7896026205551489900678) (lf 963865983540641808) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 1130484879457419272) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 140754334629998) (lf 1728667) (lf 1728667)) (node (lf 3391789) (lf 7305793459875714990136) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 12080971828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670170696942895236) (lf 698140415546802196) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 639588116121894924) (lf 7047274535) (lf 7047274535))) (node (node (lf 900803497552822404) (lf 639043) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 61026049777679) (lf 14362001486) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629957) (lf 140754334023716) (lf 130306960629957) (lf 130306960629957)) (node (lf 140753462198504) (lf 1062927584633159694) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 83418980840614172431630340) (lf 774702701744422928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407757334) (lf 7527172396562072010796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415303) (lf 1130534361507938372) (lf 135804250415303) (lf 135804250415303)) (node (lf 210014103650366) (lf 1044953871812460580) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119307280507017) (lf 138546787237904) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 1044920334828765192) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 9002641686692668473352) (lf 16980353229) (lf 16980353229)) (node (lf 3391803) (lf 8707755023276515573828) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074084997) (lf 3359103) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 116559775957036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 1062934734143586324) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 9002749775282748817420) (lf 15503777959) (lf 15503777959))) (node (node (lf 9887652990688889487364) (lf 878296495940796446) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605713) (lf 7084333437505344225310) (lf 35737416605713) (lf 35737416605713)) (node (lf 15034056904) (lf 1130537658029604902) (lf 15034056904) (lf 15034056904)) (node (lf 139104664576181) (lf 1108004265119367182) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 17044108140563) (lf 13422362640) (lf 17044108140563) (lf 17044108140563)) (node (lf 1515577) (lf 7084369478396991160372) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 1107994370387132486) (lf 119311441764505) (lf 119311441764505)) (node (lf 3383707) (lf 1071975469710950438) (lf 3383707) (lf 3383707))) (node (node (lf 1269899) (lf 756691609017630744) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 747682759690207244) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818524) (lf 972858892499451912) (lf 193520556818524) (lf 193520556818524)) (node (lf 3293511) (lf 1062968272603676742) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4764852231) (lf 10201096216) (lf 4764852231) (lf 4764852231)) (node (lf 1044936279962452104) (lf 109963242962996) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 15638012101) (lf 118757658902550) (lf 15638012101) (lf 15638012101)) (node (lf 13429788191944845590604) (lf 972878683977482252) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 43433863667727) (lf 810742495423397932) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 819750800967778350) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311307530437) (lf 130852286480432) (lf 119311307530437) (lf 119311307530437)) (node (lf 135805995245751) (lf 972878684514353172) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 100615985504407) (lf 109962437656592) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288703145) (lf 9298059833138968330294) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 1099005862830047336) (lf 761931) (lf 761931)) (node (lf 3440927) (lf 1044943972181000240) (lf 3440927) (lf 3440927))) (node (node (lf 4362280977) (lf 7822194189957278826520) (lf 4362280977) (lf 4362280977)) (node (lf 4362543153) (lf 1071941932861472780) (lf 4362543153) (lf 4362543153)) (node (lf 1892547) (lf 1098953083654111240) (lf 1892547) (lf 1892547)) (node (lf 3424597) (lf 1071986468182671468) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 98966650126366) (lf 125905424130181) (lf 125905424130181)) (node (lf 42336097181701) (lf 891797947900542990) (lf 42336097181701) (lf 42336097181701)) (node (lf 15638241445) (lf 8707908112678497615880) (lf 15638241445) (lf 15638241445))) (node (node (lf 9740205138888510980100) (lf 12215148598) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062952877763674276) (lf 138551351017536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153092) (lf 1130512369127571492) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 1153051256375050252) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288473613) (lf 954862087988478004) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 6641611587432091074604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 140749837656120) (lf 1761367) (lf 1761367)) (node (lf 1711436585662906428) (lf 8560181045397803286550) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 13745439023113) (lf 954862082686615568) (lf 13745439023113) (lf 13745439023113)) (node (lf 2056381) (lf 1130493675550572552) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 140753998405750) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 972886383511781432) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (node (lf 96218610196615) (lf 13691584588) (lf 96218610196615) (lf 96218610196615)) (node (lf 43435608825863) (lf 1130494775867523092) (lf 43435608825863) (lf 43435608825863)) (node (lf 7986798663) (lf 8559928838321111941132) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294652502148) (lf 14228676692) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 91277957943849737030778894) (lf 138552693194836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 61028197556295) (lf 882796796832153638) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662547) (lf 972878684111699982) (lf 16443662547) (lf 16443662547))) (node (node (lf 117110136283283) (lf 900803493189845008) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 140750642962500) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224555201) (lf 9076861023945032040484) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 119309428007061) (lf 94568200896536) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 1071941932593037320) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 6789041405042750504968) (lf 794719) (lf 794719)) (node (lf 3375425) (lf 1062968272469459012) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3473791) (lf 13221601413) (lf 13221601413)) (node (lf 101716168335497) (lf 98967723868206) (lf 101716168335497) (lf 101716168335497)) (node (lf 1477220814650114056) (lf 1130538756333289492) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15638257833) (lf 7305658327697637818380) (lf 15638257833) (lf 15638257833))) (node (node (lf 112711552835723) (lf 107214062026798) (lf 112711552835723) (lf 112711552835723)) (node (lf 1369129474381430800) (lf 9297969747952281223198) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 16309199059) (lf 138001057775664) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513980628) (lf 1153055654555844622) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 47832447000599) (lf 14362001424) (lf 47832447000599) (lf 47832447000599)) (node (lf 4362543159) (lf 9298023803242437673012) (lf 4362543159) (lf 4362543159)) (node (lf 123709622493385) (lf 138004280311912) (lf 123709622493385) (lf 123709622493385)) (node (lf 3293449) (lf 1153052357631524902) (lf 3293449) (lf 3293449))) (node (node (lf 105014031999119) (lf 7084261376612771282968) (lf 105014031999119) (lf 105014031999119)) (node (lf 516151) (lf 828747552983023628) (lf 516151) (lf 516151)) (node (lf 17248821469) (lf 7305586267904576503816) (lf 17248821469) (lf 17248821469)) (node (lf 3457353) (lf 140751985492038) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9597689991) (lf 774708756306296856) (lf 9597689991) (lf 9597689991)) (node (lf 15772000427) (lf 117659824472116) (lf 15772000427) (lf 15772000427)) (node (lf 128106595131529) (lf 1062934734277804054) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900154029) (lf 972885281047347212) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 96217938911371) (lf 918841537910636588) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337364) (lf 819754099502661684) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 135250333057072) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928128694) (lf 8560172037099036901396) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 118209782161559) (lf 138549740404752) (lf 118209782161559) (lf 118209782161559)) (node (lf 864792845495992488) (lf 8265060184905422045248) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12765570287955020955674) (lf 140754334580840) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3195173) (lf 129756868476976) (lf 3195173) (lf 3195173))) (node (node (lf 303139) (lf 6715425574329711493144) (lf 303139) (lf 303139)) (node (lf 106115624304824) (lf 1107970729880502284) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990851) (lf 972878683709046792) (lf 1990851) (lf 1990851)) (node (lf 3424599) (lf 140753462034542) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 112160789856286) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115941660810297348) (lf 1044920335231418382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 9076861008551869251592) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763625100) (lf 123158724870216) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980237) (lf 1130531060825522212) (lf 13758980237) (lf 13758980237)) (node (lf 1958125) (lf 738668407435853838) (lf 1958125) (lf 1958125))) (node (node (lf 10134659219) (lf 1008906383028650038) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 8264925065921484406828) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 118760409694235) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9445872513900345131228) (lf 1153056754604359702) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 31337759301641) (lf 105558351282192) (lf 31337759301641) (lf 31337759301641)) (node (lf 2056383) (lf 137997836484616) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 5534653800828964536328) (lf 6241820749) (lf 6241820749)) (node (lf 3375413) (lf 1098997068683182136) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (node (lf 127004935774343) (lf 16912810108) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 882790749048438804) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1152999579327774732) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 15033720928) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 774711505488019486) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 118758397141030) (lf 61028197523471) (lf 61028197523471)) (node (lf 16309182643) (lf 972886380693209102) (lf 16309182643) (lf 16309182643))) (node (node (lf 117110136283269) (lf 1134990677302771728) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802505322663) (lf 7896026214343152943150) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 1044943975603830854) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 1062940778772693030) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667668) (lf 105563317338136) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 140747891343368) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 8559928836122088685576) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 140751985475652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7231862348606289805445) (lf 1335312) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128105521160357) (lf 112161863598126) (lf 128105521160357) (lf 128105521160357)) (node (lf 110514274869385) (lf 1130494776001740822) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449976939) (lf 882782497342357516) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 109962437656611) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12282405043) (lf 1134993975838097438) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 138001997414448) (lf 16309182611) (lf 16309182611)) (node (lf 1135041811574325428) (lf 8707538824106122330132) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 47832447049751) (lf 783713199668314128) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543129) (lf 7527136373262611120182) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905638600) (lf 138004682965102) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3244301) (lf 1062950674377408560) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459918) (lf 810740302104395800) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953575607) (lf 891797947766325260) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 9076536749378697986056) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457357) (lf 1153051260267364422) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134610055) (lf 1134990677303123992) (lf 10134610055) (lf 10134610055)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 128107668906121) (lf 1130537656955863062) (lf 128107668906121) (lf 128107668906121)) (node (lf 16980484269) (lf 972886380558991372) (lf 16980484269) (lf 16980484269))) (node (node (lf 95667109314694) (lf 1135001675037114412) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573477) (lf 1008905283852566580) (lf 134702322573477) (lf 134702322573477)) (node (lf 134704738771141) (lf 882806692436803640) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913385) (lf 1108004265522020372) (lf 7986913385) (lf 7986913385))) (node (node (lf 100615985488007) (lf 918828887084204048) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845361676440) (lf 1008923970718318670) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 2056413) (lf 1130537662727225452) (lf 2056413) (lf 2056413)) (node (lf 3326245) (lf 17181638704) (lf 3326245) (lf 3326245))) (node (node (lf 1400995) (lf 819738700300075032) (lf 1400995) (lf 1400995)) (node (lf 140750441922744) (lf 140754333827084) (lf 140750441922744) (lf 140750441922744)) (node (lf 7315726437) (lf 972885280778911752) (lf 7315726437) (lf 7315726437)) (node (lf 3391835) (lf 9076861061328427384936) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3342701) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 123155906297886) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1130534357884059662) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1153055654153191432) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 13691543628) (lf 110511187370117) (lf 110511187370117)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832738501) (lf 1130534359360454692) (lf 14832738501) (lf 14832738501)) (node (lf 17248919785) (lf 882783596853985294) (lf 17248919785) (lf 17248919785))) (node (node (lf 7748434236364146507923) (lf 1135024762163740739) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9297969755648862617644) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 1130531062973005892) (lf 119311441748167) (lf 119311441748167)) (node (lf 9335178535360133824700) (lf 1098968476816900132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3825410057) (lf 963880277192015888) (lf 3825410057) (lf 3825410057)) (node (lf 1400987) (lf 891797947497889800) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 7305541231908302716936) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 9076897063737167347768) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 105564659515436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035937878814244998) (lf 118757658886164) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 738667307924226060) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 16912449603) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 918826693564137502) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101173961) (lf 1062940781927301158) (lf 15101173961) (lf 15101173961)) (node (lf 8389566517) (lf 1044953870336065550) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 11677319184) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 9298077843139431333934) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 1071965573368102982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3350935) (lf 972885282792177702) (lf 3350935) (lf 3350935))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 16980091053) (lf 1130484879725854732) (lf 16980091053) (lf 16980091053)) (node (lf 15101321431) (lf 1152999579059339272) (lf 15101321431) (lf 15101321431)) (node (lf 3342661) (lf 1153051260133146692) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 94568939094032) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468516) (lf 123156980039726) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668906183) (lf 882790749182656534) (lf 128107668906183) (lf 128107668906183)) (node (lf 15772246187) (lf 1062926485121531916) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 783720904101576748) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 864785697729937452) (lf 16308953267) (lf 16308953267)) (node (lf 51132995510293) (lf 127553751547952) (lf 51132995510293) (lf 51132995510293)) (node (lf 974903) (lf 1062930883168043028) (lf 974903) (lf 974903))) (node (node (lf 87421443301523) (lf 94569274638352) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107974297) (lf 8265006136212335362102) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1062977065811017832) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 1044942872669356080) (lf 3244303) (lf 3244303))) (node (node (lf 6509813785) (lf 1008898685709058072) (lf 6509813785) (lf 6509813785)) (node (lf 12819292319) (lf 1044920335097200652) (lf 12819292319) (lf 12819292319)) (node (lf 1876163) (lf 891787497708060680) (lf 1876163) (lf 1876163)) (node (lf 3440975) (lf 1071984269159415912) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13355901063) (lf 1376419) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 15772262603) (lf 1130494776941264932) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 1044953870201847820) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9346855575561) (lf 900815593925050414) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 100066833055798) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510330671253) (lf 138003206307896) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693418338862825528) (lf 1153056754470141972) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 6715326495144419672198) (lf 900815587817930768) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516139) (lf 1130480481410842632) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 140753327317100) (lf 2056415) (lf 2056415)) (node (lf 3260711) (lf 140753461166128) (lf 3260711) (lf 3260711))) (node (node (lf 10773348927599370608674) (lf 8265006119719660945432) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 614467) (lf 738675560569667598) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 8707754990291166740488) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 9076870070726705397868) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90117) (lf 90117)) (node (lf 125905692598437) (lf 11275583518) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 1130504671069667342) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1071975467697684488) (lf 15906709733) (lf 15906709733))) (node (node (lf 40133852274697) (lf 13087653934) (lf 40133852274697) (lf 40133852274697)) (node (lf 103915460010125) (lf 116561118134336) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336231399437) (lf 882795697320525860) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1153049057351761932) (lf 7449731119) (lf 7449731119))) (node (node (lf 3288473615) (lf 1135002774548742190) (lf 3288473615) (lf 3288473615)) (node (lf 6936804533563976614036) (lf 1008916278968844360) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9002984002601856041108) (lf 1130534360702631992) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2072701) (lf 7305793441184017317910) (lf 2072701) (lf 2072701))) (node (node (lf 7896026205551422750854) (lf 1008901980485435408) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 698140414741495816) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1108019659154571380) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 972885284000137272) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 12215189558) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670172895966150788) (lf 1130485979774369812) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986864231) (lf 7231763265011608305676) (lf 7986864231) (lf 7986864231))) (node (node (lf 900812293645844612) (lf 1597518) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 91277957880799342247591950) (lf 15033172046) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121509793800333) (lf 91269867372582) (lf 121509793800333) (lf 121509793800333)) (node (lf 1990771) (lf 1098956382188994574) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645284720644) (lf 783709901133381648) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717107957927) (lf 918828887218683948) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 1130537660042870852) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720439936224313406) (lf 1062968270321975332) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 119309428007063) (lf 1135023662652096528) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 1130531058946473992) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 9076428662987640897544) (lf 1826911) (lf 1826911)) (node (lf 3440955) (lf 9002902928456405270596) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 101716168335525) (lf 117659287601196) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1071941933398343700) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 1153011673955860492) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887797105876965343236) (lf 1134996726899245086) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11215908654132681342992) (lf 783713201815928862) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1728595) (lf 1130538757541249062) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 9003056021156922195982) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 30238247673875) (lf 13690830864) (lf 30238247673875) (lf 30238247673875)) (node (lf 35737953558581) (lf 8264961099116549947444) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1130538759688732742) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 1108004266729979942) (lf 3178761) (lf 3178761))) (node (node (lf 1302559) (lf 6346391613663047041048) (lf 1302559) (lf 1302559)) (node (lf 532543) (lf 1130494775330652172) (lf 532543) (lf 532543)) (node (lf 15101321433) (lf 8559955857719852957704) (lf 15101321433) (lf 15101321433)) (node (lf 3342663) (lf 1071975471858434118) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617434119) (lf 13087473688) (lf 2617434119) (lf 2617434119)) (node (lf 3154485291) (lf 112162266251316) (lf 3154485291) (lf 3154485291)) (node (lf 13490495625) (lf 138003206029334) (lf 13490495625) (lf 13490495625)) (node (lf 13429720636300764741676) (lf 8707691942095406694412) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81604190059559036492267526) (lf 819749701120606252) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 864786797241565230) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771155) (lf 138004682096688) (lf 134704738771155) (lf 134704738771155)) (node (lf 135805189939383) (lf 9002839851673342902292) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171548823) (lf 11274928144) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288703129) (lf 9298077847537477845046) (lf 106115288703129) (lf 106115288703129)) (node (lf 761883) (lf 1130537662458789992) (lf 761883) (lf 761883)) (node (lf 3473695) (lf 1107994367903711280) (lf 3473695) (lf 3473695))) (node (node (lf 6509764625) (lf 6715398552731947221016) (lf 6509764625) (lf 6509764625)) (node (lf 11806208975238779568176) (lf 1130534357749841932) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892515) (lf 140746615554056) (lf 1892515) (lf 1892515)) (node (lf 3473749) (lf 1108015265201700972) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 100066161770526) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 1130512367651176462) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443613413) (lf 9076842994153359736840) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143286557491204) (lf 13087719478) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062944631225090188) (lf 13422411848) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12249052438445024641036) (lf 118758262923300) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 131407344877742) (lf 1153055654421626892) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 3288473609) (lf 1135006073083625524) (lf 3288473609) (lf 3288473609)) (node (lf 9002857884217955877012) (lf 7084333445201925619756) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 140754334187576) (lf 47834326425623) (lf 47834326425623)) (node (lf 1711436585126035516) (lf 1062968269382451222) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 31337759301653) (lf 1135006070465789968) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 747682759421771784) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 140754334695542) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 8560181064089500958776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3408249) (lf 872488965) (lf 872488965)) (node (lf 127005338443943) (lf 1376334) (lf 127005338443943) (lf 127005338443943)) (node (lf 47833655336967) (lf 85222083657748) (lf 47833655336967) (lf 47833655336967)) (node (lf 7986798631) (lf 8707502790911056789516) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 14362632278) (lf 1138699) (lf 1138699)) (node (lf 96218744414351) (lf 123159664394326) (lf 96218744414351) (lf 96218744414351)) (node (lf 43435743043599) (lf 1130511269750145062) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662515) (lf 9002839848374808018958) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516071190661) (lf 83568118398992) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 7379517380278345973806) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 140754334285892) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248821441) (lf 1153055656032239652) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007049) (lf 95667712540696) (lf 119309428007049) (lf 119309428007049)) (node (lf 8389107765) (lf 1130534357481406472) (lf 8389107765) (lf 8389107765)) (node (lf 6510338079) (lf 7231763262812585050120) (lf 6510338079) (lf 6510338079)) (node (lf 3408193) (lf 1071975471724216388) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 11074183301) (lf 11074183301)) (node (lf 128105521160359) (lf 100067235512366) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512069) (lf 140754333892628) (lf 13490512069) (lf 13490512069)) (node (lf 15638241449) (lf 8707610877302113878028) (lf 15638241449) (lf 15638241449))) (node (node (lf 112711552835717) (lf 98967322124340) (lf 112711552835717) (lf 112711552835717)) (node (lf 1369129474381414416) (lf 7527136360068471586846) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 107762541953072) (lf 14295916691) (lf 14295916691)) (node (lf 1135041812513980596) (lf 1153056754067488782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 30238650327059) (lf 15033171984) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655833) (lf 8265096207105371308084) (lf 3825655833) (lf 3825655833)) (node (lf 123709622493337) (lf 129756868862060) (lf 123709622493337) (lf 123709622493337)) (node (lf 3326217) (lf 9076897053841562697766) (lf 3326217) (lf 3326217))) (node (node (lf 855771350710796430) (lf 711652309242986520) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 1130504670935449612) (lf 4228243487) (lf 4228243487)) (node (lf 17248821465) (lf 972859992011096072) (lf 17248821465) (lf 17248821465)) (node (lf 3375437) (lf 8707908146763358076998) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134560903) (lf 810737553325326360) (lf 10134560903) (lf 10134560903)) (node (lf 11745452171) (lf 123157382692916) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 1130533258909286422) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 8707745985290935238668) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938911367) (lf 94568939372588) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568007182266614972436) (lf 864790095776448564) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510599237829) (lf 138005219033136) (lf 121510599237829) (lf 121510599237829)) (node (lf 1112522164304265398) (lf 8707754996888236507156) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 100615985488019) (lf 783720896249823248) (lf 100615985488019) (lf 100615985488019)) (node (lf 864792845495992472) (lf 954868679756595264) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 1071986464089030764) (lf 1827037) (lf 1827037)) (node (lf 3227941) (lf 130856380121136) (lf 3227941) (lf 3227941))) (node (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 1153027620231151800) (lf 1130538755796418572) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 8560117987306438590472) (lf 1990819) (lf 1990819)) (node (lf 3473751) (lf 1108019663248212084) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 10603839518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747322053) (lf 1130531059349127182) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547813) (lf 1153051256106614792) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187370119) (lf 13423108168) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (node (lf 130305886871749) (lf 1062939682415673380) (lf 130305886871749) (lf 130305886871749)) (node (lf 17248936169) (lf 747675606690611214) (lf 17248936169) (lf 17248936169))) (node (node (lf 14161191059) (lf 1135007172595253302) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 7084360466799689891884) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 118760410406980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345131196) (lf 828752495148138532) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1677893641) (lf 954868679756480528) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 1130504670667014152) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 630578717843881992) (lf 8389369941) (lf 8389369941)) (node (lf 3391797) (lf 1108004267937939512) (lf 3391797) (lf 3391797)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 95669054717996) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 1130511268542185492) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 5534689831825006821388) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 15033172035) (lf 13624254603) (lf 13624254603)) (node (lf 1071952929991475342) (lf 783718704742776862) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322848423038629232654) (lf 138003206160422) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 9224480056519836713138) (lf 9002902898769591320590) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810731505810817156) (lf 10603446288) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968320663) (lf 7379562416274619760686) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 1130531063107223622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 1107976775717486630) (lf 3195139) (lf 3195139))) (node (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980123837) (lf 140754333794312) (lf 16980123837) (lf 16980123837)) (node (lf 778319) (lf 8707502788712033533960) (lf 778319) (lf 778319)) (node (lf 3195205) (lf 8707908145663846449220) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 548880) (lf 1105927) (lf 1105927)) (node (lf 128104447385737) (lf 11677581358) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270279) (lf 85222217875478) (lf 14564270279) (lf 14564270279)) (node (lf 16040960235) (lf 891789696731316236) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729912970) (lf 109964250382408) (lf 112161729912970) (lf 112161729912970)) (node (lf 12148170899) (lf 9298113863140357341214) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 14495907867) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1153011674492731412) (lf 2023543) (lf 2023543))) (node (node (lf 84023517438318590189256710) (lf 864777994168942608) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511056563710617616408) (lf 864791189248278582) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8265118743802991411352) (lf 138005085618292) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3260685) (lf 1107986671322202160) (lf 3260685) (lf 3260685))) (node (node (lf 8191210140077751713934) (lf 819747501359153176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575599) (lf 1130512367516958732) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 1153011673687425032) (lf 1892581) (lf 1892581)) (node (lf 3490125) (lf 1153052359779008582) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 112162400469046) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262138234951729288) (lf 1130538756467507222) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906480301) (lf 8560181039900245147660) (lf 15906480301) (lf 15906480301))) (node (node (lf 95668115988618) (lf 810743601377476654) (lf 95668115988618) (lf 95668115988618)) (node (lf 103916265447589) (lf 1135006073419169844) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307415701) (lf 1130511270958104632) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986913337) (lf 8707908119275567382548) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532423) (lf 94563234840592) (lf 118208171532423) (lf 118208171532423)) (node (lf 516157) (lf 9298167936022699835476) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 1108015258624950299) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 1062977062656868400) (lf 3162407) (lf 3162407))) (node (node (lf 1466531) (lf 7527136356769936703512) (lf 1466531) (lf 1466531)) (node (lf 140750441906360) (lf 698139315632504846) (lf 140750441906360) (lf 140750441906360)) (node (lf 7852597349) (lf 8707745983091911983112) (lf 7852597349) (lf 7852597349)) (node (lf 3440987) (lf 1153051262549065832) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 138549069316126) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1130538755930636302) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1153056753664835592) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 13690830915) (lf 110512261111941) (lf 110512261111941)) (node (lf 25841409253391) (lf 123158993305676) (lf 25841409253391) (lf 25841409253391)) (node (lf 15906480325) (lf 1130537657895387172) (lf 15906480325) (lf 15906480325)) (node (lf 1941737) (lf 891790796242944014) (lf 1941737) (lf 1941737))) (node (node (lf 1220629) (lf 10200743952) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 7379517379178834346028) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 1062957274601717828) (lf 119311441748119) (lf 119311441748119)) (node (lf 210014640652382) (lf 8707691955289546227748) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84122774184073) (lf 112155421147152) (lf 84122774184073) (lf 84122774184073)) (node (lf 2056363) (lf 1130512367248523272) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 972854494452875272) (lf 16980386013) (lf 16980386013)) (node (lf 3506487) (lf 1153055657374416952) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 109962706092076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466154191170060422) (lf 138003206012948) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 7453250302387237781643) (lf 16913031292) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622125) (lf 6420241643651337650206) (lf 35737416622125) (lf 35737416622125)) (node (lf 1679561) (lf 1130533259983028262) (lf 1679561) (lf 1679561)) (node (lf 7852433461) (lf 1062968268845580302) (lf 7852433461) (lf 7852433461))) (node (node (lf 954862087049461892) (lf 12080021520) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 963865983540903982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 1130534361642156102) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 972886382303821862) (lf 3449251) (lf 3449251))) (node (node (lf 253979) (lf 117657945423896) (lf 253979) (lf 253979)) (node (lf 1135012671898681516) (lf 698140415009931276) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15101321375) (lf 5534689829625983565832) (lf 15101321375) (lf 15101321375)) (node (lf 3162439) (lf 1153052359644790852) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 98966985670672) (lf 4764803079) (lf 4764803079)) (node (lf 1044928033423917192) (lf 138550143057966) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 1130511268676403222) (lf 119310502125705) (lf 119310502125705)) (node (lf 9224444023324234301610) (lf 1071933684510490636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 25840603766799) (lf 783720897659125804) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308920467) (lf 900814494748966956) (lf 16308920467) (lf 16308920467)) (node (lf 64327135043605) (lf 138004279394352) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 140747420860436) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615582834835) (lf 95668786282512) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 9298023804341949300790) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627771322520) (lf 1130533264412213352) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3277077) (lf 1062957271447273520) (lf 3277077) (lf 3277077))) (node (node (lf 4362330129) (lf 6420241640352802766872) (lf 4362330129) (lf 4362330129)) (node (lf 12819226783) (lf 1130531059214909452) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 118756382998536) (lf 1876131) (lf 1876131)) (node (lf 3457359) (lf 1099005866923688040) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13356032135) (lf 1597608) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 138550679928886) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980235) (lf 90170355744804) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 1062968268711362572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1140973581) (lf 900827139535339566) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025301) (lf 963870387090407478) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 1044936279022436408) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818168) (lf 9076545764274534137878) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 7895918115861830975622) (lf 918829986595848208) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516123) (lf 698136016694919176) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 140754334613612) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 1108019656671526960) (lf 3309863) (lf 3309863))) (node (node (lf 10773348923200854310916) (lf 9298059816646293913624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 680003) (lf 747682759824424974) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 9076689871766028861448) (lf 7315693605) (lf 7315693605)) (node (lf 3375457) (lf 9076897092324469669996) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 155653) (lf 155653)) (node (lf 99517145063557) (lf 94568603549726) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 882790748645785614) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1108004264716713992) (lf 16443580645) (lf 16443580645))) (node (node (lf 9739988966106397196292) (lf 12080930868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 117660629778496) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 1130511269615927332) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503516619794991923246) (lf 8781713105571002810380) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 1135002771931029550) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1135017068535447624) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 1130537659237564472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037532) (lf 972885281718435862) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1253401) (lf 1135002771930857488) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 1130485978969063432) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130538762775740532) (lf 1663131) (lf 1663131)) (node (lf 3457327) (lf 8560172056890246201400) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 12886278208) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 738675560972320788) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 7305550241306580729868) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793297612932) (lf 14228414548) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 91277957943850287122169870) (lf 16912449614) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 137999849750566) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986913395) (lf 1107963581577953294) (lf 7986913395) (lf 7986913395))) (node (node (lf 99516071190675) (lf 819738698689216528) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015777091751) (lf 8265060173910305767468) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804250415255) (lf 1107993270875504708) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249050849) (lf 1108004266595762212) (lf 17249050849) (lf 17249050849))) (node (node (lf 101715094446217) (lf 86871619387416) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 1062934733338279944) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 1152998479547695112) (lf 6510338135) (lf 6510338135)) (node (lf 3522875) (lf 1153030369411907652) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000375941) (lf 3408255) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 123156845821996) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 1130534358286712852) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 747674507178983436) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017446539126980612) (lf 94569275613228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1369129474381430828) (lf 9297942726354516951070) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 140754334040102) (lf 5839167571) (lf 5839167571)) (node (lf 139104664461493) (lf 9076861011850404134926) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 30238650343447) (lf 638992) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 7822284277342989189172) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 140754334302278) (lf 123709622509721) (lf 123709622509721)) (node (lf 3211529) (lf 140751985229862) (lf 3211529) (lf 3211529))) (node (node (lf 2080563215) (lf 6420178589958019465240) (lf 2080563215) (lf 2080563215)) (node (lf 4228309039) (lf 85221546786828) (lf 4228309039) (lf 4228309039)) (node (lf 17248821471) (lf 8707529810309797806088) (lf 17248821471) (lf 17248821471)) (node (lf 3408201) (lf 1098997069622706246) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764917767) (lf 92369916723224) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 12080234548) (lf 11745468587) (lf 11745468587)) (node (lf 128107668906181) (lf 1044920335768289302) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484331) (lf 9002839847275296391180) (lf 16980484331) (lf 16980484331))) (node (node (lf 81605370723237347941498886) (lf 878307491996762156) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 900815594260594734) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530389) (lf 134150821412912) (lf 119311307530389) (lf 119311307530389)) (node (lf 135805928259798) (lf 1153022669609173012) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 100615582834823) (lf 117659019165712) (lf 100615582834823) (lf 100615582834823)) (node (lf 101716973658265) (lf 8265105215404137693238) (lf 101716973658265) (lf 101716973658265)) (node (lf 778267) (lf 1108013062084804712) (lf 778267) (lf 778267)) (node (lf 3490079) (lf 140750776483888) (lf 3490079) (lf 3490079))) (node (node (lf 6510092313) (lf 7084333434206809341976) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744825) (lf 1098963530625744908) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (node (lf 3359063) (lf 140753327816812) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 118757658837006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676933) (lf 1153049057083326472) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277830) (lf 12886237248) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062952877763674252) (lf 116561655005256) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12249124504285601153036) (lf 138003206144036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040960233) (lf 1153056753933271052) (lf 16040960233) (lf 16040960233))) (node (node (lf 1204243) (lf 900827140072210486) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 7527055302971760164908) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 65426780905495) (lf 891820488761327684) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088509751603462204) (lf 1108004265656238102) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1677910025) (lf 864791188308672528) (lf 1677910025) (lf 1677910025)) (node (lf 1564843) (lf 1130494775062216712) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 5239505895649074839560) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 1153030368606601272) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3424633) (lf 1409359877) (lf 1409359877)) (node (lf 100616656707719) (lf 14362673238) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834057990151) (lf 137998641790996) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 8781289767206029213708) (lf 6912794663) (lf 6912794663))) (node (node (lf 1006739467) (lf 14362001475) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 138552827412566) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 891803996086911014) (lf 61029271330887) (lf 61029271330887)) (node (lf 16577880275) (lf 972885281181564942) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108257235077) (lf 954846689523597328) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 7527091332868290822190) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 118760544624710) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304157438144) (lf 1153056755543883812) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 828746454143238280) (lf 98966247473176) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107757) (lf 1130537656016338952) (lf 8389107757) (lf 8389107757)) (node (lf 6376054863) (lf 7305550239107557474312) (lf 6376054863) (lf 6376054863)) (node (lf 3522881) (lf 1098997069488488516) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 13221666949) (lf 13221666949)) (node (lf 128104447402121) (lf 105564793733166) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 738675561106538518) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638012073) (lf 1153012773467504652) (lf 15638012073) (lf 15638012073))) (node (node (lf 94567463469188) (lf 100066833752118) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 864777995108745246) (lf 1466419) (lf 1466419)) (node (lf 16309215443) (lf 138001863180336) (lf 16309215443) (lf 16309215443)) (node (lf 1135041812513849524) (lf 6789077440436839301140) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 47832446984211) (lf 16912449552) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 119311307448473) (lf 138004548747372) (lf 119311307448473) (lf 119311307448473)) (node (lf 3178765) (lf 1153055656166457382) (lf 3178765) (lf 3178765))) (node (node (lf 999886538786652302) (lf 8264852997332330070040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 516143) (lf 882790748511567884) (lf 516143) (lf 516143)) (node (lf 1153045214564942040) (lf 8707538817509052563464) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391821) (lf 1153049061244076102) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208302727) (lf 819744752580083736) (lf 11208302727) (lf 11208302727)) (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 14564270217) (lf 1071941933532561430) (lf 14564270217) (lf 14564270217)) (node (lf 15906676909) (lf 9076680866765797359628) (lf 15906676909) (lf 15906676909))) (node (node (lf 783713206178758790) (lf 107213927071788) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973740197) (lf 900818892795478068) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007239381) (lf 17181138992) (lf 134705007239381) (lf 134705007239381)) (node (lf 135805122822326) (lf 1062968269248233492) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 118208171532435) (lf 864785690750451728) (lf 118208171532435) (lf 118208171532435)) (node (lf 833265998702641304) (lf 1008911876090347584) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810643) (lf 1130534364192292972) (lf 1810643) (lf 1810643)) (node (lf 3260709) (lf 134154915053616) (lf 3260709) (lf 3260709))) (node (node (lf 1351843) (lf 8264952076524132401176) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 140746883817484) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8929278100447367282850) (lf 9076626821371245559816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490135) (lf 140753864687732) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 116558836432926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111478853765) (lf 1062934733740933134) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1153052355618258952) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 13422362691) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189316623) (lf 13690847308) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1130533259848810532) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958121) (lf 972868788506902542) (lf 1958121) (lf 1958121))) (node (node (lf 12013723795) (lf 963880284506996808) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 7379508371979579588652) (lf 65424767508503) (lf 65424767508503)) (node (lf 12618104422856248573974) (lf 138003206406212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445872513900345000124) (lf 118758262046756) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410069) (lf 963875879145439248) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 882790748243132424) (lf 1466523) (lf 1466523)) (node (lf 8389369933) (lf 6789032397843495747592) (lf 8389369933) (lf 8389369933)) (node (lf 3359031) (lf 1153049060304551992) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 98967589650476) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 891797948303196180) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 666609713886167052) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 15033983072) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 819747501761806366) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322920488879339945998) (lf 1044926383417786406) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 2007157) (lf 9076689875064563744782) (lf 2007157) (lf 2007157))) (node (node (lf 954846693886673028) (lf 1376272) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 8265006131814288850990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 1062958374113345606) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 140748628820006) (lf 3219847) (lf 3219847))) (node (node (lf 972878684850667656) (lf 112160387203096) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 698136016963354636) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 9002650693891923230728) (lf 6375989279) (lf 6375989279)) (node (lf 3227973) (lf 1153049061109858372) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1006706695) (lf 1597456) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 116559910174766) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012103) (lf 137998776008726) (lf 15638012103) (lf 15638012103)) (node (lf 15906726091) (lf 118756651433996) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 123156577386531) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16308936883) (lf 783720904437121068) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 14496784432) (lf 1744981) (lf 1744981)) (node (lf 974963) (lf 828743699055116308) (lf 974963) (lf 974963))) (node (node (lf 84023517546404981246148614) (lf 900806791724777488) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 7822284278442500816950) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638552) (lf 138005219836022) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162383) (lf 891820483057057840) (lf 3162383) (lf 3162383))) (node (node (lf 2080579601) (lf 864783497632940056) (lf 2080579601) (lf 2080579601)) (node (lf 12953575583) (lf 118757658820620) (lf 12953575583) (lf 12953575583)) (node (lf 1925349) (lf 8707610875103090622472) (lf 1925349) (lf 1925349)) (node (lf 3359055) (lf 1153056757825585222) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355835527) (lf 10603749406) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 12214452278) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 140754333909014) (lf 5302231115) (lf 5302231115)) (node (lf 139104127590605) (lf 9076689873965052117004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95668115988614) (lf 819750800632234030) (lf 95668115988614) (lf 95668115988614)) (node (lf 103916265447573) (lf 864791195288076342) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 891813891691561016) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986815033) (lf 9076861015148939018260) (lf 7986815033) (lf 7986815033))) (node (node (lf 118209782210711) (lf 819750793317302288) (lf 118209782210711) (lf 118209782210711)) (node (lf 499763) (lf 138005084799003) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 1108015261108060268) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 1108015258624950320) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 864774696573861912) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 698140415144149006) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1153029265873731592) (lf 7047258181) (lf 7047258181)) (node (lf 3473755) (lf 1153055660595642472) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3211631) (lf 1204363) (lf 1204363)) (node (lf 10846928735012479320070) (lf 11544100908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 140747891392526) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7986815079) (lf 6051171644292049518604) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261243017) (lf 13691805772) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026049810471) (lf 138552156323916) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758931085) (lf 1130538757407031332) (lf 13758931085) (lf 13758931085)) (node (lf 2105581) (lf 118756785651726) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 711652306021711888) (lf 46732801155093) (lf 46732801155093)) (node (lf 93696104730989123407855638) (lf 7896026213243641315372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610110881991) (lf 1130533261996294212) (lf 122610110881991) (lf 122610110881991)) (node (lf 210014640652350) (lf 972885282657959972) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 119307280507029) (lf 1135019264605519888) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 118757658787848) (lf 2056347) (lf 2056347)) (node (lf 14832804045) (lf 8559919828922833928200) (lf 14832804045) (lf 14832804045)) (node (lf 3277113) (lf 1153056756886061112) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 112161729380396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 1044920335634071572) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 972867688861040652) (lf 16577781959) (lf 16577781959))) (node (node (lf 1155085) (lf 92369916772382) (lf 1155085) (lf 1155085)) (node (lf 26941189365777) (lf 7527046288075924013086) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843405) (lf 1071947981182058534) (lf 1843405) (lf 1843405)) (node (lf 68727329169461) (lf 1071975468100337678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 954862087250813060) (lf 12214255632) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076653869361651826838) (lf 1008901980485697582) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 1098987171132375110) (lf 123709622509781) (lf 123709622509781)) (node (lf 3482023) (lf 1044953871946678310) (lf 3482023) (lf 3482023))) (node (node (lf 1302683) (lf 123155503644696) (lf 1302683) (lf 1302683)) (node (lf 1564735) (lf 738675560435449868) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 6789068426640514777096) (lf 14967038111) (lf 14967038111)) (node (lf 3211591) (lf 1153056757691367492) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1543626759) (lf 100066497314832) (lf 1543626759) (lf 1543626759)) (node (lf 8560118005452542083208) (lf 100067638165556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 891797948437413910) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941613) (lf 1098955282677366796) (lf 1941613) (lf 1941613))) (node (node (lf 43432789811215) (lf 878297596391964716) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 94569274916908) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 129752774836272) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986896983) (lf 7231952420594004721684) (lf 7986896983) (lf 7986896983))) (node (node (lf 118207768879251) (lf 100066832859152) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 900819986267308086) (lf 106115288719513) (lf 106115288719513)) (node (lf 778333) (lf 1071984265065775208) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 140750642249776) (lf 3162391) (lf 3162391))) (node (node (lf 6509813777) (lf 6641602569237720039448) (lf 6509813777) (lf 6509813777)) (node (lf 864796144030826654) (lf 1062934733606715404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1925351) (lf 1044909887320358920) (lf 1925351) (lf 1925351)) (node (lf 3539279) (lf 1108013066178445416) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1122313) (lf 11544059948) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 109964048269376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772246155) (lf 137999715532836) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 1098997065730392076) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 918841538044854318) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702859460773) (lf 1008906383364194358) (lf 134702859460773) (lf 134702859460773)) (node (lf 9003002018649834406084) (lf 1130531062167699512) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072827) (lf 118757322522646) (lf 2072827) (lf 2072827))) (node (node (lf 7896026205551489900690) (lf 95662746484752) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 1130481580922486792) (lf 417835) (lf 417835)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (node (lf 3326247) (lf 140753863868464) (lf 3326247) (lf 3326247))) (node (node (lf 10773348927598900822020) (lf 954846689524039704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 1130494775464869902) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 1153030365385375752) (lf 7852564549) (lf 7852564549)) (node (lf 3408225) (lf 1153056760375722092) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 125906229469349) (lf 95668115193886) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 1130511268139532302) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 140751984984072) (lf 15638241477) (lf 15638241477))) (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 123158187999296) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928551661581) (lf 891802896575283236) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 9076861010750892507148) (lf 16040943791) (lf 16040943791))) (node (node (lf 26939175837705) (lf 1135014320159031342) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002857885867424759956) (lf 1135023665605214292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834291348) (lf 1130538758749208632) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1711436585663037500) (lf 972886381230080022) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1677910037) (lf 864790088797028368) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 738675560167014408) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 140754334679156) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522863) (lf 1153029269094957112) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 100617059377319) (lf 13423149128) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 1130493676355878932) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 972855594232954892) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294652502150) (lf 14227767363) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 91277957943850287122137102) (lf 123159530176596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854107422429315212) (lf 1130504672680280102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577896691) (lf 140747018207246) (lf 16577896691) (lf 16577896691))) (node (node (lf 117108257235091) (lf 864774695634010128) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 9298113870836938735660) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1130538759554515012) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050817) (lf 140751985213476) (lf 17249050817) (lf 17249050817))) (node (node (lf 119307280490633) (lf 11275534360) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389140541) (lf 1130533257969762312) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 639585917098639368) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 1044953873959944260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3441023) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 138550008840236) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 1130537656821645332) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621353597059760200) (lf 7231871351402665394188) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9887797121270329483268) (lf 95668787241006) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1369121227842879504) (lf 7822230222052832739358) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 101165472088112) (lf 14430150867) (lf 14430150867)) (node (lf 139104664330421) (lf 1153052356020912142) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 47830836387863) (lf 14227767312) (lf 47830836387863) (lf 47830836387863)) (node (lf 3825655861) (lf 8265006135112823734324) (lf 3825655861) (lf 3825655861)) (node (lf 119311441666201) (lf 127557845606504) (lf 119311441666201) (lf 119311441666201)) (node (lf 3227913) (lf 9076861025044543668262) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572064459407374) (lf 6641539518842936737816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228309023) (lf 137998104920076) (lf 4228309023) (lf 4228309023)) (node (lf 15101305049) (lf 6789077433839769534472) (lf 15101305049) (lf 15101305049)) (node (lf 3424585) (lf 1108004268877463622) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4765048839) (lf 107213659242520) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 116560312827956) (lf 11611234443) (lf 11611234443)) (node (lf 119310502109321) (lf 1130531059885998102) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726061) (lf 9076626823570268815372) (lf 15906726061) (lf 15906726061))) (node (node (lf 81605370723245044590043142) (lf 918828892922937388) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93091568025198314593337380) (lf 95668786544686) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 138005084799024) (lf 134704470319301) (lf 134704470319301)) (node (lf 135805928259766) (lf 972885281584218132) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 118207768879239) (lf 123156577386512) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288604825) (lf 918839882334961728) (lf 106115288604825) (lf 106115288604825)) (node (lf 680011) (lf 1130538761970434152) (lf 680011) (lf 680011)) (node (lf 3178789) (lf 127557845188656) (lf 3178789) (lf 3178789))) (node (node (lf 6510092305) (lf 783709903281045528) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 1130537656284774412) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925283) (lf 7305739390291907379208) (lf 1925283) (lf 1925283)) (node (lf 3408215) (lf 1108016364713328750) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 109961766567966) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 138003205963790) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 9003074032256896827400) (lf 15906676901) (lf 15906676901))) (node (node (lf 9740205143287027277828) (lf 12885450816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8707709974640019669132) (lf 117661166649416) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980293) (lf 1044925283906158628) (lf 13758980293) (lf 13758980293)) (node (lf 17248936173) (lf 675618012652552206) (lf 17248936173) (lf 17248936173))) (node (node (lf 1543675923) (lf 963877534855512118) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 783720898397323308) (lf 1499191) (lf 1499191)) (node (lf 12618104422856248672326) (lf 1130512371275055172) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141304224719085) (lf 9076861016248450646038) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825410071) (lf 900825483422728208) (lf 3825410071) (lf 3825410071)) (node (lf 1564827) (lf 85221278351368) (lf 1564827) (lf 1564827)) (node (lf 8389402717) (lf 5460866824533992112136) (lf 8389402717) (lf 8389402717)) (node (lf 3326257) (lf 1044953873154637880) (lf 3326257) (lf 3326257)))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (node (lf 127005875314855) (lf 15033761888) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 1130504671472320532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 9076437672385918910476) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 14362894422) (lf 9597722763) (lf 9597722763)) (node (lf 855780147877691534) (lf 138553498501216) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104501263) (lf 1130512369261789222) (lf 52232104501263) (lf 52232104501263)) (node (lf 16577880243) (lf 9002893891570336563214) (lf 16577880243) (lf 16577880243))) (node (node (lf 117110136316053) (lf 1008889885857349648) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968418983) (lf 819750794927980590) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 138003206422598) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 118758396264486) (lf 3162371) (lf 3162371))) (node (node (lf 972861642219094152) (lf 100065759117336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 1130538755527983112) (lf 12953559221) (lf 12953559221)) (node (lf 778327) (lf 972855593964519432) (lf 778327) (lf 778327)) (node (lf 3547567) (lf 1108004268743245892) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 89620398407696) (lf 13221798021) (lf 13221798021)) (node (lf 101716168319113) (lf 109962840309806) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147973) (lf 747682760361295894) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 828739301008605196) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112159649513604) (lf 107215269986368) (lf 112159649513604) (lf 112159649513604)) (node (lf 3691421747) (lf 8265006123018195828766) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 108862053597232) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 972859992816402452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30238650327047) (lf 92369580179472) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825639449) (lf 7379562420672666271798) (lf 3825639449) (lf 3825639449)) (node (lf 123709622395033) (lf 130856380489838) (lf 123709622395033) (lf 123709622395033)) (node (lf 3195149) (lf 118759604289584) (lf 3195149) (lf 3195149))) (node (node (lf 999903581552459926) (lf 9297870665461944008728) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 516127) (lf 1130511268005314572) (lf 516127) (lf 516127)) (node (lf 843843) (lf 8707601867903835865096) (lf 843843) (lf 843843)) (node (lf 3440973) (lf 9076861042636729712710) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355786375) (lf 1134996726496591896) (lf 13355786375) (lf 13355786375)) (node (lf 15771984011) (lf 105565330604086) (lf 15771984011) (lf 15771984011)) (node (lf 15638012041) (lf 1130534358420930582) (lf 15638012041) (lf 15638012041)) (node (lf 16980484301) (lf 1153029266142167052) (lf 16980484301) (lf 16980484301))) (node (node (lf 86871016292486) (lf 1008900885470511148) (lf 86871016292486) (lf 86871016292486)) (node (lf 101716973740181) (lf 954862088324022324) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237781) (lf 17181925424) (lf 121510599237781) (lf 121510599237781)) (node (lf 1112522164304265398) (lf 1098997066267262996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118209782145171) (lf 900814488306286608) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495894168) (lf 9298113881832055013440) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810635) (lf 1099008061853302892) (lf 1810635) (lf 1810635)) (node (lf 3309861) (lf 135254426697776) (lf 3309861) (lf 3309861))) (node (node (lf 1368227) (lf 7084369463003828371480) (lf 1368227) (lf 1368227)) (node (lf 140750441922748) (lf 140747891376140) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 1153022668803866632) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 140753998905462) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 117658348077086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377247941) (lf 1071941932995690510) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 9076897037348888281096) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92919001325701) (lf 13423370312) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060967) (lf 116561923440716) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 1071946881670430756) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105583) (lf 1153012773601722382) (lf 2105583) (lf 2105583))) (node (node (lf 14161207443) (lf 1135023665269669972) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8264952087519248678956) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038389123694614) (lf 1044942876092203076) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445872513899808129212) (lf 1062939679261065252) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31337759285257) (lf 1008911876090232848) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056371) (lf 1130511267736879112) (lf 2056371) (lf 2056371)) (node (lf 15101305045) (lf 7231754255613330292744) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 9076861034940148318264) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298439) (lf 100067101294636) (lf 127005875298439) (lf 127005875298439)) (node (lf 963880284776317062) (lf 1130512368053829652) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 9076473701182937939980) (lf 16577847527) (lf 16577847527))) (node (node (lf 13624270987) (lf 16912769148) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 864783498035593246) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339913230) (lf 1130531060959739942) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8389566549) (lf 1153030365788028942) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 11543085072) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076653869361651925158) (lf 9298059828740921819182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 1130533262130511942) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293443) (lf 972878685722312742) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850651272) (lf 10201186328) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 16980091061) (lf 698139315498287116) (lf 16980091061) (lf 16980091061)) (node (lf 778271) (lf 9076437670186895654920) (lf 778271) (lf 778271)) (node (lf 3293509) (lf 9076861041537218084932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543577607) (lf 13087604752) (lf 1543577607) (lf 1543577607)) (node (lf 828755251310133384) (lf 117659421818926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13490512009) (lf 1130504671606538262) (lf 13490512009) (lf 13490512009)) (node (lf 16040943819) (lf 1044912086343614476) (lf 16040943819) (lf 16040943819))) (node (node (lf 112161729912964) (lf 138549740724348) (lf 112161729912964) (lf 112161729912964)) (node (lf 12282388627) (lf 810742502201393196) (lf 12282388627) (lf 12282388627)) (node (lf 46734814781461) (lf 16846094384) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 118757188304916) (lf 974935) (lf 974935))) (node (node (lf 84023517546408279781031942) (lf 1134993975837704208) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974313) (lf 7896071254737473241142) (lf 101717107974313) (lf 101717107974313)) (node (lf 977398781112287384) (lf 17181925592) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211535) (lf 118760409694256) (lf 3211535) (lf 3211535))) (node (node (lf 4362330137) (lf 900812294651969560) (lf 4362330137) (lf 4362330137)) (node (lf 12819292335) (lf 138003205947404) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 882780298319101960) (lf 1990885) (lf 1990885)) (node (lf 3408207) (lf 1062977069904658536) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11208417415) (lf 13087522846) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 117659958689846) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214667) (lf 747687708499165220) (lf 5302214667) (lf 5302214667)) (node (lf 130307497500845) (lf 1153030365653811212) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 783713206178758790) (lf 819750794189783086) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 101716973625493) (lf 900819992307105846) (lf 101716973625493) (lf 101716973625493)) (node (lf 134705007206597) (lf 1130512370469748792) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852597305) (lf 1153051256911921172) (lf 7852597305) (lf 7852597305))) (node (node (lf 118209782145159) (lf 864786790262095888) (lf 118209782145159) (lf 118209782145159)) (node (lf 516147) (lf 698134917183275016) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 1130538762238869612) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 1108016358136594480) (lf 3227943) (lf 3227943))) (node (node (lf 10773132750418740527108) (lf 7822284261949826400280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 581699) (lf 1130485979371716622) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 972886380290555912) (lf 7047258149) (lf 7047258149)) (node (lf 3490139) (lf 1153056760107286632) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335435) (lf 3244399) (lf 1335435) (lf 1335435)) (node (lf 10847144912193109418018) (lf 11678318638) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412634141899923931268) (lf 140754333843470) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274567) (lf 6124958620587021942796) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 1335374) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637770711055) (lf 14227767374) (lf 34637770711055) (lf 34637770711055)) (node (lf 15906480269) (lf 140748495478820) (lf 15906480269) (lf 15906480269)) (node (lf 2105577) (lf 1044913185855242254) (lf 2105577) (lf 2105577))) (node (node (lf 10182981059645284720658) (lf 92369177477136) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 93696104703966975552176150) (lf 8265006130714777223212) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 1071964473856475204) (lf 122610110881943) (lf 122610110881943)) (node (lf 210014640521278) (lf 972886382169604132) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462601) (lf 123151745400848) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 138003205914632) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353237) (lf 8707493781512778776584) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 972886384317087812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 11543363628) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 1130531059751780372) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 8707601870102859120652) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 774708756708950046) (lf 42334217707533) (lf 42334217707533)) (node (lf 35737416622097) (lf 6715398556030482104350) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843401) (lf 1130534359494672422) (lf 1843401) (lf 1843401)) (node (lf 139104664576213) (lf 1098997065864609806) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237015) (lf 12885426192) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 1135002771931119662) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 1130537660177088582) (lf 119311441764553) (lf 119311441764553)) (node (lf 3547567) (lf 1062968270456193062) (lf 3547567) (lf 3547567))) (node (node (lf 1269907) (lf 138548666662936) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1130493675819008012) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 7231790284410349322248) (lf 1843297) (lf 1843297)) (node (lf 3227975) (lf 1044953874094161990) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2617368583) (lf 10939990040) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468488) (lf 105565196386356) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14564270277) (lf 1130512368188047382) (lf 14564270277) (lf 14564270277)) (node (lf 68726792233005) (lf 140746883989516) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 810742501865848876) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 1008900885806055468) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308438262509879316) (lf 138004547862576) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 7305739396888977145876) (lf 7986667575) (lf 7986667575))) (node (node (lf 87421443301511) (lf 105564391079952) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107875993) (lf 7896107283534492270646) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 1130534363923857512) (lf 761939) (lf 761939)) (node (lf 3277079) (lf 118760543928368) (lf 3277079) (lf 3277079))) (node (node (lf 6510092319) (lf 774702704026288152) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 1130533258238197772) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1062924286098276360) (lf 1990887) (lf 1990887)) (node (lf 3391829) (lf 140753059381352) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852209159) (lf 13087637548) (lf 40133852209159) (lf 40133852209159)) (node (lf 90673421238059478307651596) (lf 112163071557696) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 828752501791981604) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449960527) (lf 1108004264985149452) (lf 7449960527) (lf 7449960527))) (node (node (lf 1140973577) (lf 107214061289518) (lf 1140973577) (lf 1140973577)) (node (lf 134702859460757) (lf 954873083440300104) (lf 134702859460757) (lf 134702859460757)) (node (lf 8117540287063797563540) (lf 1062950677531951160) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2056435) (lf 1107967979624464406) (lf 2056435) (lf 2056435))) (node (node (lf 7896026202252887867526) (lf 954858784151683088) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834534455200006170) (lf 698139315229851656) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 1130538762373087342) (lf 2056403) (lf 2056403)) (node (lf 3375405) (lf 140753998102576) (lf 3375405) (lf 3375405))) (node (node (lf 99517413531813) (lf 963853888912998424) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 85221681004558) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 1044953869933412360) (lf 7852564517) (lf 7852564517)) (node (lf 3490145) (lf 9076897093423981297774) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e28b5c07b210945a62a09167898e14d28b2c6a70c2217b286ec61109e24372810c3fd2041458e18c9148a2c318a42868430a2bf203c04587498ff21d228aec1a100d6029219ec63d00de10ea19dc33b07160cf28adc03d22614566302864ea18707a4861514983d645228abc1eb052a08848aac0e322a71ddc3acc8270eb14546291843aa29f003c0058178a29b002c0bd514b83d60884879808aa29318840318222886b0ffc21a418b83d6043c0c58311044620860aa87790ebf20843af506584aa11c4053430d80ea10e2184c30d07060c2258cc07b20c92c4e0b185bd0a691b462908434830306045a483ad162506061d383a3074a2c620bec181002e05f2366c6d10bae1b323c1c595017e430432f827f107a20943c14b6f8d721aec5b751478c2a0862274c4e90b0d451605780cca2871a9c36551418d4e44fe30886ca83a30e1c1c085bb03a109061ec83db048144f61eb8334a27717ac0134ea99d7e3aa289cc11102f53afe75c86f71d7d20463d38810a26f39f437b8e7883f707a4019827b03f544d605780f0a26702bc0765131815e0342897c111015e009a896c6fd0e591bb635386ce8dd31ba42ef86eca06f06f481b8586a25707bc894c63f0481449e1e9907c959f42f456747af870a0e341f747a5909a0dfc3d787a4a24b0c74891c8470f3320bc3cc4acf937a27e60ea8a18939b2b3c4e681e703ba27224e6cacf139a076c4fc4acf83aa078c0f08acea2430a241488267019d447e37386e5066614ca88ec32b0a651c5e38b81e703c626c288dd11b03c2076c4d2511b936207545065119815e033a88bc1c1019d445626486b2a22702bc07750b7a16e3d9a888c1f104ce009a873c05b21cd443e8058367026544361898222a2170f4c1f45109803217b2883c62d220b0fdc217510387fa107c006847e9fd73fac37b8f92a2030fdc0338430a1ff0b441cf50fd8de63e3a87dc1a9026943e61c38399050d43de0f5818d0632021487ac22321e703d43a150f1822e146c26950ef870e161a4d1c1931235262e12782869313268c4c586b71311268e35c86bb134543b604487698ed220cc3a2478d904e1e32875c647044243a607a88088f1320c43c450e787ee10bc04487bb10621d0a872c6f119d5438e13282aea1c3341416f8c46a1bf1adc57747e1905e1f8286ec3fd08ce010c21050db8bda1bfc3568586a1b30f041f1482d90761bec39dc73b1059435e1fa840ea1ab20c43dd50d386262bda868c1e903f5433e53e8a0f03ae26ca866c06b01413b360c9818d03323b32865c1c5129d43268648b83030e2dfa864c193031a3082863c3ab0e0d431637f86a90b0d430e16f85f7006e07f2811c6c70e29035e088813481a7034c00680d68d870f6481146bf8d861afc2f650c1875a197c38541cf837a073a85fc58b0b8142f60f181dd13491c5e4de81e1150d0fce2d08716827b1bf438a87170d4e182c2f64137826e003c09e43f183da010430982f9049e085a054c3f307020fc2053c0a90016029a39ac04d083900962678025002e14d4299863d08711cce00487350e6542ee32b847e887b01e421e50b9a01a1fea21ec3ff0a5e18f421e50b79e9e1bd47b750b58c0e106a859c1ef064e092c11f50b18bee07ea848c3ff212142be263813a89ef148421d44e789ce13dc2c350978666425a856c2d9073d42ae37a8f42a1530b4419b50a7822205fa3cec8210f3910de1ff8436a14b112c84650a387fa07b40278026a143131c2c3481b9062206a84fcc19182e161a84ed0991015426e30a804f083d1ede3fc87b6a13320cc3b450978d4e1baa21bc52308a610da84ac455212718cc84650918a46114c21d47718222012c18081388e731ce43b840bb838202ea847c3ff086d42361ff8438a11718e4844c641056142161ff9084a10f0804013501f8e7a1d8a3edd01f0fb542163208438a10707bc1205081822205e283fc127025a009a83ec265056941ee2ce84fea0f30ffc21e507787fe190421e507583de19041205073898e1412838c7b50ea3209c3a8506f87660fba3eac8430fa91d6e410875a902b209c40a506d8d4e1b22835c59b076e41a637e8716a0cf20cc3d950658c8208fa3f2c8430fc91cf639e87da8f0320e43c050638fca210c41a47ed90021fb2830c73b0fd1417e1d89044a0bb058c0da505b8f6620cc4055059837a070407748418d720eac38447919082210c3c8505784ca0ac233bc2650cee080c14450558ba61b9a829c6370dcd41468068834a09f0ec41f4504d8762412e1b383e8a0930d8c804504783e207cc1cf504584ca0a32821c6fd077219e438c504180d2028c00680eea07f01c407747418e821e5418e503da0560f8a81dc1ff076a0a1a81cc0eb03a140de08b81ce8f2720e43c950358802100c2c35033898a144a818c2d1205940be1d38a92a05b09941da839ea05720dc3d55029936607844a05027859e0c72812c35f0369408e0de8161039d4086308842090071d9c07ac8310ee503ce079801501e91eb642683e30e7f1cfc3d647878e7e1e1a398c7311006174280fc82510914076390901b854a40664248785904a1e1280bc5b70e4140560888026a02706f40e85011898e140241bc839106d403e425876590021d92806c8431081402e1b09009875e0fa2803c3b50511401642088430f51400e32d83990b0d) (ReplayFast.packedGroup 6 0x882277c2ad0c76420a268c4d10d5e0462272c4ef09c9425e31f9096a41b0d741f4520b87a20faa3dfc061235a0a643df520984da17b2073c119004d017602e80e6a40f0f541f7520589aa1552838c5f9015a00d413c80c520e2435a901c4fd0271039e0e280e6a403166c388519d80c646728ffc3d307d947f62cb84fe8817120420551fb8ca620ba8fcc30f02fd47de2fe91cea3eb13cc21051f38bea1eca8f8c381067d47be02191ed8c0e107a8a9c29522a547ae318864ea34318c48d051e98a0a154259dcb3b02a22cba8f3c631230547962dd81cc89f713ec810447b80de423a05dc47b0175478e6438c890b0d477e8ca85f50072202c83391cea393017c8e451ab8c4208828cac5f50c8d45be8b79180a2f3183420f51658e5602a28b0c3d922af16ec809515381ca454c110514b8b2e141288fc641087543f6319843a822f40d408b50f78c7e447a858c05721ed42ae034908ca073017c8ab502380b2452a3d9c6210f65400e2f88646881f0fd42074241837a090279bc62522f11e0e1d6878293f342ac79b48438e02400a41cc3fd23bd20ce02a91c8906301648be482f87fa4592412c0672329201e1fb91609003019c8d547ff8de243f23fcc1e921611fde0f189f88feb1bf481141f983d207e20fbc1e903ed07f60f481fc88170fd4205440d87ea10320e3c1bb038d08960f58224843b07ac10e443187ee10c2110c1eb0441087e0f5821e8fe30f6c81c443387ee10ca3d1c8010f451f4e40087fe8f4f20043e9478f8f4e1e3a3a5c7a70e951cde3fc87368f831fe43e047d1904a1f423e4c8250f911f1e41787c68f4320e43d0472f90721cba3e6c8390f991fbe42187ee8f2b210c3ca474f90661d3a004c8310011174640385d08ad31fd42b447ef8fde15a23d1c7f70ad11e863f8856886ff1e8c1bf472f8f420dfa004c72f00111cde39b8008a3c318e421a51ad80c246b2832c1ab20c946060339180861b0ffc186514783da451a88ac6ff222907ee2fd81faa1e3100c878510780ce441a85dc40121750fce37e83f28e6b0ff439a504f87a6413a21bc079086d42d61fe90b4a12301e48484119837e0462359c6ff0d6508f60f7823c847707bc11d447f880211fa10cc1ed0431085e0f68216842707b4109421583da085211cc1ef047110761fe841c88470ff4211465b8e02196a38ac6fd0e291c4e37e87128e231bf4388443b87fe10ea269c40309a507360de81cc83a706f40e941cb837a072a38cc6fd0e31107e1fe841e88370ff420d51b78c7a46da859c077216541d603d9074a1370ff484d50438b42410a8efc49d083d47761b683af06dd476e263853085230564013428b85160e1414850cb8206432a8ecc01d0199475e22d91d580de474e31c908c867b116c1ff85210679128e30684a2a0630f5c818518d80da09248c6477d8f4e1df2875c56d0a6143a6191839e881f00d405f840e8f7718dc28f90528f6707ac14b90ea89b343a432344d78086119c8ae442f816e03c2208c03907ee202c404883310621ecc3dd840f082210c421784d909ae16b423a87e98ad21fa428951d1801a03c2120c1ef0482072a8c6c1ef23191b4631e86d08fbf20e43ef4117a18a161c08b84d289f3044c2c344e989f213a28e7c3f50821088e0f58222a33b07ac310919ca39b0cac374517983d646b41509178a39703e4044512980ee07bc1999128a313182c8c44b1983de2c6229cc1eb0a711fce27981a90aad1fa63f4882f0fe52c661938b18a39318848be51c78bea471630d8646a387041c044510d8d4e1844886518d8c7e46328e0c63f0dc946fe2de853a90231d2c4088646a37b20443a5452da1e60212293c52d0a4d46ee3be85d10f4e201a8dcc43f2119454603c915089cb13942c351b787fe01e4297843a8317018c0c5443987fe01bc21c48278ca21a12409c83310251d564188754903f209c40f51b584f217e424386629043016c0c4810f104146ce3b982c690430c64286882123011e260f58788a363069c01f80a4a35f13c42ab48238d0a1df43d38822a2ff181c279917e8f3f210c3cf837ea2fb07ac8be51ad8c4a12c488251ab862246028d4c1a7234f00fc05051a58d4e1b9a22ec3ff0c66117421c51a383de2c62283c19b0149140e281856d0a0d10861fe84208f7f03943ac87be8f13088416487738f121dca8d0c64f0bae1b928cfc3d1066a0e0c1f4518f8c6a0934234918e8ebb20c43ae519d8622088a251c3fd0092128a177c2f505de0e7a047c1eb011d198e3288662a337043c0aa51518c660ffc22c9150a33317842f18026a32f0a4c078519587ee0c648b0918122df45bc3e044a3894a107a24ac4a3092a161a293c5270b0d13de1ff863108b213da8c9c169036946461978331073d201641988050ba108fe0f7823ea31f181c327510d89f60bec367408f8c564432046c08d0002023a8c6c329047d462e1fa8031082145fe1fe917ea3131a9c38786c8a30f07ac3158319044546161f08352a3071a9c372517f809a45fa8c0c1eb0c5a088a859c635216545fe2328420a1eb07ac0c8831121ea02328bec295044145ee14980f6a2f31f048b78220a2ef011406b51758356029a8b9c00b003618442788420a2e31eec0c888310e86022a8b7c7f90ef545b631b86ef0a3f1794345451b8a3e146c2c34539852e088229bc5370aea)) (q (ReplayFast.packedGroup 6 0x186c27d8ec5096240c407f90e689f702ac70884fb0062484227dcff90156384402d805d1fe2186c8eb9105095a12a421880bd1ae613ec77a819301161d14833927924233edc8e2c49d223113ee7fc805d1fe2186c0558e1100b6475c2188509220a12b425480bd1ae647147f184f509f63edc93c87b90e96022c0c292110aa913ee22f84faa4f317d493551c59ff202ac708805b00ba3fc430d91d7220a12b425484311fc601747f88ffb0be602f46b991c51016419c9358fb7093a117c93bc4f30e69471602e8ff11ff617cc8e28ff8a3af02ac708805b0f861d2c818808922a7042c7ba50318156384401780311e523edc30a883908be3f8a02ec0ab1c223dd4085805c88e3181c230883880bb01747ba8ff9015638446bb8d7522a63f3c02d91d7087e11c42218e871fc63edc015917f1dea49e43a28743213203d429c8f470c6a01cc93b8f2904ea49540fb85ff05be3fec8188f96a4f345fc77a80ab1c223a1c0159275832602128ebcff922a63f3c31280ab1c22016c7ba91d71f6e181c93a8f47052e08843bd84610e9220e4044802b1d0d49d68eb8fb722a63f3c0558e1100b601746bb8d7500e649d493bc04f0e9949d6303846110723a1c7ba80ab1c223ca401780890e8a4264145827524aa07dc56d85ff04963fec7cb82df1dea49ce02684fa9073012441c51d79ff2454c7e786250156384402d8f751ae600c48738089095212b43a2874320ce426407a90d50a7210c47a391d71e52180492a926ba39e435c2c884c524931234914c7d10ad1475e31a8609048e49228a9c45500b940c612591588e9b091c81845398c4e14e202ecf751ff202ac7088ec5053204049358f970e9a03d43aa926d1e8e42cc787805d09623f3c03d90948e9b49ac7cb9273015638447ba810100aa3fe43a1874d0112021493a8e87015a475c77a922903123f3c7878625096242cc8a98f46a3af49d4743843f0156384493b8fb70886475c7e75277a4e6181c0269271083e3ca42408275018949d62388fcf015638448ebcfe322a2475a939c0ab1c2200a4017802d1e523bd4938c2510c1249be17b8216a4d702ac708926b006200b47db8ef522fe3f8a936c627106149961709264a4d73dd47fc829901563844080805524d61d1c3c683e1059149ae0558e11011202140c881971fc63c3c77a915122fe3f3c2218fb6a4d301e484952678c02435a22ac63308a94966313802b01f24962932c5ff03f9498e23c865aa4c30b4419c476d80e2483a090c76d024111c60558e1108e2110c0248fb6a4bf181c92ec4650c9d496e1888af6a4b30a84927c08921e60882924cfe308d6193a22ac4550619116631984590c9d48a60558e1103123c3c8a88fe2a3af063478751758c8208f2238c0ab1c2210fc2219228815702ac01e8fe323ae3e5c0d584711f9e01bc22d80a088e302ac01e8fe323ae3e5c0d591750c3e18b47f88f4708e2095403680a4a2eb3f8c8eb8f9722ea41947f85175815600f47f191d71f2e06ac7ba9175002a01b40348f471d8a47243ba909908da029c1278f29249211047db849d083a034427982711dea00dc3fc52499fc63dd48ba806d1e8e01a476291c908da1dec3e0805323ae3e5c0d584310a1248442ac5175815600f47f191d71f2e06ac050846d1fc502ae8eb8f971fc63dd474391751e1e4924127825504923ca47f88f4704ea00cc31080630ff21d9c07a917d1d8a01a4927843f08b602ac7e7524fa492475c7cb82491e8e3dd48ba8f0f00c609547f88621049e3ca4743803304ea1fe43b380f522fa3b14034822105263f8c0d591d1a3a20282924cfe323ae3e5c0d5921588da029a8bacfe308da3a1c7f1921523ae45d47cb5227815a030290ad1d71f2e3dd4127825504923ca47f88f470bee188492a876701ea47247628fe308da493c21b8fcea19b068486651d7a44e3f8c7f886f71ff643747db92151f9e11048eb5215a42a3d1c0368fe308da4212276c4ed0a35475e90a8f4700da3fc47fe8fe30b961bdc7fd90dd1f6e475c7f1846d249246a42608ef5090200e492bd22f21ad48567f88ffd1fc61bdc7fd90dd1f6e4854029806f00d23f3c76284411e6e495a90acff11ffa3f8c23686f71ff643747db92491eea46a477a92151f9e110403387b324af1a5c7fc52159fc611b48eb8437242a11ea8ebcfe3244e3fc430d861f1ff2475c7e75255806609d4868525380720b7c0fe525188e20104129915ca49f019c0358fe303423dd4050800d0052010401e8f291d0e09d48689197a32e1d9a926c0630622088a925c52308f549267f185f50be63edc86e8ffaa48f184c10b524585a20f5c19c52438ad614d2920c5d3211948fe1da9044a47b04bc808523b82ba046291cc3d3201548de84c922ca46b1dac3a880c0a4671ee439c81fca463019c3168538a45f419c916c80b0c8d48ae02f82950c421e22914cfb70c0e20e2913c69f1ff94896020828aa44704247ba5221838a24ca818c6350c1208fc11e8217206208524ccc615042d25564cc8929028e255290fc3b107d248761c6828ca437010c23180a2a433185410a5217a13207f222ec06f08b94856284818b1e1d1db63ad876ca4270d0419d831115f548462e58ffca3f303d49079181003a47e2055c62d00ce07ac1fb80f521aa483c8c0843101560534004520f8c5a019c8cbc0f5232e) (ReplayFast.packedGroup 6 0x1bec9438708a5cb11d424452e3878e16c40a886db038e0c743cc8760a15f002c00b85b90a8a14cc85781aea5b7166c96d52e18c22107a3cdc79b25bf29f40ed8940a5bb132c08c52db8e4a4ac296cc6d70e3d4b5e41a8840a5ab16d407081c6a5a7183c10b52d186ce02440da52cf83fe4b1c3878288a58f07fc18252c587624a62961c4c70a651e6e3cd92c5258602a2962c727258a1e6c963835d06c629c49648a92a58f4b1c54952cd8d761bea963d2c707620fa41e88a71259316dc9478845106e2a442c7884114c12d763418b5ca58f0ec41f483d114e22a4c1d883e9071616dc9478845106e4b2496352cb825e1ad418352c7951a04bc9638302a5930ec41f4838d0d6e164c382865d05124b1e0ff8a26a58b1e6c8b292c386ce289a960c5b90a8a173295fc6d90df54af623a84b4a57704bc18352b980e6009a3cdc79b13654ac63389068907f20fc3e985c0a19f1b6494e928e8f3706140ec92b1219e1e6c54852b58696409e36c928f0d6e4a723cdc72b07de4a641e891650b6e0f3c5278a71028a409c3cd87652569409e1a08a2706c2298436c9026a50b093c94252b78b26210295ac1c701c22a2a959c1d51281407e80f84b4a5630ec486752af8b761b0a956c63d08694aae2d984750fb54aa632e848ca54f1a0c39052a5908a4a8e41b88408fb71c843ed84b4a543164c35b8708a53f4144384529d8df64a6e39d88468f4f1e9c42547a38f46212a94cc3d307dd4a5e1e982b4a52b1b7c38f52938db2052418e52918b664a3e1e4928d8db21c7a3eec5b90fb94a2e2cb85cca5130d9c05447dd8a7a17323c3c7870fb94a1e39d883aa50b010405247ed8fda212a941c63d08714a063d3883e907b11fc2c347d1907a1f44246527f809a45e2804c3d106aa402293ec4f50d9949ee11382aea4e301e4847525387a20d741f652238c02495289cc19b22714846495892301c224728fbc60923eb010410a51d780aa04040424769832e494c3b4808ca02b01c480a51cb8c5a0882876d255020e43b2277c07309dd454e017810721da3bd2881c10501191dfe03a91d28ad3136c8fb44778be6191a14fd06700b207ac01885f50e66473c86b84770b2212d439e85688537127439a427f8bee00bc31080550e8a1d0c84c80f50ff207f441991ab04460b3c1d4829b053e1e7c3bf827ea0ef0b74818c1a9026d3ff602382149ae718546b94ffb8bfe0b94042876903f93fe602592709fe316f48094fe38016085a7e7c04502753ede03b8327047d3dd602586130602085a7a3c04908393ca622691f49e1f127422f909a9deb17dc92a44238c2a013c2114ec587a2412202ec05d0d2e3ff2743c78d058d055e30f8445005e04362fb84ea815700c4045405d9ff201747f8810d1d0e055c0558f291eea38462fb861b246e49526bbc02b00aa472a58cc11105ee04e2055cfe301561d244078d768823090c58c40ab88223c3c0558e111d8a016402d8f471dea3f3a7cbc523089a447a77ac64121223f8a762c157015638440868e870056147608280888823055c0558e11021a3a1c01580570a3a3f8c3a4880f08223ca46bbc1571ff201747f8861b0c8e46542f785f31f6e3fec22f84f11ae7013c210451d831a022a275c811011110460558e11021a3a1c082805d1fe217dc0558e1100ae055c0868e87005602243a2909924aa3dd20abc05d1fe213ac78781571e5217dc2084157815638442758f0f00ae0434743843f00ba3fc42228fcf1fc6111c7db9223005635dc6ba86152136013c24784990842054c2798ef503120214847874301ea055a275c05d1fe202ac70884451f9e10dc7f14411821a3a1c0558e11244600ac02b8411031a0212208c0ab1c2201747f884471f6e3f8c2228fcf087e0434743802b1aee35d43a28743213203d40fe8157082213ac0a9848f211a174c2ee910289d71264275841b0e6a184477a82e51ff5055e02e8ff11ff201ec03a8156882302ac708805d1fe211147e7843f211d055e7a391d71d89054e28e85190b0d043602e8ff101563844086843f088a111c7e78fe31f6e012424e84fb213610742f785d30c223ca426a84f321223fec0178ef51e1e0b940c4810f024304840fe410d9ff201747f8861b015638440868f290bee054c7ba8647101e1d24085808c82a710447e780ab1c2206347f184371e1d04366b980ab1c220434762805502a603fc044415388223f3c7fc805d1fe2186c3a4880f232a191c7db85ef09f504360ab8ef5008e07b46b984111f9e0ffc02e8ff1015638440578075004e043488981c31f2e41dc045874301ea1d74818850902da054c78750778156384402b80591e1e3d1c0b690769f2f02ac0c98e1082af02ac708804708223f3c1ff81ed24223b1403a80af004e044478780571ae6454c04487430eba03d4086805d1fe2444c078903103860a4c28481532356055c0c88f47061e3e5c12191a2a06301d407890790526190481851538156454c7085211808e35cc7ba80ab1c2201547fc805d1fe2186c14c810101121d1c3a4878d101e0b1c8ca864704e23edc2f9914706023fea8ebc2a1235535ce2088fcf0156384401780311e523edc30a84fb889620e2208c0ab1c22016c7fc805d1fe2186c6b984fb005201240228fb71dea17d4323880f0e9210440c4808aa06346ac7a344fb815638447fc805d1fe2))) (q (q (ReplayFast.packedGroup 6 0x120e0e081bd052e189c02c82210eee1dec40f87490d0a2f5407b8bb50962475c5e88189086e2eea227c38707320a340df838f0382113c24181ed03ea428c4768907004e0ffc47488c104f24cec5f08bcd17a22f0499c82b1052e2f64129864d16ee110c47d48c187fe0e641c78bdd1ad6346c69a88c1056232e414b88829183189401a8245048e2e946ac81070886016c9a14483889e0e1c1cc828d037e0e3c0e0848311fa230415881ef004e45ec43f48c1a2f607040de88d9118235ac14c80ed1829230646c81c1037a03dc0df81c111d607bc01383fd11814cde14c80f7176945ee8bd933717b923f6241844f070e0e641468585037e0e3c2b981c1094e0ff401381ef056222fc47588d922f623f45ee517b84ea09e464948eb91d60a6414a8cbc91d716142bd85730b022fec473c297213d22fe0e081bd01ed120e227838707320a342c281bf071e15cc0e081bd19ba2f146708c7b11ce09ec25383fd004e07bc1588ca311b20a8407b8bfe889f0e1c1cc828d0b0a06fc2b981c1037a120c66e8bc5120e31ec13d88e7094e0ff401381ef0bc622fc65188c5089e07ec66787670c5a019c07a8221052603dc47580e117fd239e63d827b037e0704473848719960ff401381ef0bb6107c231846104b62312483cbc519ba16140df8573038207b48518027094e332c243889c91fb2f045da8bbd052a09dc46c48ed837e0704476448389060e1c1cc828d267a06fc0e088e904ee09e45de81ed004e09e40e081bf04ee2ef485185730b0a129c5e08399071e41641578bb5120e0a5432f88fc920f2f041cc8387071e15cc1578bb5052a1a5c834890691db08540f685d9004d23a61c38399051a45ea473c1bf0382239c4748026918306f447688e9118203846028487176945ee0df81c110fa21fc0134483837e07045ee8483004e07b46498275070e0e64146887c889f4234228844f04b5120e1c38399051a4cf465c8bdd0cfa07040de83fd07fe346c69a80350c5a019c2418c9304ea1804868917b0ecd120e65c83ff1a6a019c31683fd1a3600d42ec81c1037a08542418d5904a62e94083844301121d0c8bdc0f522fa45ea241ccb907fe34d4033862d07fa346c01a839903720e3c22085f526821edc3e091cf21ae44142188591090613142d687a10fae12d406c8295055e220a9a0c0670c5a07040de877b239245ee110917b18294cf60df81c103de009c1fe83ff0bb24cf45ee8d1b1a6a00d49a08c93042a09141238ba51ab2041c223805b0c3e4d0e2fa84eaa68309d443f533d8ae616141fe84a707fe4cec13b85fb11d24cf45e68bd100761a545ec861f08824cfe91b87f8a67b121c1fe86971a514cee2ec83ff07fa4cec13c887ea67706fc5e68bd1177a17e410a8243048a091c5e48b7717b200c4223805b0c3e191c405880f20ce1d248e7808b09aa06140cb8135176d4ce65f08bdd0be20e1c1cc828d178a06fc1c781c117820ac414b88d904ee2ef40f690a3004e2f341ff8bd111bb019c22087b291b306fc0e088dd11b2009a99bc27717794cd60e081bf21462f34014804100962ddc5db844723be191c26d880f17ca1d243099337032e2f241219334a66f07040de91d701de2ed23fac59f076e1fd2506c1e714194cd617c8212a667089c1af825ea663100c1ff8532a65f1c0432b8586a65b079448d532b82da05cc0135329898e14fc27f5327845e096a15bc301056d1b162c6848c8ccb19ac33285ec8d831b0436285eca60b098c06f9304a64b0f642de8175039d4c8e2ef85d30d9d4c861ec816103954c7e2de816303994c4e39e87eaa61f16f40b181cea60b0af4980c3cd0d064072975c3d902e2072a96fc93f141b077450652cd8caa11fa3e8c5950fa24c0215bc61304310ace15b838d056543062c6883f21814ace2d892eaa537089c19d4b378e3e4a6c1a692cc8f371e6c96f8a0e8f371e6c5078b3725654b2e2cd930ea5930f4c158528d859e0d1c06d92e2966f2cdc5134b618b1e210259bca3b06ce2cdc5ae930316c20ebc5304b6186ce48341f4838b14c22a449898a9314e216ac2c7928f108a20dc950870925962a323c1c263057a1e0a59bcb3716bb1cac9444b3795224b2498e8367260648341e785ab075206ec5ae928d0f4a211442382630f261e6439d9305166d2d765b08b2b0b1e210441a900d16ba405a98ac4cf02314b262d582dd06ce0e0c1c083b31526163c1e792c9108229c441a900d0e3e1b4c36b9314a63b0f4c825531b807e028a98cc3b30e52494a98bc3b320d14c261d9872907dd20ee2db83cf0dbe4c221f6c3af06c60fb226fc4df10754c5654781690671405e1e79016a6270eb454947878c1e0852152c2a50f0e12d2988c3d320914c3e39490688f4b1b6416787a50e3d4c3635684d2a1030c9c03b9080a5674acc507530b8df64a6c38f530982a2403e391900f038d4ace95989b28fbb165c3ee5307844e0ac2982c2cf07921ae41a386d905ce1be418d81f50c8a086c12c53038e4e02a2946c5a925194c0632f85950e194bfe2ca90c0891b11d424644df8fc2137a97ec23322794bee33686670bd94be61e192d98b5e4b6297bc6d725eb0f0c38f479b8f36283a906c3d124194bce3f68512a5e30d6c1f452efa01a4bb62d4928ea5d70f3c96c52e983fe0c0a96dc3b925b540f681e8708a5cf16dc94752878b26) (ReplayFast.packedGroup 6 0x331c0d1914e83d3181c63d8cdd03f61dbc3a487670bf607a46158211199e1a541fb8cdd0b0a15ec2b98581108633842f686510c4a1a8a108d15108aa030e6298bff01f2241a043d33503f5001e2268bc519ba113c1c38399051a16142b984050bf2121c2538cff04f631ec66a804b185601045c78405005215cc2c08007010e435c3d887b901ea1d2c06182130c26339428284db152d030e0258c2b00822e3c0df81bd220606140c4819718a6331c8a7817b04860c3c2918ca32302333a043c43f088e110c2418cd8800f01045c782050422001c223844319b21164667400780822e3c01490d70f6a1ee43a8874b26860414043800701854d0e0258c2b0082064c5c74cff8ae6161420284a7089a2f1466e8487070e0e641468a3c8907424c667444d889e0e1c1cc828d09062f742268ba5008245ec67f80fd126d49d60de879a99ff416460a444da0b2113246cc4531a951136241844f089a346c5ee88d91ab2111c2fa8c151aee1d0c3a48d4b01ea203c8e48cb919fe191a6bac45323a533fe30e861f1aea34d42908453223d236634f8d78889b2f74014804f008601348bd8c93174a3104083844d11b2352c4838c6924ea35643fc876701ea33fc8818085088a016469a8f97197133fe0df81bd030a065c8a7817b19fe0c3c29183271a6a460465c52758052241c63491511a6a016c93a490780ae062404248d997ba1d1484c90d103ee3bd42f785ff05ba35646b78d4b070e13c420d86cd0d3e0fca226c043174a041c0278c93005211343a290991dea35642328d4a889b10fc044805b1a96113469a40c5815a03f40624483870e0e64146844f090623644835341900607ea483c907267309e44b8c109126d241e0148b77008601045e6917b177a241c2fc87f92132202c5ea846d23a62f44220861f0c8d236624188d912e22f4431c908d08a62f524b8c8d90906113c0149059176a040427589078d2a2f6246cc483089e00a41c38399051a041c4b888d9120e13ac91ad059182113ae02d85f1088a187c2754907820e09e401480ad2672241c68b804f191e48d40fd4907820e110c48353398be2111430f9337902235da46cc029266e041c13c8d3126721d143ba878b058e0a4c46c804d186a22fc60491c923ae32b40c481970c76420c62e832719e923662c28573094e236468653398be216140df857b0ae616040e09067213207ec8f190a31a1a121c22390d6a66f041c2c285730c72423421f844b08a6129c99b905904f223646025337820e241c68953358ede1d24881507185ca28d263fc54d09fd31360e081bd055a03da4b8c6950905241e2439070902f205c3db90d68d471a8c39848e1a1321e2a46cc48712e1120e1cc838f09061d1e82c82b48d030c9c8a74623837e06f40c28197031231fc626832702f1120e227838707320a34241917b11b24ce43118681170e041c3a3890718ed1d1e24193390d02188c5c38107070e0e64146844f11b245ec01488e1266a420c99b824b18fe4d043a3878d07c20b2a9a0c107005216142bd85730b024d04044805b00ae478c626915119154d0608380290b0a15ec2b985812682475c0428bf900b611548f15341832e06446128c8b189a01348a88c830886321a99bc029170e041c99a8261191e0c9c6268057266e022404284470312320c0268c24a66f186c2f885850af615cc2c087470e921e34407933b0c8e2fe421f8445061a478a99ac6190c8218d46438c8f00b617c422284eaa37b46f404448e1838206f499a8ad48d03188c99c838707320a34227848311b245ec0e081bd03f61dac3c6933b0d0203dc5bd46818c46120c083917b070e0e6414689368c474ce41c38399051a113c24188d922f615cc2bd85850b02210c0148bbd16ee17ec868876701ea4cdc3118bc100b214e2311c651177a17ec01490d12132202c3b3875d03d20044009934117b218d41258681179a0fd431187310d46192c2f646238c4618945f48bd109ee2f52340cbc9177a07a40088013070e0e540268607176e0c0c2f682df0d46238458486810e614d0630d8647087e111c2228bcd17a22f540268f97223e41d45db8bbb0a120c3c99ec0570312466a99bc38707320a340e081bd266e2b5299cc38707320a34227848311b245ec99c88bf176a0a6451953398ae616142278043094e0e1c1cc828d090623648bd81c1037a4ce40fd876b102a1e348da933b01da301299dc29901fa0b1a99cc043038206f46418487161a4cd614c80ed17f123668bd8c9717c200a40fd876f0e922364021804d1752310c591c5850af615cc2c081c1037a064c8eb88e981ee427a46ccbe10b0a15cc25388d91a3d120e1c38399051a16140df85730382428c25384831a3e23a45f048c18c6a08f2241c5730b0a07040df90a3094e113c025804100520e1c1cc828d0ca223045918bcd16ee2edc2fc8483178208f430c8635266a2f62591c2792672121c586868316454ce613c8b95020e256247ec29715a923060258041038206fc85188c104f223a45ca8c31020e23f46548907852e189c02c82c70ee6088247ec1c1037e428c121824719e2345c0cb861b11fa400c8de910291fb0e3c1ca843f088a34346899075223e190484888ed8a420ce2474c27911b3121c51e48c18ca2012c02081c1037e428c0148bcd16ee2edc2fc84831782091c5ec861b2669)) (q (ReplayFast.packedGroup 6 0x12c17b81a9026523f622681e917422b6c6ae8bd900a223f40f78f971a2e110c07e88bf18213e5e0288bd9000e0e640df838703820ff430690a30936009c143804d1f2e351c663c45f198d3e5e61e8c8f04ea0e1c1ca8d61061641c247ecadb089a07a46ae86251742016c0288bd9020e00ac1cc81bf070e070465a829704421dec3a480890886345c8518287191e096c13a88fc9a832f0465e8cad01fa2fea694c02b00622f32684c3e11a1133a64018220991700bc0158bbc984b10fc22191d31a610ade02582b6964703d44188c1095b71a44003444d800e1a4422647bf887e474c3768447088a33a2376cb9908822e52226c44d087e01440038d290f7e111c2228b2317aa2ef45e68bd1005e183424d927f083603dc5db84f115b62ed45f280551ff606140c486ec96470e641c7802b1a7a03dc15a8c25192e347c77a849b24fe1dbc62187491645309607b8d41184a322c7cb8c0c9a83320c7cb8c04984b03dc241804d1a8230945f98f9784ea3bd4470933a9a830e641c780f7056a19146a0827517f2339614c8ce5143d3506083802b1a821d3c84c8ef5244e2fe26a0c10700561d143c5890726760b1c5fa8f9711d534f6083802b0b0a15ec2b9858123c6343469c8d2d04ea3bd430684830936013420d876b0ede30d4278878d0e9234f416389070de20a4c14b8c5d1a8244a465647bf8f7e001a694c44d000e1efc0e081bf2146001c223869d1a5103de1cc838f038206f407b9089061940c68e391ad1809055660b8c4318da20cc0878189197a0554187908299ff353c8e38d1299db015402b8c0d21222fd2674cd131aea3432672d08504b5331e278841a95d334340ab8c828ddb103c5dd444d8dda0144574810b000e1a7434880510b0a15ec2b98581089a30ac66391e31c2234e2663c157193d30ae5de8bd102af016c0ab444d800e1a4402881bf0382428c2268bcd17c22f4401891c700b646f2226c1c1037e428c6158d1f1a72187c2264c2b838206fc85181bd0c36113468680fd01de3012226c02b0bea4654405880f20ce1d248e79103011213540c2805b089a064c61a4ae9800e1a4402886ed037e07041ff8ae917aa353c30d8e11191607b485180271a26012c8ca8c39101e1d240c9910295d3001c34880511087114c4214adb8202041c5da4843837a0e641c781c1211a190415880f711d6293a3dfc69d17611bb63768b9d037a114c3cd46ed80a21bb45d48b77173203f482c8b7a8f73019c3d940fd815a03f43acc4b10f7d1bb6003868f17611a8e02d8430889b06fc02581348423183422740e586521b9a061cccb0882210a028c1e919b203943768211005233545e2800707320e1c2b98051087e1a8c5c78447088a332c667804f009a126c1438c7b1856106c278844d03fa1dbc3a480c30bba19ec34e87148d47010c01f8ccb18561104667905917fe03ec351809712691a8e0de840f18a6061c0e289a4881f06fc0de852302f5014666a884303d2336407286ed042200a466a8bc5000e2e3c207851d0d46014466346ed8bea17dc665804f18f501463a2909920ce00a43ac8ce90f721bb46658051009630ac2b48ce50d4e0be43674051805231ec028907703f91bb6014804f009a31ec61581fd05ba0b943768ce48f734264833802909aa473c665804f18f611340fe47598e92203c30e86468d471d1484c906700521a8c66585f5239e13543ac86f519d11d6637b8ce5231233b2351c04f009a31ec8618c2a881f06fc0de805b00b2015c6678ca318a6148c0c18333064e33a437a8cc6842303940148011002633540f48cd9178a001c1cc8387038206f42f785d30c1a183c3058ccb050e31ec67286a3171e0144223840f09aa41fc8e787b90e961ce49328cc7020a022402c80570421103e66c8b8f088e31ec3ac840f0ede07f493282dd2062331a207c7490f6e103c044805b00ae333c8488c52881f103c50e4759971e31ec0de826104b606a4840813718a60b740fe876f0e92063488146a399ca31ec66583870ae60e542c0803f1856141418584db05ca299a072ccd5037e070407280270bb207040df8cd501ca009c1ff8ccf03d233640038483199611044218b8f0bea2f1401a86a309aa473c3dc874b038206f46bb80ef17fd1a8e66a81e919b2001c2418ccb038206fc07280270d462f143ac8ce507fe333c66a844110862e3c02d8035037e0414044874520ce15a437b8c2b21f6331a072c0070906332c10981e919b22f140f78ca315b610fc2208ccf212235d41868c5319c22ffc07d806301c92b6e0f681ef1086096c43c4843837a11b43cd47598d921c3c67646a3837e07042f4913a8907183422f844f8936107a226c4f309e230ac1728ce4842706fc0e091988423314c8408ca283d31a6c00340e58c4e02b415082210eee1d6407284b1211a333a043c31315d1001e1c38399051a113c2268cdd178a001c6658cd5009e01346158043005207a466c8c7b03f61dbc3a4827b171e117c04380c3199e111451d40c3a1220c34061408799b231ec0fd876701ea2e3c30c8087088a333c320863d194633a402c86d90445021e63d827b171e06fc0de808715b606140c4932702f2314a0f4c04f18f633745e281fb0ede1d243b380f5009a30ac0218b8f0052004400981bd042207a466786350c62016c6518ce923022084047830f18a6) (q (ReplayFast.packedGroup 6 0x1d143a184af0956419c86a926b0d452c26109845f1a95084e109800b198e346c93a8b09182a01d403480711a6a2e9463484451ab2352c238860722fe45cc5ee8421188235bc865802b09aa043c0c48c93024317fc172812096133fec65c9275198e346c109800b07320e1c1c7839501b22ef4634806b00f22e9469a84451ab2352c238917f22e631046b790cb19260a3c18582e519ba0abc14a917b1611432e8bf847107320e1c865828d2431432e1cc8387072a09441468307228d2ef66638d1b177a46f407d8bdc9ff749d46638d1b0426014c039807b00da01dc60a8d35174a31a42228d591a9611c4303863522fe45cc5ee8c411ade00ac07c818924ba091c7fd8c92a16303d41104cc7837a1e6c6638ba5088600c469a8d4b042601d460a8cdd0202084c03c8c690036002c6748cb90da201746b5c62b2161331e109800b00d201b4037806b182a32e469a8c690c5a11046ac8cc704a606f48658cdc998f31a465c8399070e07046638bdd05120332663c1c5015a03ec81c8cdc8427084c00347558c22331a109d1751ab206f48de8d1b042600f45d284470f35084e8ba8d59244234d48e98d6b0c360ffc8de8d1b0bea06fc0e08213019a33a4013830d04e232e40f68c151926017c150803b0ea948868ba8d59037a48843cd51bd809246f2910c44508822e9468d803d237b127488b51b987320e1c0e080cf01a6011c14451b3888644128bad175174a425469a81bd00a211c468d84430f3545d68ba8007233300f4051517587320e1c0e0825300a20a2401e80cc99d306fc0e081ef00f6009a3aacce921a1173e0c8808c82970bdc280400983d61d5407a8221043a038c2e7814b001144ee2a78545086943ee109908c970745ec13d8c7a961f06f45c181bd161d42be66c8445199d327e227806f180a11046044c61888e344a615c07b22e92ec60a38c60970724cc0ef894a961b30ac5ec4add9dea2ac647082c691fb2ac40708adc889b121c58642c3813601440298b8f16ee11345bd8073058623f45d2827917061a4c5d84b8397162e3c5bf8ba891fb23f41614b7f852e46cc29c42c380a211345bd807317162e3c04d8b7705860a5c5d4869717610b0e5bd8073171e2e8449a825f16f624d40398b8b00a601d45cc862d04421ddc3c68c9f174a1dd484c8ef5170e183c0388b8300160b0c138821906ca0bdc5bf818712350b0e5bd80731716014c03a8b990c5a08843bb878d00e206f4161893703fe24cc1a081d703be246c4a5835f127642bc49e82cf25c62522684c33506222b8264fc279058d1136028844d00ee2e0c04d8bbd837a4882226c0d9171e0e641c78b8b055e0a5404d893883d30d84053409b80a2026c5e2810501f62e3c0348bfe8137042c084810316ee01a45da4051813611340288007089e07a404e81bd2236001c1c3838f117f1a741f7409b800e113422781e900a2026c0df81c110aa214401348838d222f82028c007089a01441cc8387110601041438691177a22fc64f8be1176a0a640818938993f042464f8275126d327e0848c9717f20a6449c4bbd837a1e6c0038387073211344418041050e1a4422781e900a20e3c15a82b101ee093447f8109126e420413a90890882323a587d2df132d23fe5e68bd908822f42472cd131a8e11046964883800e1a6c5de81c1037e2c3c0138007089a113c0f48051070e0e3c47f86910d3a220c124824507d6327c68488e491070e641c782b1117e23ac44148ff977a07040df8b0f004e0ffc003844d089e07a40288399070e0e3c1388287048a44ec87d8d0d19521a441588d1f117e0a5c47f8c04a2771a441ff8d31196a0e641c782b11aba22fc14b8c1111ff12c447f50fb87fe0e641c78691056222fc47588fb088232b46048d3923921dcc99d4bbd838206fc587802707fe001c2268bd1089e2f340de869b17b211043cd4b0f800e01441cc838f03de1a4415888bf11d62202227c60d0086118c22741e990f2113402890fb008207a45de8109126907a61c38399089a43ec020828703d201440de8b0f179a44ec04c879b08822f445ea91d301ee06845da90cb177544ee053846d17a943ee0df81c110f6009a0f4c0070d2207a2587c275143907a60f4805121f641640f48d5d00a20e641c782b518220a640f48d5d17b211340288399070e22fc8ba823d182234c410984b100820a1c6478275161d43ee6ae8399071e32d41588297143d428e5ec8275191d42068408bcca11316142bd85730b022f4413a91e2a10b304414a8cb4a10309d46414c9f84ea327a838c36504ad23a62c283990af60e3c2b98581038206f415888e895b705a40d948fd8d322ec23a3c08921e614e2296c0590a5a14e2226c44d00a22b6c0f48bd91aba2e8401581070e8e41c447e8cb500b214e43ba877b21321d24044843f01ee30448408213009a012c68b9223191d23f61ff81bf038207bc3208027009a012c68b8c8f24461dbc3a49081182223f407b5081a37235da838c747089a07a45d0805117b2041c56d8d5d073206fc1c3838f038223f407b82b518220a6483890a3050e323c83bc27512d541c6028844d03d22e843a38adb11fa03dc5ec8c111aba30f468b9071210a32d2838c3f5015a015401581eb0a721dd46a38733086e043c63248fd88a6351a3a3c44d03d22b6c1cc838f1a621d1c47e4f97837e) (ReplayFast.packedGroup 6 0x471c2fa880b101e419c3a491cf0112023426a805300ae061462e8179064e33d40cb91771869043600381bf038234341fe8049004e220c029810c81fb02f400381b90382016c30f90e701121d143a1874920ce426486a880f086203f43ac829f1a3e1d1c25287f904e2035214fc5ad0bea0a7c86b47598b5a02f40dc8049008e347c64b85f524ce0a7e23a926a81fb001c8e38bbd0092011c574400383de001c0df81c10052000c018802f0e8e220c3ac829f00e6009c1fe8ae9050a03f2441c5850af615cc2c081c123c6220c68647478382347c4418c96853f0704602888317f1084613f8009000e070414f8211005223a214fc07320b109fe1cc838f05620a7c02c827f199e338479b874717fd23a6018802f199631ec441c4a5050a03523a3c1bd01e512ae005905884ff0a7c02c8009017a06e4255850b001600a40238089192e09fc474450b977a001a255c059000e070429c8b7f0ef609c43a48089005203f214fc009000e0704656815718ee0536142804701fb127c06a4009800e014404d800b00a6002407e80731a6a220c0a68bc1005602243a4880f1af2120c658414d80a203f40398d35000e0024441874700e2014c04d8621029a34a4015802d178a2f445dd84ab17c22edc3dc90f50be62f248868be4829b188402880530016026c00380890e861d2407a880f2356053414b8cd509064654665414d80a2014c310809b01121d0c07a822321aa1d1403880d90016001c0dc8d3918da353c1fb90e7086216b4285814d09060a7c68f474780a2014c04d8cd917b232d46ae802b0e8d220e028800b161a3fec4418d3089572f645dd8bc117d2111441240fd801223f407e8d31000e0144005869117a230240038d390956220e21f84471a963432255c0071aee1d2440791c71a1a120c69640fd800e002402880530016026c07e84450c3e220c03b84ab0056022487387430e9243544078c1d181a2ed460b848320612ed633e8bb4983b01442588bb5800e12bc5da86911a9d2ed6005800709061a4468f44af8c3e4652255c61f088a001c0dc8bb519721d143a1906721aa441421884ab095e2f542418d2924f22f32441c44500a2014c0038c1d00562ed45e08f3711053076028844500a6026c00385850af615cc2c080890e8603d466e8bff17f614e484f868f18393376222805100a6026c044874321aa03d400391ad19ba111400391c90d22350268dc481191717d486b40fd99b230445ec8051000e002c7fd80fd1a3523f6004805100a6026c0038399071e322c58680890e8a426469e88fd1a6a0ad269ecd31199e42243fc8c8691fb014447e809b00a6322c0038009161a02243a190d51a7a34d40ab8d6e9a7b014403e825b046201dc04d80531916001c0048b0d01121d0c86a87452132006466c8c8f17b23044632922321da03f44038d170bfe35746b291fb1ac12c36028800b215e3fec21f8d3117a2111c3488d3c91fb322c87c800900a2002c04d8007037a34d41088b0d1ff6422460488fd15a93fee22284431a8e120c68b4b0d813600246458d350b0a15ec02880530ae61604044874321aa256c5868d6f23c52c3604d8c8b042243e40288053013606f4586915304ea23f46084d6f97f246b464b4211a15e333c5ff8cd919c2186c25890e6801301f4028807b0012096c1c7807507320abc029800b000e1a441088d6f196a31dc6518bc11ff632a2108c44b042135be02880531ade33846ae8c9717c2347c7fdc44722a535be64590f900a2014c04d8d590ef61d240448d6f05422b547cb9081088e428a7cbccd9088e332a6acc6270a720884419c2a117fd0026028807500f601e4029809b00fa001c6ac825f0d2231840048ce11996328c5ff8cd9178a111c92c4009801220cc60b8c1117f647cc602483399721d0c3a480f5101e35e4419926d1ab935e665a8cbd238e32a2630c44b1a950026003843f1a9634a46b78009088e31846548c591f2e20cc618877b0e92241a004cd6f1a522f646328cb5210a02b40044d6f9822111c60240098012351c3a18f97120e30f265cc08d1aee32e26accd5919b22f14028807517fe01ec6518053000e35bc92c8d3519c135be21f84471a96332a6acc051071e01d41cc807b055e026c69a88eb12b5352e24d909a9a6b1a440034d1b8d22357266ec69119c10856023821496ef03ec5bb4cc78a8e41e265cc18d1775324e07f8105176931a60b481b098832ef404d42158c1e0a1410a4c159122077c45a4bdd80a200f45de4b0f837a28345874bbd893e445a109c1c1042601425d2c44f11c92cee15084b116762b0a584c03d013d2366005803d00a1147688d891a8427445c33980cc800f084c5d2851d1a6a016c5848d1b000e324c01d8213087e06f46a588d9011602243fb85cb1af123660038c930426352c2358d590a3a34d430f8b091a361804408c43f1021147646c8212800f14740058047000d1476109851d1ab211ac6a5451d842614745d2cba508da352a28ec2130a3a236469a451d8c3e2c2468d85f5042610fc5de93370c3e305402d8b091a3600c4109843f17ba1d0c28e4bdd80b606f407a905901e601cc149822119712ef602d8b091a3600c4109843f038206f45ee8bbd182a033c82c848100e6435c0798cb90f620a4c8584bbd9612346c109843f03722ef40808cdc977b016c018808921ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1d1e0b083d906691bb6809879a8d030e4c1c181ff0511188e15882b5015e4ae22bdc3a7254115ce339828c894319e41f9449383fe09821bbc047050a0862190c4930942161a18fc32106ee0c7a285c0592355136622b919888b301ac088819b02fd08460df81c104210b0e29086e8853f07644a5421385ca07f2061c4db05ca2bba04ac4d90441000e001809501862e720a3c1c5156504361b38256812b23640038213021a236406180070af61604037806d012a024c034806b0a6631041c78399055e06f44ad891f129e25940a3845918a504360618cd501860b0c028809b071e01b41cc8069055e0a7c086806f0af616040358533000e06f45d2845912c202444aa4459989e0a545fa429f80de15ec2c0806b0a6606f44ad898112a202445d88922821b0b0c028806f0af61604061806b0a660e3c036839900d20abc04d80070d1a0434475845904a6256a086c38f00da0e6403482af00de333c651810d053d1166028806f00d20e3c0368399055e026c475845912f226044be842721110b0e46c850a81ef180401d8572818703dc061806f08b6236487d427f8142028c0d5825881ef030c22980030586001c5c780c304fe2e8424f8bbd01a6002c014804704e235d407b8b870ff22ea45bd876b053212b60818e8684ff0b0c5de800b2125030e0018007037a12b434080c30586128c376879a8187236434084ad04fe001c2278bbd188201443ac86230186333a311c06b00da1d1c6568bd118ba1884311475980d206f464f879a8e8f01ac036861f037a1e6c22088ff1952188c62c468184fe000c0038cd9174234c446c8bbd188201445ec806d00d201ac65a8c1118ca18b4311c0ad038a40e22c2c0671e6d15ce2b482e5246512b621f827f0006001c256846d05862e3c5cc8ba11716019c8de8691172a47cc5d444ad800e12b40368bdc895b10fc13f8003000e0b0c5cc8ba10c3e46f424f8bbd172a034c023919504e22e1c4059099081d116604d8399070e25ac4ad8253050d103e01d860121a10a7e667806719c206f4034806b17fe356462984b105421dec5618ae70f820244219814713cd09fe34d8006837319cc0674003800e1a6c0014155852e22020a6c01b22110436312862d197903f649d811d123500261258458800701f40038399071e0024001843f09463e5c07e8445088e3434285800b008e1efc68f80f7056a339460240fd80060024003843f09463e5c68b8bbd1a8e110c6988031087e0e641c7800b008a05346128c3d1aba03dc60882b500aa03f4042852d0e8632d43ae8641223e41d48488509061e466c63240fd830a06242078c64800700240018cd901fa345c018810d196a055469881b9021618b402c808909562c8c3a141b98a1600220aac00902aa0ffc0018009037e07040dc8c8f042307b40238026837300240868003196a336402c80fd1a2e00c40a680890e8603d429c8d5d0c721d1484c906700fa07d4300850b04b6473c0fe8045187a04746a389a7198e289a0a6c10124690436001800919b2043403d80071a8e1a44421410d800e0704698810d029a323a086c0fd1a2e142c0228c3d0216180402d8031000e06f404487690e8a1d0c67d9067213243548e7856903fa13546b08d4705ba182c36786a71aca201c63281a30d0103f60038049094a445a001c00900fa001c00183ff021a00a4018802f005a33a413f80fc821b001c3488009000604340aa83ff042233a40248045008e332c0dc810120b23012108c009000604340aa800704fe32a482c8059199630140808211011109fe30684fa8423332c475821082ab0554003410d8012001c086815580162ef2086c0070d2204342fa84050006002403e8399071e0ac40aa8ca319c2142c023825b19aa114c07b883315c9055682c88eb02aa01541088101011108463a1874901ea203c8d58d7882ab2fec13f80590f65043600183ff001201ec674804502aa0844080810d20b22fca108c07b20b203fc5ff410d84220ffc67480470c8201ec2fa810104fe0a7c30d880b101e477c84c8749021a022c82c8cec842301ec6268d75181a040466a41558012000c1ff8ce9008e01142fa8007042205548e386911885055600183ff19d2002402280470bea084425687450e86419c84c80f50eba473c69a807b07fe33a402385f5021a011403e8399071e416415a8c2b20ea09841af832702aa335422989b282ab1904676807b080a471c67f815508a6142488f44ad87fe33a402280470bea0844320807b011201546768c4d053f471c13fc5850af615cc2c09059213d0846005880b101e419c84c8749239e02240468057030a0434610840f187104360868622837306f46418c310bee347c30d86471016203c84c8749218602344838cf1030a1a0462c410d823a07f207ecc831862183c10a828504320bdc12f40039a6a0024003800301fa333c670805b177a00a430f80bd000e06e40248047199631ec24f80d304e21fe43b3876f21aa1edc08640fd800e16142bd85730b02040407e8211213e12ac5de42118c3e001c108849f222e034c0148049008e09c464185f7267d084630f805b017a06e401891c71016202483390d5021b441421884ad095249e207ec0071a72127c5de91bd01a600a40238d0d04e2321c8e3909d0ff1000e00481bf037a09fc0f78211000603f469c861b021a) (ReplayFast.packedGroup 6 0xf488c4f29801a3ca295cc19f039d4a9e006800b01dd4a8e00e801701d949b62d980df24d94a5606c93208acb159496b5109a41e1d9a0adc15b22114a1e54381db143140ae3d68882a0330e9c1a192b720564362151d01905454a061ae80a8a4ff059c03481b4983b16f460e4b4b8d6e2d2a79ac2a11e692c5e1d183a5162d46ee0f591bb043d49ee1d3870a8acb0eac14ed00d053a15949475047a08e33a286dc63d21b51d863b08799195149e61b39302a4eb098c1d4872e99530b3c1a28ca8a4db1a0c95e526b8ba6183c6ac451f8bbe147a250c3b90941499e1dc839ea4c7089c1af8746a4bb080c145525984060962676c64b19d948d636d86faa467007400b80f0a44f15749514b73868a0c725acc6bb16e52d1e338909f0e252d0e5ac8b43168d2d661a6834716b1488616c833685cf0b3c1735219844e0f5c82b520988ae02828fdd30f0dd147de37f82db073d47ce00e800f019d47be00e80ce96e316bc2d98b70a3b30f44978429d859e0a728e5c11d154d46f6100809704c146ce0f681ef04b146ae10080cb0515466e01e80cea0970f54825517d829243d28bdc3d522ef0ec41f7429d8db20a728bac46d0981451e1e8835b07d544e631985eca26b0e0c19c4b4386922d0a0bac3d902e93f3e02291d91f9d44a635393230dcd447e1ea875ca21b44343ac511785620d7c886c39311b1442616b88d8a20b0d6c05450fb85620e141f450f982c2467a87ac3c90dbe44944414d29a64205846948746a1df099482283798512011c153c609042d0a8e1538379054543b682892d8a1cf182414550cb8f260b9a858c5d30d9542be95292e6a14744641434999809e2662850c6050d95027e0078017013d427e1468289213b011c9235097803e00440674b658db22d92844c3d30eb9331e8238cc701a135de36c8d76a10b17dc0fe4bf986ca2fe2840c00b026941ee15a82b100e6444a823c0150016034281cc6e91f3931de1028c76a06f0edc363859f0e3140c61d7910aa05b1b5c70d4ffd8abe144a7fdc2730e0d104e209907a82e305c497e4feb83e207bc1584f9784664bf403882b29e273d44789827b1c9d3e46155913c98f7131c29f859d082613f20b5c17102d6009a11fc23f00ee0aba5fcc2d118f518ee37f8bf8847f0ad4157863b047d3cde2ce90a09e53002c0784e878d4e415436447ed8fda143a6bcc4cf0b0d35de35a86fa9adf0c1c6b090c50d9135966b08ffd060535861818613060d0a961e680df0d0616cc23a82a4977b0b445de4d5d875a4a826acc25904c201b48414d4f807e04d26a0c5a10cde1c623cac07102f10a761e2900d0f2a0a743cf427d84c609f269ec5bd03a505d62de817503a534e631e86e69a6b18fc3734d3187aa4122694c23d0671347e2b584fe997315fc2b884fe96132c2401e8cb88fb716cc3ed416582ca4bf2178c39305e20a2268bc3b50416332a686c5bd02e6074a5b2c6d716c933fe34b83ee99f70b4419a41b983720a1a67ac1cf00e2404a678d135039533b632485ec99d300f4050423d8c7e01cc11e4ce58c621b9a670c06922693376269858699b30f3496c4ca3879a2db434185b3194640643914cd580d605fa667c799063d332e01e8286998f003c0bf4cbd80da08fa65cc015019d32d61308259196301b48954cad87b640b25d8c66d1761328e3418ca29953051418e4ca381be0a9a38ec3a70e110a7614e871c993f058c0d84c97825e0c22647c35918d1321e339828a99070edc9674c7b844e1d1a63bc12b06050fce33783f298db19cc1444c658b664a9a62ec06900e206ba091c1a3039d047e2138f5e800b048c002811e981307cc60442918ce644620afc15f0521316603480a298a7313421385670a2d313e0ac92dc989b109c2594c438ce613021bec1b7036201ac051429d86fa0a7418d4c41837e0b4c8164c1781d6305a61ec20b02560c2261cc6b7250d2f2697f9281179130d6894825c9863082c88c4c25a02602bc5f94c218d920c1a5e8c64d17a12f262ca865f1791307699581ce980b0e4c1c283991809305e07480269823073c81b817e981b165454d4c0985a6009a114c22901d60aca602d04724120e7a5ffc04722892fee039823e97f30b541cf4bb5976a0c2a5fac8150ed52f761da8bdc97e7073c8098be980e203c25f2c01d02fd2f86036823897bb0a24176c2ed073d2f46113809d04bd2f2605f848c978309a49314bbd87b20e7a340c3b503fe1a041854bbb8d0e1a825dbc265200d2ed61c9828e97630ed41068ba984ca0a22343c6870d1217b2483c5a1120d17fe3109002853f075414f42138bfe084a5d2c05b23652e862d993049733079c9964b95876a4b1a5c7c05f22f923a62db88e891070f2444144d980de1362587c5bf161d2e2e03391ca970f01a482c4569807215a2591c06b22712c36292909695d3013479446d187fe1b42403c065100d2b0e1ea9156904f12c43128299104d26067f586f10dea3e423f8c1bd0fe10dde307837692fb013c90c497987664b2a4b5c25323ed259623491ee92ab01ec88f491f809e451a483c6fd0936123c877906891ff0f5498748fd8b76152c2e648eba136128c14348e9879e1c7a46cc2272279220e2d79294908708ac2f686ff05aa40b2115c22b0d12415a419cbd717aa161a3dfc38d0ed30e04144475d8e4e41ba3acc3d724f5)) (q (ReplayFast.packedGroup 6 0x34c13f8e82979b01b412480a2970f465c207427f979a12f406986971b4a12f406986950d221a5c25f91d527522f5474480d317b22e1c2f88e771c9a019c04a829301e616ec74085c700d246a430f80670c8e0254404829321aa483c0799101001a007405b850918b2028413f90cd049e152c0e7838b07020e448348d6f0b0e08642eb84d297b301a45ec8e6a91c323841624bef84ee43425ecd09b0086107c20e921b17b20284308859704b206949c6850097ab4ea425f91d5097a034c5ea86910d2e38fc7188e8923aa39ac84d8bef1c8539ae73b84411cdd391e081922a97df475413b8e7708822fbc7238e49a3920a54256c4ad0eed2fbe021841f083a17542cb8bf117de3a042e18bd909c2161c00a847e9c7f12f406984bf1c7e17dc73593af1c9238aa735ce4b1c9309dc51d4e3f897a12fc7248e4b1c5638fc9d7909b0bea39aa724c5f12762392471293af80be4eba9d8ce310be2018472693af852a02529d4c4bf23aa12f40698bd50d221a5c9d693a91c86034c51d82771d114ea673b844127523a0271ec2771c794eb60368041048a028a9d4d3a9008639ba165d0d111c20b2a9d4c06d0142152c20e8e6e97b3010c050854b08392f5634b8e5e979b12f406986971cbe12f406986950d2e12fc5e693a7088a3a0a5e6c4bd01a61a5434b84bf275239dc31c91d3086a005400590bb179a2f6c5ec8e790b8e054a5e6c44717aa171c29e841d179e2f340a94bd58b7239a45eb8bd5083a107c27493ab8c2240429d4c4bf274f042c4a040958c4202529d2c1cf0f354e8e2dd83d5039d4e8601885f9239d4e7e2369198a30b063c8c2539d89aa04da84ec2f92139457e018861f22be4652205c55109821354205450780d600fc2835399a7323f229cdc30f23014e6670384431f611dce03382970a721dcc162539780d202828e1c02b23854e5602c8088a20318b48804817890e00d440b91b4a72716e49615391a5964c6a9c7c59d09f9420600b9080a71b15d42e64c1d87aa30729c5c7290e2940462cb853d202145f6167917ca70f0b441ac92baa6ff20b438e4fe387624832467d37f119e19bc9c5893f0786162c4a3937f119e157c2ae8589206e24ec1a689450976250457193051fc6211c830873b270e1bec35a871907024c3c4a484270a1d4e2e467937f07e70ecc39383f2a71318cc21a4fe3a5da4b647f153878dae1b647f1c93d264a25227acc34d258d137e95b86bd09bd3d561e781c68a2b1b5c28a423b9eb2111c2228f54847308ec11c85d31fc543e61ae90f897a30d7c5e8415b86be056a5b8c5a916e1313e0938c4e981b163c6064c65879a319247ec59711f9084e01b8212a4270e64001865d070e0a328fcc07123f1188e7f586228f4b0f243d251f7827e484a59bc3c3166d3dae1e48b289e8306fc8fb4f2f9e5e280a21dc52308753cbe0ec89a69d3b3cbc74a8ebd052e3a72797cf411ed63cba91dc1252475305660a8876915322a435b88ba887701e421d53798c8217b27c5c26f0cb53d866f284411bcd3d667ac84431ec13e167c284431f152ed65da841c9bff4ddc6f8cdf126f237fa9c2c079039937666ee8dd7088237629afd35f0a094e0e2d492f4a7030e2c1c083048227044c09a537b83da4dea618c3b5051230c4146537f8b1e25329b1c58f15252ef62df9362919f16344a148c9837a2ef242bc8cf11920afc42b5369852e4da29bec289008e033a61ec3b5041630f41788302a6ef4ddc7d384431f7d4dee0f88288a6f311046fb5377888a111c7cf53758c1e19ea91dc4cf24754dce9b98a39057e28ca9b9c2c1057a293266eccdd12694dc684d841b0e6a1844184536f9a5e2f5c5cf8d4d25fa35229b6c6050c120c129b5c1e3134d4da63138788a6cf0d8439653658b1a162c54b4bb5809e2ed29b1cacf26c616fc5678932a6c70a7c48d53618db229da178c3b505e133760ee8a028d830edc36087189383078c0ee89c085a70b4c1cb82d519b94d360f6934ca6bf426c184535d8bb6179c33d535b8c1e47d291dc2d324754d66021841ea6ab426c9aa4ad985ee2b629abc58f0b1a2a729aac4ff060213f29a9ca7d03ce25029a8ca2503ce24d29a7c58f0b162aa29a6c1ef04ad4d2e306841aa6930e2c1c0830aa68f00fc1854b21890e2c829a2c0510b0d4d0e1d283a7148d4cee0d2819f01cd4cde03793358082028a996c0bf14210bce0208c5885db0bcc1765327835e0bdc0da49d393a60d244ea53058b7e2e6438b893e976b0ed4024804d17694bc62ef84d2a59f0b4c0928118a3d718248f5507180e201cc67d4ae3941a24fc0ef8932939b41c44e64ad9a1360be428149cd95c6273456c4f4185320a547a05071a5e24b3a7b5c2a11ed52ade2ef85d30d912ace034807303fe41c24a7c94f156e0afc5594f159caa09ec78a52fd8056041c27549cd857a257a4a9c5bf139a4bf40ec81e512a54bf648e81df124d358618386a7184335846104ed79dfa376c0c48ed6a59f4b3c4ad52f185820afc56a52e38692249296fc5a50a1d4b5e1a5898c97cb00545f247d18cbe0eb43e852cf85762562965c017001604ea963c3c30f5a4b627fecffd108132a665482cf24ea1e5a951c6b50e292d663668b4b1ef90c8e1cf8323055d08be117825e8ec30f1c3b04b4d8c261b2a5a5cb4b16b22d325a5c6b916951e569518794a57b) (q (ReplayFast.packedGroup 6 0x32dc1278cfd00be10fc1cd8391072e46dc6b383370626018410f82c9855e035e66d8cfd07120e4406b421f80c2094c1228cb7049e33f402f843f236e359c189839707220cdc66d839b07124f1415880d787d20f84594406184a6336c1228cb7052e0a546af93c51825017e129806101ae017c69940d780c2094c4bb80f5049e33f41228cb719b6035c63390d500ce18b45c59181220214e45c78293061e10f4284916d1abd017e030825312ee03d41278cfd048a32dc66d80d718ce1bfc10f8c13052a017c5c7821d011e1864187852f1acd087e1298245049e018466d897701ea33f465b80d718ce01041cd8391278a0ac460c40d78e02018c92683110a72186410e93b31abd01864bb90d501ea093c122870107220e5c7268061066a035c310821f0592318a10fd1c90c4210b462b8bf70a7e31cc1899181043e317c14b845b0efe31ba29fc33d18be019c5c591010a720a4c284916d18dd10b631087010593018c9269163044214e46818d0705264ee206bc245072e0e441278061066a25dc72690d507361bfc2bc8c5101ae4ea46578065100e10c466185090dde18dc1588e3f17fa073c07940d780c2091465985790722116c9d2406184a6091412789771c9a17cc405906700c2186431082c927510186122824f12ee393407a86ff00c2035c8e48223061e10f4216863d0a5f14bc377442da1aa03d429c8223061e088414986e90e021424218842c887b25dc07a853921aa093c21e8d071806340c9e28cf708b31b7c880443d92ee03d429c824f07120e440478c1b1afe4f141f48d4307c210f404e8a7c887b4354880850923f1035e0308245049e25dc72690d50082035c65784310a1211649df843c88b3329c035839b071215e41c882b11c7e2ff41f483e101e630944c78bc3260a028408484bf132d10f6122824f2715035e122824f194e035c91542c9872e0e44122824f01ae0cdc1ff80410e021bfc2b8857f03da4edc2f68cab0c26081c6608569185211640cd81110a46480a06bc457236d018629f843d0a7e091412789771c9a03d4380806100ce035c1648297085b4ee469d42c980ce2cac1c48391043e0c3c1f483e113f206546978c370a4a116206bc39b0dfe0e4414982b1043e18dc18786ef0a4a34ba030c245049e2cac29f800104a625dc72685f3101a1e34405906700820e6c1c88caf00c22ff406b8293056218dc9db8cab191612041f082c9058a0424138915b1785035e06b8caf16560e241c883e900c22ff407983e1264a15e41c88c25178604244ca842d1321035e657806117fa2cac1c4857907220fa41f080d7131e1e545998926931f15e41c8809d0f36263c599c109184a2f0a4fccb33013a279229fc245049e27e459593c12455035e0358185032a32cc6148459014214fc06b53c180ce492e37a8d42965733dc0338ca693f3091412789f916551c1635a865d0e0927e692589f924964f049dd8d06a783492c1898d54983301ac22b80f301424c3c9384b2b872e0e44122824f066e25dc72680f50e020e6c9e082af16564f1c8e48297278630629e3c70117fa0a649e18cbea7830e5c1c88245049e0cdc1cd93c116560ac49e2c4570efd2cae22b8b2aa783091412789771c9a1c0414993c119860a5c6bf93c38c721a2a9e0c24f24964eee37a8cf89c9b03d47268ca4a497116c9254e4d9992467462a86f519d6335c19e852519a24e6c3744977849e094c37e87b112ee336c66486f719ce184c37a8ceb19ae4374666906d0bea13548e784f5007230b24bbc809049e09141298391072e17cc67e8cb71c9a34cc03389770da62094189808f066e3524633877b03421f04880850908b230fc67e838907220fa41f0819513dd25de1298245049e20242f98cb71c9a34cc31680671ace4eec110877b0f8244042848977277f18dc9df4977996e0e6c1c882b11abe1614609806901e202bc5ed8cfd07120e441f4810907c225da9dfc6ff0dc94ef62e986e4a777094c6b38245196e1c0414982971abe4ee631b868aa76f1c0437f81ed07fa18542f64e4d84a639346b3833d1a9139361298245049e0ffc67e87010dfe0e441cb81ed0da60cdc72685ed0c261bcc6b153b385261a2a726ccb706260e6c1c886390562357c14b8b2b08b635222f9c7010b060e742bc857103da17cc1ff868f0c2a436c726468f8d1e329c679862123291a3e1ff87010b061bfc1ce85790ae207b434790db0bda18e49d993b58dea349a9d9d1c727631bd46bf538d9ada471c68e468f8c1e184c34786210dee3302347d0030dee35c22f9c04103da17cc9c6868ea75f34dc34e8d448d1f1a3c9d4c61f0c4232ba347d003232a34743478d2aa71b1c0437f81ed07fa18542f686371c994e2e653922b8dea330a726ce4d19f2341c86e91a98de23412726c6f71c9a465e37a8d549c9b437437a8d848be717cc67b8d3b238e1bdc6878d3f21ba34ba2f9c61f0be6400c6b6869d1b0117ce30f91c70c8e17bc2f885f31c9a434668e869d1a55393638086ff07220e5c1fe85ed0c86393403385390ef61f0488085090dd20cd473584670342107c25e85589d07113c6804e6b889e3532726ccc121ba32ca721ce3f18162ff43dc8c189c7f435407a91c9197e46b46574e319a6634642218ba29adf17d42f98d2297b318b45c788039006103a5eac3b3271509fe25e86970d2a) (ReplayFast.packedGroup 6 0x14b4673467f901e1d2402c876d0cfe04145e3476d811200ac5e3867f9e1e335a252c6150e021bf417c81ff1ae22f9c252867a8c5701c4853452d85f22d3222cc0590a7208748e493b70a160a4c22c880f0e92470c29686390c6e18ac6058d4317a6458c0578be918bd18ae9db821d0c42016429c84591012203c3a491c30a5a18dc31c90d50446087c128805f22021a443158f0f0db62faa315d1c91aaa4dbc6079163015e1db4631452d97c63c3c6a8445980b214e49db804f043a087c12885ff08b218dc6b684831aa111662ff80590a724edc296863908b114b69db864318c235b222cd3b70c861a5c34885ff1af5087610f825100be07b466d8ba3196e14b49df845907fa013c9db86190c7218dc6998d67104a319c315877b1062304c33f821c8c5701649ca4459843e094402f8ba31a3200c49df852d196e336c10e877b0e9248aa10ec0590e0208746b3862b0442088c149868b0c7234cc22c87c30e9648aa10ec7010dfe18dc829868b061e0a4c10e53bf8a5a087c128805f174632dc02c8cdb1abe14e43bd8749277e34649e0c03124554efe65b805919b6357c29c877b272b1d248e18bdb1e1e3522897c2f7123d19fe038802b005a2f6c8978c3e8a5b087c128805f196e336c1cd8391087e14b468c8e311a92278c1588d5f052e32dc31383f507220e5c21b86d118ce0cfc6b38319165e1b5433f8d69237617e434e8d5a93c71c041cd83910c721dfc157868a8a5b10fc10f825100be2e8c66d839b071218546b9852d1a92068c27988391a9630fc5ed8d5b051a09e40c989a88a5b4edc30a83fd043e094465b805f1746336c380839b0b060e742bc83910ae20e5c0f68c670a5a34cc27d90db0c72247c19f8d670562357c17b836506320a5c61f818913c514b621f8d73009e094402f8ba319b60e6c37f83891a923c3c24184f317b60a3461f8bb9020e247c0c4882106ae14b46b390531abd4e2e7878483051948ae085939489f7185491584fb17b548ae1cd8389017a31841464c198332022a486c6ff0dca1b9c284830f22dd087e10f805f04bd087e324821e91f71b5c6c5421f83da182489c8c1911f6087c38086ff276e17b448690238d3e3512486c391072e48ac018844327160cdc811839707220cdc32686d912194ece36b916ea04733ac661862d0c9a24341a590231b160a5c3498d7ea71748ac22186ff0dca1b9c2848525061e32cc8b7d16f220148ae34f8d2a9833306402f91f91745480e29286e4a3f31a7c5d951398e021bfc1ff9138a35304440ce817ea32f1c042c1839d0af215c46938d0f07fe436a8c2c6f71aa545b60cb8c3a977300ac0168bb8a2b7185437f86fd16b53a0e37b8bac9c9b18dc5d54e3f8dea2eba623c6fd0de24eec68284f1156d23ee47d8cf3276e30643248cfc91f7017c12f805f1726311c67b844303da18243248cc9194e1c041cd86ff072217b471f82b11a060a5c32688fa9c7f1a4c6854c478e021bfc0f683ff183233f430491389833017c322825e97af1bcc6b18d4916b713c43644b339a5e34546a88639276d02ae22380aa931f0ffc38086ff03da17b4309898f16661bbc29086ff0af215fc3738534931f1bfc6b386ef0a42352248ac445088e343a487cd49088a2e7a10fc05f04be192410f43139a56110c5d9421f83da0e5c1c8833500be097c30480610e021bfc9db85ed04be15e42bf83ff0a760e5c1c883350c9a087c48a8313175e350c2218d268627243c189831918ad24565c68caf088632aa487c6d7121d087e2bc857f07fe14ec1cb8391066a243448a86df1a0e330c1888c7283172e7c69784431a29018637f8ce480bf0914127805f087e018410f898f2506062c1cb8391066a15e42bf8b2b8a661ba20c5c43f00820e241cb833d165618546b990dd09e60c1c10c833d165613cc86e93a9072e0e4419a843f07360e24374850903163a0c32e80d683171bdc6608c47031631c2595d3a9072e0e4419a8b2b0882316c6558cf30dfe1bf437b86e70dd2348c2e985090d92062c27a8c3296574ea41cb8391066a1bfc37e8cf7195e317c3748509031630dc37b86e71a7e174c4cac4f50d91263e030805f049e263c1648b2b16b6265437a8cf6932b11044ca4b5b9a8611046934b2ba1ba2cac6838b338dee3612595c6f52351263e10f805f087e15e42bf898f13f314d423d49959a4e1bd4679498f80de087c02f843f049e01042bc83910142073c1c8838907d210fc3ca89778a8a11ea3cacae3250e252a2f9c953137a28640eb8a868a5f342c37a8d8a843f017c21f821f0a5e14fe29192708a5f093c02f843f043e46dc1648060887b12f489686a0843f0914127805f00c210fc020821f219a0b268cb8cf8843f087c21693b70592335a216cd2f08823452164c5d30c6e34bc1cd8391056210fc1c48441196633e46a88d15052e113c41c8e6b07d20a345eb83e104f22c2a10fc43f0082433206bc8390519018602f825300c2010421f90cd1a9101861298245196e0184699824f19fa0e441cb833518ce200418887790f3a336c67e86ff07120e4437e83e907c246145ad82dd0d722d346b1406184a6336c1228cb700be10fc127806101ae0a5c14a8d5f0efe304a06bccb719fa319c188839707220cd421f839b043e1dfc15880d6843f32dc67e8c6706220e5c1c8833507360b22030c253048a)))) (q (q (ReplayFast.packedGroup 6 0x874687408d8b9e1d2c0278247040a11dc699824319ee12bc5e78d3b011a471a5e7c6971a89173e23b820519a2042c2574477895e013c121824703da2c3430985cf08ed2f2e02b81910155173e2e7810b19b5173e08585ce88ef07b40278b0d0c26090c123847719b6173e66486f719cd11de0f6804f161a082410186130c821d2c2578243048e2f2c23b804f048e090c0f68b0d0c2619045e585790722352422993a488ef01ec2e78c5700ae11dc8e38d031aea33e22e7c6f718e2173c3a4880f238e35f46ba8d52979742446a48b33a30a33e23a5cb33040a013c121824703da343c6798d19161a184c3a54b33840a013c121824703da18549db8b0d0c7e33dc9258d32811b203c3a4819901192c3638086ff07fe4de23a5c6f71a4512be102804f0486091c02f87010dfe07b45d18b9317360ffc3208b0d0bd90816102805f0e962e5c257804f048e2e8c30f824317261bfc37e8b330dee2eb45a686c9060213548ef8b809667013c123805f040a2e8c1218b93161b184c741474b809e091c02f82051746090c5c993b70c7e38fa10ec04f04860e241cb845f043912be027824700be08145d1824307120e5c21f8441172e2e7c10ec4af1ae50816212804f0486091c02f8389072e081410e843f1c6235cc6a484af89e213cc1838be8881b0e241c883778b960fa4896421f8d2e35a210ec04f048e081438086ff043a186431486251ace357c37382270d15087602782470486081467e805b043a184c30a8d631a321bcc0188d671a92044428485250d4645c4633421d809e091c121820519fa016c21286ff0af215fc10e8d190062087c6b186f31ace044428486a30f861d2c04590f70a4a0644633421f8062013c123824319fa1c0437f86fd169a1b240ff830109aa30fc0cb808b0e8a419c9d0840d1ab6120433d421d809e091c1218cfd0dfe1bf49db863f17ae359a102c04f040a4edc31f821d0dee1bd46aa915b1b0908760278205276e18fc1218c471a0d0816222861f00b6013c121821d043e33246798d0506ee08140ff919508ef00c4405880f20ce1d2464580890902041c0808bcb2262300a10fc21d009e087c23b8d53095e064463886f51b0a1dc62928110895f111402d915e88ef016c02786ff0dfa184c1bb830108ee02ac3a290670d92135421e4477832e064461d8c23161a1bd462443778dfe1bf45a6421f843a348c10f8185032e064468a8c3318b613d43b8421f843a348c222861f00b60ddc10f86a286ef1f0c3e0874b101e022c8819003005a2f3c68e8c3306020dda10fc509009e111410f8c5b276a1bfc31f83330ddd087e28486ff100e4704693421d809e090c10e86f719e508760278243088a016c01884af101e1d2404486f702163322088c6ff2381013e02f821f043a013c5c684771956111c41893a9232a202c833804f043a017c5c684771956111c10f8831195e32cc33f8cc10ad230a4025843d09aa06a417b81390222314402d880f0e9206340554b1980962c62418ccb30cfe330429686f1198514b637f828488ef013c10f821d08ee32bc2bc83fd03da18542b887010b060e7486d8cc30cfe12963788cc088ef013c10e8ca500be2e34659861508be20e46a58bc325fa32ea161c6ff1a71088e2208568809f088c40480f500be087c0278b91043a19fc5d686f1175e2e7c161830f065645245c242c38dfe0b0c8298b9b24622eaa111c05f043e013c37e8223172e2e7c5d985cb26ce2fa2111c05f009e08743108223175a2e7c37f86f1175e46542208b9b050b18f429086e4844719fc10f404f843e19fc10e822301ea20240278445106208740278445044603d44048621043e19fc142847719cd0a1610e82230ef61d2407a8809009e11143e091010a1201648e185ff0b0615e42b8857f050a2fa46a6837710650a169db8425043a087c1288357094a1ba437886430d220172027c22301ea202410e821f009e0a143108d15088e465221ec5f5088e462a142c6ff0dfa14b41428c611a5d0a16142843f089617fc69b42858c2a0e6c1c485710afe35cc41c8501051a44ba027c21d043e094433f8285009e4edc5f4845f09060d8484d843d13c618dc91544598de20172142c21f0cfe088c07a88090ef61d243ba906700b2087438086fd08b210fc2298cd11a1e470c2ff803119162f4c69b84810c1e0a1433d44599ade11640188447231602ac04484d5030a156c2e5810b19dd116637e8d0f1a461bc46958d270b960b0c1ad872c8447016410e821f08b210fc2238445166619fc607820704463334687853917d5088e1fe862100b2088c18786ff03da429c29c91c913c6414c915cd3f241f1bc46a151c98e02160c1ce85790ae235f469d90db21cb1bc46bf50a78e02160c1ce85790ae2334467390db21c9303e6078be91999303e29c8be91a1e2fae4f18d2097d3247c5f3c04f07360e249c54b3399ae14e45994459843e1bfc37e852d043e087422c876d1062203c3a493c100b2087c10e84590eda203c3a491c3101214e48e4850b052634846038bcf015e2f9c8b18c5b00e22fa49078d0e97d31c049e14be79a421c049dc8d26906335bc31086468edb188402c8ccd0cfe339c23b85f51016203c8338749231615a405584d5185a061402582f7027204440c68c548cff1bfc37e852c88b3087410f84590cfe188437f86fd08ee) (ReplayFast.packedGroup 6 0x18a4002804f0bea1cc44078749015602240f18a2e8aa7235406388ed0f3a19fc3148005009e24543ad81a30bfa17d435284d50de22eb4398880921aa154a398c0050c8d154e31486a30a12154c2e58d868d4b17f448a804f0eb619fc00285710afe1a943a5850515fd1a962fa8005009e174c3078fb70de22eb46b88cc12316416c2ff45fd818e24540d1804f0eb619fc31483f7000a15c42bf8d63174617f4352894f0f622afc57f85050e96174c3078fb71ab632dc0f587310ca2357c34b83ea957f135426d8b19187d253e2fe80050ad2462c61f84d516312456002857907224e92476c6d3084a001402785790afe14c44768c630a1a2c02476cd15018e352446a8005009e15e421286d30afe14c431491951602202436f80f523022bdc1938cb291ab031c46a93bb1a9102366a986130119235646a80c7081a35a246ac8570bea18a41fb8005009e46544058809101e43543a488070dea315c3ad8b9300b600c435180ab0112078c36e8d0b0d3a1a5c2e58d011a062354328880490af031c3cec4af1a310ae61f882b88eb70104236915c8ea7361c695822318951d2e025926e8ae711b40d380a487d735a43788d8685731bc46a940c7857211ac0638609000a0fac0468d151aa615cc61d8ff90de633e22b9c62900b615a43d890d50dae10c21f5c2b908d615fc3048425009e1c041cd86ff071215e41c881ed0ae618c437386e521ee17b499886950d3e0cac15883eb10ae335a2b9c69f1b15023602786ff0dfa3dd404642b98572013c3048695000a1c041cd86ff072207b434f88d30bda33bc31a82b1028e331215cc0c7009e1a540028ce3054f042c4b04147852e2b92063d1f90c121094027870107361bfc2bc83910afe010423782a70d2a0bcc05380a300d64eb415c814d0d3e18c429d88ed129e33ba046ccb90d91001621f8147000a031c84d8573011a408c00240c7800a1d2c23880c68e9700140469023028e00142b9c69f0625062e5cd8d3b19a201640858b7e818f013c2c18571018e25f434d84a6818f0e6c1c48572800b062c0a3808d087e013c7188ba31a6625f44cc909b1ae609c416e848109aa243c78784f317b630fc5dc81050326031c002875b0ea5062e0a3808d087e013c1c48285133235cc0c5874b088a34bc27885411a7e4e1c374920e8e970a141c48b9f09e215045d693870dd21bc45d7418b811a051c142843f2136062c3a58b9f0b962eca3a5c4451a5e172c6a24285922a2e6c2208b968317052c14285cf072215e40e78147011a10fc027839b071207b43399177051a0fa434b8047093a0324612818b056215647db85e118390a160a5804f0b0615e41c8857112fa0a142538bff2026173e5678bbd12950a161c48391117d052e38b93051295051e046843f009e0104142814b054e26640a38d33085a029c036806b18be32bc0348c0b0af20e441cb81ab0b9e33da0a3c04f0296266402082a707220a14034857900d6074c036843f014e1d2c0a38c5a8e970e441cd82af0882336c6098cb71a920a540d585d0829710fc027814b014d051e1c8839b055e32ac6038ccd052a051a1a9c04f17ce25f20a5c391050a01a42bc806b03a601b400d808d0e020e6c37f839703da0d4c6058caf18be052c69986090bda0abc6688631052a0cfc6a18319165e25d406e8abe82970a14035808d18be01b465780691816013c2bc8391072e173c67b81ab0295173e0e9834106220cd44ae8ab501ba2be21a9c285030a0b741c880690af201ac0e9806d009e0e5c2e7844115ce0d0419a879d06a60e241cb8c630e96316a3cec389072e32cc655874b834e1d2a1a9c311233a257455a87790f3a076c1a94ae787120e5c0a581ab034e33cc3a5d0dd060d052e046843f0ae215fc2168cf91ae60fc40a545cf850a0e44034857900d6074c036808d009e0e6c1cb857f055e173c3a586310c5e0cfc29d88ed129e338c6008ca5167631524a7c391072e0cfc2bc81d3129e31446378bf7052a12c4573494f96fa2ff4601894f18352df65be8ca7198632fc286831505322cc25becb3b1a0635fc4a7c50d23ed23b61c8857903a615c40d583630d3e17343ca474b87220e6c157857903a6304c66d8cb718ce0a542e88363038a253a2e8cc67196e0e441cb8d0919f9173e1c8839b050a01a403682af0036013c38086ff03da17b4304820d19b641244e644fb887e028a142c43f009e4cd2046c08d043a0a1468c821d009e13ec4be4285811a013c142897d276e173c37a86f1188e19fc5f38d528b9f15e41ff81ed0ae21c042c1839d0c2a436c027897d17ce3552142c6ff1a2a12bc1428d26895f1bd43788cf30cfe348a23bc6f11af908163788bac811b023422381ed08ee2c3421f84af171a1bfc38083ff0bda18e42bc85710b060e7486d8baf173e013c1c88397086e2e1419f831917562e341cd8391056208145c844af809e4cda23bc08d088e10fc309860f0ba617d41fa830d2482014c03c807b00de2e145c68b9f174e2eb45be862113c62eac32882a108ee14b45d7447783d61a9418c85d10efa0892046c08d043b07b43049138811b10fc027839b072235242968d67086e319c04691a3196e0c644f18d5f19b60ac4102c29715c102362968391072e45ac19f405fa34623b44aa404f809e023421f916b011a0814027824700be2e6c69984471a5e)) (q (ReplayFast.packedGroup 6 0x2c0440286dd19d5083630d85f1000a48b20d4c19d027200145c8816f0eda32920cec00119a104e60008cd1011b013c0464031809e04e404681390c3600d42f8800500622e5c323880901ea0674655864100f642342298d14833b0a5c285416f809e15e42bf8641234601ec2088329211a41e42298534806300148e38809103604e430d80350ca2013c1cd8391006205bc342819d08a62e7a0b7c293052e30ac5c640318dfa013c0028035238e20343c6880b20ce00c4645810b02dd067633e868322d60ac4572416f92d2197c4b18683058d04e601a867d0be200040028d0f102e2f4c8e3880b1012419c09c8b9b274205bc002804f213a34fc2b48d2f186e06a417b939c82df013c1c4839119ee0fa41f0810b12bd04e600080350be200140278139273e34ba09cc06900da390a01ac001006a4eba044c6f11a7d00d6002804f0e021bfc0f683ff043a022468c8d5b042a183c5ed8b0d0bda336c01a8cb70c3218e46af8297027202345d14139820e0164927408987fe1c0437f81ed011218e42f6860f0d2e35ea04fd16b13c5023622b9336811304e4046808919be027c82d816e81130014027819d1ada08549ad808917c62eac25d810712c1067600291c71016419c0b78005009e35342298a2682df00140278787011200a468d4139800207b468e860f095e465a046c3ff000a1c042c1839d0af215c40f6808d271a471c3078b0d21b61a3c6bf867f08ed027e00291c719c502360468cdf0d3a33ba046c80901ea0ffc3808583073a15e42b881ed011a35b43078b0d21b632fc6bf916318de10dc6a8408d9016419c2fa83ff000a013c380839b0b061bfc1ce83890af215c437e81ed011a18f486d92fb0c2608341468d7109b22e9c8c58d4d09aa114c15c408d901203d404683ff009e0e6c37f83890af20e442bf81ed185619048d1807b161a4bec107916b20f20a34311845302de14d2046c04f07360e241c882b1011a1a741468cbb09b20a5c2858ba6811b00140278cc5052e142c57284571765022638086fd26e900e635b8b048003027c000803901121bdc67c40898072000404f808d0111031e25487ee811b027c20640898dee342a01cc089018e359c6a48d19013e001437f8579072200e42e986e50a121494633808d174611b49d2408d80ca33f400280310322022c3a190d50862189410f8d5e807302240638d67013e33f46a48d190002001402787010dfe07b401c804b011a18fc3b881110bda0534633857317460644469854710cd023667e8005009e0e441cb8cb7011a2e8c236875b18ce0cd492d408d80ce00c448686371abe1614609808d0e863062046c0f521aa20048c0910118ce0c3c284819d0c5500e667e8d190d6a013c1c48571072e15fc1838505187e0b8c26d8aee80030004063809f1a92358c37e86130dfe02246b386c9011a356c5a6804f1eea34640028cdb09aa30fc01c85f9239e1ed43c687b121aa0e241cb8d690b9644b434b83df1abe205c8d68bdb1826359413882c505260a5c11e8cb6811b1a746b44001800217d42f890d08003027c0448005009e15e41c8813910162024407906721aa1d2404680011a0a2dd4691840b04462eb2205c61f0062462c5e586a3174a435c26285ad08ea16443f44001a1aa027c0448005009e07b43098f750002349c6798c33081611b45cb819780b600b40cb808a8817435407a87010dfe234c2f6863f0c6e32ac69091070d062e2a000c04f1eea184c30f80050dfe1bf436484d5239e10f4000803908622e04284846d0816152c90a41398c3e1cc204fc089018e001433f809f1ac6361430f8d6f02722024323413981ca3304033861f0dfe435421885090dca18dc6be87b919cd027e04f8089018e04e46b38d2707e22ebc0188d8b0d3a33ac275805c87e3001402785790722088e236875b274904e604f80c7000a013c0728139196e088c2f78c3e84470fc468c413981ca001430f82231956154c09c8c288aa7088c0728cab009e1d2c0d4860f242a32ec5c68ca5006213aa072c6ff0c7e0392111c67f1ade001402785530d2e15542fe87b9121a34842e982230e9631122fec005009e33341118c2d0bdf1d2c2e9890c8aab187c91745538cfe00142a9855522021424374830f0bde46022aac5550f7917be3ba8555a0ce1d4a1f8c5690f6203d486a85550c3218fc31b8cb71abe019c88091070a120fc437445558dfe1b9437385090652440465b4553800a013c3a582f70352174c1b68329121a331204fc0c7084a352430f809e87e30c3c3418224813f19fc6a98d151a92001404f81391876001402785710dfa15fc7ba82f709fa354c15ccb0515fe1af4576409f9a2a3524002804f0ae215fc23983f109fa354c04f8c3b0273136c8ef409f80820bdc0d2809f02710226063842511aa154c0448d49057211ca044c55311aa031c33f846d011208145d1408991aa154c42b84bf0c52031c002804f006202243a581a90bde183c2aa87311016202483390d52316201c26a8b1918d63154275c10b09d51556027874b0bde06a43698425000a15e42bf85550a76319c40387bd20ce48148c545558cfe358c027874b0ba60bdc0d48fb7129e32dc3d8836d01ea4e6a044c8d50aa6215c33f84bf0c52031c00285710afe14140448d63187e15a43d890d5100e1a8c633850903461552044c03100b6) (q (ReplayFast.packedGroup 6 0xe6c330c001050d18ae1a490ce8c530d748274623932a0c0a30cc4010e41183e1d7920689630ebc25845ff83ce21522f0cdf50bc237f22fec3b1209517be2fa803b24ad17a62f485ef1fee1bcc7ca45ef8de21bdc7ce45e99f36400437a8ff48bc3110470645d980020a222e8c00107360e2414445c590aa077443b457383c621522b4c34d0d721b4c9bf4555907e21022a9c59d0a09142e1dc86710e2514061dc92b0895f12bc7c28dea89f7414480b44eb8ce22ea226dc7270fe912c61aa920a895f3d8422284471f0112b61d3903c89531b9447d4477875e221a201c7fd0b81100685c85c0841f12fc107421784a6085a1fec59b0dfa100420183fc88c31184082810b1cb111866ef81091b3d112e07d80ff1b3d108e6d981051c55104682c8c9316ee2dea1ffcbc910fd0ff60de8476843b08747af43f18b7214ca107c20f112d0d4e1ea8ff0858f0f4c871424590aa076c43b423d8bf62fba107c24508460d4c11e82531e4e083c1f88067058e091411e846107fa3ec47f282410ece03d429c86951fd10fc61228353084608f41268f44858f3dc4122c69f0479090613b840e847b1184107842306a60ff411e82411f4e3ae47eb85f908961a5c7ec8f670c4a19442588299104e0ae4254881d1e7a102484c824517de3c82120c23d08c2083c1fe84411d5a3ea47ab841107fa083c220842306a6187c11e8ead08c23ea42f884af1e3a136c2568f3904923e0c1f883ff11ca10fc2ec801b002617a43b581f921860b741708ee71f5a3ec436582c7014209242f0801b033609049818c14895b0ff47ab8295095a2e3a26dc20f08820ff41a98423047a3ab42308fa9095e3c7413b8f56895f187c1228f571e722e3c3bb8411903e209c2088faa88ef16ec2c3442987b64c3a11ec013087e006c1a980a108c2083c21183fd004211dc24084bd01de03c4149823d08823d5c7d485f108221a847d58429049209147c18f1d04ee198c40c87390f1e07e41a682c488533eac32885f10c3e0a4c1ed8f390562019c11083850eea412c40986610e061cb2208c6971f6108f6010801b01e2083c11e86250c5a3f641568f3c847b1184010801b08ee03c4077823d0d2e3f7a11ec3fd1f4e3f5c2fc8f6705260f6c2408013087e0d4c10784231fb212a4214823d275a3cf482b82210eea204c8a291b51cf108f67eb85f91e42104411e840e89533f5c32882b90d0a3cf440e8245102610443314477887e0fc41fe83ff11ca112c16384c08573189415c44618d361a74225cfdf041e11041fe8fb087e30ffc1fe842d1a91030605682750181083e1ff83fd1f3e0d4c211820f1e7609347df82451e3e180401d8f5f002600841f88ef50ff22fbc738827108c10fc61ff8fc907fe0d4c1fe8f9f0846083c79d8f5f048a3c7c21f876b102a18046978d2d0d2e1a741638fc31f8209dc225420f87fe0d4c21f801b0026083c78f84771f1202841ff8f5f07fa3e7c0cf8f0700c63f2434b869d1f860fc47e0447787fe083c2118f5f06820ffc78f821b07fa3e7c12c83e10c0200ec34a869b1f863f0414b827711c22fba230c0d1093e3f02107c42306a6094c127843f07fe3efc7af8f890bb2004c1078eb108c208641ff8f891ebe0f8400d802101e240c4448446187fe3e247af8fbf07c20ff47cf85f51a5e34b41388fc90d2e1a741638fc31f820a5c162878b1026112e33184810981108e009801b09f60d4a208cf2104ee3f5a205c2751cf50fc613b88030a710d4e1fe83ff06a64ddc34f939886a70d4c34f83ff07fa37c21a9c3ff07fa4e62194c5a711450c961ed9012858f100420185c50b92161a15cc067052e208c29c423d97ea198a11dc2d1076a4ba2111c3db039d087e1d783ee843b3dbc2868efc842b0c94874420f87c2391a045c0f90109015e02b808a841b17dc323408b805e064404541a985ba1b2a0cec4c71a3e4b0a0b7c19f19a904e62dd85cc81af042c0818dae812b08ec6ec408d8d8e4e1a02fd2af23f5013e305870f228500e613c8b7e806b13fc9708500805b00ec8e740058b362f52000c04f000225f402f804f00723dd401a8c3b0002266417c8cf9276e1864002909b08c611842258b9f1a9234bc8b6802d00b6022c3a4880f0c8e17c46a6869d1aad017e1cd8389093a126c1464039806a013c00086150ae215fc01c874b0a0235cc25d8422807300d467c80010072118401a9185006a352201cc04f00020e2430a897d0736352c06b403586a60002018c52f1ad100060188001006a34cc0009022806b08740188035009e017c046864100f600e4846408d99b6357c1cd8391196e0ac414b85d1086e352202fc031043a336c01a8d5f000a013c1cd839102de32dc158829715ca00e62298d48806b00c410e821e806300c401a8d210d2e34aa01ac031006a00e40468bab0d2e2eca01cc00117360fc46974035806200d40008bcf1a7500d601880350be20014027805f0cfe02546be86fd027232fc2ff880b1aa2419c2298039274104e68d1832921c9025638086390d160a4c0b780051062016404a405f806204e4229809f08a61914002804f07220e5c681819d2122017c19a8c6f15ee0c544c7419d8c7a4ec209cc0311aa21a5c6ab4031806a17c4002804f0ca2186c0188139033a06a46668b9119920fd41068647101e1d245e58c5519ae114c29188d1236e) (ReplayFast.packedGroup 6 0x246a28031064e33bc222861f0002328410684450002328402d915317e200bc30f880b1012426486a87f90d4609c413b85091af62f9424f8cc680a7362c01881ab00a6015c12480a680af00246a28cc500ce01ac01881ab000232842fb8cef00ae1ecc6c0808f19d21a443c6408f8c8a030a02bc0091a8a191422080c31a55014e6c580091a8a0004650839b071215e41c883970afe31d429d850d00a6331419f882506321104695844f19de0a246bd82771639014e0048d45006209240368b01014a11040218d2a8013004c0298d8b00621c0437f8391072e355c02b808f1ad218cc8a8860722fe497c63a8009029a17b46258255198a0cfc87e801117660c6421081890a8221b2061d0dd07d5023e6ab8057000232842fb808f189602143b5881500a6362c04f8d81018a12740618bf0818b19143aa83ea8187000465085f70902126c6bd827b0cc5023e0008ca100ae355c57484f30ba6183439a8d7b0902023c5f8803304f607ec186876b183e1d440628cee811f015c6ab84f3053502160008ca1006e1bfc37e81fd04260b7489f8d8680f700c42bc839103464e9202bcd5700ae01ec21b8c7480f715e41c8813f2749015e6958d570062000465080571ad2111c5d9806f035647546c08ce917e210e43208cc519de0a5c084875a80af00046508d2b0076355c8a88c7500ae2ecc22a869b183e35ec67782410ede1d240c691d680af18cc6958d570062000465083890ae20e5c2bf806f04aa46c48ac8c4b0616361c28280c280a714b46ab40318062342c02980611b161bcc6c386231aad014e68580010dfe0e2437e83971ad21bdc2978d571b0e1b9c74385d309e900c603d80311a8a25540298d690a5e14846ab405380f600c46a2864100a60e441cb8d5709ee10ec19c4031802601ec0f780311a160004650870107361bfc1c4839700ae35a431a85ed0c0a181c301936d1b0e0c4c6bd8cef05120b8413b8b1480af109403d8d0b000232840188bb3005e1bfc2bc8391072e15fc22285f7010a31d419c80570e8a426487b833d03f9021603d83330a5d01ee1878d0b000232840188bb3005e0e441cb8cc5066e0cd48db8d4523021dd484c92651b0e355c19e852503fa479c2fb8d6880a7342c0008ca100622ecc0178391072e014c187808500f6331419a817700f235148c08775213249946c38d5723ce0cf48428d6880f7014c0188bb30e021bfc2bc839100e608b403d82371a8a05340478d69088a1bb2047cd0b000232840188389072e1814303936d1b0e0c4c1708aec810b0e441cb833700ee0ce2029cd0b00622ecc38086ff0af215fc029807b00ee351463a80851b1614ec18a850d15f62d7c1188313088a05343038d68810b1bfc69a405380a6362c04282c31a8902160298d8b198a342c380862d010a1dec5c5924d052631d40388c1f05424ee46c04085998a18b40298d8b1a1600046508031176600bc37f87b71aae02146c392650ece03d45c5924d18ea01c42928c1f0dde0a8431b8d80810b1bf4743917300c21354695843d1ad1014e66280531a1600046508031176600bc0478775213249946c3808500e201e460f8d450f6a16143c78d810d2a0972042cd0b000232840188bb3005e3314029808f0eea42649328d870ef61d2463a8057032202143da8d4500ea307c0808cee8f6b0c4c8b98d568063342c1cd857907220e5c2bf8cef006201a4036806f00d6307c1578cc51a8a31d419a829506221ed46c5853b0a1a2cc2018cd0b1aae00c43e787bd00020e242b886fd072e15fc3118d87060a1f6c8c7824d23622bcc28290de8fb71bfc1c88397066e0cd431892028c47000437f83890dfa0e5c31147cf8002328437f86fd05ba0b848508d868f7b00c46ab800107121bfc37e83970f7a188e302862321411ef60308d8b1a161bcc6c340319a16355c19e803089eb450c27a8302867b000465086fd05ba0b8416f8d8724fa312a018cd691aae00c419e8d450c3e000465085f70f7a4374695803b088248dc0fe47bd9ad2342c37b8d868f6b000437f8ae119ca32d23d8c6951ad11e7601f806b033602823c7c391072e1b4c19b90d28f1b34ac6bd800119420e6c2c183890ae22fc414784a704f62c823bbc4c70a7a13f23b8c013051a0a2405790868edb0e4c1c283028eb709d456e47539d9a36f40c38dc68e731ce44ea834d13a11ce61a7835115d50846009821100a118ae007914c8bff28140ec89a887fb0d64922424587b205841ac9260841f1b5c59b40138026083c2ff88b4841f004c1228739041e15142a592af07fa22bc44588a90b5e18aa3a5c7e10f9d1d0e36b80c78b5e13142c585c10ff640343f2871f0e36143c1bd80c68027004c44847398026215444881e110c51cc67538f351ef11c4e1e990568b8b1714752470f9ffe3d2c14b8f7a8b8b3ccc1508f768ae70ec498e447788024bb2009c573002621ea194d0b9217d004e19483d50026171445a432986ce0fa41d98013116a22ec23b83290dbb163c2aa46a58d3e4a22347c1ab033e14da2b9c863002615cc45a45d9a26a48321ffc3cd0d06037c3ed40218882495a00dc39b0bb1004e10785c7002625e432e86fd041e170c00190348027083c2e18021002612f4067801b114622ec42a83ff11391a161ae91648cff414497f44df8b26131408e84de8037006c02890350712)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x184062802d003603dc34b8039071202942e5869d225a0f7c906835b014e030e5c68bab00f61dca052c39b07220ac44878cb30186354414b80a515a903de5cd8d430d2e0394657839b0af20e442bf82b11a760a5c56a80a50dd203dc4ed819f035614ca07bc579072234bc2e585251622073c0ec8aba814b15e41c8832b06b60d7c0e78b0b13b6075c55d408f80120314030801b005a4ea4000839b072203dc04780a5191217dc07286970d3a0ac469d8d370ca20a5c46d86d90daa46ea072c001191209dc34e8d36814b1b4c06280090af215fc05280c30b9606ac07240c38002323413b80c2814b0024052801b87121a7400d41018af215fc13b80c30b96039634e855900a614ec0358ce8818739ac21640a588820024062802d011e1bc405285cb0d2e44b41ef87731afa030c69040a58b0615e42b8857f085a354c308883912e220ca047ccaf088232cc044ccab01861292030c0c5005a0024000839b071215e41c88061011e03940448c79274a01ac0cf8ce9050e02945e140e580020e6c1c48579072232249d2806b033e33a41438bd3014b09d4084896e811f2e345cd80898dae1b648b74061800201845c68b89175e2e6c2fb890d0f723932030c0010112023c03085f70bea17c4642844f1929023e00086ff0af20e4463c93a500d6067c1958ce920a62f0c7088cbe80c300042c185790ae215fc03091e3121a1ee431b8c9880c31bfc2bc839100c24e94035819f065633a48298bd31c2234ea030c579072224343dc85e30c6e4e94376806b033e01840508be3001a442492a40898002330c64e8d4300ce17dc3d986971afd00b606280e5014a45ac0448baf01ee03945d78001171215e41c893a50dda0c9c2778bab1c222de4047802d09462e5a047c00107360e24144807b011d02268b580a501ca02249d380c4811311141428d2f1a86030c04440f7850a2e7c0618204818b00e400480f7194a03145c880a5849202940cf80a6814b041c12480a7035602940804107849201b490d40c581ca33ac30e80c519ae172c0a38445020d051e2bc8391274a08340d188090ab2435428485230d463342083d16b19a103de000821b01ee096c66b80c501ee2e4401783890af20e442e5912d020e33442968ceb028e068c091920d18aa0c6466e8afc828f33ac10d857907220e5c2ac852318aa073c19f8d6b0632270457e41078af20e44222815716064e940f181a313ad03de062862101ee041c34b869d19c6337c66b81ab0ab2156c284814719a2019c2208ccd018613cc6738c2d04261d9c07a90d517161a0c2194147835601bc296852319d233ac62a8bc72682458a083c5cb19ad03de080857907221bf437693a500d20284053800f007e010c8148c2d199a03dc53e89411366339c1b0835b03c61b340b78a910a7a335a080c5790722067c9d240a5814a10b2062c00118f9030e37f86fd0c222d6a042c299010a2ff2052c5790afe463429a8954810b160c2bc85710afe0a54473407b80022e2413b8ba680a7000403d8053192901ee13b827517bd01961cd83910efe0ac432090aa80c3004c01e83970afe02bc99d80a0805b2eac0008b89007617d438086fd0c36471c2f7880b0902419c84c802d081e07f4138867b0c161aec5d640578bf200ec13b933e80a709e45df403198de00c463540398d3e0022018c29704ee2b52004c06500a635a40048d45006215e42bf80390c620394030807b198a0cac2998057020100e603280531ad200246a280310af215fc05280850a6214ec6628057018a019c92f84d70c5e2ecc6c0869b08e233bc6bd8bf1020e00e202bc0091a8a019c03280531ad200c40008ca104aa2ecc1898cef005e181c8bf883918962fc413a80c30ece03d402b40c38002328437f86fd042607dc0d48d86814b362c03280531ad200246a28031014a31d46ab80c3049609546628bb3062620843f98c4a818700c40048d4500a635a403280c31b1602946ab8391072e1b6457d833f0c6a040692f80c4814b014c6b480091a8a00c48598cc50db246043ba90991aae01940298d690012351401881a3014a03168328312814b00c400080a51941030e0298d690a1201ec47d40a5a35e1fcc6c38213189501ee37f86310dc90196032850900f6331408888fa80f7014c6b4806500f6360431785090dfe12a203dc07b0cfa086c1cd839119de0ac40a3407b802619f410d80531ad21c041cd86ff072233bc158829711f233b2032c0531ad200246a2803100f602946c0862500ca1f0c3be8085198a019c29c8cee810b15e42bf808480cb44042188cc500ca42cc63a40a580a61ec2042d0b301ca14ea03dc0531ad200246a280311602092c6628cef00ce44043e1877d00af14e434a8d8080a7355c0048d45000232842fb864500620e6c37f83890dfa014c0728cc500ae2ecc03d84411a5643742278d8719de35ec14482770d42414c18791810eea426404281f918961ae435d84f3164d01ee018805301ca33140008ca10bee00246a2890d0c6e36043dc8cee80af00c402980091a8a187c2bc8391088a015c35185090dd20cac9d240578002029465040538012351430f80011942362c0298bb3088a015c63a80a5100d015e0048d4500a62ecc222807b1b16015c66280091a8a11149d984450002328430f86db0d4602963e0880f0419023e36c8b1a80af) (ReplayFast.packedGroup 6 0xf9c9a68878821b0a6c35c828e80430084428408b9e363d4413a8e62807707bc0f6810c8043004400f80cd03de006401181ed02aa00842308e591e2e3cc407d8ea100763d6c30084231ee6188443c91b306ce443c050885f1db210fc0454423802211bc62c82550d3e02a201dc0110032118c90d80a106ce02a434f91b28043004400f80cd26ba008407d84810bc607bc0f8801903da007c34d8691093612ec158908d01e23a6c74c8e911d263a7c31684410bdd008624085e303de00640f68e391c8a1a6c24d84bb1cae394484685f70c4200ec0108e5282ab004400f80cd0212040c0aa935d0bc607bc0f8801903da007c34d8691093612ec158908d01e2387c7148e251c3a388c71685f711b90556084842303de042472581f10562055474244238d2e3a22206c6b9116d0e5e0088019003e033402843778cf20ee49bd4195832a36ea19ec33d1bd206546e0433d8332064c7704337866e06340c98ece866f37040c38dca83730ec400881f103da007c0dc937a866716ec00c801f23ca073c1ed80f0862b0784446431385be21ca172c44b08450b8e2f18019097e4232170c5e300324292164c1bb0b6a0b2216fc88d0597076c42842c988ea4922161c8df0d7223c2157c86b0d7221ba153c8cb0d72235a14dc90b0d76245a147c6b712110a161678b7284af025c100825684831b1c91e4237800619745c14231856a3fac07b4217802a002c067421387aa4c22106c4271f8d08161ed915683f70e8c7ac41f9857643620e9c0bd255106a60e28eac83231814836418b99aa003c86641898b761fc20bbc683255505be35c834d26fd026604c8093004d004e0578045002501ee31b90690ca601ea0b5c2650ed2415a045c0370c8e477c405811d242d015603a908e80570154015808a82bf16e48ed41578caa02cc23f4013802640520a6c0131839051e00986c0827b004c6044107802605aa080c01302bd03de0098c1681cf004c60240e58026210a062c01325f5030e00986868183004c5dd40a580264caa04fc01320fd023e0098664810f004c888408580261afa03dc0130279019600985ec804f004c013406184a247aa02cd08d0bba11fa016c041042d006e8148a7c8013002400d840d0059015e00984d70086039a017c043083900b6017802d0036015c37f85790afe43dc1644057a2d600be016864500360024000805904ba015c6598cf9005e2e7c000839b0b060e242bc8571072e15fc2238c8d1aa6345430892730d3a20e41818c3b1a9a0a3c41982df04f62b5a017c0010c8a09745cf8001072e0e2435a8305088a3234697802f00ca49940308767236e03d48ce8c6280af00b400d80010dfa00241c4839705922ccc02b92730606450202bc00119ae32346598d150c42015c03d405980360004016864504b20024047850707220e241f4808700b233e41f08cd680b300041cb838906060e442b886fd0afe2bd45758337010a0162043c38900020e5c00d830307220fa404f808715d5027e1a48cf8811f0e441c483e90002191412c8579072e0cd40e7808f19f2027c000839b07120e4434b869d05620a244e6409f994a0c4462a408f95ea2ad40ed895c810f021c02c40898af215fc1618b2a810f1bfc2b886fd0afe1b2c366861109fd0216366914109fd019667c82e11aa501861cb8391066e33e465980871aa900e6009934d19d900b601c802c80b3000402c8c8119360b8c6134059a1c20b841728c2e80a700040298c7d178e09ec66f40318c6a093465e402d803600241c4839106ee352200dc0090072006c0188d33005a2e8c66d805900c201a40008c91014e33a4050824917b600340218cb704ea34643168067170d01660168ba300b201860d58d4880b3336c02c8c13005a2e8c0008c9107360e241c880a7049232dc157829500c201ac6748bdb050e41da030cc130af20e4463381d3038a254202cc103182500c600d8039001200b45d18031182601640818cda80b3006c01c8009005a2e8c0188c13013e357c1cd839119b645ac1588085196e0164030897505861b646b3405999b6189c5c787750e9e00046488bdb00660302018c5790afe0c3431e847b00b214d40d5803080b3067c018c065014900b666d8001192200bc6a485cb0d3a44b40858d5b07be09dc2fd82ca803700e40048001018a00b400d807d04b60a9c03e8445088e023c2e586970d3a44b41ef8031195e03940c5403187360e44158852d00620224661403180020e6c1c482890c42016414b8d7f193210dc017810b1ad600c202cc05902161e22047c445000232346598d2f00b2042c04f8d5116fe09dc03dc69d1a99006e00d800900720314016809f011e0e6c1c882b100020e245c6825b17560a5c34e828900f62b52047c009005a03142bc857f2506023c0cf81ab13f1023e1cd8391013e0ac4037800107360e242bc839119d20a1c0529013011e1cac88d869d00a624da047c39b07120004143808f0d3a014a052c06f23a1023e2ff8a4480c301bc26c835f19d1006e00480c500c2006c016800107360e4404780f70d2e0ac40528baf198632746aa8d7f0356040403382970b962dfc58881e70ee50296004808f00c20314016801b01ee1a5c01c80a50dd2030c292890f085a01ac0cf80430141030e1c885790afe073c29985cb0d3a44b41ef80c30356173a052c009011e)) (q (ReplayFast.packedGroup 6 0x44052409f8022027a047c011011d13ae008882e810b0044042406580220192013c011004d018e031918689b311d415744d78b1e169c2aa41b9879a4072010c5b7219d0046008888d03720082252c2bb04c60f0425244a9876e1b3a252cc650d06406a13dcda504f6384a251c58f107e4ada24fc57b106a403497c4499a53e4aca24bc4c70a7a14d2230c2031751112e2d08718827b082c09e443d84be010412c443b808e44620c5c1a10315065e2218196847b08f413b8ab0886f002c84744338166124485d44318b1e1ae44168840885b0d743744423883e1084209c499091e13842c3440d801e002c0bf43e794364adc50a43e58a8a069c26886e4873716bc28a42418a8209021cbc5a925ed0e560de8cac868b0d148be437780021d3211bc0bd046d057e29e815e867f0ec48ff43338b2e1dda046c3b701190c8e2db8f5481cf0e340734157892e055a016c60900590c6e3348bc0862b0d1c94e431399ea3042072cbb101c90bb61eb832285c716b462942e1825630f216fd34b17690b4e1ca82d28597180c93542c386964a4a157c5ad18990a9e00082ec85372834943428f86ca31da073c39b01cd07ce1e8875c803f0d1c00f41f18e5645ea0f7c0d11d8e0a547a440198dfa499a008c0110031007e16790f480232144008801f1162079c44641ed877213aa0aac2fb06d5053e36b8e8c81db134c41e40cd89c243c2029c545193d007e2cd86fd0bce17ac00f872500220c4c18a81bd0b760ccc2e684bd08fe161c878854b10bd014634882b2802300440f881ed07660a1c01040118022007c0668377019d00ee34a825a8033006442f83df062a214200cc051111200ec36c8018807701442f185eb0dcd0066029801900a222241a4803b0a823e4a01dc8b70bb617ac45286c90075014e0288889069200642f185eb0dd622ac36d8f9d07be014c3964019916e0144444801911561b6c02988b10b1e05bc0a7888480a7014444488ab0db6178c2f586eb069222dc1d38851258e0b8c25f84bd0212224c84b889f084e39d200cc3df0032058c1894019916e014444480191162163c0a788850db205ba00cc8b70bc6176c00c85eb0b72151407685930b2a014c45288990d9604bc26392c308264232076c0ed029f0d9443c40ed80a222241a488b7077e0f7c442840d095a0b7c4288873057e4c3c1ed888080a715142dc85890b26229496182e10eed014645b81ef03e60b2c4398747255e05841ec835911620cfc442858f0ad100ee35b8f98804720dc5b040218bd600841e885e30dce014c02883d307aa0ef40f78019004600ec1b0836302f203b445e85b7118e219436c81451df60a5414b900e81db22f443286d9028a3bfa01dc87903da00841c0805103e60c0c18286b500a60f541de85db0bd600ec32293030d9204bc43985b70db21c7c423873b0df20d2c42f405380420f44444405180420f4402988cd01da008402983d307aa231c45e88c5119606ec2db83ad00a1014e01083d107a6055447a88e3029e03b438180530bb617ac365828f0e5624440ee885c851f0eb40f781ed1efa3d34147829709f61c1a0aac0ed0e06014c01083d307a2178c2ed85eb0dce1b2c0aa88f3068e1b647cc83e5200105562ed85eb01da1c0c3658053004217ac1e885e30dce07bc36c90010e1e0f9434991b2829f00841ea887281db00841ea8873004205540a7802300420f4400c83d502f20f4c00f80ed077a178c2f586e7053621740ea886c853707bc14d80db054e0af40ea8868854f3a4c75283191d1d0a6e0dd885b10b2213c36c8ca8829f00841e888890bd600841e885e30dce06ec2db829b07a6006400f83d501da0ef41ef81ef054e216c42c86d9068e0b3c93a88450f2e1c8c18e831b0cfa053c9b485c4854f17ac01083d10bc61b9c14d83d30032007c1ea80ed00a6036c15382af057a49e446242af8db23a92153c5db0bd623c436586d9057a3dea14dc02107a6240c1e99279118d05561e98880821b1a0c070883a81a319f43988299052e3a5a029c05300421ad41c087270e2a167c44286bb1149014e01082c307aa0f441e980530d722212029c90b1186244c48183a9037616dc028c2630f490086008801f00420144004810d00a612ec068410d80420e2445f40d58e560fba028c0510bb617ac01086fd0d960b0c6c3872b00a2008437e88c511e2002446f88ef0b1e16a43268841236620d41ad900d251e238a028d00b10f100ee1b091b280430084008801f003207c40f983b3073e01441f980d48043176c2f5802100760a6c43e82af075e0e5c365801103da007c0aa82a70022006408680a108c611b4281439780760a6c15783af054e21f401085db0bd606ac36583e7021a0e5c28143e78bb617ac365801103da007c0aa439785360d9c01d801924350abe0f881f3072e0e7a153c01100460694099429b90fa0fa401083af10f217ac8d990a1002207b400f8885081a0556066815504f609e478c41559c8209dc72e403b8042055414d80a9075e00ec15385db0bd607b436588c5051f3df413b8f2a8077176c00880230bd607b401d910f0d960a3c16182af07ce3b4c13b8eda87cf0f9c13b81931ba50f9e0c98de2851f07b47be828f1e550a6e1f7815583e207cc0aa839f10f205541f481bd00220064011803b06b6443c0bc90c910bd0a3e13b887c82ab) (ReplayFast.packedGroup 6 0xf2c070817685d70ca463240cb80ea009a052d3250b7a06f417583db0fe24c3c80981cf01d205b405285bf0296413c1d8826507f2078c4d789b7091a0db415380cb200d12361d8826509ea0804065c65d050e02f406589b50b1a1a8c24643f98b7e052c82783b104ca233c4a285a70d8a0db415383f9200d1b162d388cf09ea08041fcc65d050e02f4065894307f21b12351d2ef0f950bae99285bd0d460bac47f83b107aa073c80583e9027e0d0437981e3135626bc37789ac8de724e449e893b0ddf0b3c1e286d9224a4bb2175c6a30df2079c98285a9264a29bc976884b0fa60bac2a0870685d7079c982932514de4bb44228793261e0e341c0931f02c61bbc0d781b502360d041b28a5f05e60b3c5448671051a0a2402281f522321bcc17546ef83ce4c149928a6f25da212c3e985a9013a1bbc383d0bf15051be6992893d25da212c3e985a9119e1702379c6b51a811bbe0b185bd25861bae941916685471a0c1518c648d474d4447f936b12691a1e1d9920c8c27017c393837792920ddc3438a8486ef017c35189490c260ddc9578725097a034c33c86ab8dd24d8474646138d464b6c02f4377950a07844dd431b86ee0aca00cd04303da184c1dc866f208a011c13281bd0bf20f6c923801904561aac061831b00c919962c68a9880bf017c55645698db22d5a1d3c3d7260d017e2b4866500be1cac9448a2c80bf252454286870dd615a41d389490cca16ec95783db00be08140e780e90202042c5169361012e386c2e58e048dd7252437583a68ddb077450b44778b5211da375ca85057e295a36acccf108d0e9e1d38aac8d93085c88946c18d9a3a2a1d3c5690cca0e9c395916506ba10b49b08f7e874f2a14332856912920e9c343c1db142d0e9e1d392af078629dc55083490f5a4a422b4caab0d460f7c34383d30cca163c2d49049107e15a235fc12d03611126325844926651a8e5558a8503ce2522343ca85155625240ee8a570d0e285c1ea8665076241249068a6905e629da343ca4317422a82340c6d9163919e654c80bf148519965568665137519a637f90ac8ccf07fc80346658bce07844a442af855e1cda312c2af0e65179e4dd85e71509085632e80030c060ec419f8265224e1c4c333824b0c6a2fec03286ff0429179e2f384bd0bce252454c86250c5f075450b46258e560f548bb8aa11792290a2fcc3db037a19cc1da8265176248fc31d85d10196030c620823082630ed434081ff02624482072c3b501ca07fc3338ba88bcf179c555437b86f649b22f6c1e31291124e1b0849288630d3c21845e79292078c4dd4569908229a229cc79111d114be1ed8205039e056407b451787b213dc05791568a0f031429742c781b20b1a196d2a1022b41449764077865a045403b817e8917184420d435586aa40c2224c09702b602440134403815e06bc62e803d004d0dee39e884918c90abe4298403111e0dec45682af116607740f185e710e9100e15788b303ce214a1fdc5a709650fe63e6840287ef04040e543f587b603dc0e5437b87ea17e4447837b0b1a163c2b443f5855e22ca1bdc3f706f617b2157c2af07ea22b443a83cf0bd90abe24583fb07ea2b0c9d180d9027e22b428b87eb0e7a0fd445684bf112a0fe415788a087f70fd42d788ac87ef0fec1fb83f90b5e141a1fac8530cca226c317853d114e0fd422487e30a7222e2224c6250c5e15143e4844910c10fd62c8848b07ea0fec1fc8979000a197435a84888ccb18bc29e88a70902122c3178545097e218444a84490f8a1f7c29c85698ad222e229cc3f507f614e2331c49b0eaa1c42245c48b111d18be245888f097a12fc39587dd0c5d194e2cd87290b99122e25e848b1135125e2dc84968c8300242c34609886a423c2e9800b083d17fe20f83328917122c30485ff0c4716ec30e448b891617fe31188748bb74c7c0b19169098e145629985118c7a0c32245c4bf112a214c450860907f216cc1ff8511120a17e42ca890109164c9442285fe8a2316ec1fd83f707b608140e780d9027e176c3eb87d90f8e4184224851109161654438930f1231122e3e683f507f21454245810919a518762cd861c8c5f0fd41fb8fb11f92189e20e841b00164902312c4bf1129188e0ed88528c3b1c942e6444987ea0fdc04184488c1b175423f46098c12151442981e110c118262fc88ac8c0b106c9a586110e211376021806f01411226244874b09b91806006841e886f10dc20e4295863a0c7c1ba829507c517fe94888f68bf7105499445f9878617b61fd83f70bd917be36b87ed25b117b636b92d90b5e1fb22f5c2bf21b116163d085848bcf23fc43045e38e5645da28bc3fb07ee1b5c28b45db87ee0fe425945c58b2248a42454585908a4b62188c3111e75141e3d085068ad30fcc44d45398d6e164c26e45078fce141a297c26507060b5c1449045008e009a296c52d1f6a110c7e6452d888e11147d243e787ce282228ac3f907f61e82287c55f0aba141e36b850e89f70d241a5834713d513de2dd8107039d126e24d934a85e7163c95292ec854b098c15e82a48027094c17940118022004a04cc011013101ee008807a80af004402b44f580221dc20a6c011029913be0089138828f00440a341078022041a080c011020103de00880f681cb004407240c580220312061c0110185030600880c0814b))) (q (q (ReplayFast.packedGroup 6 0x6c2038e6e90af165497f884113b9205e13182bb2601161623a85ad0b091efe41a900d102d16162c88584862f0c5c191470583fe0d8480587bf0e0a4e0242ac9af0dbe26ea429c9af204e26e20a6c14d0ca521461ad9164909f4a9c9cb46398c7210d2047c08f20d11616262858490870a743d4483b86d60982411c2d10615207e36c8e8c8c73015431c916b0565205e63289b68ffb246c05f89a88f5f298c08e8a968ccb1b5c40b45ed9106052441d44db83ca1ff441085ed0cca4d5c9b28a7f0766136c3938a63068a208c539427b84f6374a2f6c5ed0f5e1ff44218a7f2012207a421c843223e29fa421ca9d0862298a3d7c7fd0f5d20fe1ab8cfa907b090c96947d1869e261a135c26b0fa119861da82650cc20e523fec7fd260920ee36f92f29067451c49a47fd8bda2ef41ea85a90b1a17043fd87fd201a20dc44181e30eba24f44a6900916c224ea2f6c8210bd9144e0a486db0a2520c6200888288631b5c218482f8b1a2092416c67d102d209e200888319b2292a412c40119b1208e8a38a289043045440a432d875a0cb240ac8151369207e23b8a72822b0454052881f135216fc0a59089137e26dc5e4891a903f2ef499281e30b1a207623b893c8423195c108847e90372f244e5481988ee26ba12ec22704b91f461eb90fe84db24f405f8a36842309b41584001800208423d7c7af13690a5635c87d0822b045414a8a50902b078c4a14295852a205488f8815052a045454e8a9518ca211441b83d516c2298c8058a28902b205408a89b4902b04543d7c1d9142116860ec8a06822b04544d5858d03b21684503435382ee251208ac295022a447c40c8295022a16340ec875d07a2204a08ac0a5052a045440d881906a603640bb89df140219fc3d74115903a20541a980d902ee2a9451f811514e920760ec93251007200c50948199032269240dc295264a40242c68819138e273c4208835201a31944e54819865226da40bc5a908021c6a40ac1d90b1a204e23b8a0a901b26a415289b6901702fc5024809927202fc51945fb8b3e17ea0bbc3cd02ed085634c821489ef0f6427b47b987461ee239bc3b90e6d137622884dc802711bc009475984ca1d62403c3610d9920162e88bdc84630d2c91a412187b608c201bc03702411c861dc86710e31045608a92fe8bc3099c134847e8b4311dc2d043c186924bb480281f9874a07e214ac5e103ca16fc2f989b7136a26ac2de9325135e0d241e086d902ee319406c8847109a07343cc873f027e0a522f0c5e1264a1c840ec8acd15822b2c401c5a70b1a18661e686830c311c864f989e513ea0ca44e445e194fe16a42c684010b52178439046179336197c4b9447d88fa3e2a0c0d3430f720602104c2090c2e010c12d480184b2097c02080a08423099410847eb80061fac90947f9813a193411947f5956e1a646ac47f393023f6a0b6c3d502d91fc637092208e63426c475828883df07bc39847df8fbe14da3f7c64b00c91ebe97689f08a0f093c3d7828681f33a7c6ee80f91cad08ce1b3825e842308cc2838211073d10ee13283b108751fb6001809b0fd719748dc450785b208d428347e98d762b4a301c60321cd1f9e05b92cc8fc7175c82a47e18402332a3efc4cd0dcd1db60ff876d20751f6e36585df1ab11f6626387d70f9e02823ebc043007e13fa3e7c06b00de4b0a349d16b25060cea27ac69304bd05b61d885bd06a633d40e7816d1e52021e04384f482f3453c10b81788877417c21d82888f8f036c3e3437986f20a320bcd1ef02f11f2e9348530829b3ca40a647c980e601a412f414d87aa16f40de81cf029a02dc28d47c781ba2cfa3e2d075225614da3e1c21719d11f0606d80df13951ef632592588f730eac54442418b3e09023dbcb5516a2101c5a7431b84ca0ed491f828918621a8410b820b06351ed688c86f905191ece31891a485bf106c30882de80f3131c298807922cd1ec62df84c08b434c9452541478b42051a3d6c5a708ea12ca3d0c58f15111e3e2c58a828f1b0e345f947899ae60a2a28ac1630b7a1454589477d808645e23bbc6bb12751dce0df8d78817702ec064802681fb03f44a34771a5c6249a3b7c35125ad1dae146828b0096021a32bc6570ed302dc23f44fb8ed613ec3b4476b89f60d441a689e88ed327bc1a78b408ea32dbc5a486b716891d3e1a58af48e9b15b492147458cb6019205dc0bb004d1c8639087450d064bb459445e1879a3daa296c52d0bc102ee04380ba8e9745ac3bf90568d6713343594745a5da2d4a1fec16907f905760b3815c8e6f19c4822473380de4822387c47f0bca177437346f9871a33d404346a38b7a0f6c80981cf02da03da246c3632605029624686a3129a16fc05287950b9e49e466e46efa41a24f2351c48d014a1a8c49d85bf0f2a173c1b188cf07624834824893d07160e349768845106e33740ff86ef17291bce95d89468ddf1c1480346a3891a02942df85cf0d461e52362c16725a11a8e1d8920d0a170bcc49e448d814a07742df85cf0f2a12343148a0b2622282484482f31435123605285bf0f2a173c0ee8a0703ba0ec42468a1b0eba19c4393850b071a0a2494480a905f2427a246c1dd0762483450592ed108a20dc2c78841141241241c6848d142219cc14481ff140512360ee837b142505760ae802687f34bb436c83148653) (ReplayFast.packedGroup 6 0x9ae818872c84830b440b2826b0249060e120812f206e1b1c0d6830903061e1a135c1c104d51c6638a869d0e31051e2e985d5028d08fe1ed823f03951c1602093468ddf45ac40044818fbe14ca0a4d1550449043608a8791037205244a98481201226bc08689b6890326940a4c9532012254c0ec850902fa1ba450586d702920d2c78083611e5d0aa62c789be822b06e442d81150552123402f42a9942e07644dd411590b61e4415484810b1a045437785ab091a3b143c283290ffa2a9442288370e0a28aa3c2c329154a28fc2d592ff106a40343fe46ef8f2206e4401432d940a286c50a832d14150aa642d87910f0a2084154848d26ae3b1453992e710961f4c2d38a94855307741f983af014a24dc4a683ad128a0aa437748218f0a208442d8791014a0fcc0ec81dd124224c41d6892b05524024492478590b61e440dc8a1107e6286c50985a910850aa60dd8c65108a212442587850eca0aa242dc1b915c5216607080db13411e4652482eb85d6216c42c83af0b1e48343c8485b85d621642468a5a90b306e450381df1499168620092b285d706e42d089aa83730bac0dc8a49223e296c8048a4b0b1e11da0dcc2eb0372293242bc5df216120be1d9904a85d720bc88f82eb14da16a453288438b1e1862417c2eb0372297a21ec25f087a4332415cf29272d207e03688c0903726b40f1893a8e0f01cc97545698dae15a2175c2eb03721c1a2b3c56725bd1c1e698893f103e16a440d80a5150a336442587d310561994383482b950a336442587d30b522a242c785c09037206c49f481f94fe0dec540481b94721f065d08a8085d706e440d82eb0f8216a41f98821136a20bc4dd481b8f820bac1f984da85d71f0440d82eb0b5220844f9882f06ed0bae2d4866513ee0bac4fa481b8f82136c332881b06ee078c4c987431321206e26d83b703c6350435a899118ca211c39d9325131a20361a592be8f831f0440680a51352246c5d089b6901b017c1e685a9137e4b642c784008f8316a44068c6510961f4c3e0480d83c625123fed28f14e91f062e0879f83c6233a2d3c5a70b811e4e1b0897c8f2311dc52543c18b52100213ec3a5057609f20dcc1b903ce24e20dcc1e703720f7c05283c106ed06e65cc8945037224da3c1c03d228919961db86c71a810f064a288cf0d0619920dcc2630576169c34183c103724a5449e4741878224f237dc72d20710d4e06c83528d831ae437d882910561f9441b8ffc8ceb0f2c96a42e7859e0ea43d586750f260b9a33ac7a90f561e7c41b8ffa8cc70e0c8f84183801e002c0c14539809a107a1d1c38d07260d7c19a4317836a0bec0d7422f87461b64173879125e900e60328039045d0aa61e782630d060384397831705510b5e16b812725b90ba636c853905d107e61d4884303f117ee18a871e8bcf0dd43a043fd8da60ff208fd08f023d051e33a81468bc3145498f45658b3e1ad4390439b8dae4a7466c42f9804e027c2fd414d87b234a2098c3c320550496092812b004d01ee4de8131136a0be40f880d300f61cac3ee932507aa1ff40a689bf07361cac2b2929922ca397c1c291dd02163694124827f0561159640d89e70f06277a1cdc7fd125a1adc1cd8e871d150e6e40f8924829b2b0c2dc86fd2112166c0a642f9936a246c2b289bf00f61cac3ee89b90d6e0be494c92c5075e0e6a17cc91b0aca26fc03d872b0fba26e435b80f3101a1f041d885e31d924594753838d0d9a0be4403810b050e2c246dc4565a1124b6c406439b81a61ff436042c9868e159203dc9b50e560b242cb83df00f6179c1cd83d50b762b0c9d181f1097e49c406987fd04fe1784331929901d245941c28389056242cc19386a1259a0c4a331c66310370dec5e489da8cc7279c42c89de8bc324ac331892887370f7c03d85e70e560e6c2f085e3258a0f44079885a8bc30e6c1ef807b0bce1cac4069299075e215c1e7881b13850e6e1ef807b0bce1cac48e892b0736178c96283d112460434492439b923a0f3c1ef807b0bce1784490407b80f62b0c9d18213097e036409f805f14020e6c4fd407b8e560b242cb89bf21120ecc96d80f301a61ff440689491256484449186d70d0638bc03d8e2c90b71f0437486d71d951f063e089e701ba2712164c9b507be216c2f382c903e2217449689fd1792278242ec1f110ba4e8c09f88538b5e1b5c819906325410b2642d83df0bce26e426282c90bc645941e8834110a5218e6d581031bad0b262ca87fd134a26dc4d4865f0591214e2d7885290b726fc84492db0426216c4dc880d10c62522406c80d1355218e48e892b124606ec1e7885f88ea1a0c42f48618d720eac24c485f8b221e8e36b84c50f461c8a42ec3ad1351216e2d785b313fd21661e685e090af43b442b439b884e1364989839a8cc7109c73b4131826226c22f0c67f25b104c64de89b510b2165433185970a3a16ec0de813106ee4c943ee84c7135e12fc34e89b700124a442c38845106e4bfc38e89a90d6a1784808833321361cc4026828b22320742098c3c30b2a4b64422883725fe210438e927b0d6a19744d489ad0262269a42cc663137e1c9496d84bf0fba034c3fe89b700360ddc21386d71cee4ab474646638a3a198c4dc857b106a403424f8377264a26bc94889b68cc726fc28e85bb0b361c9496d861d097e198c4dc80d30ffa)) (q (ReplayFast.packedGroup 6 0x34c39380c708024cb45f68e810a8e0ea439383b30dda42249298a071416098c1678165078a1cec1bf444b818e105604683528803031c49943fb88020fec0ee80c70817023450d8a0909ae284a200c3fb011a24ec4a683fd89ae25121fdc1e507e61ec21fcc08d03ca24ec39383b30eee0fe4419893c87eb286c0ee894c87830f0478a82791c790f06791840b1ed10d4e50481dd12750ce61fc8ab48643182c36542f982d240920b7c6d702dd09761af825c85e706d40d6854d027507960638ae2830304ec0df84f882ef450c9ac8502825b03a404c40c7825a0bcc06388ff01a6252402f86130cf20ecc92986aa818f031c096837703ce10a419c40c785e6031c096837703ca4d5c04681810b7a058c8b486d30a82131c29984250b524c7c06c930f08520ef40bb871f108a212441b873d0e16185c25b86830f5a25ea0f2c0c7025a0ddc0f282f385e60f5409688ff0c2641bc02f42f3818e04b41bb931f0a82131c25d851485af150426385bd02c614cc8b4863d037a1bf479b8479010a31ec9c78515064234f41c0844a83cb16f40b191690a82131c29981bd0dfa167c29381e502ea0b5c28a8075016e0be20f2c5bd02c645a40de8541098e14cc2cf86fd0a4e18f437385e508fe02dc98f4183859e0d0c87a412d825a060c2d2808d147a24dc51a858d03ca0f543ae8555148d07960f38a38825b060c2d280c7011a16fc09683d503ca1d749ab82f311060d4c2aa86c30ad615d41ae816107fa10042a684c085e74d5c1e041e58b4a06e45319089218229b2096c18305e6169406381e703ca29fc544858d0b5617042cf81610d864c843fd82d70aea03643ea8339150213641fa8a7d025a105463f42f385e624fa0f2c1e714fe2f24540418383060fec0468a350b4a079c51c83f3148e1f7c2aa41838306031c2d2808d03ca1b741f985090a1629ec23b84a709764d8a285c3f307aa16740b086c306ba0b5c2ba83fd05520fd42b3919e894f1b5c4418477108e157c83092df084e2a920f2c3f307aa167428481b914da163c23b8a5d02c21b0c87c82d707ea15d415482350aa1060e2d2808d03ca1b7406383fb0b3a079c0c1866f09764d4c28581610d860b5c2bb833907ea04b420c84a7007a06b41af8a248a1716ac0a3884720c2143c2138a8087f702341fd83f30a15154609684190aa1159e09684190c7e15468c185048a17233c2d2893b0aaa25321fdc8cf0b4a0bcc36b85c10b561fec99087d50fca036425d899126a6109c2b383fa85e7233c2d283c305e510060da87d7024f0fd409381b0852b11d414a43538b4a155453d42f388024b62011ccd9004621120bbc9a1130a05dc4ce4115822a4adc41a900d110633645964115967204545b141658d760592175c35f25350aa61ae85d8828f220c53740c7828e031c5208a97128e0bac1548a5517422a7a154d089153e2f2455440c7828e4d941a980c705520ce447f82f2867324fc51c87c114990aa60638353028e4d942d285510a160aa4343833921820ff64a68a5b17422a92063c429018e017c8448376818f0d4c046855107fa422406343fd828e4d941fe45518e862a02285c74315290d4e0a381e7128624dc28589390e820d4c990450b83ce10a44a4874312890ce651f86191465051e0a3858b269e233c1f982ea828f051c4a382eb07e62aa42d4808d0aaa299a0a3c08d0b7e051c47f83f30a164c841ae8161018e3ca4919813b036212ec2a840c782c20d7447f805f07aa442c1c183390da616940638a6509462a92285c3f311fe0ff402f44998a162532179c61300be0ecc929847714ed0aa62d28826828f051c1bb930f07024c9404681e509320aa417981828553350435a83f883cb24ec0f38a5e83072a240f3894c82cb0d1c91a41478b5217043fd900d0dae4e0c0638a80822b1aec1a3839a811b04542c6808d102a0b74046810d022a163c0a388cf03c642244df4147811a04542c781470552079454441478cca023408a858b0f3e26e2046c1150b1a162c2c782dd119e077404681b902ca2842046c115119e07742c6858b0b1e17cc5718a11143628541b19239028e1b1c046812f030647d418445f3822a233c0f3858d07b617cc8248a7e8be719fc9888115119e079c2f9467f87b6045446781e720921e3a2f9c6650f41059650d86651429045608a81652609039e073865a85d7079c541416585ba045457181b907b64c3c2f986c305a24c84122835902ca05842ba80e90e8e049411a82ab055a0baa2f9c11505ba2b8c0dc83db261e0ddc08a85ab8b4a20c424cca6f03ce24f2175c11904d706b48c1812100820c220efc6d51105045608a90091032078c40e4115875e0b741b18499022a077c38182dd0b7e09ac1758933140a2e845094499a21606e20efcd3103bd0ff636b8477018e29d20efc115091a286a0ecc67f251d04560ec85ab05ba077c17588250229077e2df81c303be17cc1fe884b0fa6169c54043fda5ce4acc4748a6f07fa2a120ecc1d90b56126480489af251e212c3e985a7136d12661d787fd03ba0b742df836304d60bac08a83cb0376253449b92d9075a098c422872f09320b3435a86b70de509ae1b1826b01511ff63fe81c315c51ff63fe82dd211204323fec7fd0b4316ac2d047fd86c60b7481881148fbf163c52347918d6e2a0a3c3c2c114391e16405932d1579) (q (ReplayFast.packedGroup 6 0xb6437285dd0c9200e43e4809d1886021a12bc02301764c941bb83d902c20d7c0ee839b04361c1c67882d504ae0d3454342d580461b5c0fd8ca31669095e084810b1b2a02749d68c870981074e11981d306be095c1138f2883db008c53c41d38046080404b800f0466077405d81ed261e058c1c0838d050e0a2402284030ce215043968b4b0d9a074c148c10b1c3107b6011820116ca1ba40b781ed1e5108ce0ee80bb263e4c841bb823304021ba404682d505220e34338901323560a2c2ba856b098201140248c7f059508ce11980bb263e4c840ee82d580460ddc2d78b430dd20234148867107720a240fa82cb0b3e1c8435a83c514f208bc53542cb80462a1c107c0230b5e2a9c1078a6a83bb008c05d83f5053607740f193210dd22d9411986670ce20a463968f7f02063b2a119c38d04ce0fda0f1c1dd0522099413392331566009a0eec3b506ca46f4170828f0c920b5406240c980462aba05dc3b106ce41347f192890ae60e2c1c680bb03fe320c9c08303200e04bc3fa40bba5120d9c17385fd1fc641342b9836726060b2c35291bd07f603241c5913303c6027405d823303ba040c75442338466040c7b642339d7e3aaa05dd133034e433498a80bb0981078e0118367046644ac1a985411696078c1aa43fb86ce005c04881670d8a06b42a0813a81934a241b380c905cf1a7490f40c98bfa3f8c2b9928906ce4c0c165869f01910b2e011805f02ba29e450c928d14d505760118a5881930d9c98186cd07623f8c9448573209a0e341658b4d0992177c101914304021504362908304be1fe417381b102ba032420f84ff0b120fe60118a5914f22abc1648a6a85cf15043ce82e685970a2416586990fb50fd61da83f507160a3c1c6829b263e0a46333829120750fd6826930f0535022e045827704f238ea1e2c023150d0e6e0118a6a872f1d444c481db06ff0dfc56386b715910dfe35c87e886ab378407f8ea286a71fcc35a87ff13023f7219cc49d1e8d0b9e21c8536853b008c58b41e783ce2c1c35c8aee83cf1adc35d8af283c7042c0818db483bb3d9c37b8f4e83a7008c5ac41b98dd205be3968e1b02163dfa0a3c5bb0a5d04f635786890dc904461df811082431b5c1e7930a82230eac1f184ad0ac60b9a086c227222d031e1a3829c814b042c70b408d80462d92023cb6d0047008c5cc80468047011c0f380c7014a25241ef85bf0f2a008c13283db011a24ec088893d1106212c3e989450bf20dfc4a1408d808e079c046894d119e031c052816f1291023602381e700460f7c4a285bf0f2a031c0528949072e006442583c51285008e02381e7018e02944a4808d0372008c04681b9008e079c06380a5129216944a68939041e0d344a385650735008e0118938811b011c1ef8ae2808f011c09081d3021a0f4c2c78bbd037a04f440d808d06aa099482788050ce60d4c40c413d977a0b7409e85a90b1e1c0c1fd410d83ba043440d8bbd027b078c3818147264a04f20eec9ab09ae0ff20e9c121260904f6218805e8243011c2c780c7024204f49888629067211dc52e4147893224ea09ec121018e011c09e8703014a017c1fc81b8827b031c1d8858f027a24cc38180c7014a017c2c785a0827b077490688128243011c38180c7014a017c2d2858f0b7e24fc14d8121027a17e42aa8a5e827b011c49f81211502031c13285bf05360f6c5878703014a017c2c78a7f08ea0fd452f83b5176218ec08880c3028e0ad442280e901d630c43e681d302790fd60238339818e1c0c05283f900bd048606380470e06029402f85a50b1e24fc2df829b0aaa06e2023c48d03c6011c4df8a8907ea031c2fe8a30808f12342df80470e2e447c85e4047818e011c3938338808f123406380a50b7e0a6c1bb83ff149a1cdc00c81ed04ca47cc53f804702421b5c2c6882c87ff12342d48a8107fe158430c448d929a24fc1f9872706a6246c0638339891a0ce209ec265076a198409e828682230ed4464816106b209140888cfa824f1afc093400184ca0f5c33480c304ca0f5c3349057046a0004062828889af163c1d586b90f7e1c2206fc93301be281a253c957094e2b12211c7c70845037e06f8a12896f038406d894487f3163c1fc44a781be036c5684339a2ee4a241c68338894744343e4880088971b5c9b0442390b2261220ad32322b1102e08e8a8288030d3c1cd43fd821a26b21fdc555137d0fe62d28554878b1f4c1bf41df8dbe077a120c359048107e61a681f8875316bc2f642638b7a098a1bfc58d0b4d08563468214821b0b740864353830a136a19cc3b9168d098e2a085da83cb117c2114165a11228ca063c1e502ca031c04681dd07fa0d4a0f2c16503ca031c0ee83f5119e0ecc393925310390596063840b03ca0594063808d07661c9c2cf920d25121c5435a8339144105960b28a4106fe098c0b281e5011a28d452392b7106a40341e792d925ce23a45218a370da60d741e8920d02d244d21bfc1e50e4e4a240b28a1c865b0e1494b4263818e28140b2c165018e28540ee894702cb098c0b283fb06fe07742a381e5018e0cb41ae8169036a0274501437f87f6098c2a38165011a1b340f280c7129a0d4c35e92b7106a4034499849911d20d740b486d3036a1fcc22e853684c7059402f85a5018e0fd4251841482cb05940ee83f882cb0fec22581e507e6) (ReplayFast.packedGroup 6 0x290c08f81bf140a08cc9578a37059e16ec0e990f5027e4e8c0e78a3907b607ec9b98936823b08cc2e5811f037e2814119811d13524abc47e8545146e290452181650dbe16bc59b8a38823b24dc0f08a39037e281411993a3030a047c16e8189148204dc0b2811d264a149451b86d91df106260df8a0504664e8c09f811f0fba290c10981d30b5e1b5c3608a468253121c740411f926e04a451c81bf140a047c9b98189148610a40f089a8831306fc50282330b7604a408f937307b6073c09f820501b228fc51c83c325b21b5c423884920c21cf425f826a823f08cc08f84bd1479047e0948245148e28fc51c8233037e28141bd8595146608c40c48a41097e28ec0f089a90a96098c08f8a42848b09143928232848b24dc0948a39146a08cc0df8a05147e16cc0f089a9255e23f451b8a4106921b6497a8845108e20dc39d857b148e166c1db8d770e2908c60948a39078606fc502849f0d6e290c2568349264a28da094ca350252402451b4129846606fc5028a35048a290c36b85af15864e8c038813f07aa0f2444188470f32418439d90331482165c0949049135104a618783af030a144c161823102fe130c16686b502520c2c18387930a090916119824514820a8e39587dc848b06fc5029325146e23fc4d483d5048a087a140c6d907921adc4068c390bce20a2122c2330e52291c95a85b3147d074e0df8a0504660d3c1a389a9255e28da0dfc937037e076c51c41bf846606fc52184bf147612f451f8937147a037426c873d10924aca0dfc2330e561f74119872b037e0f4c0e9904926120912135c2e314750596119872b148205941358a05037e0f4c84483ed048b0914523426b84661cac52193a307aa084c09f83ed148e28d41d5885282cb290c5208165135106fe51983cb046629040df89a9097e28ec1358a4712f20fcc98c865d147a28dc51f85b70b22101c36c868325ca1e9c391426b84661cac122836322c9091652086b70b261c0c1198a350d9a21847f685451485074e4d481bf83aa24da0b2c4c504661cac1d48a37096228d435d84df0802059452341958ea63b340ca407387a607040df83990956009c03982b107a60e1c67f41718e564a620adc6e91bd902960528f7a829b0ec4636412587ea0a4208cc3c502320d240f6411987ea049438b8118824b0f14092834d073504961e2812503a60b441a083e10f2a4c843a38bf901b2086c17382a302b5049616883c506820a6c0b086c32642041c46c85a301b2078c0ae8177102e08ca083c2d1029a09140b086c326424c943a381710aea03a4156863f05564b3c092826a808f0b840ee810705022e8402342d987ae089c0b09263221a0e8c16c80e9260e112406143f586a20f121f3cc0d05910ee6234804308410d562c884888047008c8e5407b804601ea191c02316950b9e011898285c3008c4cb42db80462aaa16bc02314310b560118b688597008c4f64291804626f2141c02316490a060118b1e84d3008c4ec425780462bc2121c02315bd08ce0118a44845f008c548422b80462a6a107c023154d080e011894a8403008c51741d38046259a0bbc0231545056e011899e8233008c497410780462cd2077c1cf223500ee2a781b48003486434883d70002484c13292190006030c33483b10eb200ec07480ef097e1e52077c759007603a490c83d70456000400180c70186484c1328669076203bc1af903b003a0a2c1008133049e005434a8657044e1dfc84d879b1bfe1e5408386a70d5a1b848a58556820f0b64331810702f61b34359410785b2198c88a84ed02f503be01d801d002a1d6407483d72432000400180c3044e1fc416c913d02f62f44132903b0d2a097c5919221034205dc09f805f0da619f406c85af0e36211442588370eca0c8c1f3403ba4321a54000828b0402486400180c305b21d6411380ef007644f2077c001051608041eb921304ca486400180c30cd20ec43ac835f049e03bc27b814a81df1a5c07780750f2a12fc84d852d003500ee083903e800719b492e4001a43200041418759015e089c8cd803a80031d64057826526fa197433680030001040610b9198818f1bfc3808064810f287405f8a28810b0e0490e4039804602ec0ee839b007207b408c80850cba19c433980c90f72303435c870d106a403494880c71679021601180bb03ba08cc0e98119246600e40f68b430db2021400a80af010e0a2c1c083b9261e1cb40ad86e9049e3e72042c0230176074c11981dd023248cc01c81ed16860e6c0808027012201cc03a815b0772090c107911920861ad4042828903ea080c11782d722521b3c26691be845f2dc411783c4810b077405d838d050209a4987825b06ee192404282ca841f056c1dc828d071a09a437c869f0d2e4c3c2b583770dd21c841e28643010a083a121c3b90a0212842b587b482b707b436c839b0e5a03240b786b90fc6450c1488f7c823300e40e982330176099421483db01d203dc11586e9011a04040e7857502b604647a080c5048504661c183b9023206940b7424384ca3d045d484610186090c158415b80460f6c0e9823301d204040e78577017600e4214808d0dd20ddc11580f704ca07745a18f5302120b2c7338c4f22320e0c16d86730cee030c3a2403983a608cc01c815b01ed00e60b0932506be074c119923304ae1d1c3de833b0706))))) (q (q (q (ReplayFast.packedGroup 6 0x10c2023c0190e0604641f9401f897a00643818125064a03ac21f83db03a6011c849916b0e9618e4186812311fe07a42e9885706da007c12d859d098e086448f804b0a09048e023843f0c720f6c987814a808f074c00c8703040604941ed804703720dac091816f23f60daa0dcc20307b61c5c09183fb0371011e00c8125008e07a61b08200808f0d0402386b90735074e00c8703024a0c94075843f07b608340e986e90fc616f495c80a70142469c0a5804306c2007c8a181e8841b03ac1ed8639061a102c2de8393070a4ae494280a7234e13740a583ab10ae007c0f4c4c70aa5074e00c8703024a0c9407583db03d2080c38b868f03a507a621f820d209207a2106c703068210fc106801f0142469c2ce8419048641cc35a8047808e07b2121c70300be023422d420d8e0606ac091868f00be08340bb4125864a0f6c1218257024a4c3c25e82030032046438180bb00be1ba40468177084e3d8c08581091bf61e0c73a4125848612f4092903103da0d1c1a582ca803f156c36681370646007c777425784860c94075843f07b618e498783b7059212f48188256876f424c3774243864a03ac21f83db097a006438183b70d3e1a74230872d2062413c8858385081612bc24e891f04c2022c1214461876e1a7434b84bd064a10fc00c870307b61cb4827910b0f060e1415893ad011604721dbc4bd04060edc21480a90e2d074e04686e90e5a074c7ea432587b6455c19243f3811a1bea192c32507e60ddc21f863900321c0c04686e90e5a3f54213817687e70c9421f86391586080c1f9805f011a1ba40bb84271d6a040c7b1445b82ee10fc2ac820c85930b244e944578ede1dc21dbc08d20710b661af82d8875f37fc00d41f98e0600640fc9009029507e61db86fd03f20ebc1ac83d911924c840b080b520e2115c07843af8e0600620fcc2030f2a07e41b18407075d11360fc8407974205da1fdc29308521e541b183ae87bf101c00d40cb816e032a090c5b102410ebe818815c869305740bb84a502390cde1e485fa85472adc11742318dae0dda117cfed1fbe1bc47f7421392760b9c53140ed886a177c2ee80ec83c73d5c74e83c1089a3da20cac785126504c66c7818d1c6503b68478015002e03b208fc33700f503563a9818f0329008e2bb85cc803f0a44011839a80371e6c117801b255e29c400f8a930b3603549608a8f0db6084c53e8349077e16bc098930b07424a8a06ac22f003e1c94549401b845e007c54982130035007e0f18a7d0546283c1ea822f003e29841d780d4803f078c53e822f0546283c9d1813f023e2a3c11889b3255e007c538423183c629f411782a3141e4e8c09f811f04622a3a151c1c30f35047e3cd81e314fa08bc9928a7111fe26cc08f82a31519047e0f18a7d045e4e8c09f811e83c71c0c11783df205e25040f1879b00364c9498f854508524c3c53883c315161454527838b1742319426382bf147621144268a8d106e1cfc2c990190e3a0f8c5308a270d6a0d045ca41e3951e0f7c00d822f0f3616ec3618a710e0640bc1a4813187be006c117879b0b761b0c5388883109a1cfc4a085eb0262293c16083db040a28ec51393a503c604fc0c18a6083af075c49943f7883e4eac20e423fa042184427584e708f2107a086c3d7021907e611985cf0177080c05d820083bb18c485441898a8a06ba00cc3f700320a4205fc265186208fa00cc0190401011e1e486d902ee16cc98540198192080c02383f3017e04640ee801903f20d940f684290db21ba40c48f5283f307741ed81f9261e023214ec6d903d907e61f981dd00320a7408e811907f60f0c16081f887f70fcc1e2429d853a0f120fcc3e30f52403438f85b302ed048e369808d02c616f4091853683bb0fcc1fd83c503ba07e21fdc15d05ab05dc5d0811c817f080c05f80c8808f080c0648047017d06261e282c1023902fe93c829a808f0324101882f008e0b7401c80bf03120b041fd81f8817f20bc1e24047a4f200e408c839b06ca02fc0f680d305aa0b9c02386d908521ba473340bf823200e41b2818901a60b0405f8e4e87ef080c22d81850e2d02e605c839e85070b9c1fb8282864b16f4192445b81920a7c88f82d688af0e4c7c84449870a1a5c15844318dae1a02205d08b211910060c68dc487ff04dc272928a87fb175c9de426990ae460a12bc257069e09a2045c08b1e250fee21481fb06ed0fde10180bf817e08aa1f6c3ed0bfd0fd62058a5e87db0ccc0269010879739c47e084871f3d0eae1b08302875325344a3811f12790e8e6749224873319243f74357a1d617321a6c6cd026e03f44c48ee2862b034c09b807b09f60dac76a8e4f01fa1ebc173c0bf023907e6101839b02ba07b401c81f903110b8e39a841d008606ca11dc35704750b8622d847a85930d443a742c3876a208a155c30b05a20dba142c7391dca064c6f740e181c2407c33a428186b22b6a135c4c50bdd08c61a78230848b115c21c41d382ee109c16d41bf8a561c3c2c34165a6961e2208fc34b0501047608f8233023a06fc50285bb031228e43298a47274604fc0b289a903a61ae41188a43264a28dc1e486d9050a0c5438f92270f2d08c62d786d70d8106260b289a903c224da0b2c11f046606fc50292af146e05942148a330312291c25e8a3d0b2a0b220c4c1bf140a08cc08e862282cb) (ReplayFast.packedGroup 6 0x32e0878a7e818f040c2e58eb6814b284c0ed8a8080af00a40d081ab0122152c2a280f3211e444c02b84bd005e1ba41bb81090896399c7368e371cea0f843db81e902a22b3202bc10d05d604f446c40298052015c95780c7014a153c2a58545031606ac37491e5274603640348377089604246708e6707c212f4847802f019639b40f4846516d502960848103018e029402b84bd255e1ba42258e7f257a3b02075cfdd07ca3eba065ce75257a3ad2052c057018e00a498f8f2900d2029425f80a2814b015c06380cb01d2014c0b18029255e4c7c03487c5097a4af404e821d0d3e09641808109014903a61b28120819706f402b85bb02c64c7c0149233261e0e44794809f018e23fc09d8053024202649b940c780ae16ec01481bd0196031c075836501d24c3c0b1931f072206bc7949233013e04ea074c0e900ad031e02b92af0052151406340eb8196015c9578029097a03ac39589cd06d2031c1da930f02c64c7c1c693271e52428a075c057255e00a425f81390ada178406340cb80ae032c074d2af0052031a065c54520b9031e374810b020604242258da31b6e02bc25e8f29019d031608580bf8212366a052d1371cc102662dd81bd0a8a4c3c0b1931f1e5248cc1c0838d072202641b2809f027606bc201898a813f165c26392c30196161a04cd30f07220e3498f81630a8a16ec93f8053036a009c22d809d016e40ec0d482630301023615e811c80af00a402b80bb02ba0afc1e240578052011e08e82bd02b900a60858103021210a401480a500ae068c0b080bf0176011a02bc0a50052042408583db0396015c21480190e06007c04686e90132034c95e80bb02dd02668ba8da280af029401481090216015c16c8029018e0f1202bc2d907b6073c2b58575039603a4075842901764124844835d055243e41fe9143065e08d43728057035a027c7e783231b41015e0d384d100ae02648f440a5805210a4084810302160f6c05280bb2092422405f81cb018a0b641ae82a9036a049c0d883fd20da1e0c19193911cca11bc89b40c5803e023437480d31cfd02fe0ac8161003e023437480d31b4638bc09684c0814b00a41e282c1018e00e408e40298852042408583db0b764abc0a381cf00521ba422580bf007a3812014c0c503e24b6c1ed85bb039e051c95784290216152c0d181a10306031c2b480290149060e374805f021646f434f902c814b1b3437485690ea20292062c4bd0189048e2e580a8818b034c2dd83db039e10a495781090216060c30e805f018a366c0cf91650245060e0d181a122ca1ba41bb86d71b45031606985bb07b6073c28492af0212042c37480bf9b46068473f402985ba00a41ed8293037a09c413285f917620ed410582c51a2e02fc31d878b018a030c84c905703ee18fc6e840c785820afc1f08201033a047450f85bb255e0f6c2148a23039e0ddc09f81df21ea060c10d82cd1442415c1ca8bb10d12031a232c3df16cd1186248847e88b702bc88986a301e1111e2e98438888b17d430f8810888703cc0788071274510fe0058420821f28440ed8942806f3c448008ef91e5a043c0c38036875b0eb408e41a58d2e1732090c201097e00c60908363034a08040cf93a306ba06ac3959041097a087421f85cd085a15d421891fd006242244bc8be10d223a7450f4031897a04049d190410d9a00c221fc121040206ac0cf84bd02024e8c820836306ba166c2cb86cd087e00c6221869b0d2a00c401682b305160f0474e8ad488871cac117443f8356067c09082010e56087421644278e9a4b02211c28b1399087696081a98ada1d3494183f08243080425f812100de028c10081ab0352165c3eb84c708f506a609084270846067c0d5844100de028c01e80430352087421f8a10835308744994121884e108c0cf81ab024200bc2208443128606a449944439406076c0d48a7e88832a0c50a81db128d10fe1ef8e6901f64104756421d805e08744a181a9128d087601781db14fe2a0c0d4c3df1e0a41040d4419d940624d40ed8a248243108c0cf81ab034a08740ce850306ee1ad45018341024108761008597084e067c0d581a500860fdc8bc841f2436426c5e68c59006a085c2ba85cd0ba6175c1bb86970dca087414582b3139910c60218035083910ae21581db0f222a22215c9470d6e253201ac5970069008e2b78022847f16e411f92c2884f12f410044238846067c10091e5097e3162211c19f040216ec0e783db1e52479220cc1e91f8d020621f86468037020400d440b888e006a204c409003501fe03f801a87f7111400d43f58886006a1f2c44100350f36215801a87870f341f2426b878609aa070c5b501c10fce1fa89b0864b119419241d783c2075a0b2cf4702c90ee630383b887cb16b442f43b78b5e1e8a154c3d70551084605b8210875706841f243938c0e14e211fc5970b72125c26390110c7a13fc846800b047d0d5e21184a686a3459c26387ca869741a42548710867b184c1bb931700bd0c9603d854b21690b2e2dc83568107020c00d40ff81fe364a0fcc11d03f203241158bc902ed095e1a887d08487446c0eb893e843301ac66a916102f506de0db833d00f5047e0d7811e841b4c8c8464095812a006a0f4c4270035074e1eb90fa83730f6c845840b0c720c3468641258dae252200fc01f0976006a091c5690582)) (q (ReplayFast.packedGroup 6 0xe62b5856d0071015e84982a32119011e1fa8dee80734474298401f8c06193a00cc203008e052c3ca8019023a00e41004019808e0f14138801903da007c1cd814b0f2a0d6499080d906920b64083401f808e0f1410182c1003207b40fd82db264a080c023829a80330c3c00c82030402011c1e282c104e202ec00f839b0686015a00fc0470f2a0c3c00f81f88177011c0a583c505820efc1d2827102ba04641f187a90f5640343c088371aba083c02b839b06ca02ec25686b5192e07d413e80fb069102ee2ae928e80af1ae408840478406015c16b83d5008e0574100900b07360b540778203008e07b405d8291068a0b6c085816d0ce608aa02bc1c3008e05742268202808f011c0728057106a403407781ed252205da072c04707a603bc0f6837306ea0e841d683e901760d04148815905ae0394091405782a20474827834101760a4407781ed053a0f2402b82d701ca4b9c2db884710961e643b2831f038e086c1634057803e015a0a8c15105ae056602b80ef003d05461e980ef03da06ec14f829120920e6c16783470d722104863855d25ce1e944228273219504fe1f28de681df03bc1d891d9040103be08e820301de101c0ae40ef87a208041ad82270152112488540e583da051416b40d79eba3d941fa8de2819301ec25e829081570f4c13283b1224e1c4c83d8073254e411414382a7107902066ed83f51ead016e7b38f5707ca3d7a02bc0010981011e00c81f30191000625f8201097e12ec000805700b6011c38180190406052c14d809d17a20d7c06b932080b707e41014047800212ec25f82030506034c02b80470e5a397a02bc05706b600043268047097e080c25d80d30506395c727805b0d2e1a7472d8e590c3617c437b80811caa3974407846d08be114c3a482611b26394472982b7032e38d202dd10500af015c000864d008e12fc10184bb01a60a0c72b80e500f602741b387f903f2364c1309075123e394c728805b088a02aa072c4bf003206142e783d5201604fa02bc4bf24720542000c4bf09761fac02b80ef07a64224072800102a3006409fc29d02ee07b41cd86b90b660cda077c4bf00ae12ec07783b123b20e6c00c815d07ce07b2077c0570c9a011c1b0849303fe09642369009196242da02bc057097e052a06bc16124663ca41794057897e080c01c829a808f035c02384bb097e080c02b80ef0e2d042e085817681df080c10080ef02ee08ac085c37b02b903be1ad822703a5035e25f820300ae1c5c25f8019008e12ec06b83d5040608ac0bb813f06f645dc0ae869d087641f2023c04701af12fc25d820300ae1fdc03d404781ae1a5c34884bb097e011c10180ef00324b1409f40ef84061fb4077810b027f05dc1158bc90239042e064813f0401011e06b83d50d2e12ec25f820302a2042c023415180321c0c606821f07f104fe1d9914682170ec48a3820081df0ec42e8833f04ca10ec17640d7897e080c02b814a819f0784512401180ae12fc06b836f002102be22a8695056500460b78183027e054406b815900f6020c08581031b5200447949118802316ec057807b010607841ed80ef019e04b453f840d002237940db83df0a7a2a0a0c1c0d7223505be260815981ae12f40a5410b821604246ca415181ae0b2209fc0a701af008401480d70206042406290411c4d046e08d8e72821f1e1c51240d78052035c36484bd00ad035e02b810f01ad049e7568eb107ca3ae206bc10300ae008406b84bd042e049c756840b07ea3ae48498eb0824f11c441c85d3211a3ae41fd8eb081af00846d7403d80ae00840858103021204fc093815102b205bc06b8121007a0df20b7cd8d024245920a8c159024e008462e8029222604fc82080c4824f04fc084810b004200a409381512226056498d8d9a82b312fc02b4151824e04fc02b84bf00424c6c06b412782a2008402b81090206049c713415180ae00840148069018a002c8a283b102e203ca09fcb5d00ad04f673c811b9cd20f9473840c79d663b0c1f28eae811b2adc1a94057818e02ec023808d00ae046c063802904020f4c8248019263a0e841cd81ed059e0d1c35c82e905ad023602b80c701760d740238201263a02a41138385233e0e9c0cd84f480af00a416b80c7011a04f41ae920d01520574100838500ad04f606380bb0042011c10081ed06ce48e41e381b1073604fc167834702470a7418e912325cd023606380bb0119015e34b83a6804300a402b854f0f2a015c2a780bb008e015c2a7802117a2080202bc057024604f4010c0bb005208cc0f682bd00320574100923907361ae41a3802105ad04f602b812301760d7490680a904660e0c1c282bd02ba080411388d9074e068427a412380ae04f40d58122827b0424081810b00ae15142a5802902a204f425e81591b1a4a9c02a841d02d736641f28d9682b30ce410b86c9211e36ac1f28dac82a345941b181a30e562d742a285c7097a1a6c9c4833d085a051c0698d911b3214346d14147a2ee0ec41c68378827b36c409e8d9c80af015c0638545028e172c014810b06ee029402a81e91bf9051e081810b0b9636e209ec4bd0d9104e61258138827702cc230413984a205aa096c0492389049e25e821680af015c014819c821f12f408040578052015c3ca40c780521e5202bc0570a8a0ddc014810f12ee031a087c1e90149) (q (ReplayFast.packedGroup 6 0x4a0c04640358552131c0cd80348033023c00c40db81b600620c1c18300310ade83580188567480400c41f783ee00620f6c1ed003106260c4801883f307e400c41a5834a006210ec21d00310aae5ae801885534e4c00c42a7884e0062151c3f1003100d601a8018853f10c400c429da3fa006204fc09f0031026604c80188537110c00c4295864a006210cc2190031008e011801885230b2c00c428f87ee0062141c3ed00310a061ff801884ff214400c41f183e2006213ec5e3003109ce28b801884df187400c426d87560062029c0530031057e0af8018840b081400c42678666006212cc27f003109169d18018800b001400c42419586006211fd13b003108e696d8018846f455c00c42358fba0062119d2af003108b68f280188457459400c41d183a20062113c5b90031086e2e18018841f14f400c420b8a960062103c5490031080e2cb80188403153c00c41c78e4a00620e1c5bb003107063958018835b12f400c41998b9a00620b8c5c9003105a62e38018828f166c00c41378b32006208ccf570816376a086c63322d60c3415940fb8ba6108207cc10f126903be0c98e0081cb00642bc839d0b0615fc2b880e10b9a00040c140e181c2002400c85cb0a9e11b42a484b900f604dc5d981931895038600c85cb0012153c2a1846d0a9211ac25c807b01c212c437480e508962eba072c6fd00be1b5c0c9818d1892046463940e180f615e41c88bb303fe06640c981cf19ea342c62591a905f60fac1958d8a81bb11cc1d740b9844e10f4251403b87be032a01cc0190072002401d81690b7215142e480e1009e1a4c63492c307e200fc05c80dc81c315149578169036a0be41ae819c81bb15f40c040398072131c2a080fb0fba4a043ca403982d2037400c85452582109c0c481b50072039437192cb211903760b480d981b20062058cfad1f8a0f947ed409b8a8a0062027c35f024100ee00c804f2632037401d404f803215142dc80e1001205a4077803b0b2e131c24b80b125861b84371804f0a22450c941916b211a1a5c5a685d5097a0be400a8217056611fc1458587139a026c5e2823712b100ee00c8545001205a43668317191e49cc01d40ef80321c94070c0190fba03bc1ac80e10d9903be0778545232503be2a28169043902e607792c101de0d642a28c6902d21a4c2dc92af05a21a140d280b9021a3e5c98d40b98e4a151425e869f05c6016c07984411d520d5c08186b712860f7c7d6403b82d215141ac86930a6e087417f830123120904342803b097a1a7c080842300b502c62a285b906b205a409792c30d260a0201dc5450dc61b841ac82d102d202c441f838f072200ec07780b9025e08fa05cc28f011e02e49c0819104b102e62a2923b040e01940da85450b7202440d280270d3a11f201dc16906b200ea058c35902d202c401dc09d007502c691d82d1051e08b401381c106621b8437185450b720d6400480ef232202e4133826f0162131c0328207060a46240d7408f8e4a023a070c59b2581037629e85b902d20d749c99167036a18f412240d98a8a0872055c019097a021c03d81d501c2037406c801901561cac25b8939258a05c413f832c81c3006425e80ab07a240242f19309129a250c4a2893b052a047206ec019097a021c03d872b0002250c4a2893d0b6e0f3c23a8145038e1d8c39e84b3096a07a4341894912721f7484483a881b70ec4395850722c902ae00c80bd097a021c03d872b01b60ec405583ef1286251449c83d108ea1a0c070893c81570ec400c872b038647fc82286910155036e00c84bd1286036c49a8019097a0f3c2db808700f64594428836104da084c0a286d90ec2071a06dc019097a250c49a8851023a16dc13684b703b224e4844894c810f006425e80dd01b62d7449a8b5d010d036e06e80bd003245945ae812106c61cac25e81c30002178c1d892c501fe0e3439880f301b624d401e80f91b4e102c74c40db80322d748b2835d0e564b141b180dd017a0ec42f1838d050e08e40428691038603cc06d81ef12b503fe34d814681bb00645ae8935003245945ae8121097a00f40d680db01a603fa06dc0dd01b61cac9628a52835b00648b2803d16ba048439584bd0386000410085e307624b141c6873101e63a640d68da71c42102c10b90951d3d080600c803d0e5612f40698e5e83db01ac0f6408f8b36023a0ffc24300f503860a280e083f745ac84d83ae808f3e340238f8683533ec40d48e0683f3165c2a484f309c213c49af41f78b96075a0fac6b712ad07ce0f08a7e83db165c050840d0a7a1f620f1c24d0561077e7dc81db8b9600620ebcfa91fae0f947e041d39f763f4c1fa8e14839736f476f83f51db906de1a78a5e83633ea47918fc11d762f6479f41af878204720d6cda71d320fd474d41a987ea3f22040c0811ebd065e0f18e548307172432041778a7213a40bac5d302220054846416f85560dc20b6c11d0cbe29fa0b0d0f3005505767eb8fc107f638020acce131fa20fd47dc41519c02052e7d4840b1fad02e605c8586826338047d483f51f81048e1f981370ea23b8a08cd081235104462ea841708fd042e0988193030e3642083c1070326061c6e6410788023b4207dc51502e903be00c859901ca01ec077932503ad03be07293252012446c49f40e5803215140b48359035206d205dc3df1f61) (ReplayFast.packedGroup 6 0x2dc964829a81df034c0ca810b04b218ac8f686a0811f03241e883d526920db40be80d480ff0db4115405989e61384278820b040e029c101821b011e01ec84d807f06e20dbc0b782c3070e016432081c501a609ec08e40cd83c205b4544408f81c2086c1058413037a024203fc4f30416081c053807b03f20a1200ec1f900fe081c10184e104360e1c320838121360384105820f038a023c0f285d502221da400a801d046e05ea047c049011d01fe10d84e109e2081c101890705661c542418387001a4b343204059810624d2015c30706120ed44b5401b8b0e0b4c1c3830a800f006c003805900fe05740c7802b035a038c03d402b82d2086c00381850326033493b84f3091e00ac32040e3835a05a410d809b0416106c20e85d70baa0034007847f09a61902066cef307f63baa057c1ad0136082c19c82c080ff006c03f8159026101fe0d6807f015b11c484d82c680ff01fc0c281ad052901fe8bf81db00b201fc77b8105134501fe2388e7b03b63a2202cc1ad003601640ae813108e2367c84d8dcf1bbe0a2c08d406382d2086c2c382d5019a175c20d405983b6384a026c1690436107420d800d0bae1754066847f0c8100ae02681128037006c202802b02a2076c709840b03b63fca015c69f005618cc186909305ca06b410b402b80364e2411a8633061a45ac0d68695128602bc1ef81ef12fd006e0d6801b0056001c0198fb30d3e3ee2019c609044e038c147800d0016423402c85d30836139c141402b9ab6347430384ee8037006c6f98e010056148c0199277020e0882019c02b041e35cc6e785f70a463734290805d0a32089c5d38007092a367c8b580331baa018c3ba909903fa0b743788e0f22e60832015c22509e20b44707401b8296006c0158609000e07aa015c02b000e148c0f59277020d006e0a5802b010601fc00d80ad044e353400381ad01de038e0bb8734815b255479f862124e2182402a91e11e16127475d8fe11cf60a8405680e281df03bc776402b85ae00ac4aa8f3f24e24ab430480551e16017424e8ebb00c6058473d402b85ae353400382270056080c2638587091e05d420f800d00160162015c62722d63cfc19c8e7b044e14246a68007026e123c2c385270a520174785831900c61de43bd875f0e924cf40158eed1d76013407d830c85af001c0f5822085a31b4422c4225a11e089421a42af8136082c11f908f044b174c21f422180f6082c04d843683d705a410d848f05aa190428c81dfa11e10d400b92f0829719140ef814a831f063c7d98df307f63e820c7c2d108160f946fc414588ce00ba035c06b030e05140ed8fbd07ca3f520c3c0eb1f8d01ae0a48145030a010c0c380a701424e5c035806d1d823c347a1844f00ba063c1278f6f1e4a09dc724418f831e3e4a0c3c14921ba010c0ed90cd03d6061402180a1002e353c77c81871e2107ae0ed821b09aa13cc0048d89006e18540f24149828a052405241c5838a120a0a4c1db1faa076c1fd8e1a828b3f740ed8ff681eb017c0a3833c80cf06147e381451c0a029c4b2824d04a63dbc7d78f431e4a019c31681490ece03d45c782211d820a4c4154149a446103c73f8271208d05167e383f51f5e0e4c0c98ef082873ef47ea83f51c35050610181371e8d038e071814102860522071c1eb055e18943bd8757044a0514071415983b6056216ac2030436138432042d19f960fd470442cf810249a476b42cd883a07ca162cdaf0532380a160c41b083a175c2ea800f09a609d214ec1db03e50a5e1138203098e190213ac21b02d20034005800908fe4d12121ce071fbe102c7d841f383e63f347d2840b1bf9045e2c0857f022d07ce0f983e507f637d208bc4e3022d07ce70683f51f69075e2658556838b0034966412185824b3208dc275023904660de822d039e01d402a83db085e054a06cc3df01b1039e0f9894281b33ce414b8faa81873d9c6ed83fb1ebd02967028fdd07f63f1a04ec06f1f11026608c8f66812f24e40f08a4c8127089c10187d88123090c28e408d90aa07842b4408786ce00c2037cf8f07ca3e0a01fc0a5128900d60d6806f007e027404b809b083e1074223803480df01bc01f809d010e4a0c0d6809b055602340cf82a7049e03a41138093013a024404b826f0d3a014c351931f0132116c0d7408d844e026c049809d04de0232029c0cb08820f7c02940bb819602ec2204093813a026c11384c7053a066c37540878136021c263829d03360aa2043c03f0126026c11382a30ada0664037809b007e027402d8091012e0aac34e808703ae1a8c98f809908b6047413c811a8127058c1558087807e027404d84411f3e0f7c0d680ca80df00fc04e82270136192c1298255055609bc34f845d046a0a4406c906d0336058c184806e807700ec22040538d9a0e5c7d6403f80a600fa037c3971f89019603280c301cd014e1668121013601ac93f806f012601b498f803900a60b147df40538c8a049c7c48f07059e071455a403f85a2048401f8053033a021c50142d18002028a167c3111e0d0b36113809b059a1f3c90d42cd81360b340908f890772026c16680431f7e118c81086f71f890b36021806f08a2028a165ceb908ba3ac2163c28b035d0b1629b8631044e1202160c00d002a028a15fd32f08f90af6263829c83eb10ac0fa8440811f0a2c1dd408d8872)))) (q (q (ReplayFast.packedGroup 6 0x39f4713931f0206014412c81f503821a82028c08504fa07d201bc02b0cba09e401b80bd035a006404d931f0212250c08e8487010a09f40fa8fac806f02f400080210136023c06e81ad0032089c3bf830d00ea1a842ee817103821da400485870ee614a408e8189036a02143b582f5261e014a015c021035a006404d8001044e00d4212802b03821a740fb805b001600dc0b1931f257a01440e7808526710146212813c806f07d4058402b813600040d68019043a058c0cf822b017500860d68019000200e404d869f0042117410e829102c6066c0cf86310dce08ac113826f08ba0a440c886af0056014a010c09b00021a7c0d4809b00021a7c34a869b035a00648b58455212a49a40868217054e06240da806125960d8c1b2828b139a065a00cc09b0406131c27e80010072089c00c87b306a1006604d8001044e006c137801880370af4154879d01b9006604d82bd025e080c26384fd10ae000401c822708724234047801502ce01e40d6808922861834293400f9512197c4b6400b884a04240818127257a04f2002c1ad00320804105809b000a00841bb803700a201a46b9841d0836122c39a8f47001a003c00585d70baa11fc26986d707fa086c0b480e101c6006c20889891b0501a6100829c80a3026c1bb8201041614fc11f82af211e4ab402a81df0bba005411686d708fe032c22083df043605a46928640806f071c100820b028e181437e809b06ee086c01b853f255a046407686d7019611041ef8d24806f071c100820b028e181410081f28043001400c80510456068c122809b0402082c10d816901c202ac49980210fda03b404a40058402082c01b81c1055608ac1b1841503460014122807301a602ac499837f032a008472e403781360ddc36b82012712061414a8019041601a437482330882076c01b4069840203ba028c201015d00de01b80ca8033026c170820b035a051410d81db035608ac1bb81a1040200640e780cb088200de01f83df03d23e9200cc09b05c2082c0d6814502d2076c0d5822b06ee069c100838b0702006437483fd046600dc8348d6120da032c220803f072e0f7c0f48fa2806f026c00c86e907ae08cc1fe83bd07020e2c170820b035a05140d5822b06ee069c100869b006e358406381bb019611042c2803e806f197404d80190dd208cc1c081ad02d206ac11587190d6a032c01b8475007d00de04d83770402082c0658441098a0f7c1aa401987020e2c036809b05c205a40ed81ab034e0804105803700a21a6c0348719003219ac3678643275a0c0a034c3810716082c61083210bd1014601b838100da03fc04d820b035a05a410d81db035608ac0d0820100a20f6c82280a280a30e3c11586a100a208b41ee833b049a207a028c0691e52316491980f10732134c15f403787020e2c03680ff0136082c0d6814502d2076c0d5822b06ee069c0d082010bae177c02880fb20d21a843278085049a094c19d83030d9a08c402e8e8d0426041c08a8036820f121c7de40fb80a217942eb838f070203fc04d820b035a05a410d81db035608ac1bb81a101f619ec38c90c50ed208b40a781950376032c220803f0786202207dc69b01fe06b40b4821b03b606ac0d38201041608e42f486cd218a1db409040518bca0e3c1c6838101fe06b40b4821b03b606ac10080fb208a0a1c34d93ad0bd201443b490c481f70f6c07f809b041606b40ed81ab04560804051c377029e032c17380fa80db026c0d6816903b606ac1158377034e082c33e86950d22042c12c806d07160e041de9069014617a43668c210a3e0f6c08281bb0221028e37486370dca0f5c28f406d835a026c08582590d2219f407f821b035608ac1bb81a10402082c0e7810503760f3c08886e90c6e09b43728107261a1794357851f00da09d446c80a282231b5c02e80cb088212142c883b682171a44100869501fe026c0ed81ab034e06841058239051602149d681070bd21b3417882fd184248fc28f41078dd218dc37286af0669031e079906d06fe037c0634105835a065412c40ff8356086c0b48201035a026c08080d30fd6466c059864123e6082c26986a90d622e54986823903424af411681db04560ddc36b8397200103ee01f84410b5e07a4135893e819f033c1fa83fb1dd1033e6e183e51b7d03267848dc908163c0a047cb9d1a8e102c689407381fe0ec41f783d1071a02a41b1807300021a6c053828d051205e417b811e80e702a4832805906c601ec039846b01560b7c50a89331572020c1ef886280e703cc04783b107a601cc132907b0192033c34690ee819f09941e990310d1a2012064c08f04ca4a9c88c904f04a20532047c0f3042a417a02cc0cf00b20d04115407f8a7e07ca02cc935041603240ea8a03126a082c10780cf0192081c041807f014e0414103820b041e03240418059014e14fc083808f0292473407d4107840e082c0648083020d033e49a80cf0416269a083c20b040e029c10791a10382386a082c1c3048a073c1ec836f0592056a07dc13f1bc903be0ed8142811f382c8e68dea80ff01fc107812480ff082c10786d706ee017c064911f0c5d01660ed81ad041e13c402c84f30416081c053909b011e087c103820b014e016410780c909e213cc84d808f0456086c270820300fe02ac13e83ef070a0e1c32081c501de091412083270cae) (ReplayFast.packedGroup 6 0x8dc10281d107160e341ec800d0d3641a400a8007005a034c059937c805b0a3406640158012070c00181ad0002029c83290cd0f3a49443f081ed06064dcc18a400d800200240e181cd0a7e00dc0ed81ad002a1a840ab81c5259a00d400690cc802b002411b838d0002070c0e6853f03a208142be8169037a06b40018691265e10cc85d868b04ea0a3400a85d30142107c0168258806f15f40b481db003e00240e181bd035a00040018037039a081429f803b00724cbc21990bb0d1609d400a85d30142107c0f94039800206b4004801f03b600dc01d8205000601ec35092cd001a005405080388077007c0018009046e0f6422b838d03a208140e181cd035a01ec00086950d3600e43e19065219a4944045811d0fc2029a01cc1db1bc636e470a8299012d00de2be81c3000602dc3b48657259a17942ea85dd0d420c34327803701e22fcc415807107b21b9c29d81251c3500de3b486590cae0f6c10883a703c6092c22b8dee803f00240e181ad00020704054824107aa0fbc1c28389003e00dc01880b70ed2195c5f992cd0baa177496486a10496193a01bc3d503820fbc1c48385043e447c12080a9038606f40018199004615b4101828101fa00dc79481b91b82029c14f8255100e26240584037a72e370200fc00907aa07041f78389070a087c0e18cf5035a07c40698241048a02a4001807b0002007c34a90b3259203c441592331e5202dc09991ed006202fc167403180120f5412281c3037a000400181690a36155c189827f00b1007e00483d503820fbc1c48385043e06b40f880d30482091405481bd0002000c00f81690a7e00c401a80a7105609fc124818b0422146a01ac02d02d63672018c00907aa07041f78389048209140de81ad0002018c0e286570d4100b60848094803f034c0e181bd0332008c2b68281003e03146ed401f90560a7c0dc805b021204f2004c009003e0f4c05581c1000606b403d8001258a4a640698195020a24cc1c28083056a213c6d2402b899e075a014c5810afa054c31c40278dae01aa00fc003012100260d6801f0012000c0d6807b03aa037a010c1e912890046017800b841e024a004c003035a01ec000802103aa07fc509800b0022002406d80a6804306b400fc00303fe02ac49940118002000c0d6807b010603cc6c681091b4d002e0008003035a1f0c03d808301e636bc0ed8db88013047450382a514210016366800904ae078400240098d9a048c0f0834c800b06dc091400380020014001800b0d3603d4005869b035a02b4001800b271200ac0138011046600247af81e9007d0026008802b004e00a4005869b035a043c010810100620024301828b010a193c0ee802c802300ac01380290022007a013c00300164e24013803d010100ae014800300164e2434d869f035a250c0d48fb11fca040409440298006002c9c4869b0d3e06b4014894300560a4c0d48fb11fca3dc41298409047a3c9a015c0290006002c9c4869f035206b400586950d36094c12682c7257a3a7449c402980161a6c0d6802104a600a406982c68053002c010824d04a6000c9c486950d361a7c32281ad04e20a2c95e8f710362040c75e82cb1d2a19440f482b88043000c00593890d3e06a200fc00b0d3e3dc2005c01f0006002c95681ad0c1211ec36b8fdd1f5e102c702401f835a000c005860908f60ddc4a4803d0131002e001800b003e009c1bb401f8042007c0058003035a009c36b80cb007e061c0f48fbf0dd23e7c0ce804f0076027437b8fc90162071c34e8269079604bc11d80d2804f021c1154021835a000c005801f0086107c30883fd045e070436b8419007d007e00f823300061ba436b8f6e803f08cc0e1800b035a000c01486e90dae061c021877d005e426c20f805d040618440d283531f8e3c947f3803104920f3413b8b7f1e85002e001800b038609bc02f82330dd20082005c003003e002c1bb803d0185002e01381e900163f240e0819c804f28ac005c1ad01ba000c0058020803f000c4a4801f00431b5c052401f926a000c06e81ad0017426c1fe86e90a7209741af8c350365002631a801e800706b4000800b0012106c7a3848b216a00e404d87e3045e0d4c0e0802105be000c1b4402180160004004809b26963d1c84d81ae801308d400580010072071c34e800904c624cc4a1909b128a253449e85b30652165485781d9127224ec5db811c80130004004800b0072026c11382030fda00cc154815f00331f8c30081be8017026c113826f004206b400c80010072026c01386cd156e00dc02580dd006a03a4015806f00160f844a1899307be3e9c37a91a501d5012e00c80270d9a2adc000809b087242340b38316806f00640138ab70d9a000401c809b044e00dc0b1931f061a120201bc02b035a006404d800100763d5a015c3630455009e010809b000200ac04c80010056009c003869d0002008404d8242804f000404d8021005603748b5808f035a0064113865d006e01443bf830d00ea1a842ee817103821da40048773030614a40c481b500a639f40258027030202d41b282ef186206741ed89cc809704ac025825b03cd014e022845a80a300dc32e802b00a2008400c809b0002089c98f808f01ba06b410b908d23a61774350813b0382060c01f84410076032c2618d1108ea16cc2e24051806e197401080190136)) (q (ReplayFast.packedGroup 6 0xf6c1ec800b03b6004c37487bb041e0054350401380120f6c1168f29002e002c0008003035a01ec0028083038601ac092820f0a7610742be8012802f002c0b480e50012070c000853f0231005634d800900220f6c00581db035a0004002807d0386126c00987e700fe0732009c00b000600042ab816901ca001403e8009038606f40d6807b0c82146c0a9822d1e5206340c98113019e0322008c009035a08dc00a87e7001600240ed80110002070c0e7853f01ca06b4002807d037a004a00ac0110002002c00481c3039e14fc11b81db01ca06b4002807d037a1a8432b801380c607ca008c001001600240e181cf0a7e33d411b800d03b6039400181ad00f60014041807d037a1a540168769016e17542ee865901e2193c15883a704961dbc009820f002201dc1cf4013a16a011a008c00b000606b403d800d00020014041876f0012070c0e7853f19ea076c03e820f003a46a40c981ca801b002c0ed80e5001206b4054824504820f5401883ef0cae1da405b83850caa0a6c35090b32591002e004800d00160704307400b800206b40048005001a01f400880130d3a002c06e909b002a006419c82df035d00560058001035a0024002800d0022004c34e807d0035002e00081ad00120014006801100261a74005800300fa45ac00a8ad9058e096c10b836f264a423a00ac003035a01ec002801100020024072800d002606f40c68171038609bc04180ed264a0ea2009c1c300fa066412182032136050416f934b035d004600081ad001200140e1807d0d3e004c0cc8203216a06a2005c001035a0024002800d0386000c03d808300fa24d4005819904064dc412180130351002e002807d035a000434f800a801b00240e1826f01ca000400181ad00f6001404181bd001a0664011828104061b3407e89891ddd00360048001000606b403d8005010601f40e0869f001a002c49a400d86e20dac00581c307b24c940e79271064e037484d825a801709840fd825e800b001400f8003035a01ec000800b001a45ac31c8055002a3a7404b400d8002000c0d6801f00160ddc00680050012070c008820303321a7400d87c3002e0104163401783864e5c05081cd002e086200dc009038606b4000800301ba426c163812d23e6085c024827302fe0732008c01101ba030c6fb909b269605947a381e9018a0f044b9401180f61f0c017813d00b6039c084894707be00847cf400b800a00240e1826f037a06b40008011004a14a40b991b7001642340e885dd003500960728009038606f40d68001000608b411180250a2220ac794809f0a6a044c08f400b8022000400481bd035a00140e1826f0a5205cc8db908d0bba002c00dc76903060a5c02b400b802200040048173211a177429481bd035a03940199325001a00140e1826f003e000c11b838d0036080c00582bd046a0a5c13380990d3a04ec42b8155051a4d5413080f88037002411b838b040a00048468015037a06b4072803322d6003400281c304de007c001807b156e006c053873310021c141b5401b81320b1404b40158012070c000877f270a474a008c00d000a007c0d680010006005400880c3003600660049325038606f40d6800104060a5c0af92c30b06006200dd34b02ca3d1c00393391b3500560049325000606b403d800101ba006c02d80a70f86039c09e810908ae251c04e83df049e092478e8fa7058e1d6c34880d8801b001400481c3000606b4000869b0d3e06642b6800d00260a8c0b98e070f86028402083a3035d004e004800124d21154116400d8002000c0d6801f27120014004869f0d36003470392bd00260b1a006c07b046e0f643748067011a0492002c009038606f4000800301c205a40028641001a009c0e682370a7e146c87883d900b200a434a869b002900a63748003035a01ec000844b00d5009e0b48009038600040de80050c82076c070801f000600b401a80370d22009c4158f29090600a40a981f2805300dc00f8005005a05a400481c3000206f432080350d22009c7948483000620ac0ed805503e5009e0048003000205a40e181bd0c8200ac07081ad00f608a411180290a3605fc1bb80b90656009a01bc01f02d200240e18001037a00143208035005a000c006802b03b6038435080370446030407b82ad0a36045c10440378002076c00f8005005a1a843bf800302d200240e181bd0c8206b44158f29059a13840f9403580060004006802b0012070c0d6807b014e00d2016c003000205a400481c3037a1904006802b01c206b403d86950d3600b400a803580b2155c878932504460dbc794813501a90056001800d0386192432580150732196c23e878c801b13340064015838606f40018014805b070c0de8003014e20ac324864b002b088c032851b001b13242ab400583b600240d680010006003405b87690cae4b342ea85dd0cb21a84327800510560f6c0f140058002076c0d6800d0cae02dc96686a10ed217542ee864f0bca002401b857d02d2007c0e1800300f6001c002801517e60e040429069019900563b486590bba17542f280b7259a195c03d83db04220e9c123824b0dce0a2c06682b7069613ec107844b1bd900160b481db001206f400181ad00f604b410b80d3223203c411c81390636011485085050009003601b816903b6007c00481c3000606b403d8001039a) (q (ReplayFast.packedGroup 2 0x4400381c90016000c0d6807b001a0004002808307b21dbc1ed801703b601f434a800f216a47b4107840c801f011c0e990b301a2025a003c00900220f6c1c08017001a002c0b481db035a0004001807b000a020c4a1807d045a3ca488c80130d3647b40039069010a047400780d70576025a009c0090022) (ReplayFast.packedGroup 1 0x170016076c000800500fa003c0f9800f000e002400883d9001a002c002807d037a06b4000800321361d5493b804d269220ec02c400f8012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34563 : (runProg 6 (evenMask 217) (s34563,get4 s34563 0) p34563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6097 := (m.poolC false [5, 63] [12] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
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
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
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
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h60 h63 h64 h72 h78 h80 h88 h103 h104 h120 h124 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34563 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7852 u64 64),(R u1 Z3 1)⟩,⟨Z921,(R Z5034 u103 103),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6124 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6864 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z156,(R (R Z4134 u14 14) u78 78),Z156,Z156⟩,⟨Z1127,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨Z1924,Z6360,Z1924,Z1924⟩,⟨(R u63 Z2805 63),(R (R Z7021 u44 44) u64 64),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z359,Z4399,Z359,Z359⟩,⟨Z1353,(R Z5376 u20 20),Z1353,Z1353⟩,⟨Z2185,Z6516,Z2185,Z2185⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7351,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z563,(R Z4820 u72 72),Z563,Z563⟩,⟨(R u93 Z1484 93),Z5964,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),(R Z6700 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3528,Z7688,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z959 u20 20),(R (R (R Z5075 u14 14) u20 20) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1762,Z6170,Z1762,Z1762⟩,⟨(R u49 Z2579 49),(R Z6889 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R (R Z4159 u14 14) u78 78) u103 103),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1167,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1167,Z1167⟩,⟨Z1967,(R Z6400 u64 64),Z1967,Z1967⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7113 u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z483,(R Z4736 u72 72),Z483,Z483⟩,⟨Z1385,Z5464,Z1385,Z1385⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7546 u44 44),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z600,(R (R Z4881 u72 72) u103 103),Z600,Z600⟩,⟨Z1500,Z6006,Z1500,Z1500⟩,⟨(R u109 Z2363 109),Z6728,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3591,Z7736,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3880,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z988,(R (R Z5095 u14 14) u78 78),Z988,Z988⟩,⟨Z1821,Z6214,Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z6956,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z268 u14 14),Z4196,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1215,Z5224,Z1215,Z1215⟩,⟨(R u104 (R (R Z2078 u72 72) u103 103) 104),Z6440,(R u104 (R (R Z2078 u72 72) u103 103) 104),(R u104 (R (R Z2078 u72 72) u103 103) 104)⟩,⟨Z2979,(R Z7156 u44 44),Z2979,Z2979⟩⟩,⟨⟨Z513,(R (R (R Z4758 u14 14) u72 72) u78 78),Z513,Z513⟩,⟨Z1413,Z5587,Z1413,Z1413⟩,⟨Z2272,Z6594,Z2272,Z2272⟩,⟨Z3341,(R Z7614 u44 44),Z3341,Z3341⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4921 u20 20),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),Z6050,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R Z6757 u44 44),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3649,(R Z7777 u44 44),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4051 u14 14) u78 78),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1041 u88 88),(R (R Z5117 u14 14) u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1856 104),(R Z6266 u44 44),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2755 u56 56),(R Z6985 u44 44),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z320,Z4319,Z320,Z320⟩,⟨Z1322,(R Z5328 u20 20),Z1322,Z1322⟩,⟨Z2164,(R Z6478 u88 88),Z2164,Z2164⟩,⟨Z3041,(R Z7241 u44 44),Z3041,Z3041⟩⟩,⟨⟨Z544,(R (R Z4789 u20 20) u72 72),Z544,Z544⟩,⟨Z1450,Z5670,Z1450,Z1450⟩,⟨(R u45 Z2299 45),Z6662,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3463,(R Z7654 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u16 Z794 16),Z4959,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1623 16),Z6086,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u113 Z2513 113),(R Z6826 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3710,(R Z7823 u44 44),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z925,(R (R Z5060 u14 14) u78 78),Z925,Z925⟩,⟨Z1725,Z6134,Z1725,Z1725⟩,⟨(R u113 Z2552 113),Z6869,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z164 u20 20),(R (R Z4142 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1143 u88 88),(R (R Z5146 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1945 u40 40),Z6368,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 Z2820 120),(R Z7030 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u16 Z367 16),Z4442,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1357,Z5418,Z1357,Z1357⟩,⟨Z2189,(R Z6530 u64 64),Z2189,Z2189⟩,⟨(R (R Z3181 u61 61) u64 64),Z7364,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z567,(R Z4831 u72 72),Z567,Z567⟩,⟨(R u93 Z1488 93),Z5976,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,(R Z6710 u64 64),Z2329,Z2329⟩,⟨Z3545,(R Z7698 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3858,Z35,Z35⟩,⟨Z968,(R (R (R Z5079 u14 14) u20 20) u78 78),Z968,Z968⟩,⟨Z1772,Z6184,Z1772,Z1772⟩,⟨(R u49 Z2589 49),Z6895,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4164 u14 14) u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1174,(R (R Z5176 u14 14) u78 78),Z1174,Z1174⟩,⟨Z1989,Z6410,Z1989,Z1989⟩,⟨(R u113 Z2927 113),(R Z7121 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z495,(R Z4741 u72 72),Z495,Z495⟩,⟨Z1395,Z5521,Z1395,Z1395⟩,⟨Z2230,(R Z6566 u64 64),Z2230,Z2230⟩,⟨Z3306,Z7559,Z3306,Z3306⟩⟩,⟨⟨Z607,(R (R Z4906 u14 14) u78 78),Z607,Z607⟩,⟨(R u29 Z1505 29),Z6014,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6737,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3614,(R Z7749 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3884,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R (R Z5102 u14 14) u78 78),Z1023,Z1023⟩,⟨(R (R Z1840 u40 40) u44 44),Z6228,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u120 Z2661 120),Z6962,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z283,(R Z4260 u20 20),Z283,Z283⟩,⟨(R (R Z1226 u20 20) u56 56),Z5245,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u109 Z2115 109),(R Z6452 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2993 u124 124),(R Z7171 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z522,(R (R (R Z4762 u14 14) u72 72) u78 78),Z522,Z522⟩,⟨(R u60 Z1420 60),Z5606,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2279,(R Z6632 u44 44),Z2279,Z2279⟩,⟨Z3357,(R Z7629 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z767,Z4926,Z767,Z767⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6058,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u104 Z2475 104),Z6770,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3656,(R (R Z7781 u44 44) u64 64),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4062,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1077 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1860,Z6274,Z1860,Z1860⟩,⟨Z2770,(R Z6994 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z340,Z4336,Z340,Z340⟩,⟨Z1330,(R Z5340 u20 20),Z1330,Z1330⟩,⟨Z2171,(R Z6486 u88 88),Z2171,Z2171⟩,⟨(R (R Z3048 u124 124) u127 127),Z7251,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z548,(R (R Z4797 u20 20) u72 72),Z548,Z548⟩,⟨(R Z1461 u124 124),Z5720,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6672 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3489,(R (R Z7668 u44 44) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4979,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6094,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),(R Z6832 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3719,(R (R Z7829 u44 44) u64 64),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z5064 u14 14) u78 78),Z929,Z929⟩,⟨Z1736,Z6146,Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6876,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z175,(R (R Z4148 u14 14) u78 78),Z175,Z175⟩,⟨(R Z1147 u88 88),(R (R Z5152 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z1954 104),Z6380,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2869 104) 120),(R Z7083 u88 88),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4494,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1368,Z5426,Z1368,Z1368⟩,⟨(R Z2211 u44 44),(R Z6541 u44 44),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3205,(R Z7397 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z573,(R (R Z4851 u72 72) u103 103),Z573,Z573⟩,⟨(R u93 Z1492 93),(R Z5984 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3563,(R Z7715 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z972,(R (R (R Z5086 u14 14) u20 20) u78 78),Z972,Z972⟩,⟨Z1789,Z6194,Z1789,Z1789⟩,⟨(R u113 Z2603 113),(R Z6900 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4170 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1196 u88 88),(R Z5193 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z6422 u44 44),Z1996,Z1996⟩,⟨(R u113 Z2939 113),(R Z7138 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z505,(R Z4749 u72 72),Z505,Z505⟩,⟨Z1404,Z5526,Z1404,Z1404⟩,⟨Z2236,Z6578,Z2236,Z2236⟩,⟨Z3318,(R Z7573 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4910 u14 14) u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),(R Z6026 u64 64),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z6742,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,(R (R Z7753 u44 44) u64 64),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z3978 u14 14) u72 72) u78 78),Z87,Z87⟩,⟨Z1030,(R (R Z5106 u14 14) u78 78),Z1030,Z1030⟩,⟨Z1848,Z6244,Z1848,Z1848⟩,⟨(R u49 Z2682 49),(R Z6972 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4273 u20 20),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5290 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R Z6460 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2998 u124 124),Z7183,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z531,(R Z4770 u72 72),Z531,Z531⟩,⟨(R u60 Z1432 60),Z5654,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2289 u124 124),(R Z6640 u44 44),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3375,(R Z7638 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R Z774 u80 80),(R Z4939 u20 20),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1580 93),Z6066,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z6804,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3675,(R Z7790 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4115,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1095,(R (R Z5128 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1864,Z6284,Z1864,Z1864⟩,⟨(R u120 Z2775 120),(R Z7002 u44 44),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4362,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1342,(R Z5347 u20 20),Z1342,Z1342⟩,⟨Z2176,Z6494,Z2176,Z2176⟩,⟨(R u60 Z3054 60),(R Z7276 u44 44),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z555,(R Z4804 u72 72),Z555,Z555⟩,⟨(R Z1465 u124 124),(R Z5823 u103 103),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2316 109),Z6680,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3496,(R (R (R Z7672 u44 44) u64 64) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4994 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6100 u64 64),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2523 49),(R Z6841 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3735,Z7835,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3817,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5068 u14 14) u78 78),Z934,Z934⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨Z2575,(R Z6882 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z182,(R (R Z4154 u14 14) u78 78),Z182,Z182⟩,⟨Z1158,(R (R Z5159 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u104 Z1961 104),Z6388,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 Z2877 120),(R Z7108 u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z455,Z4687,Z455,Z455⟩,⟨Z1380,Z5441,Z1380,Z1380⟩,⟨Z2217,Z6548,Z2217,Z2217⟩,⟨Z3209,(R Z7509 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u16 Z582 16),(R Z4862 u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1496 93),Z5994,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6722,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3575,Z7730,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z983,(R (R Z5091 u14 14) u78 78),Z983,Z983⟩,⟨(R Z1814 u103 103),(R Z6206 u44 44),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6947 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4183 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1200,(R Z5199 u20 20),Z1200,Z1200⟩,⟨(R u104 Z2067 104),Z6430,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z2959 60),(R Z7152 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z509,(R (R (R Z4754 u14 14) u72 72) u78 78),Z509,Z509⟩,⟨Z1409,Z5557,Z1409,Z1409⟩,⟨Z2240,Z6586,Z2240,Z2240⟩,⟨Z3328,(R Z7590 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z4914 u14 14) u78 78),Z618,Z618⟩,⟨(R u93 Z1535 93),Z6036,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2409 109),(R Z6747 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3641,(R Z7762 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3990 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1037 u88 88),(R (R Z5110 u14 14) u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1852,Z6254,Z1852,Z1852⟩,⟨(R u113 Z2726 113),(R Z6977 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z300,Z4314,Z300,Z300⟩,⟨(R u93 Z1293 93),(R Z5316 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2154,(R Z6470 u88 88),Z2154,Z2154⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7233 u88 88),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z539,(R (R Z4784 u20 20) u72 72),Z539,Z539⟩,⟨Z1442,Z5658,Z1442,Z1442⟩,⟨(R Z2293 u124 124),Z6654,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3385,(R Z7646 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R u16 Z784 16),(R Z4947 u20 20),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1591 93),Z6078,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2509 113),(R Z6820 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3683,(R Z7819 u44 44),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4126 u14 14) u20 20) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5133 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u109 Z1905 109),Z6352,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,(R Z7016 u44 44),Z2780,Z2780⟩⟩,⟨⟨Z354,Z4382,Z354,Z354⟩,⟨Z1348,(R (R Z5355 u20 20) u103 103),Z1348,Z1348⟩,⟨Z2180,(R Z6508 u44 44),Z2180,Z2180⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7292 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z559,(R Z4816 u72 72),Z559,Z559⟩,⟨(R u29 Z1474 29),Z5956,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6686 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3503,(R (R Z7684 u64 64) u88 88),Z3503,Z3503⟩⟩,⟨⟨(R Z905 u20 20),Z5007,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2528 49),Z6851,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3756,Z7844,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z922,(R (R (R Z5057 u14 14) u20 20) u78 78),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6865 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z159,(R (R Z4136 u14 14) u78 78),Z159,Z159⟩,⟨Z1138,(R (R Z5141 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1931,Z6362,Z1931,Z1931⟩,⟨(R u63 Z2807 63),(R Z7026 u64 64),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R u16 Z361 16),Z4414,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1354,(R Z5377 u20 20),Z1354,Z1354⟩,⟨Z2186,Z6520,Z2186,Z2186⟩,⟨Z3158,Z7353,Z3158,Z3158⟩⟩,⟨⟨Z564,(R Z4821 u72 72),Z564,Z564⟩,⟨(R u93 Z1485 93),Z5966,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6702,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,(R Z7690 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z960 u20 20),(R (R (R Z5076 u14 14) u20 20) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1763,Z6172,Z1763,Z1763⟩,⟨(R u49 Z2586 49),Z6891,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z190 u72 72),(R (R (R Z4160 u14 14) u78 78) u103 103),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1171,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1171,Z1171⟩,⟨Z1968,(R Z6402 u88 88),Z1968,Z1968⟩,⟨Z2893,(R Z7115 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R Z485 u14 14),(R Z4737 u72 72),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1388,(R Z5473 u103 103),Z1388,Z1388⟩,⟨Z2224,Z6560,Z2224,Z2224⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7547 u44 44),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z601,(R Z4887 u72 72),Z601,Z601⟩,⟨(R u29 Z1501 29),Z6008,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,Z6729,Z2382,Z2382⟩,⟨Z3593,Z7738,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z5096 u14 14) u78 78),Z1017,Z1017⟩,⟨Z1822,Z6218,Z1822,Z1822⟩,⟨Z2626,(R Z6958 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R Z269 u14 14),Z4246,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1222 u20 20),(R Z5227 u103 103),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2083,Z6444,Z2083,Z2083⟩,⟨Z2989,Z7160,Z2989,Z2989⟩⟩,⟨⟨Z515,(R (R (R Z4759 u14 14) u72 72) u78 78),Z515,Z515⟩,⟨Z1414,Z5593,Z1414,Z1414⟩,⟨Z2273,Z6596,Z2273,Z2273⟩,⟨Z3351,(R Z7616 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z724,Z4922,Z724,Z724⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6052,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u104 Z2466 104),Z6758,(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3651,(R Z7778 u44 44),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4052 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1044 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1857 104),(R Z6268 u44 44),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2757 u56 56),Z6987,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z321,Z4322,Z321,Z321⟩,⟨Z1323,(R Z5329 u20 20),Z1323,Z1323⟩,⟨Z2165,(R Z6480 u88 88),Z2165,Z2165⟩,⟨Z3045,Z7245,Z3045,Z3045⟩⟩,⟨⟨Z545,(R (R (R Z4791 u20 20) u72 72) u103 103),Z545,Z545⟩,⟨Z1451,Z5678,Z1451,Z1451⟩,⟨(R u45 Z2301 45),Z6664,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3464,(R Z7658 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u16 Z795 16),Z4967,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1628 u64 64),Z6088,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2514 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3712,(R Z7825 u44 44),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5061 u14 14) u78 78),Z926,Z926⟩,⟨Z1733,Z6136,Z1733,Z1733⟩,⟨(R u113 Z2553 113),Z6872,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4144 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1144 u88 88),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1946 u40 40),(R Z6374 u44 44),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7035 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z370 16),Z4462,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1358,Z5420,Z1358,Z1358⟩,⟨Z2204,(R Z6532 u64 64),Z2204,Z2204⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7378 u44 44),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z568,(R Z4836 u72 72),Z568,Z568⟩,⟨(R u93 Z1489 93),Z5978,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R Z6712 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,Z7699,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3859,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R (R (R Z5080 u14 14) u20 20) u78 78) u103 103),Z969,Z969⟩,⟨Z1774,(R Z6186 u88 88),Z1774,Z1774⟩,⟨(R u49 Z2590 49),Z6896,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z194,(R (R Z4166 u14 14) u78 78),Z194,Z194⟩,⟨Z1186,(R (R Z5178 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1990,Z6412,Z1990,Z1990⟩,⟨(R u113 Z2928 113),Z7125,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z499,(R (R Z4743 u72 72) u103 103),Z499,Z499⟩,⟨Z1396,Z5522,Z1396,Z1396⟩,⟨Z2231,(R Z6568 u64 64),Z2231,Z2231⟩,⟨(R u120 Z3310 120),(R Z7565 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z611,(R (R Z4907 u14 14) u78 78),Z611,Z611⟩,⟨(R u29 Z1507 29),Z6016,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2386 45),Z6738,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3615,(R Z7750 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1024,(R (R Z5103 u14 14) u78 78),Z1024,Z1024⟩,⟨(R u104 Z1845 104),(R Z6232 u64 64),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 Z2667 120),Z6966,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z292,(R Z4262 u20 20),Z292,Z292⟩,⟨(R (R Z1227 u20 20) u56 56),Z5259,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2116 109),(R Z6454 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2994 u124 124),(R Z7172 u64 64),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z524,(R (R (R Z4763 u14 14) u72 72) u78 78),Z524,Z524⟩,⟨(R u60 Z1423 60),Z5633,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2281,(R Z6634 u44 44),Z2281,Z2281⟩,⟨Z3359,Z7630,Z3359,Z3359⟩⟩,⟨⟨(R Z771 u80 80),(R Z4929 u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1567 29),Z6060,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u104 Z2478 104),(R Z6772 u44 44),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3671,Z7782,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4070,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1082 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1861 104),Z6276,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u120 Z2771 120),Z6996,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z343,(R Z4338 u103 103),Z343,Z343⟩,⟨Z1331,(R Z5341 u20 20),Z1331,Z1331⟩,⟨Z2173,(R Z6488 u88 88),Z2173,Z2173⟩,⟨(R Z3049 u124 124),Z7260,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z550,(R Z4799 u72 72),Z550,Z550⟩,⟨(R Z1462 u124 124),(R Z5725 u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),Z6674,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3491,(R (R Z7669 u44 44) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4980,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1654 u88 88),Z6096,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2519 113),Z6833,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3721,(R Z7830 u44 44),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R (R (R Z5065 u14 14) u78 78) u103 103),Z931,Z931⟩,⟨Z1749,Z6148,Z1749,Z1749⟩,⟨(R u113 Z2557 113),(R Z6877 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z176,(R (R Z4150 u14 14) u78 78),Z176,Z176⟩,⟨Z1148,(R (R Z5155 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1956,Z6382,Z1956,Z1956⟩,⟨(R u120 Z2871 120),(R Z7095 u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4506,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,Z5432,Z1369,Z1369⟩,⟨(R Z2212 u44 44),(R Z6542 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3206,(R Z7501 u88 88),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z576 16),(R Z4852 u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z5988,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),(R Z6719 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3564,(R Z7716 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R Z5088 u14 14) u78 78),Z979,Z979⟩,⟨Z1791,Z6196,Z1791,Z1791⟩,⟨(R u113 Z2604 113),Z6901,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4171 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1197 u88 88),(R Z5194 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1999 u40 40),(R Z6424 u44 44),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2942,Z7142,Z2942,Z2942⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4751 u14 14) u72 72) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1406,Z5532,Z1406,Z1406⟩,⟨Z2237,Z6580,Z2237,Z2237⟩,⟨Z3319,(R Z7576 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z615,(R (R Z4911 u14 14) u78 78),Z615,Z615⟩,⟨(R u93 Z1530 93),(R Z6028 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6743,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨Z3633,Z7754,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z3979 u14 14) u72 72) u78 78),Z88,Z88⟩,⟨Z1031,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1031,Z1031⟩,⟨(R u104 Z1849 104),(R Z6246 u88 88),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2708 113),(R Z6973 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4276 u20 20),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),Z5296,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R (R Z6465 u44 44) u88 88),Z2133,Z2133⟩,⟨Z2999,(R Z7214 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z534,(R Z4773 u72 72),Z534,Z534⟩,⟨(R Z1434 u20 20),(R Z5655 u103 103),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨Z2290,(R Z6644 u44 44),Z2290,Z2290⟩,⟨Z3376,(R Z7641 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z776,(R Z4940 u20 20),Z776,Z776⟩,⟨(R u93 Z1581 93),Z6068,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),(R Z6805 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3677,(R Z7793 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4122 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z5129 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1868,Z6288,Z1868,Z1868⟩,⟨(R u120 Z2776 120),Z7003,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4370,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1344,(R Z5350 u20 20),Z1344,Z1344⟩,⟨Z2177,Z6496,Z2177,Z2177⟩,⟨(R u60 Z3056 60),Z7278,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z556,(R (R Z4805 u72 72) u103 103),Z556,Z556⟩,⟨(R u29 Z1468 29),Z5845,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),Z6681,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,(R Z7673 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6102,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2524 49),Z6843,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3737,(R Z7836 u64 64),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,(R (R Z5071 u14 14) u78 78),Z936,Z936⟩,⟨Z1759,Z6164,Z1759,Z1759⟩,⟨(R u49 Z2576 49),(R Z6883 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,(R (R Z4155 u14 14) u78 78),Z183,Z183⟩,⟨Z1160,(R (R Z5160 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u104 Z1962 104),Z6392,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u120 (R u104 Z2878 104) 120),(R Z7109 u88 88),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨Z459,(R (R (R Z4733 u14 14) u72 72) u78 78),Z459,Z459⟩,⟨Z1382,Z5444,Z1382,Z1382⟩,⟨Z2219,Z6550,Z2219,Z2219⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7517,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,(R (R Z4868 u72 72) u103 103),Z593,Z593⟩,⟨(R u93 Z1497 93),Z5996,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),(R Z6724 u44 44),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3578,(R Z7731 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z984,(R (R Z5092 u14 14) u78 78),Z984,Z984⟩,⟨Z1815,(R Z6208 u44 44),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z244,(R (R Z4184 u14 14) u78 78),Z244,Z244⟩,⟨Z1203,Z5208,Z1203,Z1203⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6432,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u60 Z2962 60),(R Z7153 u44 44),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4755 u14 14) u72 72) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1410,(R Z5560 u103 103),Z1410,Z1410⟩,⟨Z2241,Z6588,Z2241,Z2241⟩,⟨Z3333,(R Z7598 u44 44),Z3333,Z3333⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4915 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1552 u78 78),Z6038,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2412 109),Z6748,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3642,(R Z7765 u64 64),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3998 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1038 u88 88),(R (R Z5113 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z6256,Z1853,Z1853⟩,⟨Z2731,(R Z6978 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z308,Z4315,Z308,Z308⟩,⟨(R u93 Z1299 93),(R Z5317 u20 20),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2156,(R Z6472 u88 88),Z2156,Z2156⟩,⟨(R u60 Z3009 60),(R (R Z7237 u64 64) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z541,(R (R Z4785 u20 20) u72 72),Z541,Z541⟩,⟨Z1444,Z5661,Z1444,Z1444⟩,⟨(R Z2294 u124 124),Z6656,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3417,(R Z7647 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u16 Z785 16),Z4952,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1593 93),Z6080,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),(R (R Z6822 u44 44) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3684,(R Z7820 u44 44),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4128 u14 14) u20 20) u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z5136 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u109 Z1906 109),(R Z6354 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R Z7017 u44 44),Z2785,Z2785⟩⟩,⟨⟨(R u16 Z355 16),Z4384,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1349,(R Z5357 u20 20),Z1349,Z1349⟩,⟨Z2182,Z6510,Z2182,Z2182⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7330,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z560,(R Z4817 u72 72),Z560,Z560⟩,⟨(R u29 Z1475 29),Z5958,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),(R Z6688 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,(R Z7685 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R Z906 u20 20),Z5019,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6118,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2529 49),Z6854,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3758,Z7846,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z923,(R (R Z5058 u14 14) u78 78),Z923,Z923⟩,⟨Z1712,Z6130,Z1712,Z1712⟩,⟨(R u113 Z2550 113),(R Z6867 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4138 u14 14) u78 78),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1140,(R (R Z5142 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1934,Z6364,Z1934,Z1934⟩,⟨(R Z2810 u56 56),Z7027,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u16 Z364 16),Z4415,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1355,(R Z5380 u20 20),Z1355,Z1355⟩,⟨Z2187,Z6524,Z2187,Z2187⟩,⟨(R (R Z3179 u61 61) u64 64),(R Z7355 u44 44),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z565,(R Z4824 u72 72),Z565,Z565⟩,⟨(R u93 Z1486 93),Z5968,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6704,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3540,Z7691,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z962,(R (R (R Z5077 u14 14) u20 20) u78 78),Z962,Z962⟩,⟨Z1765,Z6178,Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6892,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z191,(R (R Z4162 u14 14) u78 78),Z191,Z191⟩,⟨Z1172,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1172,Z1172⟩,⟨Z1969,(R Z6404 u88 88),Z1969,Z1969⟩,⟨(R u49 Z2895 49),(R Z7116 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z488,(R Z4739 u72 72),Z488,Z488⟩,⟨Z1391,Z5476,Z1391,Z1391⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨(R u120 Z3304 120),(R Z7550 u44 44),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z605,(R (R Z4904 u14 14) u78 78),Z605,Z605⟩,⟨(R u29 Z1502 29),Z6010,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),(R Z6730 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3596,(R Z7740 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3882,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z5097 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1828,Z6220,Z1828,Z1828⟩,⟨Z2628,(R Z6959 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z270,(R Z4254 u20 20),Z270,Z270⟩,⟨(R (R Z1223 u20 20) u56 56),Z5233,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u45 Z2084 45),(R Z6448 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2990,Z7165,Z2990,Z2990⟩⟩,⟨⟨Z518,(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),Z518,Z518⟩,⟨Z1416,Z5601,Z1416,Z1416⟩,⟨Z2275,(R Z6600 u64 64),Z2275,Z2275⟩,⟨Z3352,(R (R Z7617 u44 44) u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u16 Z729 16),Z4923,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1564 29),(R Z6054 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u104 Z2469 104),Z6759,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3653,(R Z7779 u44 44),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4058 u20 20),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1858,Z6270,Z1858,Z1858⟩,⟨(R u120 Z2762 120),Z6989,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z323,Z4328,Z323,Z323⟩,⟨Z1327,(R Z5330 u20 20),Z1327,Z1327⟩,⟨Z2166,(R Z6482 u88 88),Z2166,Z2166⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7247 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z546,(R (R Z4793 u20 20) u72 72),Z546,Z546⟩,⟨Z1453,Z5693,Z1453,Z1453⟩,⟨(R u45 Z2305 45),Z6666,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3465,(R (R Z7659 u64 64) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u16 Z796 16),Z4968,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1639,Z6090,Z1639,Z1639⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3716,(R (R Z7826 u44 44) u64 64),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z927,(R (R Z5062 u14 14) u78 78),Z927,Z927⟩,⟨Z1734,(R Z6142 u44 44),Z1734,Z1734⟩,⟨(R u113 Z2554 113),(R Z6873 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4146 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z5150 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1948 u40 40),(R Z6376 u44 44),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2867 120),(R Z7036 u64 64),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z406,Z4476,Z406,Z406⟩,⟨Z1359,Z5422,Z1359,Z1359⟩,⟨Z2209,Z6534,Z2209,Z2209⟩,⟨(R Z3183 u61 61),(R Z7381 u44 44),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u16 Z570 16),(R Z4838 u72 72),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1490 93),Z5980,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),Z6713,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3547,(R Z7704 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3860,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z970,(R (R (R Z5082 u14 14) u20 20) u78 78),Z970,Z970⟩,⟨Z1783,(R Z6188 u88 88),Z1783,Z1783⟩,⟨(R u49 Z2591 49),Z6897,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4167 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,(R (R Z5181 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1994,Z6414,Z1994,Z1994⟩,⟨(R u113 Z2933 113),(R Z7130 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z500,(R Z4744 u72 72),Z500,Z500⟩,⟨Z1400,Z5523,Z1400,Z1400⟩,⟨Z2232,(R Z6574 u44 44),Z2232,Z2232⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7566 u64 64),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4908 u14 14) u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1509 29),Z6020,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2393 45),Z6739,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3619,(R Z7751 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1025,(R (R Z5104 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1846,Z6238,Z1846,Z1846⟩,⟨(R u120 Z2673 120),(R Z6970 u64 64),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4266 u20 20),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1254,(R Z5260 u103 103),Z1254,Z1254⟩,⟨(R u109 Z2121 109),(R Z6456 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2995 u124 124),Z7177,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z528,(R (R (R Z4766 u14 14) u72 72) u78 78),Z528,Z528⟩,⟨(R u60 Z1426 60),Z5645,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2283,(R Z6636 u44 44),Z2283,Z2283⟩,⟨Z3372,(R Z7631 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R Z772 u80 80),Z4932,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6062,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R Z2484 u80 80),Z6774,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3672,(R Z7786 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4074,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1083 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1862 104),Z6278,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u120 Z2773 120),Z6999,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4340 u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1335,(R Z5342 u20 20),Z1335,Z1335⟩,⟨Z2174,(R (R Z6490 u64 64) u88 88),Z2174,Z2174⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7273 u44 44),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z4802 u72 72),Z551,Z551⟩,⟨(R Z1463 u124 124),(R Z5727 u103 103),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2314 109),Z6676,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3493,(R (R Z7670 u44 44) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4986,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),(R Z6097 u64 64),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2521 113),Z6837,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3722,(R (R Z7831 u44 44) u64 64),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R (R Z5066 u14 14) u78 78),Z932,Z932⟩,⟨Z1753,Z6150,Z1753,Z1753⟩,⟨(R u113 Z2558 113),(R Z6880 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,(R (R Z4151 u14 14) u78 78),Z177,Z177⟩,⟨Z1154,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1154,Z1154⟩,⟨Z1957,Z6384,Z1957,Z1957⟩,⟨(R u120 (R u104 Z2872 104) 120),(R Z7100 u44 44),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4568,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R Z2214 u44 44),(R Z6544 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3207,(R (R Z7505 u44 44) u88 88),Z3207,Z3207⟩⟩,⟨⟨(R u16 Z577 16),(R Z4853 u72 72),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),Z5990,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2337 45),Z6720,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3572,(R Z7722 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z980,(R (R Z5089 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1812 u103 103),Z6198,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),(R Z6905 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4172 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1198 u88 88),(R Z5196 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2001 u40 40),Z6426,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2946,Z7143,Z2946,Z2946⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R (R Z4752 u14 14) u20 20) u72 72) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1407,Z5537,Z1407,Z1407⟩,⟨Z2238,Z6582,Z2238,Z2238⟩,⟨Z3320,(R (R Z7577 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4912 u14 14) u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z6030,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),Z6745,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3635,(R Z7758 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z3980 u14 14) u72 72) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,(R (R Z5108 u14 14) u78 78),Z1035,Z1035⟩,⟨(R u104 Z1850 104),(R Z6248 u88 88),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2713 113),(R (R Z6975 u44 44) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),(R Z4293 u20 20),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1287 93),(R Z5313 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R (R Z6466 u44 44) u88 88),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7227 u88 88),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z536,(R Z4774 u72 72),Z536,Z536⟩,⟨Z1440,Z5656,Z1440,Z1440⟩,⟨(R Z2291 u124 124),(R Z6648 u44 44),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3382,(R Z7643 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u16 Z782 16),(R Z4941 u20 20),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1582 93),(R Z6074 u44 44),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2507 113),Z6813,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3680,(R Z7796 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4123 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1107,Z1107⟩,⟨(R u45 Z1873 45),(R Z6292 u64 64),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2777,Z7007,Z2777,Z2777⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4374,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1345,(R Z5352 u20 20),Z1345,Z1345⟩,⟨Z2178,Z6498,Z2178,Z2178⟩,⟨(R u60 Z3061 60),Z7285,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z557,(R Z4814 u72 72),Z557,Z557⟩,⟨(R u29 Z1469 29),Z5942,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),Z6682,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3500,(R Z7680 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z883,(R Z5004 u103 103),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6106,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2525 49),(R Z6847 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3738,(R Z7841 u64 64),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3820,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z957 u20 20),(R (R (R Z5073 u14 14) u20 20) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1760,(R Z6166 u64 64),Z1760,Z1760⟩,⟨(R u49 Z2577 49),Z6887,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z187,(R (R Z4156 u14 14) u78 78),Z187,Z187⟩,⟨Z1161,(R (R Z5163 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1963 104),Z6396,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 (R u104 Z2880 104) 120),(R (R Z7111 u44 44) u88 88),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨Z475,(R Z4734 u72 72),Z475,Z475⟩,⟨Z1383,Z5448,Z1383,Z1383⟩,⟨Z2220,Z6552,Z2220,Z2220⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7524 u44 44),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,(R Z4874 u72 72),Z595,Z595⟩,⟨(R u93 Z1498 93),(R Z6002 u44 44),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2360 109),Z6725,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3585,(R Z7732 u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z985,(R (R Z5093 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1817 u103 103),Z6210,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),(R Z6952 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z247,(R Z4190 u20 20),Z247,Z247⟩,⟨Z1204,Z5213,Z1204,Z1204⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6434,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z2965,(R Z7154 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4756 u14 14) u72 72) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1411,(R Z5561 u103 103),Z1411,Z1411⟩,⟨Z2269,Z6590,Z2269,Z2269⟩,⟨Z3335,(R Z7612 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4916 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,Z6046,Z1553,Z1553⟩,⟨(R u109 Z2421 109),Z6753,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3644,(R Z7768 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4002 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1039,(R (R Z5115 u14 14) u78 78),Z1039,Z1039⟩,⟨Z1854,Z6258,Z1854,Z1854⟩,⟨Z2734,(R Z6979 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z309,Z4316,Z309,Z309⟩,⟨Z1307,(R (R Z5319 u20 20) u103 103),Z1307,Z1307⟩,⟨(R Z2157 u44 44),(R Z6474 u88 88),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 Z3011 63),Z7238,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨Z542,(R (R Z4787 u20 20) u72 72),Z542,Z542⟩,⟨Z1445,(R Z5664 u103 103),Z1445,Z1445⟩,⟨(R u45 Z2297 45),Z6658,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,(R (R Z7651 u64 64) u88 88),Z3422,Z3422⟩⟩,⟨⟨(R u16 Z786 16),Z4953,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R Z1604 u127 127),Z6082,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 Z2511 113),(R Z6823 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3688,(R Z7821 u44 44),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4130 u14 14) u78 78),Z141,Z141⟩,⟨Z1116,(R (R Z5138 u14 14) u78 78),Z1116,Z1116⟩,⟨(R u109 Z1917 109),(R Z6356 u88 88),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,(R Z7019 u44 44),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4388,Z356,Z356⟩,⟨Z1351,(R Z5358 u20 20),Z1351,Z1351⟩,⟨Z2183,Z6512,Z2183,Z2183⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7336 u44 44) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z561,(R (R Z4818 u72 72) u103 103),Z561,Z561⟩,⟨(R u29 Z1477 29),Z5960,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3506,(R (R Z7686 u64 64) u88 88),Z3506,Z3506⟩⟩,⟨⟨(R Z907 u20 20),(R Z5029 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6120,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2530 49),(R Z6855 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3759,(R Z7848 u64 64),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z924,(R (R Z5059 u14 14) u78 78),Z924,Z924⟩,⟨Z1723,Z6132,Z1723,Z1723⟩,⟨(R u113 Z2551 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z163,(R (R Z4140 u14 14) u78 78),Z163,Z163⟩,⟨(R Z1142 u88 88),(R (R Z5143 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1943,Z6366,Z1943,Z1943⟩,⟨(R u120 Z2817 120),Z7029,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z365,Z4416,Z365,Z365⟩,⟨Z1356,(R Z5401 u20 20),Z1356,Z1356⟩,⟨Z2188,Z6528,Z2188,Z2188⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7363 u44 44),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4827 u72 72),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1487 93),Z5974,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),(R Z6708 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3543,(R Z7696 u64 64),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R (R (R Z5078 u14 14) u20 20) u78 78),Z967,Z967⟩,⟨Z1770,Z6180,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z6894 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z4163 u14 14) u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1173,(R (R Z5173 u14 14) u78 78),Z1173,Z1173⟩,⟨Z1975,Z6408,Z1975,Z1975⟩,⟨(R u113 Z2921 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z489,(R Z4740 u72 72),Z489,Z489⟩,⟨Z1394,Z5492,Z1394,Z1394⟩,⟨Z2229,Z6564,Z2229,Z2229⟩,⟨(R u120 Z3305 120),(R (R Z7551 u44 44) u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z606,(R (R (R Z4905 u14 14) u20 20) u78 78),Z606,Z606⟩,⟨(R u29 Z1504 29),Z6012,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),(R Z6736 u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3613,(R Z7748 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3883,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,(R (R Z5100 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R (R Z2651 u20 20) u56 56),Z6961,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z273 u14 14),(R Z4258 u20 20),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5240,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2110 109),(R Z6450 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2991,(R Z7169 u64 64),Z2991,Z2991⟩⟩,⟨⟨Z519,(R (R (R Z4761 u14 14) u72 72) u78 78),Z519,Z519⟩,⟨(R u60 Z1417 60),Z5603,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2277,(R Z6630 u44 44),Z2277,Z2277⟩,⟨Z3353,Z7625,Z3353,Z3353⟩⟩,⟨⟨Z750,Z4924,Z750,Z750⟩,⟨(R u29 Z1565 29),(R Z6056 u88 88),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u104 Z2472 104),Z6768,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3654,(R Z7780 u44 44),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4060 u20 20),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R (R Z5120 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1859,Z6272,Z1859,Z1859⟩,⟨(R u120 Z2764 120),Z6990,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z325,Z4334,Z325,Z325⟩,⟨Z1329,(R (R Z5332 u20 20) u103 103),Z1329,Z1329⟩,⟨Z2170,(R Z6484 u88 88),Z2170,Z2170⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7250 u44 44),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z547,(R (R Z4794 u20 20) u72 72),Z547,Z547⟩,⟨Z1456,(R Z5717 u103 103),Z1456,Z1456⟩,⟨(R u45 Z2306 45),Z6668,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3488,(R (R Z7667 u44 44) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u16 Z797 16),(R Z4971 u103 103),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,Z6092,Z1645,Z1645⟩,⟨(R u113 Z2517 113),Z6830,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3718,(R Z7828 u44 44),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z928,(R (R Z5063 u14 14) u78 78),Z928,Z928⟩,⟨Z1735,(R Z6144 u44 44),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6875,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4147 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1146,(R (R Z5151 u14 14) u78 78),Z1146,Z1146⟩,⟨(R u104 Z1951 104),Z6378,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2868 120),(R Z7056 u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4492,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,(R Z5423 u103 103),Z1360,Z1360⟩,⟨(R Z2210 u44 44),Z6536,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3195,Z7390,Z3195,Z3195⟩⟩,⟨⟨(R u16 Z571 16),(R Z4849 u72 72),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1491 93),(R Z5982 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2332 45),Z6714,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3551,(R Z7712 u44 44),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R (R (R Z5083 u14 14) u20 20) u78 78),Z971,Z971⟩,⟨Z1788,Z6192,Z1788,Z1788⟩,⟨(R u113 Z2602 113),Z6899,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4168 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1195 u88 88),(R (R Z5185 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,Z6416,Z1995,Z1995⟩,⟨(R u113 Z2934 113),Z7134,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z501,(R Z4746 u72 72),Z501,Z501⟩,⟨Z1401,(R Z5524 u103 103),Z1401,Z1401⟩,⟨Z2235,(R Z6576 u44 44),Z2235,Z2235⟩,⟨Z3317,(R (R Z7571 u44 44) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4909 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z6024,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6741 u44 44),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3620,(R Z7752 u44 44),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3974 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1029,(R (R Z5105 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1847,Z6242,Z1847,Z1847⟩,⟨(R Z2678 u124 124),(R Z6971 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4272 u20 20),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 Z1255 29),Z5263,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),(R Z6458 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2996 u124 124),(R Z7181 u44 44),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z529,(R (R Z4768 u20 20) u72 72),Z529,Z529⟩,⟨(R u60 Z1429 60),Z5653,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2286,(R Z6638 u44 44),Z2286,Z2286⟩,⟨Z3373,(R (R Z7636 u44 44) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z773 u80 80),Z4935,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6064,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2497 49),Z6801,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3674,Z7789,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4114,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1088 93),(R (R Z5127 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u104 Z1863 104),Z6280,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 Z2774 120),(R Z7000 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4350,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1336,(R Z5345 u20 20),Z1336,Z1336⟩,⟨Z2175,(R (R Z6492 u64 64) u88 88),Z2175,Z2175⟩,⟨(R Z3051 u127 127),(R Z7275 u44 44),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z554,(R Z4803 u72 72),Z554,Z554⟩,⟨(R Z1464 u124 124),Z5736,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3495,(R (R Z7671 u44 44) u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4991,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6098 u64 64),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2522,(R Z6838 u64 64),Z2522,Z2522⟩,⟨Z3733,(R (R Z7832 u44 44) u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,(R (R Z5067 u14 14) u78 78),Z933,Z933⟩,⟨Z1755,Z6154,Z1755,Z1755⟩,⟨Z2574,Z6881,Z2574,Z2574⟩⟩,⟨⟨Z181,(R (R Z4152 u14 14) u78 78),Z181,Z181⟩,⟨Z1155,(R (R Z5158 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1960,Z6386,Z1960,Z1960⟩,⟨(R u120 (R u104 Z2874 104) 120),(R Z7106 u64 64),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4666,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5438,Z1374,Z1374⟩,⟨Z2215,Z6546,Z2215,Z2215⟩,⟨Z3208,(R Z7507 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z579,(R Z4854 u72 72),Z579,Z579⟩,⟨(R u93 Z1495 93),Z5992,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2356 109),Z6721,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3574,Z7725,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R (R Z5090 u14 14) u78 78),Z982,Z982⟩,⟨(R Z1813 u103 103),Z6200,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6930,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4182 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1199 u88 88),(R Z5197 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2002 u40 40),Z6428,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z2958 60),(R Z7144 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4753 u14 14) u72 72) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1408,Z5549,Z1408,Z1408⟩,⟨Z2239,Z6584,Z2239,Z2239⟩,⟨Z3325,(R Z7581 u44 44),Z3325,Z3325⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4913 u14 14) u78 78) u103 103),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1533 93),Z6034,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6746,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3639,Z7761,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3988 u20 20) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1036 u88 88),(R (R Z5109 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z1851 104),Z6252,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2719 113),(R Z6976 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4306 u20 20),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),(R Z5314 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2145,(R (R Z6468 u44 44) u88 88),Z2145,Z2145⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7231 u44 44) u88 88),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z538,(R Z4782 u72 72),Z538,Z538⟩,⟨Z1441,Z5657,Z1441,Z1441⟩,⟨(R Z2292 u124 124),(R (R Z6652 u44 44) u64 64),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3384,(R (R Z7645 u44 44) u88 88),Z3384,Z3384⟩⟩,⟨⟨(R u16 Z783 16),(R Z4942 u20 20),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1590 93),(R Z6076 u44 44),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),(R Z6819 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3682,(R Z7818 u44 44),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4124 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z5132 u14 14) u78 78),Z1108,Z1108⟩,⟨(R u45 Z1886 45),Z6350,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2779,(R Z7008 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R Z352 u103 103),Z4375,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1347,(R Z5353 u20 20),Z1347,Z1347⟩,⟨Z2179,Z6500,Z2179,Z2179⟩,⟨(R u60 Z3067 60),(R Z7286 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z558,(R Z4815 u72 72),Z558,Z558⟩,⟨(R u29 Z1473 29),Z5954,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),Z6684,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,(R Z7683 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z904 u20 20),Z5005,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6108,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2526 49),(R Z6849 u44 44),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3739,(R Z7842 u64 64),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3821,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z958 u20 20),(R (R (R Z5074 u14 14) u20 20) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1761,(R Z6168 u64 64),Z1761,Z1761⟩,⟨(R u49 Z2578 49),Z6888,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z188 u72 72),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1165,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1165,Z1165⟩,⟨(R u104 Z1966 104),(R Z6398 u64 64),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7112 u88 88),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R Z482 u14 14),(R (R Z4735 u20 20) u72 72),(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1384,Z5459,Z1384,Z1384⟩,⟨Z2222,Z6554,Z2222,Z2222⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7532 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z599,(R (R Z4878 u72 72) u103 103),Z599,Z599⟩,⟨(R u93 Z1499 93),(R Z6004 u44 44),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2361 109),Z6726,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3589,(R Z7734 u44 44),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5094 u14 14) u78 78) u103 103),Z986,Z986⟩,⟨Z1818,Z6212,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6954,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,Z4194,Z263,Z263⟩,⟨Z1209,Z5223,Z1209,Z1209⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6436,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z2978,(R Z7155 u44 44),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (R (R Z4757 u14 14) u72 72) u78 78),Z512,Z512⟩,⟨Z1412,(R Z5564 u103 103),Z1412,Z1412⟩,⟨Z2270,Z6592,Z2270,Z2270⟩,⟨Z3339,(R Z7613 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4919 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),Z6048,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6754,Z2435,Z2435⟩,⟨Z3645,(R Z7776 u44 44),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4050 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1040 u88 88),(R (R Z5116 u14 14) u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1855 104),Z6260,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2754,(R (R Z6981 u64 64) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z310,Z4318,Z310,Z310⟩,⟨Z1321,(R Z5322 u20 20),Z1321,Z1321⟩,⟨(R Z2159 u44 44),(R Z6476 u88 88),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3018 63),Z7239,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z543,(R (R Z4788 u20 20) u72 72),Z543,Z543⟩,⟨Z1447,Z5666,Z1447,Z1447⟩,⟨(R u45 Z2298 45),Z6660,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3427,(R (R Z7653 u44 44) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u16 Z787 16),(R Z4958 u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,Z6084,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z6824 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3708,(R (R Z7822 u44 44) u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z150,(R (R Z4132 u14 14) u78 78),Z150,Z150⟩,⟨Z1119,(R (R Z5139 u14 14) u78 78),Z1119,Z1119⟩,⟨(R Z1920 u103 103),Z6358,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u63 Z2801 63),(R Z7020 u44 44),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R u16 Z358 16),(R Z4392 u103 103),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1352,(R Z5375 u20 20),Z1352,Z1352⟩,⟨Z2184,Z6514,Z2184,Z2184⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7341 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z562,(R Z4819 u72 72),Z562,Z562⟩,⟨(R (R u29 Z1483 29) u61 61),Z5962,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z6696,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3527,(R (R Z7687 u64 64) u88 88),Z3527,Z3527⟩⟩,⟨⟨Z920,(R Z5030 u103 103),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6122 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2531 49),(R Z6863 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3762,Z7849,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34563 ok34563)
