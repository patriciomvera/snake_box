import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s36895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 210015244697710) (lf 17181016076) (lf 57349)) (node (lf 1269899) (lf 878300894658461736) (lf 8781532981377116962864) (lf 1269899)) (node (lf 106115288604825) (lf 9371765736944066543656) (lf 106115288604825) (lf 106115288604825)) (node (lf 1761493) (lf 1107970730551590934) (lf 1761493) (lf 1761493))) (node (node (lf 1122313) (lf 3326245) (lf 17181081620) (lf 1122313)) (node (lf 8486322024707295297670) (lf 918834390481076278) (lf 9003056057440805912656) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 7084369475098456277038) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248821457) (lf 1130538757541249062) (lf 17248821457) (lf 17248821457))) (node (node (lf 3154255887) (lf 3318163) (lf 91270471270436) (lf 3154255887)) (node (lf 61026049777679) (lf 117657408552976) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638012103) (lf 738675560167014408) (lf 15638012103) (lf 15638012103)) (node (lf 9076870068535266164902) (lf 1107994370387132486) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 83418980840614172431630340) (lf 878301992559493136) (lf 17181769832) (lf 83418980840614172431630340)) (node (lf 103915996881045) (lf 9371864807339775852568) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 828747553117241358) (lf 5436448785) (lf 5436448785)) (node (lf 9224480056519836713138) (lf 108860778528776) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1335435) (lf 141304291655872) (lf 108861181181966) (lf 1335435)) (node (lf 19193643030) (lf 12215148598) (lf 1153052358302613552) (lf 19193643030)) (node (lf 1564827) (lf 109962840309806) (lf 1564827) (lf 1564827)) (node (lf 761931) (lf 16846028880) (lf 761931) (lf 761931))) (node (node (lf 110510650499207) (lf 3211577) (lf 1153051256911921172) (lf 110510650499207)) (node (lf 57728185999397) (lf 1144021520621748288) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 8265105211006091182126) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1130534360165761072) (lf 1990891) (lf 1990891))) (node (node (lf 9346855575561) (lf 3342697) (lf 114360350015526) (lf 9346855575561)) (node (lf 7010555477762724118670) (lf 6198808653873847435288) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 614411) (lf 1062934733338279944) (lf 614411) (lf 614411)) (node (lf 1941613) (lf 1130533264412213352) (lf 1941613) (lf 1941613))) (node (node (lf 7822230220957683957892) (lf 13087473688) (lf 1153012775078117412) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 116558702215196) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709085524113) (lf 140754333843470) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975260727) (lf 7305658325498614562824) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 9076536752677232869390) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 15033720928) (lf 1153049060304551992) (lf 88255274414891845003001860)) (node (lf 12953559221) (lf 112162400469046) (lf 12953559221) (lf 12953559221)) (node (lf 9224371956932425629850) (lf 828752501791981604) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 7379454317793767399556) (lf 3195205) (lf 7231862349700968775702) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 1008922877850550356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630279) (lf 7527136373262611120182) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 1130534360702631992) (lf 6778560549) (lf 6778560549))) (node (node (lf 97316511015049) (lf 3277175) (lf 17181311024) (lf 97316511015049)) (node (lf 4362477585) (lf 109961363914776) (lf 4362477585) (lf 4362477585)) (node (lf 114912724082885) (lf 747682759690207244) (lf 114912724082885) (lf 114912724082885)) (node (lf 909359) (lf 140753461534830) (lf 909359) (lf 909359))) (node (node (lf 100615582834823) (lf 954846689523949592) (lf 8781541981979301953572) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 7822320292945868685340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 1130531059751780372) (lf 46734814781461) (lf 46734814781461)) (node (lf 140204310323415) (lf 8707691939896383438856) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 2617368583) (lf 3375389) (lf 1153052356020912142) (lf 2617368583)) (node (lf 88858040197222780681601030) (lf 864790088998453300) (lf 1153051260133146692) (lf 88858040197222780681601030)) (node (lf 12953575599) (lf 116561923440716) (lf 12953575599) (lf 12953575599)) (node (lf 14832803997) (lf 1130504672680280102) (lf 14832803997) (lf 14832803997))) (node (node (lf 9887797112474236461060) (lf 3457359) (lf 7305793441184017317910) (lf 9887797112474236461060)) (node (lf 8560118009301034107016) (lf 6641530507245635469328) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729796874311) (lf 8265096213702441074752) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1098986071620747332) (lf 7047274535) (lf 7047274535))) (node (node (lf 10109185075051545919507) (lf 3473791) (lf 114362497499206) (lf 10109185075051545919507)) (node (lf 16308953267) (lf 8264952076524132401176) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898083468) (lf 1130537656284774412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449747505) (lf 9002677715489687502856) (lf 7449747505) (lf 7449747505))) (node (node (lf 1261038683667218452) (lf 864776894858919964) (lf 1153022670817132582) (lf 1261038683667218452)) (node (lf 106115288719541) (lf 6715398561528040243240) (lf 106115288719541) (lf 106115288719541)) (node (lf 65426780905495) (lf 1130500273559961622) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 9076842994153359736840) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 155659) (lf 141304358953199) (lf 8707908114877520871436) (lf 155659)) (node (lf 1279072875734867988) (lf 900812289283219496) (lf 8707755012281399296048) (lf 1279072875734867988)) (node (lf 7084382990303170461848) (lf 7822320299542938452008) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1761481) (lf 16845668388) (lf 1761481) (lf 1761481))) (node (node (lf 22541666230281) (lf 3260711) (lf 1153022669609173012) (lf 22541666230281)) (node (lf 22542605918217) (lf 963877534855512118) (lf 1153051260938453072) (lf 22542605918217)) (node (lf 9445602264933595545776) (lf 8264961095818015064110) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 942183) (lf 1130504673351368752) (lf 942183) (lf 942183))) (node (node (lf 122891) (lf 3473761) (lf 108862657576996) (lf 122891)) (node (lf 91277957943850287122137102) (lf 7379481334988652527632) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128107132035269) (lf 792718755695558664) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1044949473161969744) (lf 15638257865) (lf 15638257865))) (node (node (lf 117108525670547) (lf 918841536031588368) (lf 17181802604) (lf 117108525670547)) (node (lf 9002857885867424759956) (lf 92369446043676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 794705) (lf 891797947900542990) (lf 794705) (lf 794705)) (node (lf 7852564565) (lf 130851011411976) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 130851414065166) (lf 7158066364012550996100)) (node (lf 303139) (lf 13087801408) (lf 7674728341350577111096) (lf 303139)) (node (lf 2056371) (lf 123156980039726) (lf 2056371) (lf 2056371)) (node (lf 1810635) (lf 16846258284) (lf 1810635) (lf 1810635))) (node (node (lf 110510650499205) (lf 3391803) (lf 96767089967126) (lf 110510650499205)) (node (lf 57727649128457) (lf 963880277192015939) (lf 57727649128457) (lf 57727649128457)) (node (lf 55531042086981) (lf 7527091336166825705524) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990819) (lf 140749300785200) (lf 1990819) (lf 1990819))) (node (node (lf 44531361898505) (lf 3457393) (lf 134151559610406) (lf 44531361898505)) (node (lf 8781505959783715618958) (lf 7526974227183351070744) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 1130537656016338952) (lf 1679437) (lf 1679437)) (node (lf 7315693645) (lf 1130537662458789992) (lf 7315693645) (lf 7315693645))) (node (node (lf 3691192343) (lf 810731500307120152) (lf 8707655926492527198244) (lf 3691192343)) (node (lf 105015777091735) (lf 6641611578635998052380) (lf 105015777091735) (lf 105015777091735)) (node (lf 123159329702032) (lf 738675560972320788) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798732086116386390102) (lf 6789194527430081380360) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 10000375941) (lf 3178765) (lf 9076545759876487626766) (lf 10000375941)) (node (lf 125906229436549) (lf 17047249022) (lf 7674737355146901635140) (lf 125906229436549)) (node (lf 1564735) (lf 139650191573046) (lf 1564735) (lf 1564735)) (node (lf 794717) (lf 1130512369127571492) (lf 794717) (lf 794717))) (node (node (lf 9597722763) (lf 3342661) (lf 9076536757075279380502) (lf 9597722763)) (node (lf 101716168319113) (lf 1144031964036055126) (lf 101716168319113) (lf 101716168319113)) (node (lf 6912925767) (lf 9371846809433940754486) (lf 6912925767) (lf 6912925767)) (node (lf 15638241445) (lf 140749837656120) (lf 15638241445) (lf 15638241445))) (node (node (lf 114908697043081) (lf 3219847) (lf 127555697705016) (lf 114908697043081)) (node (lf 106114751733905) (lf 123155503644696) (lf 106114751733905) (lf 106114751733905)) (node (lf 121510062301381) (lf 882790748511567884) (lf 121510062301381) (lf 121510062301381)) (node (lf 140203773452463) (lf 5460866824533992112136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 819738705199775878) (lf 1008913529116033048) (lf 1153049058962374692) (lf 819738705199775878)) (node (lf 31339772813337) (lf 9371864809538799108124) (lf 31339772813337) (lf 31339772813337)) (node (lf 12544200348022960848916) (lf 1130534358286712852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896681) (lf 9076680864566774104072) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 4765048839) (lf 3522845) (lf 1153003977911222292) (lf 4765048839)) (node (lf 88859811120685952352403462) (lf 900827139937992756) (lf 8781587036667273412678) (lf 88859811120685952352403462)) (node (lf 17114325167) (lf 117661971955796) (lf 17114325167) (lf 17114325167)) (node (lf 17114587351) (lf 1130512369261789222) (lf 17114587351) (lf 17114587351))) (node (node (lf 86321394720901) (lf 3391829) (lf 7674737329858134196246) (lf 86321394720901)) (node (lf 10994736874783047434250) (lf 6641584550441164013584) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 44535120437257) (lf 8265060189303468556360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 140750642962500) (lf 7986798631) (lf 7986798631))) (node (node (lf 14161207443) (lf 98966985793588) (lf 134153707094086) (lf 14161207443)) (node (lf 64325255864371) (lf 7527091320773662916632) (lf 64325255864371) (lf 64325255864371)) (node (lf 7449698375) (lf 140754333827084) (lf 7449698375) (lf 7449698375)) (node (lf 7047094321) (lf 6124994647185017716744) (lf 7047094321) (lf 7047094321))) (node (node (lf 101715094462613) (lf 918820090991370268) (lf 1153049059096592422) (lf 101715094462613)) (node (lf 106115288719529) (lf 8264925063722461151272) (lf 106115288719529) (lf 106115288719529)) (node (lf 14430134471) (lf 1130511268676403222) (lf 14430134471) (lf 14430134471)) (node (lf 2105529) (lf 78074720927756) (lf 2105529) (lf 2105529))))) (node (node (node (node (lf 1204357) (lf 9445881521099734106302) (lf 6124994650483552600078) (lf 1204357)) (node (lf 846763051944411276) (lf 954870334661230632) (lf 8707800048277673082928) (lf 846763051944411276)) (node (lf 1414164371881738282) (lf 7822338313941447966760) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15101239449) (lf 16845766704) (lf 15101239449) (lf 15101239449))) (node (node (lf 79790579942186610048679940) (lf 3326251) (lf 8707745989688981749780) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 900827140743299136) (lf 1153052362060709992) (lf 57727649128487)) (node (lf 1153027620096901296) (lf 8265006131814288850990) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1925349) (lf 1130512369932877872) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3162467) (lf 130852890460196) (lf 96216999387271)) (node (lf 105015240155303) (lf 9371729694952907980816) (lf 105015240155303) (lf 105015240155303)) (node (lf 128106595131529) (lf 882790748243132424) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 1071971070926241872) (lf 15638012073) (lf 15638012073))) (node (node (lf 99516071190661) (lf 1144021517400522768) (lf 17181868148) (lf 99516071190661)) (node (lf 1499191) (lf 7822176177757792567324) (lf 1499191) (lf 1499191)) (node (lf 6510223437) (lf 1044920335231418382) (lf 6510223437) (lf 6510223437)) (node (lf 16443662549) (lf 6125057697579801018376) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 6125057700878335901710) (lf 2483101701)) (node (lf 1351843) (lf 13691543628) (lf 8707755016679445807160) (lf 1351843)) (node (lf 9224227824150015983770) (lf 109963242962996) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827019) (lf 16846323828) (lf 1827019) (lf 1827019))) (node (node (lf 110511187435657) (lf 3375425) (lf 114359276273686) (lf 110511187435657)) (node (lf 101716168335525) (lf 954875276826345539) (lf 101716168335525) (lf 101716168335525)) (node (lf 97926681115943859833552900) (lf 7822320306140008218676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 891813891691561016) (lf 7852597349) (lf 7852597349))) (node (node (lf 44533509398541) (lf 3506547) (lf 107763951239216) (lf 44533509398541)) (node (lf 26941189333009) (lf 7084306412609045069848) (lf 26941189333009) (lf 26941189333009)) (node (lf 44535388872717) (lf 1130481581190922252) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233612) (lf 1071986464089030764) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 5838659603) (lf 878301993096364056) (lf 8560118002699601379364) (lf 5838659603)) (node (lf 100617327796375) (lf 8264952078723155656732) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430150867) (lf 1130504671472320532) (lf 14430150867) (lf 14430150867)) (node (lf 16577880247) (lf 8560081958509419560968) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 7674737325460087685134) (lf 13221666949)) (node (lf 8412526037914533249156) (lf 900815593925050414) (lf 8560226106682844512324) (lf 8412526037914533249156)) (node (lf 8523358271) (lf 117660629778496) (lf 8523358271) (lf 8523358271)) (node (lf 6241820701) (lf 1071946881670430756) (lf 6241820701) (lf 6241820701))) (node (node (lf 7453250302387237781643) (lf 3375433) (lf 8707610882799672016918) (lf 7453250302387237781643)) (node (lf 128105521225897) (lf 6198790635077291409424) (lf 128105521225897) (lf 128105521225897)) (node (lf 963880284776317062) (lf 9371909859828724056118) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547845) (lf 936856485035114564) (lf 16443547845) (lf 16443547845))) (node (node (lf 936828446616682632) (lf 3441021) (lf 135252279214136) (lf 936828446616682632)) (node (lf 105564995960976) (lf 7527055291976643887128) (lf 105564995960976) (lf 105564995960976)) (node (lf 130306155323533) (lf 1130517865075179532) (lf 130306155323533) (lf 130306155323533)) (node (lf 139654017663150) (lf 81372987424776) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 963870386017198214) (lf 878294296783290396) (lf 8560081975002093977638) (lf 963870386017198214)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 14832803989) (lf 140747891441684) (lf 14832803989) (lf 14832803989)) (node (lf 17249001657) (lf 1153030365385375752) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 13355786375) (lf 3473695) (lf 101165002326036) (lf 13355786375)) (node (lf 127005875314855) (lf 963869282075697204) (lf 9003056051943247773766) (lf 127005875314855)) (node (lf 1441187619047702584) (lf 139652339056726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802128) (lf 1130531060959739942) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 702640716170477700) (lf 3424599) (lf 8560226081394077073430) (lf 702640716170477700)) (node (lf 1433647) (lf 7822176171160722800656) (lf 1433647) (lf 1433647)) (node (lf 12101532530700077023240) (lf 698134917183275016) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257863) (lf 1044943975603830854) (lf 15638257863) (lf 15638257863))) (node (node (lf 29139004465171) (lf 10939924496) (lf 129756331606096) (lf 29139004465171)) (node (lf 64324987297813) (lf 7822284261949826400280) (lf 64324987297813) (lf 64324987297813)) (node (lf 1504262754050588742) (lf 1130485979371716622) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 1657384043480219696) (lf 8559964864919107715080) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 12416393367) (lf 954870333855924252) (lf 8560118009296671146032) (lf 12416393367)) (node (lf 12416639145) (lf 7822230227550390878248) (lf 12416639145) (lf 12416639145)) (node (lf 16577650887) (lf 1130517865746268182) (lf 16577650887) (lf 16577650887)) (node (lf 2056435) (lf 91268860657676) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1204359) (lf 17249067233) (lf 91268994875406) (lf 1204359)) (node (lf 8117414155484147122316) (lf 13087653934) (lf 8781695110963702595632) (lf 8117414155484147122316)) (node (lf 1548443) (lf 9371954888128416448552) (lf 1548443) (lf 1548443)) (node (lf 1843401) (lf 16845930564) (lf 1843401) (lf 1843401))) (node (node (lf 79791760605869320014209030) (lf 3424565) (lf 8707800032884510294036) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 954870336271843392) (lf 31339370061861) (lf 31339370061861)) (node (lf 614467) (lf 9371846805035894243374) (lf 614467) (lf 614467)) (node (lf 1925351) (lf 1130531061630828592) (lf 1925351) (lf 1925351))) (node (node (lf 95667176464522) (lf 3178857) (lf 96768163708966) (lf 95667176464522)) (node (lf 131403519221903) (lf 8264961079325340647440) (lf 131403519221903) (lf 131403519221903)) (node (lf 15638012041) (lf 936833943771676680) (lf 15638012041) (lf 15638012041)) (node (lf 15906726059) (lf 1107999867945271376) (lf 15906726059) (lf 15906726059))) (node (node (lf 6641530511650192507012) (lf 756694357796782104) (lf 7305658340891777351716) (lf 6641530511650192507012)) (node (lf 65424767508503) (lf 100066027552796) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510223377) (lf 1071941932995690510) (lf 6510223377) (lf 6510223377)) (node (lf 16443416757) (lf 8707601867903835865096) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 7305649321597894688782) (lf 4630618117)) (node (lf 1351717) (lf 14228676692) (lf 8781587028970692018232) (lf 1351717)) (node (lf 532541) (lf 123157382692916) (lf 532541) (lf 532541)) (node (lf 2056403) (lf 2097403) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3506497) (lf 135249997512726) (lf 7379382255801213173892)) (node (lf 97318121824393) (lf 1008918477656555596) (lf 97318121824393) (lf 97318121824393)) (node (lf 7822338331541218279556) (lf 8265060178308352278580) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1044936279022436408) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090457605734408) (lf 3309941) (lf 129754184122416) (lf 10035389090457605734408)) (node (lf 3288719377) (lf 95667712540696) (lf 3288719377) (lf 3288719377)) (node (lf 100344827939109294114947140) (lf 1130485979237498892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 140754334613612) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 900827138058944536) (lf 7305793448880598712356) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 7527136358968959959068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 1130512368053829652) (lf 16309182611) (lf 16309182611)) (node (lf 16577781943) (lf 7231952413996934955016) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1543577607) (lf 3162391) (lf 8707908115977032499214) (lf 1543577607)) (node (lf 25841275035655) (lf 1144021519413788718) (lf 1153035866970128452) (lf 25841275035655)) (node (lf 516143) (lf 116561655005256) (lf 516143) (lf 516143)) (node (lf 15101305045) (lf 140748495478820) (lf 15101305045) (lf 15101305045))) (node (node (lf 15944059559941) (lf 3457357) (lf 1153018271696814102) (lf 15944059559941)) (node (lf 8560118009301034123428) (lf 7084234350616960499728) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 7896125303430559924288) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1062957274601717828) (lf 1892455) (lf 1892455))) (node (node (lf 936845489248239752) (lf 3359103) (lf 127556503011396) (lf 936845489248239752)) (node (lf 12282405043) (lf 7084360455804573614104) (lf 12282405043) (lf 12282405043)) (node (lf 8117504253868195217548) (lf 1130533258238197772) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449976913) (lf 7305577260705321746440) (lf 7449976913) (lf 7449976913))) (node (node (lf 31337759301653) (lf 810737553593761820) (lf 1153018272770555942) (lf 31337759301653)) (node (lf 11511056563710617616424) (lf 116559507521576) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 9003002017000365523092) (lf 738675561106538518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17248985321) (lf 9076734907762302648328) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 11208417415) (lf 3195173) (lf 127553281785876) (lf 11208417415)) (node (lf 6715398561535624495238) (lf 864791194952532022) (lf 1153052359779008582) (lf 6715398561535624495238)) (node (lf 106115691389105) (lf 7379508373079091216430) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425))) (node (node (lf 918820095354028164) (lf 3440987) (lf 1153049058022850582) (lf 918820095354028164)) (node (lf 26941189316623) (lf 105562780467216) (lf 26941189316623) (lf 26941189316623)) (node (lf 110514274869385) (lf 1130484879457419272) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911015) (lf 1071965573368102982) (lf 16040911015) (lf 16040911015))) (node (node (lf 46731190542357) (lf 783705504496336912) (lf 17181573200) (lf 46731190542357)) (node (lf 99517816152213) (lf 7896107267041817853976) (lf 99517816152213) (lf 99517816152213)) (node (lf 1712209) (lf 747682759824424974) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 91268592222216) (lf 16577896691) (lf 16577896691))) (node (node (lf 12416393353) (lf 11275624488) (lf 7305793455477668479024) (lf 12416393353)) (node (lf 12953526453) (lf 7527091329569755938856) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 1071941933532561430) (lf 135804116066455) (lf 135804116066455)) (node (lf 208914994659388) (lf 114358605185036) (lf 208914994659388) (lf 208914994659388)))))) (node (node (node (node (node (lf 155653) (lf 210015244697662) (lf 7305649320498383061004) (lf 155653)) (node (lf 1286173) (lf 819747494782369827) (lf 1153029268558086192) (lf 1286173)) (node (lf 12953526441) (lf 7379562412976084877352) (lf 12953526441) (lf 12953526441)) (node (lf 14430150809) (lf 1130538756467507222) (lf 14430150809) (lf 14430150809))) (node (node (lf 13745036271623) (lf 3162407) (lf 7305649324896429572116) (lf 13745036271623)) (node (lf 1384489) (lf 954863182198366262) (lf 9076843033735778336848) (lf 1384489)) (node (lf 141300197728433) (lf 7379517380278345973806) (lf 141300197728433) (lf 141300197728433)) (node (lf 1153045214564942032) (lf 140748629696550) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 139279) (lf 3375457) (lf 96768029491236) (lf 139279)) (node (lf 91276186993368266130636814) (lf 123154966773776) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 13490512009) (lf 1130493675550572552) (lf 13490512009) (lf 13490512009)) (node (lf 1908841) (lf 1130538759688732742) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657363) (lf 878307490117713936) (lf 130857722298476) (lf 86321931657363)) (node (lf 134702322458773) (lf 8265096191712208519192) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 1130504671069667342) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 114358336749576) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597579) (lf 3162371) (lf 114358739402766) (lf 1597579)) (node (lf 19193643022) (lf 13087719478) (lf 1153055656837546032) (lf 19193643022)) (node (lf 2056383) (lf 112161863598126) (lf 2056383) (lf 2056383)) (node (lf 680011) (lf 15570526312) (lf 680011) (lf 680011))) (node (node (lf 110512261111943) (lf 3277113) (lf 1153052356423565332) (lf 110512261111943)) (node (lf 57727112224777) (lf 918844288233209928) (lf 57727112224777) (lf 57727112224777)) (node (lf 1728707) (lf 9371909855430677545006) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 1130537658700693552) (lf 1925315) (lf 1925315))) (node (node (lf 26939175854093) (lf 3285391) (lf 127554489745446) (lf 26939175854093)) (node (lf 8781505959783715651750) (lf 85772107743256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15772262603) (lf 1130533257969762312) (lf 15772262603) (lf 15772262603)) (node (lf 893035) (lf 1071984265065775208) (lf 893035) (lf 893035))) (node (node (lf 7822230220957885309060) (lf 783715955561054232) (lf 6789194542823244169252) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 117658213859356) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159329734856) (lf 1130485979774369812) (lf 123159329734856) (lf 123159329734856)) (node (lf 65428660084791) (lf 8560036922513145774088) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 1153011674090078222) (lf 10000343173)) (node (lf 99517145063557) (lf 15033172035) (lf 8781713129760258621496) (lf 99517145063557)) (node (lf 12953559197) (lf 116560447045686) (lf 12953559197) (lf 12953559197)) (node (lf 1810525) (lf 1130504672546062372) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3227973) (lf 7305649325995941199894) (lf 1138699)) (node (lf 101716705222821) (lf 1144030864524427348) (lf 101716705222821) (lf 101716705222821)) (node (lf 5839069255) (lf 7896071254737473241142) (lf 5839069255) (lf 5839069255)) (node (lf 15906709733) (lf 1098979474550980664) (lf 15906709733) (lf 15906709733))) (node (node (lf 114908697059465) (lf 3342711) (lf 107764488110136) (lf 114908697059465)) (node (lf 106114751783081) (lf 112160387203096) (lf 106114751783081) (lf 106114751783081)) (node (lf 130306155323595) (lf 1130494775330652172) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960495) (lf 140754334629998) (lf 7449960495) (lf 7449960495))) (node (node (lf 118209782161559) (lf 954870333587488792) (lf 1153030367264423972) (lf 118209782161559)) (node (lf 1515577) (lf 7822338307344378200092) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 1062934734143586324) (lf 64327135158293) (lf 64327135158293)) (node (lf 140204310192311) (lf 1153022668803866632) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 82473304375316) (lf 4764852231)) (node (lf 88859811120685952419553314) (lf 878307492533633076) (lf 1153052359644790852) (lf 88859811120685952419553314)) (node (lf 17114341567) (lf 117661435084876) (lf 17114341567) (lf 17114341567)) (node (lf 14832738461) (lf 882796796832153638) (lf 14832738461) (lf 14832738461))) (node (node (lf 86321394720907) (lf 3490127) (lf 7674728322658879438870) (lf 86321394720907)) (node (lf 1400875) (lf 7822122127965194256400) (lf 1400875) (lf 1400875)) (node (lf 44535120453641) (lf 9371900858127027437632) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 1130537660042870852) (lf 7986864231) (lf 7986864231))) (node (node (lf 10134659219) (lf 3506559) (lf 127556637229126) (lf 10134659219)) (node (lf 16308920467) (lf 9371756720948718764056) (lf 16308920467) (lf 16308920467)) (node (lf 7449747527) (lf 1107970729880502284) (lf 7449747527) (lf 7449747527)) (node (lf 7315726417) (lf 9076464691784659927048) (lf 7315726417) (lf 7315726417))) (node (node (lf 1261038683667218440) (lf 878307490923020316) (lf 8707800042780114944038) (lf 1261038683667218440)) (node (lf 101717107974313) (lf 7379481348182792060968) (lf 101717107974313) (lf 101717107974313)) (node (lf 1540295949585891398) (lf 828747553654112278) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2007225) (lf 1153049057083326472) (lf 2007225) (lf 2007225))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304358953151) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 1279072875734867980) (lf 900827139132686376) (lf 8781541988576371720240) (lf 1279072875734867980)) (node (lf 516157) (lf 7896107275837910876200) (lf 516157) (lf 516157)) (node (lf 1761433) (lf 11141341222) (lf 1761433) (lf 1761433))) (node (node (lf 40133852274697) (lf 3309863) (lf 7305793440084505690132) (lf 40133852274697)) (node (lf 57727112241189) (lf 1008906383028650038) (lf 1153052360450097232) (lf 57727112241189)) (node (lf 1153027620231151800) (lf 9371765740242601426990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843843) (lf 882802294390292528) (lf 843843) (lf 843843))) (node (node (lf 122887) (lf 3490145) (lf 114360215797796) (lf 122887)) (node (lf 97318524510375) (lf 7527055287578597376016) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912455598217) (lf 1130500272620437512) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 1130531063778312272) (lf 15638257833) (lf 15638257833))) (node (node (lf 86321931657349) (lf 963877532305375248) (lf 135255903092846) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 6420223628153316507676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510223377) (lf 1130512367651176462) (lf 6510223377) (lf 6510223377)) (node (lf 7852564533) (lf 134149546344456) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1089541) (lf 3260675) (lf 134149948997646) (lf 1089541)) (node (lf 319523) (lf 13422362659) (lf 8560172056890246201400) (lf 319523)) (node (lf 1400987) (lf 139649654702126) (lf 1400987) (lf 1400987)) (node (lf 2056413) (lf 15973179502) (lf 2056413) (lf 2056413))) (node (node (lf 92919001325701) (lf 3506491) (lf 101165136543766) (lf 92919001325701)) (node (lf 57728185999369) (lf 963880284506996808) (lf 57728185999369) (lf 57728185999369)) (node (lf 46734412128261) (lf 7896026217641687826484) (lf 46734412128261) (lf 46734412128261)) (node (lf 8929278100447367282850) (lf 140754334122032) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 44533509398543) (lf 3482023) (lf 135251071254566) (lf 44533509398543)) (node (lf 8781505959233624260750) (lf 8264843990133075312664) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 42336231399437) (lf 1130538755527983112) (lf 42336231399437) (lf 42336231399437)) (node (lf 893005) (lf 1108013062084804712) (lf 893005) (lf 893005))) (node (node (lf 5838675991) (lf 878300893584719896) (lf 1153018272636338212) (lf 5838675991)) (node (lf 135802505339063) (lf 7895990175650529263644) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839167571) (lf 1130493676355878932) (lf 5839167571) (lf 5839167571)) (node (lf 13798700558169410289718) (lf 7231916385199915925512) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11074117765) (lf 3195149) (lf 1153018271159943182) (lf 11074117765)) (node (lf 810740302977712260) (lf 810743601377476654) (lf 8707755023276515573828) (lf 810740302977712260)) (node (lf 4362592311) (lf 109964048269376) (lf 4362592311) (lf 4362592311)) (node (lf 6510321693) (lf 1044925283906158628) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3162439) (lf 1153011674626949142) (lf 11476770955)) (node (lf 128105521160357) (lf 1144031961552699459) (lf 128105521160357) (lf 128105521160357)) (node (lf 5839052807) (lf 7896125297933001785398) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 140754334187576) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 3375485) (lf 129754720993336) (lf 114910844559501)) (node (lf 864788446912512144) (lf 139648178307096) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 130306155323589) (lf 1130511268005314572) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663206) (lf 76974940848136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 963853893275631750) (lf 1144003925751349272) (lf 1153051257985663012) (lf 963853893275631750)) (node (lf 35737953558569) (lf 8265096193911231774748) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544308438262509879316) (lf 1098963531162615828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023669) (lf 1153029265873731592) (lf 2023669) (lf 2023669)))) (node (node (node (lf 9597689991) (lf 3359007) (lf 90169885884436) (lf 9597689991)) (node (lf 100617059377319) (lf 954862087988478004) (lf 9076734941847163109446) (lf 100617059377319)) (node (lf 1581121) (lf 123159530176596) (lf 1581121) (lf 1581121)) (node (lf 139653010940118) (lf 936839992360697894) (lf 139653010940118) (lf 139653010940118))) (node (node (lf 112709673787525) (lf 3424597) (lf 8560181045397803286550) (lf 112709673787525)) (node (lf 11745452171) (lf 6715371526736136437776) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 9371954907919625748556) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 140754334285892) (lf 6912794663) (lf 6912794663))) (node (node (lf 7748434236364146507923) (lf 684626312694005776) (lf 135253218738246) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 8264961083723387158552) (lf 31339638464533) (lf 31339638464533)) (node (lf 5033746447) (lf 698139315632504846) (lf 5033746447) (lf 5033746447)) (node (lf 13577299093589848621104) (lf 7231799291609604079624) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 10268893333) (lf 918841536836894748) (lf 1153051258119880742) (lf 10268893333)) (node (lf 106115288719513) (lf 6715425583125804515368) (lf 106115288719513) (lf 106115288719513)) (node (lf 14430134423) (lf 891797948437413910) (lf 14430134423) (lf 14430134423)) (node (lf 1908921) (lf 6051171644292049518604) (lf 1908921) (lf 1908921))))) (node (node (node (node (lf 1335429) (lf 9445881521099733975230) (lf 6789077437138304417806) (lf 1335429)) (node (lf 990878240020267148) (lf 963877533915988008) (lf 8781587024572645507120) (lf 990878240020267148)) (node (lf 1564861) (lf 8265060171711282511912) (lf 1564861) (lf 1564861)) (node (lf 1745097) (lf 12349300792) (lf 1745097) (lf 1745097))) (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 7674737328758622568468) (lf 79791760533807327459983364)) (node (lf 31338833174537) (lf 918841539252813888) (lf 1153052362329145452) (lf 31338833174537)) (node (lf 1597507) (lf 9371810776238875213870) (lf 1597507) (lf 1597507)) (node (lf 1990885) (lf 936845489918836784) (lf 1990885) (lf 1990885))) (node (node (lf 783705509597364358) (lf 3195235) (lf 134151425392676) (lf 783705509597364358)) (node (lf 97318524477583) (lf 7822230214356251344912) (lf 97318524477583) (lf 97318524477583)) (node (lf 15638077641) (lf 1130511267736879112) (lf 15638077641) (lf 15638077641)) (node (lf 1049465172316979368) (lf 1130534362313244752) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117110136316053) (lf 734172511369134104) (lf 17181884534) (lf 117110136316053)) (node (lf 31339772796967) (lf 8264898035527627112476) (lf 31339772796967) (lf 31339772796967)) (node (lf 53331750395921) (lf 1130531059349127182) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662517) (lf 6493992579054663139336) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 6493992582353198022670) (lf 4630585349)) (node (lf 1368227) (lf 13691805772) (lf 1153030368606601272) (lf 1368227)) (node (lf 1548349) (lf 112162266251316) (lf 1548349) (lf 1548349)) (node (lf 2056415) (lf 16510050422) (lf 2056415) (lf 2056415))) (node (node (lf 110512261177481) (lf 3408193) (lf 127553416003606) (lf 110512261177481)) (node (lf 92919941079177) (lf 954875284275494988) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747322053) (lf 9371846808334429126708) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1130512370469748792) (lf 7047258181) (lf 7047258181))) (node (node (lf 44533509398537) (lf 3178869) (lf 108863462883376) (lf 44533509398537)) (node (lf 3288719401) (lf 7379454317788934766616) (lf 3288719401) (lf 3288719401)) (node (lf 59928820162573) (lf 698139315498287116) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906717900) (lf 1130534364192292972) (lf 15906717900) (lf 15906717900))) (node (node (lf 47832446984211) (lf 864774695835664408) (lf 8707691955289546227748) (lf 47832446984211)) (node (lf 105015642742935) (lf 9371756723147742019612) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309199059) (lf 882790749048438804) (lf 16309199059) (lf 16309199059)) (node (lf 17114783975) (lf 8707655911099364409352) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13221798021) (lf 3522835) (lf 1153030365788028942) (lf 13221798021)) (node (lf 1026919682161262724) (lf 900827139535339566) (lf 8707800059272789360708) (lf 1026919682161262724)) (node (lf 4228309039) (lf 123158187999296) (lf 4228309039) (lf 4228309039)) (node (lf 761933) (lf 1130534359360454692) (lf 761933) (lf 761933))) (node (node (lf 1155085) (lf 3457353) (lf 6789194535126662774806) (lf 1155085)) (node (lf 128104984289417) (lf 83572547584016) (lf 128104984289417) (lf 128104984289417)) (node (lf 1035937878814244998) (lf 9371954895824997842998) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443547813) (lf 1130517868833275972) (lf 16443547813) (lf 16443547813))) (node (node (lf 7674638247921714299016) (lf 3473789) (lf 17181376568) (lf 7674638247921714299016)) (node (lf 864788446912512144) (lf 8264925054926368129048) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 121509793800333) (lf 1044920335097200652) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654017630382) (lf 6051198663690790535176) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 963870385950048390) (lf 10940022812) (lf 8707655927592038826022) (lf 963870385950048390)) (node (lf 35737953542169) (lf 105564391079976) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443416773) (lf 140754333892628) (lf 16443416773) (lf 16443416773)) (node (lf 2023657) (lf 8560226073697495678984) (lf 2023657) (lf 2023657)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 107762072190996) (lf 10134610055)) (node (lf 127004935774343) (lf 1008905279020367907) (lf 9076843028238220197958) (lf 127004935774343)) (node (lf 1441187619047702576) (lf 139653010145376) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 23623114844) (lf 1062940781927301158) (lf 23623114844) (lf 23623114844))) (node (node (lf 7526974222789667537028) (lf 3490135) (lf 8707800033984021921814) (lf 7526974222789667537028)) (node (lf 26941189349415) (lf 95667175669776) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614661) (lf 1130480481410842632) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257831) (lf 1130531063107223622) (lf 15638257831) (lf 15638257831))) (node (node (lf 46731190509587) (lf 9664225296) (lf 130855843250256) (lf 46731190509587)) (node (lf 93091568025198314593337364) (lf 8265006119719660945432) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1504246260973486094) (lf 10403037198) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 7986913395) (lf 8707538817509052563464) (lf 7986913395) (lf 7986913395))) (node (node (lf 101715094446217) (lf 963856087936163868) (lf 8707691961886615994416) (lf 101715094446217)) (node (lf 12416639129) (lf 8264952085320225423400) (lf 12416639129) (lf 12416639129)) (node (lf 14430036119) (lf 1044920335768289302) (lf 14430036119) (lf 14430036119)) (node (lf 2056427) (lf 101164465455116) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1335431) (lf 17249067201) (lf 96766553096206) (lf 1335431)) (node (lf 4228046863) (lf 12080021539) (lf 1153049059767681072) (lf 4228046863)) (node (lf 2056381) (lf 98967723868206) (lf 2056381) (lf 2056381)) (node (lf 15101141145) (lf 13288824902) (lf 15101141145) (lf 15101141145))) (node (node (lf 79791760605869320014209028) (lf 3359031) (lf 1153035863748902932) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 963875879145463872) (lf 26940786647049) (lf 26940786647049)) (node (lf 680003) (lf 8265060175009817395246) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1062946279485440048) (lf 1990887) (lf 1990887))) (node (node (lf 95667176464518) (lf 3211625) (lf 101166210285606) (lf 95667176464518)) (node (lf 131403384971431) (lf 8265006115321614434320) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560226109437932765320) (lf 1130517864806744072) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943819) (lf 1130538760359821392) (lf 16040943819) (lf 16040943819))) (node (node (lf 7822122132367603810436) (lf 878294296514854936) (lf 8560036937906308562980) (lf 7822122132367603810436)) (node (lf 65424633159703) (lf 105563585773596) (lf 65424633159703) (lf 65424633159703)) (node (lf 123709085556937) (lf 1130534357884059662) (lf 123709085556937) (lf 123709085556937)) (node (lf 1103514964915290292) (lf 1153011673687425032) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 8560027918612425900046) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 14362001443) (lf 1153035866164822072) (lf 10773132748219717271556)) (node (lf 4094074909) (lf 139650057355316) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 747687708499165220) (lf 1728667) (lf 1728667))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 17181098006) (lf 7379454313395251101828)) (node (lf 128104984289447) (lf 1008918479804039244) (lf 128104984289447) (lf 128104984289447)) (node (lf 8412634141899923931268) (lf 8265105214304626065460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1130531062167699512) (lf 7315693605) (lf 7315693605))) (node (node (lf 79724190736521) (lf 3342709) (lf 130853695766576) (lf 79724190736521)) (node (lf 35737416572945) (lf 98966247473176) (lf 35737416572945) (lf 35737416572945)) (node (lf 100344827885064449117683724) (lf 10403020812) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735147) (lf 1130537662861443182) (lf 8523735147) (lf 8523735147))) (node (node (lf 84023517546404981246148614) (lf 918817891968114712) (lf 1153029267752779812) (lf 84023517546404981246148614)) (node (lf 9076653869361651925142) (lf 7822284264148849655836) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 936833944576983060) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577650871) (lf 7305739390291907379208) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617319431) (lf 3277079) (lf 1153049057485979662) (lf 2617319431)) (node (lf 56628003282983) (lf 819754099167117364) (lf 8707908145663846449220) (lf 56628003282983)) (node (lf 8523341871) (lf 117661166649416) (lf 8523341871) (lf 8523341871)) (node (lf 15101305037) (lf 792724804284579878) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143965709) (lf 3490125) (lf 7305739397988488773654) (lf 42333143965709)) (node (lf 8560081976655523119240) (lf 7379382255796850196496) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 8265060184905422045248) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 1130533261996294212) (lf 7449944167) (lf 7449944167))) (node (node (lf 1204243) (lf 3383707) (lf 129755526299716) (lf 1204243)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 8707800064226900869260) (lf 1071941932861472780) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976881) (lf 7674512142180183867400) (lf 7449976881) (lf 7449976881))) (node (node (lf 31337759301641) (lf 878300893853155356) (lf 7674674288259443916838) (lf 31337759301641)) (node (lf 11511025036863824265240) (lf 117659019165736) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1761367) (lf 747682760361295894) (lf 1761367) (lf 1761367)) (node (lf 2105589) (lf 1153035862943596552) (lf 2105589) (lf 2105589)))) (node (node (node (lf 13355901063) (lf 3227941) (lf 129752305074196) (lf 13355901063)) (node (lf 8486322024707362447522) (lf 878307492667850806) (lf 1153055658313941062) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 7527082325669036064814) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821471) (lf 1098969578946330662) (lf 17248821471) (lf 17248821471))) (node (node (lf 918820095555379332) (lf 3473755) (lf 1153051257046138902) (lf 918820095555379332)) (node (lf 61026184060967) (lf 109960827043856) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027399367) (lf 1130485978969063432) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 1130534361642156102) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801155093) (lf 810737552788455440) (lf 129757942218856) (lf 46732801155093)) (node (lf 103916265447589) (lf 9371846792941266337816) (lf 103916265447589) (lf 103916265447589)) (node (lf 5436448841) (lf 1130494775464869902) (lf 5436448841) (lf 5436448841)) (node (lf 16443662547) (lf 96766150443016) (lf 16443662547) (lf 16443662547))) (node (node (lf 828746454143238280) (lf 13087604776) (lf 7674728336952530599984) (lf 828746454143238280)) (node (lf 101716973658265) (lf 7822239234749645635624) (lf 101716973658265) (lf 101716973658265)) (node (lf 9076798001593970114710) (lf 1130534358420930582) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914457788476) (lf 127552744914956) (lf 208914457788476) (lf 208914457788476)))))) (node (node (node (node (node (lf 90119) (lf 210015244632126) (lf 7674584201973245181964) (lf 90119)) (node (lf 33537050976269) (lf 878301994170105896) (lf 7674737344151785357360) (lf 33537050976269)) (node (lf 12953526425) (lf 8265006128515753967656) (lf 12953526425) (lf 12953526425)) (node (lf 1843415) (lf 140754333909014) (lf 1843415) (lf 1843415))) (node (node (lf 22541129293831) (lf 3211559) (lf 1153018271562596372) (lf 22541129293831)) (node (lf 26940786663461) (lf 954870335600754742) (lf 1153049061915164752) (lf 26940786663461)) (node (lf 141300197695665) (lf 7527091332868290822190) (lf 141300197695665) (lf 141300197695665)) (node (lf 843877) (lf 140754334040102) (lf 843877) (lf 843877))) (node (node (lf 3154255887) (lf 3408225) (lf 101166076067876) (lf 3154255887)) (node (lf 91277957880799342247591950) (lf 139647641436176) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 128106595147913) (lf 747682759421771784) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047028777) (lf 140750777180230) (lf 7047028777) (lf 7047028777))) (node (node (lf 99516071190675) (lf 900799095143686160) (lf 134156257230956) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 8265105198911463276568) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 663625) (lf 882790748645785614) (lf 663625) (lf 663625)) (node (lf 7852679253) (lf 127552476479496) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 1335443) (lf 3187075) (lf 127552879132686) (lf 1335443)) (node (lf 157234323701774) (lf 12885426211) (lf 1153056756349190192) (lf 157234323701774)) (node (lf 1466539) (lf 116559910174766) (lf 1466539) (lf 1466539)) (node (lf 190221686292554) (lf 16846225512) (lf 190221686292554) (lf 190221686292554))) (node (node (lf 84122371432581) (lf 3309881) (lf 1153055654958497812) (lf 84122371432581)) (node (lf 31339370061833) (lf 954873077803057219) (lf 31339370061833) (lf 31339370061833)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1107982275759226928) (lf 1925283) (lf 1925283))) (node (node (lf 44531361898509) (lf 3375473) (lf 129753513033766) (lf 44531361898509)) (node (lf 8781442908838841073806) (lf 6641530511643681980440) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13758980235) (lf 1071941932593037320) (lf 13758980235) (lf 13758980235)) (node (lf 7315742797) (lf 1130534363923857512) (lf 7315742797) (lf 7315742797))) (node (node (lf 1237015) (lf 878297595049787416) (lf 7305703376888051138596) (lf 1237015)) (node (lf 135802102669491) (lf 123155772080156) (lf 135802102669491) (lf 135802102669491)) (node (lf 114912656949392) (lf 10403086356) (lf 114912656949392) (lf 114912656949392)) (node (lf 69826975031351) (lf 8707610875103090622472) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 11074084997) (lf 3260681) (lf 6789149494732342476814) (lf 11074084997)) (node (lf 125906229469349) (lf 15033983072) (lf 1153051259327840312) (lf 125906229469349)) (node (lf 12685058205) (lf 117659958689846) (lf 12685058205) (lf 12685058205)) (node (lf 6510321749) (lf 882795697320525860) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3260741) (lf 8560027923010472411158) (lf 1006739467)) (node (lf 97318121808009) (lf 1144030862041055299) (lf 97318121808009) (lf 97318121808009)) (node (lf 4899528711) (lf 8265006136212335362102) (lf 4899528711) (lf 4899528711)) (node (lf 16443580645) (lf 1130537659237564472) (lf 16443580645) (lf 16443580645))) (node (node (lf 114910844559503) (lf 3449251) (lf 108863999754296) (lf 114910844559503)) (node (lf 97318524493969) (lf 116558433779736) (lf 97318524493969) (lf 97318524493969)) (node (lf 114912724082829) (lf 792718755963994124) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735087) (lf 1130538762775740532) (lf 8523735087) (lf 8523735087))) (node (node (lf 118209782145171) (lf 963859940656201752) (lf 8707908128071660404772) (lf 118209782145171)) (node (lf 35737953558581) (lf 7896125283639350624284) (lf 35737953558581) (lf 35737953558581)) (node (lf 51132995510293) (lf 1130533258775068692) (lf 51132995510293) (lf 51132995510293)) (node (lf 9372058511608756486326) (lf 7674728314962298044424) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2617434119) (lf 3440925) (lf 7674521155976508391444) (lf 2617434119)) (node (lf 88859811084653856798556166) (lf 900818892459933748) (lf 8560226107782356140102) (lf 88859811084653856798556166)) (node (lf 12819292335) (lf 123158993305676) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 1130511269750145062) (lf 15101321431) (lf 15101321431))) (node (node (lf 112709673787531) (lf 3539279) (lf 8560172038198548529174) (lf 112709673787531)) (node (lf 3154468875) (lf 92368640737296) (lf 3154468875) (lf 3154468875)) (node (lf 57729259986953) (lf 8265105220901695832128) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 1107993270875504708) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161191059) (lf 3539327) (lf 129755660517446) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 7084369463003828371480) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 1130538755796418572) (lf 5436399631) (lf 5436399631)) (node (lf 7315726385) (lf 1153002877594271752) (lf 7315726385) (lf 7315726385))) (node (node (lf 1261038683667202056) (lf 900805692213452828) (lf 1153035864956862502) (lf 1261038683667202056)) (node (lf 101717107974297) (lf 7527055300772736909352) (lf 101717107974297) (lf 101717107974297)) (node (lf 1540278906820018198) (lf 1130504671606538262) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 2105577) (lf 1153051256106614792) (lf 2105577) (lf 2105577))))) (node (node (node (node (lf 1106053) (lf 141304358887615) (lf 82472901722126) (lf 1106053)) (node (lf 103914386137229) (lf 918826688060915747) (lf 1153030368069730352) (lf 103914386137229)) (node (lf 499755) (lf 8265042157312772997160) (lf 499755) (lf 499755)) (node (lf 15101239497) (lf 16845684774) (lf 15101239497) (lf 15101239497))) (node (node (lf 40134926016521) (lf 3326247) (lf 7674728321559367811092) (lf 40134926016521)) (node (lf 31339370061863) (lf 1144014371850010678) (lf 8781713156148537688168) (lf 31339370061863)) (node (lf 1153027620231151792) (lf 7527136368864564609070) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 106994141370981130044981282) (lf 1130511270421233712) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 385039) (lf 3514795) (lf 127554355527716) (lf 385039)) (node (lf 97318524510351) (lf 7822203192758487072784) (lf 97318524510351) (lf 97318524510351)) (node (lf 15638012101) (lf 828747552714588168) (lf 15638012101) (lf 15638012101)) (node (lf 128108608430249) (lf 1062963871671484496) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 99516339658901) (lf 1008913528579162128) (lf 17181818990) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 6641584557038233780252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663569) (lf 936833944174329870) (lf 663569) (lf 663569)) (node (lf 7852433461) (lf 135249057988616) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 872488965) (lf 3285391) (lf 135249460641806) (lf 872488965)) (node (lf 352291) (lf 13423108168) (lf 7674737348549831868472) (lf 352291)) (node (lf 2056363) (lf 100067638165556) (lf 2056363) (lf 2056363)) (node (lf 1810587) (lf 16846274670) (lf 1810587) (lf 1810587))) (node (node (lf 110512261111941) (lf 3522875) (lf 107762206408726) (lf 110512261111941)) (node (lf 89462576903014139050622984) (lf 1144024264971190339) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 97926681079912863791333380) (lf 8264961099116549947444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 882806692436803640) (lf 1876069) (lf 1876069))) (node (node (lf 26939175837705) (lf 3506545) (lf 17181229094) (lf 26939175837705)) (node (lf 1450033) (lf 92369177608216) (lf 1450033) (lf 1450033)) (node (lf 59928551710733) (lf 140754333794312) (lf 59928551710733) (lf 59928551710733)) (node (lf 130307833233612) (lf 1130538761970434152) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 47832447000599) (lf 819744752580083736) (lf 7231952429390097743908) (lf 47832447000599)) (node (lf 101717107859607) (lf 8264925057125391384604) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704933395) (lf 747682760227078164) (lf 5704933395) (lf 5704933395)) (node (lf 17114783987) (lf 7305703361494888349704) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221601413) (lf 3244301) (lf 7674674275065304383502) (lf 13221601413)) (node (lf 1026919682362613922) (lf 819750800632234030) (lf 9076689904751377694788) (lf 1026919682362613922)) (node (lf 4362592303) (lf 112163071557696) (lf 4362592303) (lf 4362592303)) (node (lf 6241820749) (lf 1062939682415673380) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3211591) (lf 6494001593950499291158) (lf 13624254603)) (node (lf 128104447385737) (lf 1144031966183538774) (lf 128104447385737) (lf 128104447385737)) (node (lf 98531217821732469624815622) (lf 8265060179407863906358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 891820488761327684) (lf 15906676933) (lf 15906676933))) (node (node (lf 114910844559497) (lf 3391869) (lf 130854232637496) (lf 114910844559497)) (node (lf 105564995961000) (lf 7084333434206809341976) (lf 105564995961000) (lf 105564995961000)) (node (lf 114912724033677) (lf 891797947766325260) (lf 114912724033677) (lf 114912724033677)) (node (lf 1144045712696983726) (lf 5460875831733246869512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 963870386017198226) (lf 1143997876692082712) (lf 1153052357497307172) (lf 963870386017198226)) (node (lf 35737953558553) (lf 95668786282536) (lf 35737953558553) (lf 35737953558553)) (node (lf 14295916741) (lf 1130537656821645332) (lf 14295916741) (lf 14295916741)) (node (lf 17249001705) (lf 7674737322161552801800) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 10134560903) (lf 3408159) (lf 91269397528596) (lf 10134560903)) (node (lf 96218610196615) (lf 954870335466537012) (lf 1153035867104346182) (lf 96218610196615)) (node (lf 11806208975238779568176) (lf 139652204838996) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843297) (lf 1130517866820010022) (lf 1843297) (lf 1843297))) (node (node (lf 112710479126669) (lf 3359063) (lf 8781541974282720559126) (lf 112710479126669)) (node (lf 15772016811) (lf 7379454313390888255504) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 8265105231896812109908) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 936857584546742342) (lf 16040927463) (lf 16040927463))) (node (node (lf 1220629) (lf 878294295977984016) (lf 17181491270) (lf 1220629)) (node (lf 64325255864357) (lf 9371765728147973521432) (lf 64325255864357) (lf 64325255864357)) (node (lf 7449698319) (lf 1130484879860072462) (lf 7449698319) (lf 7449698319)) (node (lf 1657385143260282928) (lf 7305586267904576503816) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 101715094462601) (lf 954852741669879836) (lf 1153052357631524902) (lf 101715094462601)) (node (lf 12953526455) (lf 7379508369780556333096) (lf 12953526455) (lf 12953526455)) (node (lf 14967038151) (lf 1130512368188047382) (lf 14967038151) (lf 14967038151)) (node (lf 1153056760913526968) (lf 81373255860236) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1597573) (lf 9445881521099197104318) (lf 9076473702282449567758) (lf 1597573)) (node (lf 990895282651873428) (lf 1144021519011135528) (lf 1153035865627951152) (lf 990895282651873428)) (node (lf 1548467) (lf 9371864816135868874792) (lf 1548467) (lf 1548467)) (node (lf 14295834777) (lf 16845832248) (lf 14295834777) (lf 14295834777))) (node (node (lf 79791760605864921497911300) (lf 3506479) (lf 8560181044298291658772) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 954868685058244672) (lf 57728185999399) (lf 57728185999399)) (node (lf 565315) (lf 7896107279136445759534) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1130517867491098672) (lf 1876163) (lf 1876163))) (node (node (lf 79174434898054) (lf 3309923) (lf 135250937036836) (lf 79174434898054)) (node (lf 131403519221927) (lf 8264952072126085890064) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027399305) (lf 891797947497889800) (lf 14027399305) (lf 14027399305)) (node (lf 7449976939) (lf 1098992668690514000) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516339626117) (lf 702645109250031640) (lf 6494001601647080685604) (lf 99516339626117)) (node (lf 31339772698647) (lf 95667980976156) (lf 31339772698647) (lf 31339772698647)) (node (lf 5436448785) (lf 1062934733740933134) (lf 5436448785) (lf 5436448785)) (node (lf 16443547861) (lf 6789140484234552836104) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 6789140487533087719438) (lf 1409392645)) (node (lf 1400995) (lf 14227767331) (lf 8560226100085774745656) (lf 1400995)) (node (lf 4362575925) (lf 116560312827956) (lf 4362575925) (lf 4362575925)) (node (lf 1826971) (lf 16846340214) (lf 1826971) (lf 1826971))) (node (node (lf 110512261243017) (lf 3440961) (lf 129752439291926) (lf 110512261243017)) (node (lf 128104447402149) (lf 963882476215304259) (lf 128104447402149) (lf 128104447402149)) (node (lf 125908377247941) (lf 7822338320538517733428) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 936849887965347896) (lf 7047258149) (lf 7047258149))) (node (node (lf 82209907429028706310520840) (lf 3195253) (lf 114361021104176) (lf 82209907429028706310520840)) (node (lf 35737416622097) (lf 7527028270378879615000) (lf 35737416622097) (lf 35737416622097)) (node (lf 51132458639373) (lf 1130484879725854732) (lf 51132458639373) (lf 51132458639373)) (node (lf 130307833233612) (lf 1099008061853302892) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 3691175943) (lf 878307490654584856) (lf 9076626836764408348708) (lf 3691175943)) (node (lf 135801968320663) (lf 7527091322972686172188) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130511268542185492) (lf 16309215443) (lf 16309215443)) (node (lf 17114783959) (lf 8781442887394336833544) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1105927) (lf 3178773) (lf 9076734911060837531662) (lf 1105927)) (node (lf 1368103) (lf 963865988708352046) (lf 8781587035567761784900) (lf 1368103)) (node (lf 516151) (lf 139650862661696) (lf 516151) (lf 516151)) (node (lf 6241755165) (lf 1098968479434702884) (lf 6241755165) (lf 6241755165))) (node (node (lf 15944059559947) (lf 3375437) (lf 8707655918795945803798) (lf 15944059559947)) (node (lf 128105521160329) (lf 6641512492847125954576) (lf 128105521160329) (lf 128105521160329)) (node (lf 8486466154191170060422) (lf 8265042170506912530496) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15369543845) (lf 1044942876092203076) (lf 15369543845) (lf 15369543845))) (node (node (lf 936845489248256140) (lf 3506557) (lf 108864805060676) (lf 936845489248256140)) (node (lf 105564995911824) (lf 9371729699350954491928) (lf 105564995911824) (lf 105564995911824)) (node (lf 130305886822541) (lf 1130531059214909452) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712696983726) (lf 6789068426640514777096) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1253401) (lf 13087506460) (lf 9002803832771928522790) (lf 1253401)) (node (lf 31339638497305) (lf 109962437656616) (lf 31339638497305) (lf 31339638497305)) (node (lf 14295802005) (lf 10403102742) (lf 14295802005) (lf 14295802005)) (node (lf 16577798329) (lf 8707800026287440527368) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11208351879) (lf 3522847) (lf 108861583835156) (lf 11208351879)) (node (lf 100617059360903) (lf 1008905283517022260) (lf 1153049061244076102) (lf 100617059360903)) (node (lf 1441187619047669808) (lf 6715425586424339398702) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 193520556802128) (lf 1130533259983028262) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 918813498284261508) (lf 3359067) (lf 1153035863883120662) (lf 918813498284261508)) (node (lf 26941189349391) (lf 98965710602256) (lf 26941189349391) (lf 26941189349391)) (node (lf 13490512069) (lf 698136016694919176) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 1062958374113345606) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944596496389) (lf 13087408144) (lf 134154378182736) (lf 15944596496389)) (node (lf 93091568025198314593222676) (lf 9371810764144247308312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1504262754050588686) (lf 16845488142) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 7852679251) (lf 1153003977105915912) (lf 7852679251) (lf 7852679251))) (node (node (lf 10268876937) (lf 963877533110681628) (lf 9076626843361478115376) (lf 10268876937)) (node (lf 106115288703145) (lf 7084369471799921393704) (lf 106115288703145) (lf 106115288703145)) (node (lf 16577650839) (lf 1130531059885998102) (lf 16577650839) (lf 16577650839)) (node (lf 208914994790492) (lf 107761535320076) (lf 208914994790492) (lf 208914994790492))))) (node (node (node (node (lf 1597575) (lf 141304358772929) (lf 101164599672846) (lf 1597575)) (node (lf 157234323701774) (lf 12080930868) (lf 8781713125362212110384) (lf 157234323701774)) (node (lf 1564851) (lf 100067235512366) (lf 1564851) (lf 1564851)) (node (lf 1843353) (lf 16845946950) (lf 1843353) (lf 1843353))) (node (node (lf 84122371432583) (lf 3424567) (lf 8707908119275567382548) (lf 84122371432583)) (node (lf 57727649128485) (lf 963877535526600768) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 1130533260654116912) (lf 1892547) (lf 1892547))) (node (node (lf 95667109314694) (lf 3260777) (lf 107763280150566) (lf 95667109314694)) (node (lf 131404458746023) (lf 8265096187314162008080) (lf 131404458746023) (lf 131404458746023)) (node (lf 630859) (lf 1044920334828765192) (lf 630859) (lf 630859)) (node (lf 16040943787) (lf 140754334384208) (lf 16040943787) (lf 16040943787))) (node (node (lf 7822230220957885309074) (lf 10200834072) (lf 8707610890496253411364) (lf 7822230220957885309074)) (node (lf 93694038668630720082395158) (lf 109961632350236) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912724066449) (lf 1107970730014720014) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 6494001586253917896712) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 8781388847497343172622) (lf 4630683653)) (node (lf 10773348927599102173218) (lf 14362632278) (lf 8707908139066776682552) (lf 10773348927599102173218)) (node (lf 499765) (lf 105565330604086) (lf 499765) (lf 499765)) (node (lf 2056395) (lf 1130494776941264932) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 6125057705276382412822) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 963886874261880899) (lf 101716168335497) (lf 101716168335497)) (node (lf 8412670170696942895236) (lf 9371909858729212428340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1130533261190987832) (lf 7852564549) (lf 7852564549))) (node (node (lf 97316511015053) (lf 3211639) (lf 134152230699056) (lf 97316511015053)) (node (lf 4362477609) (lf 100065759117336) (lf 4362477609) (lf 4362477609)) (node (lf 100344827939109294114947084) (lf 16845471756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1040495) (lf 1108016360619688046) (lf 1040495) (lf 1040495))) (node (node (lf 100615582834835) (lf 918841536568459288) (lf 8560181053094384680996) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 8265006121918684200988) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130517865612050452) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 7674674271766769500168) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4764803079) (lf 3408153) (lf 8781713106670514438158) (lf 4764803079)) (node (lf 30239724199943) (lf 878301994975412276) (lf 9076843027138708570180) (lf 30239724199943)) (node (lf 1040447) (lf 123158724870216) (lf 1040447) (lf 1040447)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989))) (node (node (lf 42333143932933) (lf 3359055) (lf 7674674279463350894614) (lf 42333143932933)) (node (lf 8560118005452542083208) (lf 7822104113566684741648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729259987013) (lf 9371864829330008408128) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1071964473856475204) (lf 7986815079) (lf 7986815079))) (node (node (lf 1543675923) (lf 3408255) (lf 135253084520516) (lf 1543675923)) (node (lf 16308936883) (lf 7527082313574408159256) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898132620) (lf 1130534357749841932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 8559955857719852957704) (lf 7449944145) (lf 7449944145))) (node (node (lf 31337759285257) (lf 819744752848519196) (lf 8560118003799113007142) (lf 31337759285257)) (node (lf 11511056563710617518104) (lf 123156577386536) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 47834326425623) (lf 1130494776001740822) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248985273) (lf 8707908112678497615880) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 13356032135) (lf 3260709) (lf 134150351650836) (lf 13356032135)) (node (lf 8486285992611741450374) (lf 900819985864613942) (lf 8707908152260916215888) (lf 8486285992611741450374)) (node (lf 141300197744817) (lf 8264952088618760306734) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305041) (lf 1130537658029604902) (lf 15101305041) (lf 15101305041))) (node (node (lf 1171471) (lf 3490139) (lf 1153052356557783062) (lf 1171471)) (node (lf 61026184060943) (lf 112159850332176) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035271) (lf 10402988040) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1098987171132375110) (lf 16577781927) (lf 16577781927))) (node (node (lf 29139004465157) (lf 819744752043212816) (lf 130857453863016) (lf 29139004465157)) (node (lf 101716973625493) (lf 7822338305145354944536) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510223437) (lf 792718756098211854) (lf 6510223437) (lf 6510223437)) (node (lf 16577880275) (lf 101164197019656) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286299) (lf 783718705078321192) (lf 8560172052492199690288) (lf 1286299)) (node (lf 12416622761) (lf 7896026211044618059816) (lf 12416622761) (lf 12416622761)) (node (lf 15101255893) (lf 1098963531296833558) (lf 15101255893) (lf 15101255893)) (node (lf 1711431637323710524) (lf 134149814779916) (lf 1711431637323710524) (lf 1711431637323710524)))))) (node (node (node (node (node (lf 286727) (lf 1720444884563640382) (lf 8560226075896518934540) (lf 286727)) (node (lf 51129237020685) (lf 864783498371137576) (lf 8560181059691454447664) (lf 51129237020685)) (node (lf 12416524441) (lf 7527172394363048755240) (lf 12416524441) (lf 12416524441)) (node (lf 15101255833) (lf 11007123492) (lf 15101255833) (lf 15101255833))) (node (node (lf 40133315338247) (lf 3227943) (lf 7674674278363839266836) (lf 40133315338247)) (node (lf 31338833174565) (lf 963870386754863158) (lf 8781713142954398154832) (lf 31338833174565)) (node (lf 869299194305118384) (lf 7896026214343152943150) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942181) (lf 828759098861748272) (lf 942181) (lf 942181))) (node (node (lf 3154239499) (lf 3440993) (lf 107763145932836) (lf 3154239499)) (node (lf 91277957943850287122169870) (lf 6715398548333900709904) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399365) (lf 1130494775062216712) (lf 14027399365) (lf 14027399365)) (node (lf 13282128667113555558440) (lf 140754334302278) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 99516339626131) (lf 900827137522073616) (lf 135255768875116) (lf 99516339626131)) (node (lf 9002857885867424759972) (lf 9371954879332323426328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436416017) (lf 1130511268139532302) (lf 5436416017) (lf 5436416017)) (node (lf 7852679221) (lf 129751499767816) (lf 7852679221) (lf 7852679221)))) (node (node (node (lf 1597587) (lf 3195139) (lf 129751902421006) (lf 1597587)) (node (lf 1335331) (lf 12886237248) (lf 7305793459875714990136) (lf 1335331)) (node (lf 1466523) (lf 117659421818926) (lf 1466523) (lf 1466523)) (node (lf 1827037) (lf 15838961772) (lf 1827037) (lf 1827037))) (node (node (lf 92918464454789) (lf 3359035) (lf 91269531746326) (lf 92918464454789)) (node (lf 57728186064937) (lf 954873085252239432) (lf 57728186064937) (lf 57728186064937)) (node (lf 46734412161093) (lf 7379517383576880857140) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990851) (lf 1130538758212337712) (lf 1990851) (lf 1990851))) (node (node (lf 26939175854089) (lf 3408241) (lf 130853024677926) (lf 26939175854089)) (node (lf 8781505959783715651726) (lf 7379400274593406222360) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1053954476615417994) (lf 1130534357481406472) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 893029) (lf 1099005862830047336) (lf 893029) (lf 893029))) (node (node (lf 1677910035) (lf 810737553325326360) (lf 8560081973902582349860) (lf 1677910035)) (node (lf 105015777091751) (lf 139648446742556) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159329734800) (lf 16845537300) (lf 123159329734800) (lf 123159329734800)) (node (lf 65427854778423) (lf 1153012773199069192) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 7674593210272011567118) (lf 13221568645)) (node (lf 125905424130181) (lf 17046986878) (lf 1153052358839484472) (lf 125905424130181)) (node (lf 105565801316508) (lf 123157516910646) (lf 105565801316508) (lf 105565801316508)) (node (lf 6510321741) (lf 891802896575283236) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033271307) (lf 3293509) (lf 8707601875600417259542) (lf 5033271307)) (node (lf 128104984289445) (lf 1008923977362178134) (lf 128104984289445) (lf 128104984289445)) (node (lf 47833655336967) (lf 7896107283534492270646) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241477) (lf 1130538758749208632) (lf 15638241477) (lf 15638241477))) (node (node (lf 97316510998665) (lf 3187075) (lf 114361557975096) (lf 97316510998665)) (node (lf 106114751783057) (lf 117657945423896) (lf 106114751783057) (lf 106114751783057)) (node (lf 112713566560397) (lf 1130504670935449612) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203773485231) (lf 140754334695542) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782145159) (lf 963877532842246168) (lf 8781695104366632828964) (lf 118209782145159)) (node (lf 31339772813353) (lf 8265060165114212745244) (lf 31339772813353) (lf 31339772813353)) (node (lf 64327135043605) (lf 1071941933398343700) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249001717) (lf 8707745983091911983112) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4764917767) (lf 3490077) (lf 8559964871516177481748) (lf 4764917767)) (node (lf 88859811120682653817520134) (lf 900818886352986164) (lf 8707800060372300988486) (lf 88859811120682653817520134)) (node (lf 17114325175) (lf 139651667968076) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 891803996086911014) (lf 17114603743) (lf 17114603743))) (node (node (lf 112710479093899) (lf 3375445) (lf 1153029266813255702) (lf 112710479093899)) (node (lf 7181033515) (lf 6420223621556246741008) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 9371954901322555981888) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 1130538759554515012) (lf 7986798663) (lf 7986798663))) (node (node (lf 12013723795) (lf 95668450910254) (lf 130855172161606) (lf 12013723795)) (node (lf 1482805) (lf 7379517368183718068248) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 140747891376140) (lf 7449747471) (lf 7449747471)) (node (lf 7315529777) (lf 82472499068936) (lf 7315529777) (lf 7315529777))) (node (node (lf 84122774184073) (lf 900827138327379996) (lf 8707908129171172032550) (lf 84122774184073)) (node (lf 12416639157) (lf 7822203205952626606120) (lf 12416639157) (lf 12416639157)) (node (lf 1540295949585891350) (lf 882790749182656534) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 17248886969) (lf 1153052355618258952) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1138821) (lf 9445881521099734106334) (lf 6051207674188580175886) (lf 1138821)) (node (lf 121508719730829) (lf 918841537642201128) (lf 8560226095687728234544) (lf 121508719730829)) (node (lf 516139) (lf 9371846801737359360040) (lf 516139) (lf 516139)) (node (lf 1843413) (lf 11812429872) (lf 1843413) (lf 1843413))) (node (node (lf 40134926082057) (lf 3457321) (lf 8560172037099036901396) (lf 40134926082057)) (node (lf 26940786663433) (lf 1144014369366499382) (lf 1153051262549065832) (lf 26940786663433)) (node (lf 1153027620231119024) (lf 7896071250339426730030) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892581) (lf 891809493645049904) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 3539297) (lf 129753378816036) (lf 96216999387275)) (node (lf 131403519221931) (lf 8264925050528321617936) (lf 131403519221931) (lf 131403519221931)) (node (lf 13490495625) (lf 1130504670667014152) (lf 13490495625) (lf 13490495625)) (node (lf 15638241449) (lf 1130533262801600592) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108525703317) (lf 1143993478645571600) (lf 135256305746036) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 7527028272577902870556) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5436448841) (lf 1130517865209397262) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 17180983304) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1409359877) (lf 3293443) (lf 17181032462) (lf 1409359877)) (node (lf 417827) (lf 13423370312) (lf 8560181064089500958776) (lf 417827)) (node (lf 2056347) (lf 105565196386356) (lf 2056347) (lf 2056347)) (node (lf 1827027) (lf 16375832692) (lf 1827027) (lf 1827027))) (node (node (lf 92919001391241) (lf 3350935) (lf 108861718052886) (lf 92919001391241)) (node (lf 97318121824421) (lf 1144024269602144328) (lf 97318121824421) (lf 97318121824421)) (node (lf 97926681115941660810297348) (lf 8265006135112823734324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 1130511270958104632) (lf 7315726437) (lf 7315726437))) (node (node (lf 44531361882121) (lf 3424627) (lf 101166881374256) (lf 44531361882121)) (node (lf 35737416622121) (lf 6641584554839210524696) (lf 35737416622121) (lf 35737416622121)) (node (lf 59928820162629) (lf 698136016963354636) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906717924) (lf 140754334580840) (lf 15906717924) (lf 15906717924))) (node (node (lf 3691175955) (lf 819738699561877528) (lf 7305739405685070168100) (lf 3691175955)) (node (lf 135802102669479) (lf 7379508363183486566428) (lf 135802102669479) (lf 135802102669479)) (node (lf 7718232147) (lf 1130494775867523092) (lf 7718232147) (lf 7718232147)) (node (lf 16577880279) (lf 7674638242969750470664) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 11074183301) (lf 3457297) (lf 9076626824669780443150) (lf 11074183301)) (node (lf 1026913085091496068) (lf 864786796906020910) (lf 1153030369411907652) (lf 1026913085091496068)) (node (lf 532543) (lf 116561118134336) (lf 532543) (lf 532543)) (node (lf 761941) (lf 1130533259848810532) (lf 761941) (lf 761941))) (node (node (lf 13624270987) (lf 3293511) (lf 7305658333195195957270) (lf 13624270987)) (node (lf 101716705222793) (lf 5756068777307456864272) (lf 101716705222793) (lf 101716705222793)) (node (lf 1035945575462789314) (lf 8265105215404137693238) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906676901) (lf 1130512371275055172) (lf 15906676901) (lf 15906676901))) (node (node (lf 792713258540826760) (lf 3416479) (lf 134152767569976) (lf 792713258540826760)) (node (lf 97318457376912) (lf 7379481339386699038744) (lf 97318457376912) (lf 97318457376912)) (node (lf 121510062301325) (lf 936833944040112140) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 78074452492296) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7896026202252887867526) (lf 1144021517937393688) (lf 6789194543922755797030) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 98967321215016) (lf 31339772715033) (lf 31339772715033)) (node (lf 14295916693) (lf 1130538756333289492) (lf 14295916693) (lf 14295916693)) (node (lf 2105591) (lf 8707754990291166740488) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11208302727) (lf 3440927) (lf 96766955749396) (lf 11208302727)) (node (lf 127005338443943) (lf 963869287243235380) (lf 8707908146763358076998) (lf 127005338443943)) (node (lf 11806208975238779568176) (lf 123159664394326) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193520556802128) (lf 1044926383417786406) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112710479093893) (lf 3408215) (lf 1153030366324899862) (lf 112710479093893)) (node (lf 1053937981793255562) (lf 7527028265980833103888) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12101424440460528091144) (lf 9371954913417183887446) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16577798375) (lf 1130517868967493702) (lf 16577798375) (lf 16577798375))) (node (node (lf 15944596496403) (lf 9663963152) (lf 127557308317776) (lf 15944596496403)) (node (lf 64325255864341) (lf 7527136356769936703512) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449665551) (lf 698140415144149006) (lf 7449665551) (lf 7449665551)) (node (lf 1657385142991847472) (lf 7674521149379438624776) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 10268893321) (lf 954848888547205148) (lf 7305739412282139934768) (lf 10268893321)) (node (lf 101717107875993) (lf 7527082322370501181480) (lf 101717107875993) (lf 101717107875993)) (node (lf 14967038103) (lf 936833944711200790) (lf 14967038103) (lf 14967038103)) (node (lf 2089211) (lf 90169349013516) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1138823) (lf 9408965512754617893054) (lf 90169483231246) (lf 1138823)) (node (lf 990895282651873420) (lf 11678277678) (lf 8707908134668730171440) (lf 990895282651873420)) (node (lf 1548459) (lf 8265096200508301541416) (lf 1548459) (lf 1548459)) (node (lf 1745049) (lf 13154607172) (lf 1745049) (lf 1745049))) (node (node (lf 79791760605869319544422404) (lf 3522863) (lf 8560226080294565445652) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 954868679756505152) (lf 57727112241161) (lf 57727112241161)) (node (lf 581699) (lf 8265042160611307880494) (lf 581699) (lf 581699)) (node (lf 1876131) (lf 1044931880975925296) (lf 1876131) (lf 1876131))) (node (node (lf 783705509597364358) (lf 3342691) (lf 17181212708) (lf 783705509597364358)) (node (lf 131404458762415) (lf 9371756716550672252944) (lf 131404458762415) (lf 131404458762415)) (node (lf 128107132035209) (lf 1130512367248523272) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040960235) (lf 1130537660848177232) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136348821) (lf 878287699444989976) (lf 6789149506826970382372) (lf 117110136348821)) (node (lf 65424767508519) (lf 98966515908636) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510223433) (lf 1130533258372415502) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 8560027915313891016712) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 2483134469) (lf 3449251) (lf 7231862345302922264590) (lf 2483134469)) (node (lf 1466531) (lf 14228414548) (lf 8707800052675719594040) (lf 1466531)) (node (lf 4362575901) (lf 117659824472116) (lf 4362575901) (lf 4362575901)) (node (lf 1728715) (lf 2097307) (lf 1728715) (lf 1728715))) (node (node (lf 6198790635083801870468) (lf 3473729) (lf 130851950936086) (lf 6198790635083801870468)) (node (lf 101716705222823) (lf 963882483530252364) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670172896167502018) (lf 7896125296833490157620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1130517868027969592) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035389090457605750792) (lf 3277173) (lf 127555160834096) (lf 10035389090457605750792)) (node (lf 4362477615) (lf 8264898033328603856920) (lf 4362477615) (lf 4362477615)) (node (lf 59928551661581) (lf 698140415009931276) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906668748) (lf 1130537662727225452) (lf 15906668748) (lf 15906668748))) (node (node (lf 5838659591) (lf 900803493190197272) (lf 1153022670682914852) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 8264961085922410414108) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 891797948303196180) (lf 14430134419) (lf 14430134419)) (node (lf 17114783927) (lf 1153018270757289992) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1006706695) (lf 3277077) (lf 1153035863346249742) (lf 1006706695)) (node (lf 30239724216359) (lf 1144009973803499566) (lf 9076734940747651481668) (lf 30239724216359)) (node (lf 8523341879) (lf 112163608428616) (lf 8523341879) (lf 8523341879)) (node (lf 761885) (lf 1130537657895387172) (lf 761885) (lf 761885))) (node (node (lf 42333143932939) (lf 3391821) (lf 9076590800270807924758) (lf 42333143932939)) (node (lf 6789194545579406164104) (lf 6715299469142098378768) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1035945575395639430) (lf 7822338327135587500096) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9003074085041038983332) (lf 1130531062973005892) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936845489248256136) (lf 3539325) (lf 114362363281476) (lf 936845489248256136)) (node (lf 3691421747) (lf 6715425574329711493144) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 1062934733606715404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976937) (lf 7231790284410349322248) (lf 7449976937) (lf 7449976937))) (node (node (lf 13745439023113) (lf 878297595318222876) (lf 9076590809066900946982) (lf 13745439023113)) (node (lf 35737953443865) (lf 112161460944936) (lf 35737953443865) (lf 35737953443865)) (node (lf 134704470204565) (lf 16845553686) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023609) (lf 8781587002582412951560) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13355835527) (lf 3178789) (lf 114359142055956) (lf 13355835527)) (node (lf 127005875364007) (lf 1008913530995081268) (lf 1153051260267364422) (lf 127005875364007)) (node (lf 1441187618913452080) (lf 7084360467899201519662) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 23623114832) (lf 1071947981182058534) (lf 23623114832) (lf 23623114832))) (node (node (lf 918820095555379338) (lf 3391835) (lf 8707908120375079010326) (lf 918820095555379338)) (node (lf 34637904994343) (lf 100065222246416) (lf 34637904994343) (lf 34637904994343)) (node (lf 128106595147973) (lf 1130481580922486792) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911047) (lf 1130533262130511942) (lf 16040911047) (lf 16040911047))) (node (node (lf 29139004497941) (lf 783715955024183312) (lf 135253889826896) (lf 29139004497941)) (node (lf 101716973740197) (lf 7822320290746845429784) (lf 101716973740197) (lf 101716973740197)) (node (lf 1504262754050555918) (lf 738675560569667598) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 13651122103080490516530) (lf 90169080578056) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 12416393365) (lf 11274616867) (lf 1153022671488221232) (lf 12416393365)) (node (lf 106115288703129) (lf 7379517376979811090472) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116164759) (lf 1130533258909286422) (lf 135804116164759) (lf 135804116164759)) (node (lf 208914994790460) (lf 108861046964236) (lf 208914994790460) (lf 208914994790460))))) (node (node (node (node (lf 1204363) (lf 17248821441) (lf 107761669537806) (lf 1204363)) (node (lf 19193315342) (lf 13087703092) (lf 1153051258790969392) (lf 19193315342)) (node (lf 1564843) (lf 105564793733166) (lf 1564843) (lf 1564843)) (node (lf 1646745) (lf 13959913552) (lf 1646745) (lf 1646745))) (node (node (lf 92918464454791) (lf 3178809) (lf 9003056024455457079316) (lf 92918464454791)) (node (lf 31338833158153) (lf 1008911876090232867) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 8265096203806836424750) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 1071953478740197424) (lf 1892515) (lf 1892515))) (node (node (lf 1187857) (lf 3309929) (lf 108862791794726) (lf 1187857)) (node (lf 131403384938639) (lf 9371954874934276915216) (lf 131403384938639) (lf 131403384938639)) (node (lf 876619) (lf 1130531058946473992) (lf 876619) (lf 876619)) (node (lf 9224444023324234301610) (lf 1062977065811017832) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7822230218758660702340) (lf 10939990040) (lf 8781397866791225835556) (lf 7822230218758660702340)) (node (lf 93696104730989123407855638) (lf 112160655638556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709085556881) (lf 1130538755930636302) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975260759) (lf 6789149491433807593480) (lf 69826975260759) (lf 69826975260759)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 9002749776382260445198) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 15033172003) (lf 8781695115361749106744) (lf 10773348921001831055364)) (node (lf 499741) (lf 109963377180726) (lf 499741) (lf 499741)) (node (lf 1663131) (lf 792723704772952100) (lf 1663131) (lf 1663131))) (node (node (lf 7379454317793767399558) (lf 3178821) (lf 6789140491931134230550) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 963886881576763476) (lf 128105521160359) (lf 128105521160359)) (node (lf 8412670172895966150788) (lf 9371954894725486215220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7852564517) (lf 1071957876786708536) (lf 7852564517) (lf 7852564517))) (node (node (lf 114908697059469) (lf 3252619) (lf 135251742343216) (lf 114908697059469)) (node (lf 3288670225) (lf 105563317338136) (lf 3288670225) (lf 3288670225)) (node (lf 100344827939109294114897932) (lf 738675560435449868) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735087) (lf 1130538762373087342) (lf 8523735087) (lf 8523735087))) (node (node (lf 118207768879251) (lf 954852741401444376) (lf 8707755005684329529380) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 9371810766343270563868) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 1044920335634071572) (lf 64327135158341) (lf 64327135158341)) (node (lf 135805995245751) (lf 8560117987306438590472) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1543626759) (lf 3424537) (lf 1153051256509267982) (lf 1543626759)) (node (lf 56628540203047) (lf 864790095440904244) (lf 1153049061109858372) (lf 56628540203047)) (node (lf 12953575607) (lf 139651399532616) (lf 12953575607) (lf 12953575607)) (node (lf 14832804045) (lf 828753601303609382) (lf 14832804045) (lf 14832804045))) (node (node (lf 9887797105876965343236) (lf 3408207) (lf 1153022669743390742) (lf 9887797105876965343236)) (node (lf 8560118009301034123400) (lf 85771570872336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 40136939708425) (lf 7896161332227578953792) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1130534361507938372) (lf 7047274567) (lf 7047274567))) (node (node (lf 5570224147) (lf 3441023) (lf 17181474884) (lf 5570224147)) (node (lf 12282388627) (lf 7896017195049270280216) (lf 12282388627) (lf 12282388627)) (node (lf 8707854107422429315212) (lf 1098963530625744908) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449944113) (lf 8781316786604770230280) (lf 7449944113) (lf 7449944113))) (node (node (lf 10330428896601853558792) (lf 878301993364799516) (lf 8707691956389057855526) (lf 10330428896601853558792)) (node (lf 11511056563710483300376) (lf 139649252048936) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 65426781003799) (lf 792718756635082774) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007273) (lf 9003056017858387312648) (lf 2007273) (lf 2007273)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 135249863294996) (lf 7305658333200028598407)) (node (lf 8486322021408760414342) (lf 900827140072210486) (lf 8781695128555888640080) (lf 8486322021408760414342)) (node (lf 106115557171377) (lf 9371756733043346669614) (lf 106115557171377) (lf 106115557171377)) (node (lf 17248821469) (lf 1107976778201088038) (lf 17248821469) (lf 17248821469))) (node (node (lf 1140973575) (lf 3539291) (lf 1153055655092715542) (lf 1140973575)) (node (lf 25841409253391) (lf 116557896908816) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912455614601) (lf 16845438984) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 1130537660177088582) (lf 15503777959) (lf 15503777959))) (node (node (lf 46732801187861) (lf 819734301515366416) (lf 135255500439656) (lf 46732801187861)) (node (lf 134702591025317) (lf 7896125281440327368728) (lf 134702591025317) (lf 134702591025317)) (node (lf 663629) (lf 1130500273023090702) (lf 663629) (lf 663629)) (node (lf 16577880243) (lf 107761266884616) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269907) (lf 810740302842593320) (lf 8707746005082144538672) (lf 1269907)) (node (lf 12416622745) (lf 8264961092519480180776) (lf 12416622745) (lf 12416622745)) (node (lf 14430150857) (lf 1130537656955863062) (lf 14430150857) (lf 14430150857)) (node (lf 2089087) (lf 135249326424076) (lf 2089087) (lf 2089087)))))))
set_option maxRecDepth 524288 in
private def p36895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa8c1559104a78b3e147be82a11eed4f0e118804b04954f062279354a77f058c0cc4737803e039c96447338e6e1a4439953bd8dbe1c1a1d5c6d504a50e961d583a508614eee23283b6a773058c0e553b78d9a155439b5239a46a48e43ab9236a76b1fbc3a853b38d9a4b9211fc229006e08fa909c163033d484606480f48eff4b84218877f06c9483e90892130eae483a9d8c40301814ebe4b288ad882222f445653ad92be22764a2889c842f07f410b53ab88c21d329d4c20103fa03ca2d9c5b30f0124d64a48934a74f20243a553a5872e099a9d1c2f10e9d4e8600d86aaa73f1be43a7539d862a1d3a9cdc49700d2133249bc923126d4e661ac8430a72f01440cd539584661be4355539384ce4e469608840a71f05a42f585baa71b0af437c806f04f94e2e04a887990f24e264a48842a70f4b0448c5385812a4e0e465894710814e0627684e11a2d4dfe762836b1b9923ae4a288eaa6fb1274287937b808e12f29bcc6ab0fe21df43205377801621dc4a38822929b11342374835929a20d49bac9050ce54dce24a84aca6e3251c465536fa6de4dc4891828522194dc614e829122014dbe8819137051644629b6c39717ed4dae114823ea6d309b43a753638fe24d8a9b3c4950d66139c2565365909a21ea9b1c77b0c814d861b586b50076090244fc3db1106251c44f535fa6be04c40919022a6bf3fa40958ff881f7058c0cd40f781ee003c07d5355a6aa19ca9aec7ef0cd21f0c409535b88aa06a4110535988b204341115341889a4d029abc67526ab11cc29fc90b121a22e2247c667091d14ee29d86210a7d249e322866e8923194c3958926891f1fbc40e84631029068e41b886e833b067400881a281831244209848e817f030400680bea6a701b405f535180a212e2414c01f00320452413c00b1052209a9a7c71b0a4d4d36066854501e9135e03d84d6a6971fbc3d688130c5e1e029a3c675267f2014490d2a71205217e4a2885e89af127c2fc86fb09ad228e2348816905b1b1c25b40878d920ad4389400780b6017402b811f025a001c8109133223e0154043411b8d6a08fa003c12d023e016402d805700aa001c80690a72152021e189811a810b127c4904007825a04bc08f805b00ae0154003933f226a408c08d80838106406418c912681070c541899028800f001c096812f010a020c043811f00b6015c02a933f226a408c890831304661bfc9a3930d04fa45bc1d682af0db6451c88586b50e0e247441688a307ba11ac1a8534988ce20429a3c2330de60aec13e534586b20ee29a1c051033d4d0621c847291434cbc450533d928e2462440c163039d205e3f788168503248c4514007825a016402d805700aa0e44003933d201a429c85483132619001e1c8812d010a021c02d805d00ae01540038001204244cc88f831304660a0413c86d90de60abc8b191090d6a220299fc05526594cf699e805b00aa04bc890932d893e4cb299ec391025a04bc02b8055261a4cf489a831320454cf637f805509f64c9a99dc49d0462014c01445b18b62190299cc54b0e6124e699a8706906320c449c53379b3636643205335a65e246a999c6d500a612ea998c901118d4cbe4a48878a65b17cc27d84d0a65713f497fc6f1264d24862f984fb09a922063838921047e20ce419888081a30804068431186220c2c218486ba5fe21aa994c49f09a14c9e24f84d2a64b1bdc991c6ff06454c6e24f931a907b21d433a883d121d4c5698a886aa6431ce419345738ae64afe41c887091c34afc470531f8e2e1d2a98ec7ef05021be437e8816a6371bfc269531984660a0298bc16303914c564ad8902842b198410a53138df64c4624f84d6a6034c0433a530f893e1bfc26b52fd83fa4bf2986c2330dfe0a02985c443091924fe461884d927e213297dc1fd25f523764ad88dc918b060446288579246215a984c65b0ab14c1e4a488c0a60b1bfc13f48ed92b623b2981c863120920e641c88e0a6034ae448252ff92b6252a479c90d11e520de41b88f0a5fb198c97dc443042d4be6463890110fd20463f78810a5ef1c1c97ac8c11292246a979c20102294b9638b872e92b30d0c972476d92b21db244cc899128a2542978c6f50e954bbe34d86a10e954bb634786910e954bae41d895492b325644ad8924925320e449452e9a54e252a973c73d10014b962008486a5c70fdc95052e1846a08dc218529f8e7a4a7a96fc28b22294b769668470a5b722cc431c94f10c54b66966846ea5af12842518640a5ab16ac2f352d3868211ca968c65704114b3e1a08afaa59b4ae445952cb888a063423b52c9842e084c222819ea58f195c3fc52c58da212f2961c8772583251c441475390ce11d23a8c7510d321d4a488c103255d046608c8017023522ee41e88ba912f20f444b4825904a244434652bf92562582449c92b11254af60b18028a577090c16e49278eda1fec49392b9929e253295bc341256b113c2398223256722c4958c95b10d54abe39e92ad88ba2014955c2232553258c439c90d10e54a9e4ad8958a54b10541dc483f92b2258441f8839129623843fd86210ae94a8e1fa92a18882121a94fc451100a11cc433c95912b622c241dc83b10cd4a762c48674842b07f40c7821488ef07f410a447588ee102c23a529b8c9610dc1045299889e088294bc5230aad4a561e6844b08e9) (ReplayFast.packedGroup 6 0x1b9e24b86e6917b01a4a1e411b8452046a11ec229047908ee114823a848308a412044b1892a12c2134c22b04d109861158260899b125c266426584560992131c22b04c5058645e816090eb22f443a4869917a21a2428c8bd10a12246486889091c7243448548db921a238a457c90d11b50ba645782e8905f240441748cf9202233a46cc92b11b1234e49588d2911f24ac447484f9256213a47cc94511f1214e4a788529057253c41548d7929e235a454c95b1151226e4ad889a91f7248c4a0484b9292212a411c94710451dde498877691f324bc3bb468d922e1a3247bc9150d19189647f862491eb23e431248ab91f61892454c8f50c49224647e862490a723dc312441191561042415c8a908210ba644882e882c3214c0b0400b9056002a411c823001520be417800aa93f1a84397542d83fa50b2a4ec6f7099d4f560fc93d4a81301a4a0443bf893e0efa9e9c49f27a50eae11883aa8b671fc42d9549b8d7608fa9c7c4a3271d4d3e250934ea6c30a849b05351893a4d42996c07b265920b624e882c810b01ec04240878de6021a0b5c1ff02d51e063f8878085df08d4177480f8fde203a409c7ef102520563f7881484fb08cc13e427b846609ea293c4a10a4d08460fe8210842707f4109421983fa0862129c23104a509461188250849b08c4126424f8462093a13cc23304f112e624e84b8897f127425f471f8fe61c7a26ac49f09a90d9611b83648b77128c2dd424b8462092a963c43f258d12ee24e84ba896f127425b545b8df6516a9aec46726b94c3603e930ca6671274999549980c601a481854978a9a12eaa4ac425083e0ee2a49c0290d3a09f29a9c2b902824d4aa48c2b9028202eaa47c147016d099e370822b28fe099aa46c4f9264d522e1678141016d134624f85db09a152260a09402a90f007c078548580e24e3637b9326a67b1b74a3f93ea9107140c24f85f1077d154e36f8883267a4ef218ec6cd0aa509fe15e806f04664e3437c831b063a09faa41c6f90e95509e1b3819e911b22bc44648cb852a509a441c22b092e220c4658267099a0e442ed81cea7b314942ae427f84fe0e8e1d184309183011c28793e68b8b19a445144af852a4f62256d3bd007a125c48d89191292251c46088cb095a12bc26685c50b821474478c62511e2179aa40c295013651fe9c38706a8fb003c08b547b8f9e0302a3cc3990bc2331a1d7c233075e1bf413d5477846609fc13e83a306211cde3318736a82f08cca0b53cb8df64f2a474c94f11d151d615b9304a8e701f49875471892a12baa37c22b04cd509e11586e1284d51b60908094a60b08cc98253f184564fc2478c8f1128a23e2982c3ad260951ae3709406a8d301dc9885467825a0252a32c6b12779505e37e9416a74f1c5c9d35463a5ea4ef2a23c6c70e2507ce0f99446a8c34e44048545f911a1a344578916a7c301ec9f0545d8b9e1902a2dc49f00f617e426a53d780ca4f5aa2cc6f109a7127c03884d2a8370a4c02d86e92835515e3768712a8ab0b4c389545383ba0dbca2754518d7a171c3c7544f852651361cb889f0135512e00f811ca89307d4a23c04301791436363850c927722343c788af1275511633386828a1b175428648a792b6229c208540784560a3ca0354438d860262a20c36f0b8e0602a1fc6a10e9d50f61ca9408a87707d402180b8a8731c4405c5437893e1bc428284d2a86b08cc982541b81361dcc3d5941b111950ce3dd83bca863079c05e542f808602da25ec49d097950b63308212a8571a443a75429882e0c8242cc94710b1509e1ca82668aa712740268552813708ac04d542582ba06ea9f0c6f1093e14049f054238d3a1a7c014542185e2045a9fdc49707361b9ca0493fb119d154e2aa84ba8a8f154c2a38640a83f1c5c3a5941d8f5a1aaaa0dc8af1285244e4a489130d19231e119827e906320c44635419819204f408b53a58456016c04dc6e92749026638b873080030264000809aa82f0ebc13f5415892a00cc25754138e2e1d3a0f4c1e911015046135874e8a1b1274286540f90c621b2a06c2ed08614e269c488c0a81708ac374839b04cd1436028850ca81308ac37582668a1b143425e53938456076c1ca93930131501e17c8264a80b0bc408e540383f20b3c05f5401863204629ffc91f0e0d4f661ca836f113e4f629fec5d503354fee480888aa7f318c42ab53f78aaa03d29fac6af0e0d17be37a87c50d421d522f5c5ef0bd619029f9d37112310d2e1fe834aa7e30bec132537b893e13e49bd53ef80fa4c6a3bcc7790da21aaa9f6c6d10ba64df2962c49d2589000e02c81bb0006025a9f5c39b27b14016018802d20091b9e37385e109994fa69de805d123e025c423c901108d4f9e0f7806d01790efe37d807109a90ef61de841d077d4f96020813b24214d861149360a7b308ac9ec53e385e21d429f0c5f309a94f7e008800d03914f7600681caa7b708ac14982652722025a9ecc6e100ca099a267c49f099d4f5e115815d03b20e5413381bb1112216e491885aa7ab0b5428c80bea7a701dc269438f8f6a1edc0e6438b871e10541c553d188ba4f3e40193cda5520882982c07d26094f2e2f884ce927b1a343d48913129224f29e4c439185d4f1e315862708ce204a0e8c041016e005c07a41cd83a200640e653498f6e4d229e2d3c5278e443414f9148a78f)) (q (ReplayFast.packedGroup 6 0x545636093730a524842a89c6c70a1224aaa88c051298524ae026892aaa1f51c49b9864d0b56543629e88d91155542e35f823ea7e31b949f8550986fa0942a83c6e511fd54061b69500aa0b01ec97f55038d824dcaa77c6f129dd53d6372802d024253d2a80c6bf048153fe28487128e3f148c38f54fd86b20eeaa7dc145069d53e612088a191420f6a42bc857030153de372805b025253d618094f3812a53c69c88264a9df13f49e954ed828a045a9c1c6ff04f9024e9c18092a9d70dec12554e980de02f2a70c82329bf212406f54dd8a62301aa6dc06b027603248da54d7807a0dac12054c980ca0e54a3754bd8be65302464c03f09ba23241205421a842246a81ad035017552c61ac8465077552b63479326a9571a3c12741bf837e05aaa50c29105f22f8a464d32f12364ef2419c8c910660902a4cc6c9049d523e36a8250834f069c41153afa75e201aa45c6d5049d517603681ed016d514e022824aa84f4d8435a8938a8434cbc120540780e250da42bc85710f94fa6023851101754cf61e183bd072a2ff298ec39529bd4c4e0c6930f888a471e3318476a3831ad438351bf807e51c412085bd284d1586370829704c9156e2ad86290ac146e696091b52812007ca6d51b58dd601a4960942104c946be3599463294546b618f903b8df24c6281cc31f280d400e48d93070b024d9a2e8c5d128b902d680180b52942442c28c903b20724304a585039a006442ca70903d207146961f58486a33f14a4396519988be122285fc67310a62412841c1632685410e1ac8384a0831bf413e491d91f624722d9c3610b6540de17686aa919707d44655003a9ae400a81ac61f016d175e2eb84bea0671a643965003a94240cc8858769200540ce28185192379400e05a806f2006442c05a903300de506ca7091c0a06701bc15c9003a61e469205ad0032216528405a90330a32522a818c6ed282524fe35c80c50072037c49f9372a007442c2b280b52942442c28c850327d13fae2979366919716f40cd40b5a942146405a94a1221653848019031207640e4a6494990a1e40dc35984d90c3e232c0a38feb217e528a807c4670861232e35990bf29463fac821891925824dc4266900b00da403c46585e1208240d2821d3bd052a410c8419034a17f4c1c48d94ad2779400ea7080b52942442c28791990aca532426c91bd2372400ca5591aea10712141aa50038d660a54383891b12324c1c84194a300da07bc8059002a17b218c94d508380c24b0446590bea07f0194465500b8082523a05ad4a10e225284885900b016a5284885850329621da42b291a4816b528488580b5201740ec2b291bd2076028c8e344ad8362209a05ac0b5059e0a0ca5084d9095a40c481a8065072a099c35886b3207e4fb481b44ad816a528488584ad2332028c8cf44ad8a1e12b416791ad0d66028c14184d9267a46d42b29313235d12b602f828309b20e542b2850329be46e205ac2cf2942028c05a828309b2420c8079031207640d437085032072526428790370d6625041338391039e058c256900aa10752848859083217e0b3c05184d909f24c4c85e5083a942028c05a84d9221653848df94bd22164664a6480610506442c84181cf0722514ca37508380c20a0c885815b02c6514c13280610456442c2b282832372420c24a86b3007a1c1c98e891aa8a74b0448c856523724ede3598706a37f5384a6e94a1221652f48859199014602d414184d9221646fc1c89453039d46fe9db91bea8a702cc056801f27ee442c2b29452a37f018413386af0aca46faa73c39104cd467e2b393110dee467aa6ed4a1014602d4141910b29c252f42879003233208ac2b294dd092a46e2a72c919277953760628061299215948dc803929b9538e38b8778a9c3140ca5051c78ace4c4437b91c6a9bf1acc13354dda94622fc960882328de056ca6dc391039d53663588706a94700e4a5154d78aca442aa6ac6bd28e1331e0d581a9198d534e0d684cca95b0a54a569034a0831f5c82054d18baa12f2a67c2f904c9533602386c7097546662b29198a99718c434154c98dc21bac8de54c7888611daa1ec7e50181432630b84bca18b50f48d891970522468a861c6630425400e2b29002a1830ae4037941aa17f159486150bda18a42fc86090c9217a1acc0308940a943405ca6094a1221553160ae8035018a209a8e0c5670aca4702a61c5d7258953060389328a97f01c49c954bd8aca46f2a5dc52501a152e67238e490c8152de417888aa96b1b0c38954b380da072aa58c769206552be80b81251fdd52b63f49042a9571fa48e154a980c20be43708264a94f1bdc26a54a5a54a1222a51c53126cd52862b29108a92f1b3425d54918dda1c4c40c92eca9171da481d548181c600a2a3bc81f018151ae32e8445042d515603681ef0171514e3b191bea89f1974109503d8aca158c81e543da87a469c146919aa87b0a541539194a8370c54a03c6f904f94fee35993bca7d346943b491bc8017215c00553db8dfe13529c9c6f109a94c760838826a593192c339495b856e51da4a7c05b27b5252627293e8928f0a4c9c9494583fa4b224a0c6e1290124c602d944e925f08cc98e492b893a525a491c0752921245e035948a922b015ca35490d8dda5152485c3972835240602d945291ff016ca034779893a1de247ec06927f5) (q (ReplayFast.packedGroup 6 0xb34690812d09be02544208dc3a5822866a678265280a3652467c2831ce6127c77a80690dd6127476c80390856108426e86b31b865a0499888cf28e24dcca5184cd0c9a14ac2d5885311be15d407e82f906422862b40c0690dd6080444594a904ca1da46ca82f11e1a59f60a181129b87127476c849f1dea137438182831ce601a401c8d2105be04b41be837f012a370c79a8843260e5352b3bc63f03fe18b410082330052127424f86950abe59dc6ab8ed91dea00e4b3e8e4d049e0a0c15982b51a423c7c09684eb2cff017436f86b327fe0252b3ec49d1db200e434a86f903fa28cc4ea853101b63c34b3c8f1f2cf60a0c14d87130a2e3482b3dc49d1db21b0401c849f1dea27ec1608d2109be59cab3cc975093e3bd424e8ed909ba0a7408d8a2f13f621fc05988471a42017404a56778c5a18fc24e855f2ceb1cac519567380ba4e2ab38c695093a59c451985371c8a093c15a87651da959c669f824f056a1d946a9566f83fe080450c8a17005159b60d5821eacd70dfc126566984d60fbc16f5667846a08cc19056658c9656b2b31c3832c89598624e84a10aad597e9818672acbb040c2c5965b8446596698a867690a32144487565781de0862b2ac2232ca74c543394fd3a4a23f4c26f9264aca313a42738fe2ac9f49647e584ed24bd593607e8154ac97027cb24c34502ad591eaf588d4ac271174b0955c9882e104c13695c891333e648e2829723390dd644c83748d431b2c39786a10f3559163698252ac8711a4194c7b50cd2204a192c329083e0c92a16c18f2859587e222961eac8316ac454563f84d60ef2448c8910ff558963e19624ac7b1934a86563b84d6525419156398d92094aaebc57f2bad58de2348814ac6b1974965486790ce200ab19c0ed042558c62308322ac5f1bf413d495988c22562b16c405103e122ab15c4052c01585622e87a52c2958a603a8278abf357e44a856278e7e588ab12c1c30775588e22e8804907f1cf441f562188c20d1c243561f831a0842acac6cf049d0c1e18395950ae9570e0b695c2abfb1184afe561d8ca61feab0dc1652c331df42dd56178882122ab0ac1b9100e584e9548224a88b2074a22532181fa4c82af2c45d2bc9582eb058306ac230fe4245559b8806566ab07c6cf049958363db8812ac1721cc44a56098882433ab03c26b0645581622b95c6ac07206c06056018886122a97ec0ed25f957fe1a1848c8b9705b42e555fd868e4b8aafdc51d0a79575e22895d6abcb1fecaf2894aabf323ac2e555f784ea4eeaafac82f11ed57ce2288802a34b117c8d255f18b3e5642af7c43d0f1a1fe2479c8f30bcd57a62d595e8abdb252caf5d2a72bcd57a62e588e70a3a22a2af3c45d2b8d57761e895dcabcb4a9cae355e38c621572af0c5250aba1564aefc6cd097922464488954abbb0cf423755db8f3a06941de55d9a59a1feaaebc73d0ed9575639587f6915f1fec29cc8af0a71574e3d2839f275b4eb440155d18a3a14e2ae7c72b0a71227644e886eab9b1be413d55cb85124742ae4c1110641571e39e8804ab8b164433755c38f060e22ae0c51d0ae956fe39f876c8feb1cac3fa55bd880a030241fc83f100956ee086822486e71e341b987faab73206c24655b78fae122a3b6c76d100956d695f8574ab67117c1f68486ab63117c1f6848aa55711749558802ab5f1bec26748e191c215c2ad5c51d2b5556b60bb820886e722641b955ab900a23842ba55a9832e11daad3d2e90ff156961a384610919568e2308326ab431974a63559f8f4a200aacec4012b370d2406053b18692207c9d85599a5da515aacbc6f304f5565644b88e483bf21740ef48f391e6258a457c8af12a9564e369824cab23149c320558f92a6236429e485d90c62172950c45f07c24a82ac6c3ed0181562e027824aab130fb4a3b5587834a1e741dd558584d60c82ac1c6c90499560632e92faaaff197410b557d80f64ca2867c45f07d6122a7d0c84f10e13da68678fa100d2019c7b44fa1a19e3e840328f6ca19f016402d805d219d55ee360823eaaf3079c9dc55778d9255d6022824ea97f1414a5f48a1aa020db4450557380ae049c04854d783ba535c43c8000aae3210c997936aaadf058c0f581cea897176ca2552bd80e64af2ab6c6eb04c94e2e11f812d271555ae03a91aca89701cca2581d2aad300c4096938b2a61559e18f811caacb025c0038000aac7199c409556180ee4e32aafc6c90e2555760258158a9ab171ca6a555b80662522290d30700b608ac01986b3104e51c49b985212ab319342ba88ab907222aa81cc0752071555e423891f2aab1b8438353e3a7c60992aa9c5db099d554601888432a9f4cbc08d53a3a7460992a1fc69b287d5536025824eaa9713ac9db554988fa10c2aa3c36b0475548e36a9522aa8b211c04a51bf8d8246faaa1c00d04a155060ab80f6aa7f1b54029824eaa7b1a042d3553b809e1b4c1c18250aa7323bc2f15537809a12e2a68c4f529a154d6358802f2a6707744a455318d6a08faa97c6d500a612faa96c45f25c554ae0198096aa5319040b285baaa4f13949de54fb862653eaa36c02d00ae51b2982c2b1260954962f984f527b5548e02984bcaa4317b42f4864090af215c12053ff908e4ffaa8fc4f3125554760eb8096a987141ca61551b8d66543aa8cc5d526a1545e36a85071255) (ReplayFast.packedGroup 6 0x4dca11fc7651c45021e26c84ed2ac23bc2002c12d1e3e1ca401584190c7e07f43168427010e08e411486bb053608fc43b887f108e1f7c6e5855d000a125c02e938b0122137c2718ed11e2a01441c68dbb06e22e5c61980d702de208a002c63f0c5a157414d86bb047e21fc423887b109a21dc114812d010200ac6e884d9000a024428481532ac23952284c02b03fa2bf456f89730a663cd406b8051104605bc6dd4005800a015c06f85330a11374614d86bb047e21fc423887b109a04b49c5946d000a037c2998f351b1a3bb427b95609b97021c14d86bb047e21fc4238f1f0e5200ac100932b1b964e2ca36805d00b63624ab38e669b971f7c14d86bb047e21fc423812d0056395402e84df0122374477080511b961fac0ee8ec29ba31fac3168419047218fc21383871ce607741b6872b1866157c02887e51ba139ce3f28ec89cab1f9478245099b1a558477640878e5207fc10080870a12395499d804f04861f7c72cc62d0c7e157c0fe863b0bb21cac6198b9f18c21e340bf8dca9cab020416b8dad8fce3962422d37327120252284c087025a020478f85092cce2b94376863f0c5a1d9c395910b17ae157c2ce94468a131ca431f81ff0c5a18ec100933b009e1b24ac1855f0a122114b3585d91a420a3c7318dad1cf614dc2e38c609a431cac5eb48459cbe3ab41478d208a13106421383c3054a3952043cf1f0e52106431f81ff0c5a109c100808707860a9428488452676013cac1855f1cab0e245eb87d90a6e3ba2422c6ed118e40e46bb80c51089142678f82b50a1236a610095668a13021c09680810e5200ac6bb93e1018a3954421884b01be14dc72285091b51395602b82a50056025473995729b530204294814f0b492116152812d00560e4474d8843108a212c14080df0a6e39140288da91db20f6c1b78e590fb23952043c087056a0afc72040879e3e1bb409681ff040240e446394252676560c04383e709b23604756893f8a6e24faa12c7eb1c814f8631f862d0aba054c885853315f93cc62e3837118693c7e3b2875b1e461f947a04f0d875a4f7a76cc1ff03aa07740eb8e411bb20eb40e44e9b825a00ac31f86350c5a18ec74d809500ba0164a5c93e11bb13a6e096802b0c7e18d4316863b09b239ccab980911aee017402c94b91bb253bc9ed81c30aba442c2998b429ce707740ed8da91bb201449f08e4509be391a726c5db0722365602c81d72849355e100967c9a4314dc5eb4a338de609f250cc5f107751ca6713842b0c5a18fc10081ff1a424cec2af8231005228cc11c8729084259c41918a189a431ca421581ff0842080474d968d2ce636541938323046600a46908d570eb6356a6abc5372d2134860fe89d5093a355c7268ed901b6037429889752cf23c3478f81432cf60a6c6904d9583fe0804b37968f14323cc472682fb05fa00dc7398d950466044c014811f0d3a59e413e8f1f050659ea50cd66f040204740ff82012d0208cc014849d14315a4624e875b1db95a3eb3782011ab60bf408e8d2ead1b3a6c394842b0c7e07fc210862d0402157c24e802904660c8ca7f966f2d035a0417e82f91ced5a0631f86350c5a18ec6bc82fb266d53fe100811c9d371ca4215863f03fe108431682011d36351474f968d0abe127401482330646396cb378301023a35f2394c63f03fe18b410087291d3635145198e3f2d1a15742af849d005208cc34f8e5b29fe0a0cb40949b1d1e21dc375806925820994178811d021a35f2a7fc2331cb61a7c34b89f9051653fc74b568d9c7e07fc10096730a6614dc7498e8b093a00a411986971cb612ec28585091a120b6c14489f89467351474d863f03fe18b41008231267600a42af8e8b0a6e28cab45ce6305f23612467c1ff0402233ab44c201023a4bcc178811f29e55a1e9c88094919f093c118869500511ca646787290c5a18fc2af872b2ce55a1621b9677889e11c2b39c1ff040228c451980289e6b3cd4299852f1a913cd66a785371da12866519810d1b0a14dc6974729919e59dc31f81ff03fa18b4100849d267600a434f89d314323cd42ae8a312d0627e4b408729016625c42c080db1a9d1ca626c81fd13a61ca42bf8d4f1a32442c77680dd2ce55a0e6e185112ccf599c142829b1a09599e71d828f1a013cd6284850b05b63bd64fc8dc39b860a741488e3a9b87392c1428e6e943308040ff849d00521a5cb3b863f0c5a12ec2ae8dc314321a7c34b8283053a0a143898e6e9b8708040ff933b1c0d286610081ff093a00a44fc86a50d3e4cec2108a1905b628f4b33874e947b050c9794a1993f21a9434f842b08421d3c19092f302860b5c3f38e36919f59dc0ff8635084208046ab8e73119e00a4118869f0d4a393414289f91b863b64b408ef52d0628b42618a19147a22149979531047e3c7c35f8f350e961ed43ec8812ad0708c46ab863f0c5a5a0c518855d0a12142c16d568383fa274c11880db12e202cc16d85090afe3c32b40d327280b13e427b82da9b8739cc1188e4d050a355c4fc81fd13a61a7c31f862d094a55ec2af887714624b0429880db1e1a25c450c8ef5264e4cac05982da9433080437580691431233eb3b8e731aae1ce4100849d093e3b6477a80390dd601a44678e4d0d820a149b58dc310ed233e739849f1dea01a4375849d1db200e434a8201049e094c14188cf1e3e)))) (q (q (ReplayFast.packedGroup 6 0x370c31f86350c5a18ec97f96952ce70a14a5c4f35ad862bec0538be292ef1084215832114a2262470f81a71c1e35346a08d2f1a7e0a1409582f9093e07fc1008be51e6200a499389fd016625da5f2c63f0c5a011c2ac8be516162b9c2bd80ad16112f9605480a717c615ec5f24a519c3e5aecb5a842108565aec190863f1e6a262470f81a71c1e18b4b5f8a510ab25adc298967318ae02a472c4a51884210ac19096bf026207fc10080471e6200a43528a510e9e5a02528c97714a202ccb4189fcad7f07fc10084db2d6e011c79880290d4a1d3cb408a16ad773cd44c48e1f034e383c002863f0c5a5aeca7f96bd2d7e1564a6e84e109b63b52a6ecdc302625b04b618afb014e537470b56c3815a02a457256c19b8604c40ff82012d8200a2b5fcdc3026207fc100804700525afcb60ca2d2d6202cc4b856bf8832109c26c84e12bbe392c2e985d51e4e36fc1c6837114395af6b558004a9ff10ac21094fead7713043b48d532d565aa2b5cc7691aa53cd6002863f0c5a127434a86a31e695ade2b28d84ad6b159469749899c3e08040ff933b0c7e18b42ac8231034e011401496b31c1e34ec10081ff04620114014933b1c2e04c429884db13122a8c0598a0f1c160a4428c8e22ad67127c70d56b183fe08044fc89fb00515abe3a587e710255aa6b548d4cad5b07fc1008dcb2676529ab55c6c325c95aa62b18d5aad4f158c76e56a58fd634323f0c6c3084e18ec38b86ab0fc21f543c056a3812a4e449f8569d8ec23b42a30c05b28c24fc2b4ace6b1cc614c462b5693829e2b9a0d3c1a72cc74d94711555983fe07f4027837d03ee0662a9ece771cce15bc6bc553188e214fe29f929ca9ff0c8ca7f54a7805a00cc6a453658fca38da991caf3066e2be28d6c29b054a39028cfd36501bd233e20c84272b06233c0278388a00b0f9c1c44dcb806200b469f4d11809e598a678c6ed0e95069e0028dcb235a069cb3e897389b24e344b984eb09ca59fa4b9cd1509ba34420d3c005235a1c5c6e584d91c1e07fc100931b0d9a4cec0d38cf11a02346401b829d2a62138443d8d15109a558467a919f0e51069e10081ff1b964c6c99d91ad09b2383c15484ed09ca5a546a7900522163bb411495312ac2529c43b887f02a636342f9884712e6031402b8def034e55ca98dd31b09d613b4768531b9a32139c68851ad9c56383a5c5d31b17153d063af8edc9dd310ac2108201023a4c8c9e94dcb9c1e07fc1008cfd05525a748d6933b1b9600b40968ee92d263c1436f805d012a210c420930726e259e4aac875f029e3b7435993730a5254f47a055598af203f43af8edd0d6651c49b985ab0a565562715c75f1c555a4e7748cfd2d3a10ac210820109f65a4c99386ff064604740a74dc79b32371c6fc891502ba075c73b81bb07224c62b48c05700b202146b74f058ebe3be2774d69d040207fc8d6933b1dd259fc67e8e0f1b9604b4016800505523c1472a96910db21be4733805b2d1202546c4884125822452b48c6b30e2e1d3c9d38f010dba4ffc016946d012a362402d831f1ccd3c1672a8f04acff39547664ee999fa383cb4e91ad1b9604b4016820103fe4cec154805d012a211c48f967f277a1ac477087db1dd159fe67e8e0f2d3a46b46e5812d055200b4b3f5385908e247c9db4dcb840207fc99d8e0f055200143908d4900665a3c6ad8e552d22372c6a686df00ba4e14b3c4dcb806615e472a96911b9635328d6d69d0af2383c67e82a9000a1c843af91ad1a7e356c0188e551a9a1b7c02e9691012a21049b896791b965a866a4967d8d9a59f26e5c05d055202544218dcb260e34bc2b5951aa35b383c3af969d19fa0aa4b5091ad00ba55a470356a19caa38aa98dd31b05b55a7e283854b0ba612dab48c11f25e65a42b4ece0f2d371da470f56978ed25a5ab4cd4251bcd5a5e3af8f10a35b0aa4381863f0c6a18b431d94b92ad21d7c02d805700b23be47338d891bd640e48d683ad05c15a56099812d1a9d5a4e97984fb1c1e2becb48c127025a34bab47c75f1c1d5a3614e9530acfb152c04c567ba66a4f8279ecf3d0df21bd473f4f3d9e7a1bf473b567980ba1332b38c1ff03fa013c0cd566f8e2e4e52b33c28b1c7d511e366935e8127024c373542583fe17cc0e554238d661ad474580531c7d4f8636e8706a7131b34283935f8a9612ea79ac5590e61296e1b6839714b53cc60ff820128453c7e6be856f1d3d3b0e7618e8e9d933a3c2b18e929d873a4c2b28d7c97d70dac1cb8bea9d5b1fac7434e9b90f20242002c0051c1d3966098853115f900160028e269cab13ec9c64d5f80b2075c0484729818a048c06f40058e523c7c0028cfd1abe011c70b862d0c7e011c2af8043008a14dc72a8e590ece36ea72cc5370c5a18fc2af8419084e14549c68c571b6e13746df87df071a396272acdd10a2a4e3462b8e551cf7386c26e8e229ba33744739c0a715fa04c470f4dd19caa011c02280431ba207f45cf8bd71b8640e47398b4302ee05e4619879918c139ce052935f15f93956023804500861f7c6e8c1fd173e106431684270c760e342ec8c3302fe31826afccf1008e011402187651aa6357c3ec8d669abf34cc69f8d49083218b4213863b1abe0e342ec8f30800b00143b28d530fca359a6e5c05d0402047418f8d41051e1bacb444005800a08fa284c53709d6) (ReplayFast.packedGroup 6 0xaac71156c785065b143f585131cbf2944720ce41053e0a4c71d4e419cbe0a2472056c59c0e0a8c7114eb99d720a8c7204f3185563cc2b61d6c31cde0a2472556c3852e0a8c71d53a99a0a0a2c680500b85420aac6804f319a3a0a7c725451983ce02da054d00b050602a43798519296902a670580a91c260a0c1438f30a01702a41418e131c460a84798cd571c0d02a60fc80a89cf715449d44dc3a5e604ec0a0800481530a0c6ab80a903fe375403681c9075a370a6abc0452b2902a605482830c7e011c3168041001a00146ab8dd18ab21cca6abc14d1aad02a6141863f0c5a37440548e7b017a402c798850f0ab2396439856af83360e3272cc1ff04023962798c1ff04021a8c35280289cf701bcb618dc38fd6381c705828b1c4502a6b6180a900de1fac6e140a9ad86374414180bd016e02a409d8e7b0a32370a73dcf31034a0a0c21581ff0c6a108431d82010466505c13e8029064e127c35185fb016a3b0c14e96af1cf5599e2b28d909b87370c74b96671cb55b0e1419594ad831bd43a74dd1ad8205240a6800500de1fac6e856c18506355ab5dc2f12d755afe02e8033012a210c420856b260e4dc4a87967890af1afc1b88856ad7b1fac1c456bba5820992b5cc02d28da0314b5bc1af10815ad614782f903b60e54ab9939104c15ace36482c70e2521e643c9360ad63052402080baad5307fc100823300fa00a2b4ac3132d291a2e1448094835f08ac960826504c21a2c0d788228c37186c30384cead4f3cc4993408789c6021ab4ec00d02395a56100968b80ea0472b41c657087e1feaa7fcea9051e3a0aa6ece9f051e39da9fed2b308e14e0e74b84e51d1d4d7e0868be2a5f301f49c14f35916611b277ace5105463c8a73dcd9129ba3c226e8ce0f1c460a447054ae783fe07f49fe4a3d8c7e10ac31a84210c5a18ec1938ae7021a35f46c693372d02158c03e8d888fc30a9472f41818036007437687e08017002c0c041a78dee504a056c0051c1e34ec091812d1ae601ac67e40058152069c28a8005034e02a42ff80ad03fe080451e8231008a0b34014849f12ee28ba51ec005034e02a42ff8e171c1e069c05480050bfe02b41418dd11a7614a401c8e072af621ec4268729147939ce01f86c125f255ea51eca3d1ae5374600281a71ba202a42ff80ad014e16926e8c1ff0402374472cc6950d2e00a26e8c20103fe374401486a30e620012715ce510ade35da6e8c0050d4a1cc22ffc6cd008e142c9af40ad815a383c2ff823104663bd26abc515017d17fe6ab81a70bfe02b40548e0f1c2e14545ea8e7b271a38aa6abc1a71aae01142ff8e0f053a381a6abc5ff1c1e08040ff80291aae1a5405481a70a2a0a4414e82a7017a3cc47038e0b1c2609441f288c69aaf127c05680a9034e145450589779cf6385a4b6c04303ea145405e45ff9c4602b605481a71c1e0014215863508421b0c28b87130dda1bcc3778f310646205c0228d572d022f342158421064630ac39e8e51050a39da054c1a7000a18fc316897704665a0c2ac80a9015a17fca218f088bff069c4bb82332d0602b47688d4f01521be4707800503fe08046e89039118e36340918e590d9e01141288029093e3bb426e85ff054e0f9c75a45ff83fe07f44e8896d141602c44cd8e73142217fc0e58a13035637ba739c5bd02f259c46dd4e59815a353c70789770152374481c8d8d0246069c11996831da2001438b863f0c5a156431d910b053a5ac45eb80432d862f54253873117b21b2c2ec4dd1834e25dc1199683015a353c00280a90e2e18fc31685591c1e07fc10082bd0566374401486950e6137468858eb5083207f42138043014e36ec1c28e7306d62e5c06d8af4815b18fc31681a712ee08ccb4185591c1e07fc20c81fd084e080479a81311ba20a0c16082bd056653fc24f80290086029c05680ab070a2bec72c84e71b662b7c569817715e9396672c8ed4a9ff1da476a8e4b1de214c401c86c126d6136c97cd2f926e537467078769000a25dc31f862d034e08ccb4185590152510c81c8e0f1e6a07fc1008ed50a6253fc24f8029008637446df54ff9b2253762b28ef09e6b25dc05480050e2e18fc31681a704665a0c2ac8be51aa61b0c3964be58ed2383a4c4c75f1ab502a64c48e0f01523c443af8f088153383c0d38977131218fc31682332d0615640028be51e6a1bfcb5c94dd1cb202a499354ddad3a3b7279ac63f0c5a1564b548f350a6239640548c5709b6139c7784f35ad4e3b325f2c1ff040200a434a86a30e61294637994b49313069c28c89770de6069c16094b5000925de4bb94ff12ee29440d389891c3613e4ab049899c1e069c70f898914a25af431f862d0ab25acc69d8e171c46139ca6e497794a210ac4c48e1f034e383c0028421064225dc5f296812062370c79a80372ce65a3443d887f109a4cc4b4a94a32d155a5609886cd008e5a0c4b896b1016612ec29487291b12011c798948cace7364417c8e6e9e6b38ec17c8d7697cb10842158321142e387c707897702621084215832114a226240d381ff04025a0c79a96b309b200a45f28dc315e6029c5e64be58c7e18d4316863b17ca4bfcb39568383fe080424e804700513cd670f8e0f12ee04c4210842b064229444c481a70c7e07fc31a862d0c7608042ac96b300523cd46e196830a0a59ceb398e66ad07)) (q (ReplayFast.packedGroup 6 0x2a4713863f0c6a18b431d809510824b049b884cd0bb634fc6be8d7927e2502499b83910e2e07346bb96c11b3935de04a88412582026c0f88d809a7f139436f800500aa02b4054809510824dc426685db2582210c983842108560c84040807f001a389c2b78d3f1d3e396c38b940907225b040e68ea5013607c47434d3f815213942b28e27295254f4735871727121cb473185291a0b1acc9b94a03800a015400680ad0152389c74b8d531b2200b46d6809510824b045018df300f239bc47fc6eb11fd280e6c88005095a060404081a500fe389c006856f1e461be438b86cf0d0b4da412744ad8302001402a80ad0152389c21584211b9636fc04a884310824cbc9b88e2b092e34141908275064e01e413684ad1d2e392c6a98d911be608a49c580c5104e1a140d884cc895b125c056800500aa02a46e5809510824dc436f84cd095a35dc69f8dd9018a06c40dc8a03104512b6056800500aa02a404a884126e21b7c2668497108608a471d8d7d1a8a377c06284ac9c771ad405486df1c4e55a43b48d2f2d7e5a846a74e2b9de2046c7234d05800a341404082db04e601540548e27030236fc71d8e411c563434ab489889c83504c7134e3b800a020416d827300f202b402a80a91b96389c0c08dbf012a21049b88843265e006c74b8e4b1aa636446f9957b271615bc3738ed50d7e3c8c79594e31e4d36fe002800d270636fc2728dad9b5a138c7844dbf9de213b42758eed1d9a59f47824dad89ca137c9c48ed49a1b3c7c7474d05815202b4040814f15c906060568005010202a403e807703020b6c682815315c93416040800500fa060416d842100ee10ac1908055001a02a471381a71ab634147378e3b1cb635046868e629ab713cca234d05800a01546828e9f1e4639446ad8edd1a1b13acab44d059b96001402a80ad1a1a222c42380951a0a0c045e64d259d2e13ac7454d0d8dca4fc41328a3d860235f20c0c421000a01dc215807d064201ec02a80ad010202a4713818105be28f40d38d151a1a3a7c7458e5b1afa3a5c6a284eb29e934360548d0d1a4a36643af8d909a4b33d442092c11a3a2454a838f229a3b39bc68cc75f1ced345627985009a1b02a471384d90a02529c6828d0d09d6398c6f39559122a36cc44588471abd343668294a71aa637cc73796731a1934166c884eb1b0928f6040800500fa060416f807700f6015400680ad147a341468a8d9109da363268ac4d9010202a47138d1509da4c6c6f78d4f1cd6577c01680c505f217540d78dbb1082357a68acd531be639bcb39802d1a1b03140d788412ab2357c6df4d0580ee01ec03e8055015234146a98df31b2239bcb3996b89a0b02a402a807d00f601dc3b48d8d1bde353c7358cf5005a031417c96b699eb51b469d4a3d8842001403b842b00fa0c8403d80a91c4e396c6be8e971a8a377c749802d09da53dca368e9f10821c5c37b92c127d63a943a688091d5106060028077015a02040548cf51d2e34140a98181147934166a2800500ee35f403e8e5b00aa02a47138d0529ea060474f4d0589b213ac2808e8a99eb00142108077085601f419080ad010202a40c096812d251f8698087fa8a03152c99941818842001403b842b00fa0c840d38e268153389c280828301525b240c086cf1a020014006824e8303060474b82a31c7d0606154829b1c9502a614186c319ea08c46808005003a0604377941f015233f468287e11d3e0a9475f47e181520a0c67a8d0119fa341400287e100fa345403a856f1a19345674782a51d6134366c082a51af934163ea81819a0a02a41418cf51a0233f4002807900f601cc3f0818129ba34342b78e8f051e399a686cd7d051e35e2684c3e707fe0732682cd05015233f437987e10fce53fa682ccf505063404002800d0d8609440548cfd1a0a1f9c0c083e729fe10ac2108075064e09ea682c2830d8633d46808005001a094400e80a919fa08c42158421084e18ec1dd87e100ea09ec19387170d561e4c3c047e19a0a1f8472d4d05851e0a4c7434d018096565267ac0a919ea342468080a905325a9267accf51c7e36b48d64cf5853e0a6c75648cf80a65652280ce270c7e233c31685010506397a280cd25119e02a41418d052d2a390468c8cf51a1a402c68e8a510a02159468a4e41919e0a0c0548d251a0a5a547208eb91b023ad452885010aca3ac2720c8cf050602a46928d052d2a18fc31a862d0c760a7c798910b14a21404a5c96cd207934167208d011a0a0a1c6864d25919e02a477a87eb1a493bd6141863f0c5a397eaca804b00a63742692c2831cbe5a54b56941b1a4a3bd4b678567282d5ab672f807d2d5a346468a856519e95ab6b6796cb0aca505e88582a31e114ea608e8150a67701445734d259a3233d42b38d249cbf5b0c9d48d1c919f5b1c467859d0e65233eb6896c92d8e052c1418e5f0d9e5654027933b0fd61f7c467533b850609341b3820103fe4cecb568e171c46369414b82ab09d6382c70994172cd638cc717877329aa20c641894509cbf5b24b6296c90506397ab68d6c905060034aca96d12d8a397e3f58e5eada35b24b638283001a56540a2851309f65b0cb6596cd1dea15bcb67cd91054635dab66c6f9062a504ab65cef10546391ab64c0a919f95b1e0548cfd05065b1c3679595009e09341aa83f90832109c1c487df1c26) (q (ReplayFast.packedGroup 6 0x3a2c6c28127122a02524c4c6cd2a3d2456745968113111486713868503fa0804280c00d01f106065f2808700fe02a471381fd04021404290800d00aa01dc0c08e93122a39aa290c50117ca021c03f8e270a4212b62568e6b00b628f2256c42b0842069c2568320947b1b8451e49159b1a049cb438914947b02a4713842b0842069cb4483208a4314045f2808700fe0204054842b08420c8c2908e5b1d263a7c573804b05b613ec7748a3d17c52b9e71385510ef1148636596810a42015c4c48a03824e02524c4c8412582158468e46cb81fa14863af85208a032f94043807f0a02383c365807d024e280a365c07d1b52395474981271b19140603f8087093e5aa40248be51c4e14046dd85510e651406054808700fe1acc03e8be50102389c0fe8ae710862104983932f258221644c494710a0236a472a95408a0301f424f96a900961acc2808049010210ac0fe842119ea0c9c97c930d05c20fbc1d686cb1c7e3a4c12084fb02fe2c9a365c6ff0d9601f43af8f111b8e13ec2ed93da99eb03f4290875f095a3a4a573c6ff00fa025402b86cb1b52280eb4785208d97015cb488d8c8a4318fc31a862d0c764cdc2568f108a033b640bd8240810f01fc71380870a02148401580330ef2155470b452183fa080429086cb023e03c2365c7690a4202a471386cb00ba025442193070ef226262948d050d091de60fe820101f11b2e71381fd0402060477645219c4e1c5c054800d0092148429480eb0d964c1c68287690d091b2e36581ff1086233404a8097024e075470d86df099a176c97981cb1ad6075c6b746cb8402017402d80571cce36242eec31f022514860258049009a034c05481fd01ee047c2908843012a000402e805b00b207547668db71c8e399c6f586b329ae3c3475845218152389c99785211b66391435a82410e620dc43658ee08a434c1c05486b30a4236dc72394d729aa3ac43f18efc8a4302a402e86df012a21049b88779099914060548e2703fa0804747805d0a02148404a8843108e4c1c48f85dd01f2508c9de45dd8a5215442aa8e9326ce3a2a290c1fd04021482280c11f03fa03dc71385510b1a3a4a043c07f010e047c2808e8f1d3e389c0fe85631d26154407b4501823e389c31f86350c5a18ec09381330ebe4cdc7888e7b001a4bca043c07f010e177478280d30152389c02e86df012a210c420930726e213343af89890a021de635987690ef24dca4c4c0d3009a012c76e8e510d66540c3b487798a3a543a342c5510aaa3b422eece27005600cc3af850183fa08042808edc810f021c03f8e9f0bba3432290c02b0a41177603a8ec9095b04fc979408780fe10ac2108323010e3a3c74f856f095a35f2290c0331d1614062aa80f8895b3b240d9c13f0231021e043805b00fe02a43af81b30056012c04a95511ca106ce71381fd04025a5c0c0c55101f1021e68c8e5a80ff001403f8075010e060468e8e5a830302a4002807f00ea021c71381811b7e12b40d9802d131235120d9c00500aa02b4054809510824b042b08741000a015405486e1015a025442092c128de4dc4421842b084201d4191807301fa00340408e271df237e424b84cd0bba06cc08c81590af24e242908edc895b001402a80ad1d2e354c7378f23005a5a8a043c1811c4e36fc03f8e270e2e001403980750302015405680a90a02021c6a68e671bd600b404a8841258215849f582f12d823c02043c0a9015a001402a818100fe01d40398e270e2e021c280800d0d0a12b437a93a71acd1a16713871701fa02a401680951086210442392c126e2247c3428ddb0ac20bc4b608e0128ca026c6fe87e31bc51a1636f84cd092e15e471387170e7202a437385dd0d0a1584a0482f103665b0429093891dc91a1639c8e271e7a39fc9d38e828a033bc46a98e6f1be600b437588fd012a3cac42096bb2d81021e7138717000a01fc0398075030202a404385010d0a3bc47378df311fa5b047954685830201fc043800500aa003405680a90d0a222c42380950002529c016802f03aa2b9c69946858152060403f80870a02389c38b800500e601d4b6086851cce37ac9f58f008d0b001403f807300ea015405680a9095a00b404a884126e21a143b48e6b1bde23f478c46859bbe1b9c7524501800a01d402a82f10a023bc473386850ac114060028055015a14046a98e6f005a1baca794501800a015405685010d0a15843b48e5a8d0b001402a80ad1116211c04a802d1a7514066a78e6b005a5a1c2b04087810e3c242728eec895b354c69b8d411ac6139447e407f830212b403f8ef11b123a3c0548d4d1c4e1404a368841258252a473386cf000a00343428f048a0313b477684d909d61404766407f9c4e12b43678181000a015400680ad0152280c272807f19ea00b404a8841108e4dc448f8d2f1afa1de43af8d988ef301e46b78d7d0e721da43bc4d2f800a01e471386cf001a15942b787791bf21a1638b86f90d091de602a8e270d9e006c3738d2f1a7e095479e80a91c4e3b447888f190e2e1de4a328f149a7f095479e800d003a389c9c48edd1dca1c5c3a587ad272934be05493fa99eb1b7c27280a91c4e34bc67a884310824c1c9b884cd0ad615946a79389294e546c6a4407f800a0034713807f294e00b469785652712353a03fc42108560c84040800500fe1b7c2728055015a) (ReplayFast.packedGroup 6 0x518639f8ecd2552588a299c6530a661feaa2ccf9b05163f8aa23c44b079a11c25ffc437253d2cde59b83d7079a2ffa59bcb6b07962cdaa16c315077150ae1ad8386a84b10e43fc54238f86205aa0fc103205d507606d8c64a82f1e640c9838a91471d2445153fb8f2e09141c553f784860e2a9b2c44f26ca11ca9f0d2b1254e4b9cac38220a7b708dc77e4e7b88a239ea990d6232642088a89ac58d22694f2e9588ee0a7774bac68e53a78c4e578a9d1c439253d4e8632192ca9cf7252c4ab8d539aa639ea9c5c06b01754e0e3ac87faa6d340dc9685367898645829b2d2b304414d7e95c87faa5e7195c21f92f304114d2e85790b10ac642da98dc1952cad4be6080845904454bce97592c6a37f1dcc41851af80f209f28d6c187032a00a281ec425064540de96d8472a017008c08a5005a6823e864588f41a5624d6279ec68f28553cc68c691810eae4622795cc471cbe31ba215c425082e10ac7764f2783722e12667cb6b0356333a791c35d0f0120c64188db6929300bc0ee82ab12913c7e1c38389009e093a78cca41148a1aaa78ac35d0f264d2a788c6530cae2f1a2e2c7b50b893c3621c844f1e1311cc782c8b11e034ac47334efd86b600a277cc7970fd93bd69ac84592c153bc61918edd064d3bb6970903708613ba619a8c289dcb012ca4c4ee1889e399a76ec075118d11d696d84749db3040c8114ed589fa1aac01181169da30d742184ecd8202088a764c1190206406a761d3fd26b53afe959846c9d73013425f4eb5803e073a745ce8b18a53ac633191790aa2085a756c72b23113a1e4278e869d5301bc13c4ea58e5645c274fc35522813a2e1a083c308ea3a7c45b884f07fa3a2c5ee4e9f87fe2d2274bd2b91d2710e472d4e8f8e921aaa745c0891d0f163408181369d070cd49a04e7f88964b7273dc8bb08e139de22782229cdf10e4735c103256d1c7e3a3871e9ccf040c1114e63917611ca330c4450cc1397e0dc82209cb71cacb0e4e51848a0b82725c3d708e909de35587b904ee0ee2723c44f08e51ee63d887b90d553916222847685370a6c9c54e41851e518271fc05b2d6938ee14e95689c5701e4ab348c98d822322700c4e1235d251e02d89468e6f003c39b41978f32065a6fec6b127c11de635f87789bf3119cb124df38222592a6afc02f1abd24fe091893e9bdf10ecad64deb805a55926f3c03b2a8d378e02693f69bbf0184a6742e9845a0ba2257c1d9095d376e22b959e9a3b10fc68e4ae180e22b826ecc03f2a05294615d8a509b9701a4ab64dc780f650926e1c3452b9136fe369966a9b77193caf74db7807a53526d9c06d2af1198633095a89b5b0144a614da980a253426cec04b29d5366616194ea9b2301eca924d8d852252a26c4c49f27951b9e03386e6842b110c10a4b8b8d9e2e2a2ebc6d10bad361616695769b031444a664d7d80fa4f6a1d5c053075535e6af38921253935de32395c4832f0d640cb90049adf10fc32b886325720824ae192c69ad7193c0bc843f0411359e13593ba9ac7199c23388129aa74ac495382210732200a06dc65501b5353e076942c9a9b06a494c4d498f6e0eea6a2c5890ced35061e584749a7f088c7d081369a77111410a400b818a00d40054d3783560882699c6731a5f24844014d2588ca56123b6c4510e7e0cdc3b646258a3a19343124d1d8cae082a68cc663042d036e06d820a9a1b1ecca0e4cf580de0ae405d4be5808a0b14aca4b8b8096094a573c0310d6a25222b0c05b0ac12b8627f96b095ab4c1c99791be8baf01442eb4acf8a22516251ec03f0d8251c24c4c06d02c6079c0e749738e2e20ce37b874a8ef30dc412046cb8d9a5a7a290c2c3071112b61ca8266815b1b0401f883280ff1b2c03f80710a0612b4b5340a38352375204fc0b9017607e416c407f80fe33f4290809f1c36387c2b28dc31ae5027e29096630ef2027c3b48eec813f01ac6b980a90146598c2908779084201bc215806b064201b402a84ad03fa08044c4935f12e6027c07880ac9313125c0548e2709ba13847688e6b1bde1b349be831d045652a42ea8d4f110a53146dd4973a6be027c0868b088ef301ac7614521895a598c05193651c4e10ac21085ff0ef21484002806f00d60c844c489731c1d26260358d7292e701bc4bb8e0b29420be404f8b0881474d943658515095a028c7788f0912e615946e18d9092e701acb3344ad801a010400240a3815212b400280ad0142028c57244ad895a04ecb4d8ec2906753541b88832922b1bac03492c127451de60a48e7a8d9701fc67e4685807e1b049b54521823e39ec056407fa6ca01fa27ec01d274112b60fe820101e106060c08ad502f22b820c0c17f02f62b3a07cc4fd296a1fac16b408790ee21640dd407f810202a4713842b03fa108403f808709b20c746928e2309ca13b4275931b0d0a3b343bc800d0056012402589731b66391476e8ee9064e1ad46c28057024e0bf45c580f90122518442188411cc64cbc42c86ff27b64c3412080850bb60e440b881bb1bcd03e60ea81d72d31021e711807f1c4e07f41008be5010e00ac019868501f1021e5f2808700fe389c0c085210d9612b4290849f09825aa4026967f1da11b2e03f80870302127c36596a9009a3d0474546cb80fe021c5f281810a4202a471386cb13123c443af8e928d973a2c73186cb00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac0ef421384f23aa403c81fa8317198c0c58212aba706f4ae951a78e56469ab75c1b9234508760d4821cac9706a485d4ecd88ae592a22dc45b1d995ba6232840eadcf564cb0793c30756562cb4456e58f76072a244c45f0911084e0778212ad6b0d04b5a545f8456517c13156e3a54e1482b70c4390ff54de637d9378adbf115422e8cd28ffb10f43fe56dd87e2359ab6dc00f003e067ab6cc7510e014f3e232826b08ba359c9e783b8adaf117c1f4848aadab100c24556d38e56319223ac3d308ea37ba89ac5a722695aa695996a49d0732bc22c8e82a5a35aa496856d18a465b02b67c6cf0e59044e010801b02255b2e21c92b6ad93206cad84ee988c6206c77456c7a562399ab62c45d1d855b0e1b083b88b7316e43c056bf8b5245e2b5dc765230150e6a1c82d6ad731a7c352874a9d073c1474156b78e7e5852b5ac435253d5ac60bd9080ad035a9c9758dbaa5b70f4c96d8deeac0708c411982d889130fb424445818a3a16042ba55ff86be0eeaae2c3f10771567eb3e9140aaf3040cb3654b788c257faa11c4672845529637886aa9e5710541dd4ef5a54e589a774c403091139be9598e5e8f4709ac69283250eef1094acf425d84ba2e921ced6b11a490c2623387b704bf206c409425dad0209745ee83431d92100cb01425d861230a4ae296810672118c080834b1872311c1ab8455148628fc21f865710361d041948f2b18de21b4438887310c64ae441588931a3a4b4417282e7060a03640b8825f04ba20bc1ce878b0f0e23da1cec7fd0e4e23dc3d185af0eed0c267378bdd073a314c1a1826b07d2226c1844809843e0694b1f8d67101240f244dc45f10361edca52430998a60fa41a58c39087e195cabc8c7310c211741848d1d02463ba21cecc29067211640808391148628fc1a58c39087e1d0497c858d10da21c477a8d3f10c6224c41c82e51a3a4b44182857701b2001c0b894b72811087622a889b25620e7410e825501fa0c82b58c4251acd55e6abc8c2918a60fa41a18465081e31cab06d60d10c91e5621f8794aba70d7c6b3541d87d203028d1c4572ba5399e22e8e668613252c6dd8861087a0d2c32b830925a23474a0e92c70ff631ac0b680d30f060dc439096890756468ab56c30b29294c863db9349063e0ee2207d2b1254e4f842129320861310fc1a5886112964b44963836f1871077e044817703bd0c16184840f06091e5643192b925a20dbc96347918f2a1e447474edd8de63b72b54c371258d5a9e21d865102fe0822b52c44b08e14c8622e93209cbf115472f56a3ac5e573440b548f90c6082244ec053291d0e7e0dc839f113a0882b50c011003202daab2d56522915a7e025804907095a6e0bc8f508a431144ae3438d8a420e32747c7471d1d5a66006819aad2f0e240278386ad2b005c00680f4ad2711741105691808233d2b47c45d04455a2632f855f0c6e1762b43c4451d15598e782846ca9bb598c02283849d170634b05961e86975374745834aa9bb0fe41a5d68106963b24234844129b92cde59b8cc516e60f3c60256819cde314ab3fc2951f4d59f61a08c52ace71ce407e832484930654124838aab3f2024acf566b8cd2205ab33c89d0739598e1c295c9049d595e367872eac971e94403562586b21e5c3c98276a81b1fcca06559f86360ee2ab3c6990e5d3de695396229eef11547334ee9844621b443992b912c61fec3ad96229da31fc47684ec9922231ca2d8c65f0b610fd67c28f7905163dda1a5c11f1dd20fd41a5959e87eb567c1fa8ec89dd30fe4acf43f5aace0fd4774531b8cc6111498d561d90de583642f81e095732ae455d802891e71e946ed85ab035a23cab05d5c92a9a0e12af7c91119494f8622e93e0abc70d44764c11f1d91572e233960cab930e143698388ab7f01ec0e74ee99dd256fc64855c5aaf230a2208c8730821570e021819aab7f0cd462953f78d9e4b920c8c19127ed567e737959eab5b1144239559fab3e314aad4c25f04ba57d2acfcc29088255e423194dcab0f4b342395585834a0954a87445388a6116c6694ef58e823bd2abcd46118e555de15091d09f233e7c7c882a11f454ebe9d78f7d22360a5c8a4556d83f6182c0e9556798520cc45ee52dba5b611c28d3c5950672116cadf485d90ba07928cac6512acd3e4e7c991a72b963ec27c9cf93052e0a8c8ca55698ca210dcab3c17904115596145911aaab301ac0378320aa8f0704afb4f939f260a2c7ce55418d3a1a8c3a5553d802a009c0cd474d8df21d329e7c79d034a4f3a06dc43f01b5549615282a9051e4772822c43f25a14046822839920211ebe2da87af0f263c8aa8fce6f1222339a9e6c45d279a588aa8dd12d072e454a7e6c4dd1f99543e1ac83b6aa0f252c9538ddaaa07446480d8301227553fe02080b6a9ef53d468782a71a3d53d66858e8905563a62a79c06d03910bfe1c982fea9d7010405c5459a8b23e9aa71cecb1e5e0aac69654dd9036122aa6bc45d1bb606e49e6546188b25182a6ac10120395346a68829f05264402a68cf79050e3dda9d7d3af052a0a4c7c253afa2460aac7bc41df887e077c968437986f210c217fc453072e0bfc9d754cfa3c23e9c14f91a0a99b0a8488054c586b21edc1dc54c388c6122aa5cc079283552a6ae6962f1021529e19383210df2528603788c6a0770b8416c806f2075) (ReplayFast.packedGroup 6 0x5d6e02287f30fe208c424e86d50d561b643b294d90a1e4fb425d8f370a961da478b57598ebe3beababc7691e255d567798ed709be347aba9c6b30d623b8aba8d5230b3654baba7c6eb050a377c342d2c30d095d360378045056602eaba5c67d2a415d262c8872b0fc15d1e35984dd27795d162218210ae870dbc4185741890a0d32b9fc3f505460a5c880560d82f258348ca573d8b320404b2d573b889e4d5ab9cc1030b165922b9bc179208a4c0e98192c884bf118c12f573583524d6c1e4961cae67012c157824f0d1e46baa18c06d008650c2b98c11f0b49221e6ef8729109a221a44fc89f2811533ea678293050e3e6ab97c1450b51519e016828f28cd1a2e018868aae5b016c1478094a8030504a00539b8dd64e6ab95c39129415ca62cb858f18255c9e882911b05123df2b92d2b92d0540de81b929a90cf114443395ac924319d449092e6ae47051c2ad5721ae423e647e082871f495c86b90829f05264672b90d1b30512477ab8fc06f04f95c760a680c0ad330064b4c571b88825bfc2455719835211547cb5717a08a503c11048e39bde503c69b48b991c622e2b8ac46910215c4e37884cead23248433b55f99b761e34afc51f988760822519c07514653eb67d684eb09ca47e2aa1c27b04f21a3caa1566584960934006868f118d53161f394c495cf0a8c573473783fa1cda826c4552099574e1f795d28e3f051cb48419187f60642176c2ed0e3d3c463248f10832f11140cb477980761de22dcc43b2cc90d8e1b185b8ae2300c48855551852e55422a9c0690aa546e603991b8aa2b00fca8a41af80be06ba448c43911214cf60d2933c8fc319243f0533fa67e19cab87c5f32e055c361c3951107095c2e20983baa6bf10e49af54938c3e182c26a541787fe505a280c0170a0106fe1199492830b06140df57098ba60e22b83c44f1a6d5c1603c93b8ae0701ec26a5207802e00340784fe99fd219d28fec6ff0d553ec6430886325622414111812b0ce93ae62aa8eb89f5b47f426f92069e6b1fec95c84511e693eae7d88fab09ba3eb2b80c68f09a934be6978674adff10742098386adfb007c00880f4adf705940cd54f788a24d1aa7ad4f529ee0a941548eba9f3f20f4b474f9d9f3e3e72b7cc437041556b621c95acadef01342ae41bf8b6e06fab7acc4b094e313a362c6c50d920e1a7d1cfa309714eb636384bc8743115c9d683a0ade71144ac34bc38c96191c3228bc2ade3191c3228ab2aa4b1f6c1c54fa3888a065402682109f3f54947d18291054e3e7a7d1d5251f460a347df51ad888a4f6c1c48387046246b2b77c1a51f2d5bb6118823305b9465e1189196aca720f410f433592e20cd450b556581d600a20dfc35b037d4746b29821ea3635594882519784660b5a7fcc6cd096d3ae63668eb88f7b119c3de96c29e9f40748a381251fe53d2e7a78f4b232e3fe28cdc1b91f2d465e0908f829e9704940948f4aa01f01c402280ba9fd34c541104f4fa0463fa40978f4e9f2f594c1104f958fde0d648074f919f2e465c7ca828b05463e428cbcf9705560a547c84f959f2a0a5c8cb4f979f2e466c143829f1f21466e8ee82891f7d3e5e8d8919b05263e5a7ced6ed239e47441558f9caddb5bb47d882951f515bb614b829323e15b5634d85ba86630a1c881432f865e0cc2b65c44503fa3bf69708efd086159f60388156a78f0bf417c91268663307c1988bd2865f4f1c19755878872561ca124d1981da3462b24c44f2b3f19d498a8222a987113cb2a48e391c619da197c32f15e54f1e19a833b17993ad600b8eb4865f0cbc572433186622be282ad6a7281e397a828c019001a0682826c1b90449411e05796489e4f104c4094ec9ac4e4ba472d44fd886a39aa1e3c1c104ea0ef2186c30d09fa047c1e3430d83be3b2422184632c223b2423181df0886123408f8ec903be07f422184631e4e0c34823840506520734667810320191dfe9e1958b04210c363f7811928020c34414877f10213c9e1f6904689fb13f4acf967c999f3c9c66750479d92077c22194c29dab044c76a4e9f87e209aca4a8d2489fb13f48a04d3f8d9e094a3d6c61f0b511e46261905089fb3b24b6a8469065213f4acf87ad10220c5418c9047020634fc203861f023e16a42c687909a7f0734793900c8f5b567c27e8ec92daa11a419487ad0f66411c82687d30206187c1a58ec9023e133c2d4858d24da4a1482b830d08aa3a7c21992b71a7e139466a504d839a3c9c85d50478206411a3c8d0550f224132823d6cb19891e461cb904689fb3b243db83f12daa58fc9a481df26ba4f1c2338315298a57140b38237082a0d8427e81eb08ed13f63a48747039611dc00e800d09fa067c38787910fd95b5608f83512b3f077c764844308c65b52793c1a91e4d4fee1fe93faa42b1d8c90a542d8f1a05fc7b047d58faa4dba990c00f001a0452754c58d20453a7e23487ef063258dc31a843110520d9212ec3650861077e0ef811f04ba0f1e1aa959e84bb0a0c12e40ab87f6090c05582d683bf0d2c61c81df080a077cade8ec908c6122c20a811f1d920974141834f02060ca463783c71d92047c12e8283069e4074a0093211022311c3ce8357073f11541cf43c7878e311c9a487b72859077e08f81df08d60d0412e82831d3d077e629834b18723b24231825d16920f541948ba518de)) (q (ReplayFast.packedGroup 6 0x16f42ea85d31b451db616388830506347c6838cfb0dc21db46648d270dee345c47e85e1129d33263f987572cae348a3b6c28327d64b0448c88830fe61fc43f782312eca344cba38d17093e1aac3678d230eae1d2c69340039cba0b1c2148423076e220c14187f10fde000c3b683db1a551db63f887ef0eda3a041edc6fb07b51db602d8c830db21bec7968e03207e076c44592c1108e24646458ee70eda1364a9185d50ba65dca645c4eb2a55320e02d849f0fe61fc43f782312eca1aac3568c8319160f6c2568e0299171fc43f78c8a99071fc43f78c8319170f6c7964c838fe21fbc2758ee707b717c43e240039cba0b1c2148423076e220c14187f10fde0f6cbb280032ed24bc4baa87c52eba176c64184e509d63b3a641c883129e345a001cf691916000c68f8d07263a344a001cc8b0006320a645c7f10fde37d47018ded1bd25d743e285db099a4fccba34003872a076c00188bd207e3bca001c7f10fde2224445885b108e000c04b85db00661f147734c839ce237747348e6503b62db6359955a87b7220c7b48e5d058e0a0c36c83db1ce2341c6ee8e691d02139437a8e7916da211c48f94d90f9639f25b6c1db09ca37ac04b8d43006639942b195171cd90f6e36c88831ed23974163828307b61bd47968d2b1c063c0c272903f03b6222c960884712321db604b94d9005e3d146888dce87b71b644418f691cba0b1c2148423076e0a0c38083db072a37b46fd876d12324b043a08dca929f136444182831a3e33ec26e93d71a2633e41eec5d52a450f6e14186d928de4b0448c888905021a3c16388830fe6322c3b683dd05e21cbc1ed8c831a3e349c3ab8d2287b71b64441828307b6347c9fa8d2287b71a3c36c81db129e2db41ed4c8b8db2220c1418ef31df6322ca6c8f070f8e3bfa645cd17270213ac7778ecf00a64e243ab8ef687bb0a0c36c946f258224644448281058e0cb444183dd0ed9320e441828303b613941ed975506ce0eaa5b6c367128f00ac129476d99f637d427294d91c0a1f1c6ff43dd8fde320c1ee8c8b0e7a1f3c7a143dd89b21fbc1ee87411a4e076c30f8b6c87bb1d146938f2503b6251c9fa83dd0b1a1db2641c7ef19065df46938f2503b613941ee886719915df63f7873f2efa3322641cc832efb1f3c79784e51a59397644182df0e163972bb6c39b0bc25db2bbbceeb09be34b272ec2310852108c1db888305be1b243e987f30fe218cc31c97650d56127c2fd87df0fca1c4472e92f12ed23c1cbbb84df1bd23abc77185e112155dde6878cfb072e178454457699a563c0c26f8ee6a5e3341c73484df1cc939763198639093e17ec2148423076e1fbc53f8aab155e1e947638e81072a380a441ce5d1106136416482c50836108c3f7976925e2512cbbb8f072ef71a04bbcc48710415dde26e8e18aee7373c2578f449b475d746d18ddd1cd236bc73e83990bc20dbc6554da3872e5dcc6ff8da31bda1ac41b7877312765022bb9d03f111223ecbb985e11dfe12bc6dc5773872e4f5c65587ab0f0e3732bb6c2fb190d5da672e82c52ed25db2bb7c6d51b515db671087691c215da60388e5d058a3954708875f1c595d6e74a875f1e254bc6a9185d525e1512ea2584e109ce3b3aa25ceef09ba3b4a978c045083610a436a93ed0712094a72ec2cd1c49220e16688831cba4bc47794e5d91060b34141976925820b2475d82b31ce20b1474c8e5d1bea4dc43f780690dd6372ca04939b27e2377c17883912896176c2f78f24a5e30b3415982c50592220c74c82832ed24b0475d8e711cba52f46fa4e5d8fe61fbc03294c9072a4fc436c82612ec23c92441d76926e24b0416482c505660a0c21184291cba4bc41db975b1b1a1b84bb68de51ae2220c70183972812098c6f682fb0a0655846fd48838fde220c6f680691b964e6c9f882f10bb617bc6fd576d8dc21fcc3f7806529924fac13293f11d823b1c1789766aeb70acc70652f185060acc16282c92ed23974bad891b260e4bc436c86e12ee65d72978c28305660b1416497691cba4b043f887ef2ede4bc46c6826528de0bc41c8944b2eda5dc637d85f90f895db69b8828325824fc4a37839104ca0bc43f887ef2eda1f1437a8e2caedb1fcc3f785db099a5dc2a25c39105923854141976925824dc404d8d9f297a3c0ca25939aa5e35dbc14182b3058a0b24bb48e5d26e2108c21494bd1cd213342ed976d25e20ee4bbb52f18fe61fbc978577783de0732bbac5f32af95dce214842305660b2444183b9093e1fcc3f882312eca1aac73286d31cfa36dc6d785f313115dc6bb38efaaedf0acca5e8e1d00d23832bb6c75f1cf15dae37b87549cbb4b0472e8e89207e3784bb58ea7072e502474894bd8a0652f2bb5d2c11d1240fc6f092c10fde220c2fa81ef1d22372ca0482f1072217bc750856f0ac635fc74a814323715da616282b3059a0a0c48c97691d32397437094d91d461c1c35993ed1d195da648c82b3059a0a0cbad8e24aecf1bd43aa57658fe61fc4118849d0daa1aaabb0c2f10ea95d6e02287f30fe208c4bad849f2ec21b5435586f70eca1d7c3b48f331ab63c4abb0c49f0fe61fc411897610d561b6437b93b72ec71d7c76f57618d9e1b4cbb086e10eca39d2bb0c76529b23cdabadd75b2eba5364bb08eff0fb63c1abb0d4d92e8e3b8cbafc7db1dd55d7636f86e11cd1) (q (ReplayFast.packedGroup 6 0x30e44182832e8e1acc26e8069128234ac24a86e1045606943f7891b1232247c98392c126e20994a3784cd05e20e441c985db0bde349c2b785690ac61d0c67b8d1b122601cca0c8145236a16bc67980c3007220bca3893730c9a189447a81611b6e23e2133c38d0e1a000c0d2828304ce1b7c02e84e51c3200cc35997471236246498392c126e250549b984cd0c9a16ac28e88f5106e179c9d28e0c84cf0e343868003050608c41338e651d9e016c26b93a5258224642fc84ed265a3b4a2fcc6e127ea14264a38eda89af3b3c3f887ef1dce23f42fc86fb28b61ab43e284d929cd099e386800305061acc27585091262099c983891b0e0e5554bae84d71d01099e14180030e1a142449884eb0d6650542de8267108e247c38395550d1239f449d97431b5d099e14180030e1a142449884eb1b9e24041338e7d1b6e36ba133c4eb0d661fc43f7805b04ce322c1c881dd2ee236e26e7c6b309d650542de828300061c34284893102c624ec02d826719160e440ea8e1d0be656fa49dc163009e1fcc31e842f0c6618ac1188e691d02127ca2d93790c3e09140cf493189d61acc21184290f3a1b741dc87071236246498392c1274a39a473e807b1b6e36bc2f9956e8a1313ac359803305061fcc3f886d312621b74383891b1232247c98392c1108e50549b993a50b7a14a43cd824307061cd46d78e7503ba142404b80011a86015c08f92111af524c636984eb0d661fcc31e87f1085e18cc31582311262127c35593790db21c1c48d891f260e211ca0a89010b7a0e0c3cd49318f963c0a480ce811b9e016c0ee8c8a91fb1fcc31e842f0c6618ac7738ecf093e4de21c6c90112761394441870305be1c34141838d11fa24c473e87db1d0924c6bb286f51d021b643f786b129b21dcc48d89351262548c2838e6d0aca35ec6f2c3190ea124c62de85d50f1e0dbc6d748fd89825d9438187011cf21f2c73e86b10ac639b428395172a46350c2ea802d2a6636ba1c6c93b12025d94441870305be000c47e86f50bea1f2c141841b085224c41c683aa94b33ceca9a8dc892631394bb286d902c607ac2ea95230a0e24c47898f170ade1ac46c780730aa524c62728931123253642b18f3a92634b04a0485650722158c0e780731b3523f6480893b09ca017426097650db21c0c38682830fde1c044988a591e8a23f4a6c4a598fb63d1a498c4e500ba250435786b1128e3cdc1d58d1106ce37140ee893092772404441870d1a0e24ec3ed8d2c927701a4bb28883050634a43588de52a4616f42ea8cf906de2964695809b0ee624ea6f2c06909b2141c4a08d1b1a56158c37a8d2694b31bd452c4901aeca220c4808d1719931bdc52cccc91a4d240638684a5aeca251c2528e691dee016c35787571df61bd4781894109b2548c2ea85d31b72240477f44a5aeca1b5424e87f30c7a10bc319862b04624de437b84a51e7e1d5c8c344a5aeca1bdc2528f331cf21abc02d894109b2548cbb785d31b92240479d44a5894a1d5c3ae8ddd1e1e13cca91976f0ba637144808f368e1b1c34757976514b23acc37886f71bca3aea52cc70d1d5e5d9452c870b1d7529663868eaf2eca220c6878e6100b60a0c2728a589bff00b4097809494b31b643f789471d7a1d5c76093f511fb246496093e28e1b220c38682df1d7637943f789471d7a1d8c7658eb70d0220841a187508e1b220c68788fd1d66137c730842d08461fbc11882c70d923a2452c870d0dda0c8c76082fb19331cf464c4a599d1239843f9842d0fe2108c3f786ab12160c8c76082fb0e7a2962485c7ef2a8123f63f987f10462127c47e8ebb0d92529247ece610462000c4418d0f00b623f4763849f12161bdc6f2cec10eae251c75e490b8d661ba44418d0f092a016c11582830fe61fc43f782310d561b3c3698ebd1d8a552c3b9891b1232244c960871504ca5d8476048fd893e0a0c3f9863d0fe210bc319862b0fde516c2fc86fb26f213643e286ad0e1e0e441338eba8007220c14187f108461fbc21483b71cba0b1c0018d0f1cc23aec6f286e111fa3b1c4858dff1d5e4edc70183db1d65380e370805b1232247c9609371108e502426681ad191537febb286f51d8218cc118849d0c561fcc31e842f0daa4de47598053058e3aec2b18eb70eae4e2475e490b89d613947578eb30df65d9247ec8830006343c730805b1bca39741638ebb0506106c21493eb11164b04423891911fa136427584e51d5e3accbb783ab2e12548a47ecdfd1d8a34446d8802f2a391db627587068a1300b4357850889a314dc9b940039cba0b1c441828300061db447e8e711bea016c37493a503b6222c4238dff1dae00cc04b84d92eaa24c41b384d12c8a094c794868f2aa6242a268c00d009e370426893d69bff0b1c73881db07560d9c49848fd91fa37de3ab8deb928e38a26eece6d1cca39a468a8e7491fb000c72e876d0852108c1db828311f9368e02d894091fb1b744a388fd1cea377473c86af1bd61c1c48c93710dce368a6f5c4e51b47253c73448fd928e1b7402d809b2582246447e8dfb1bee4fd4272894f1bd9251e3f9965691fb016c04d888b108e076c498836711fa250404b86ad128d23f60ed893106ce016c04d888b108e322c26c84e511fa253c76f95232ede174c6e484af1e75253e3f988338fde20ca47ec79d0c6618e42fd8ecf2a46) (ReplayFast.packedGroup 6 0xf0417e8dfb0ade35c217ec2fd1af6360c2178d9e85fb14247308e811cf217841cc82fd190d14262b78ec11e7e10be14685e126790cbe211842d030a01ac0378321013a007400087f30fe208c435586c91d324b8c19742cb9de609a676b84db1e150616000804509b202f40fc9449083610a4a6e842e82d71364000842d0c7a10a431c8231093e0b2c3868045201e01c40c28147028203440b58028830b1364165870d0002011403880bd201e127c216863d046209a4570814301a200a42178185298110be000824a82d74f9ca24816a84d309a470c8269085e5d9437b82712eb510be00086892a7e3b5a165c2cb0d1209a43808ed6859709a426c84ed05961c1421744a580fa3952217c49f098200043f9863d085e18cc31582310a121b5444e97652a4616bc9bc83670dee16f43a184a51e263cfc2e98f3b0ee61e3c49992c127d64cb46fd44a584621b542d784c100021d5c46784a51e721fa475e47439bba1d5c73c4509929e3b7c3ab8508859709a426084d905965d7cba942cb80022274a91879905951c361348d130e030004a9f42698dfa13ac118826904e61fc43f9849f19921aaa1edcd271a0e10b421183231a160a441ed4273800255d2134c6fd09d6136436986cf0d1e1acc24a842308524f4ca56805500f601f40388cfb1a0e348c6948cf70dc2253c6938715060209a469587d7076e09ca134c22b0ee60e6c346888d04d11bf6712868984621b2406143db85f62f82139c7f10fde0f6a001d435143235f2000c003056a00041398ef3055e3a440f497588bdf01640ed8c8a84e708c400185af0d9e1bfc15782b504e63a6474e87f30fde1d5c3a58ea084e708c400185af0d9e1bfc3f987ef0bde09ca312c7651e1d17e697a8db68bdf1d943af874b1e65179e3b997428b7f00cc7f545af8fe61fc424f91fc858f1fbc3a540019106000400182b51a3e0abc68587f30fde1d7ca418d2684cf17d41334001800209ce00182b51c4907a63f987ef2905000600182af05061fcc3f886df09ca07a424e86d5272a00043f993f504e209cc3af8f1326723cca139c7f31d3a4ce474a42718ed21d747504001858e000c0f497650dfa09cc138826f0fe61fc436a849d272a0abc1418e1109ca1b7c48c93712cf2176c48f8847000215a62b18e2c800301742f3802d005e16fc0d285af000207540e7856902c6545c6de45af823e049c2d78d3d2a2e07ac6de45bf8b7e35943738d388b7f16fc37395171e35179e04b809503aa07740ed811f025a049c2b485af0b7f545c6f845af9d6a073c08b81631ad915a669a88811a710b1e00181e90fe61fc436a849d272a0ac41578e890ebe3b020f4c4e500ba000c15882af050607a41638e891d5e3b142b482432e8e00cc48d891f260e211c68280950a52047c09681271a8e48446c142c783d2139436f8283058e00cc5b681dd2e8e246c48c930726e20e3468296790c9a57a22b4c6d30fe21e6c2de853dae8e0dfe97a838c858f07a477186d300060abc74687f10fde1d9476d875f1dbe5504b3742678fe21fbc37e83b50f8907a670c828303d2139402e8033071a34142df9465123e211c04a900300060abc708812d0a3a193445488d50eca14f20f4c6b109ca518a001ce0d03d2220c00187e91a5907a6133800303d22214983856906fe099c2b4975304ce07a496089190506549c163456984ce0b1c27281e92582246400182c305061f8c2b494651d4515a613381e91116211c9608919058e139402d94670eca099c0018283277a1ac42b483aa86ff1fc41bf86d30f3616f43ee8eeb071b1acc2759414858f000c16383fd07550b1e00181e91116211c442930704ce0b0c14182c7071a13b42758ed2871b0e3474687691da50e3602d87ef0066341404a85951d2a3bbc3af87651e2625cc78742c780061f8c0f492c11232221498382670dc20b0c3f982c709b213ec7488ecf0eca00cc6828ef70a525b3a163d75305061db47468ecf058e5d8a0f4c05b04ce000c161828303d2136427584e507fa0e341d58e8c871b4fc41d58ecf058e3b7a165c6af0d623cdc78b8d151dfd07a6133800305060b2c0f487dd1dd600cc1c641e984ce0b2c2d785e700b60a0c00182c304ce0b2c708891f108e519c48c937127e23634370946f072215841788edf1b0e352c06485ef27d637a403985f91d9e4e6c8da85db023e07a404a802f1b6917e63f987ef2ed517be76f87f30fde5d9c77345e780060b0c13382cb1c2216bc48f88470ac200cc19c972c8b5f5d4c1419554871b1acc3f8837f0da61e6c2de947125ea5552165c0030586384402d826705064fc4165838d2ead15a636a87f306fe3cdc6b085550e690e36133856105e24ed2165c28300b64fc4bb2805304ce000c1658765071a1bd49c48f32871b1d9402d93f12eca15a437b838c8ad35d943808d151e650e36bb2856105e21fbcb6c42c78fe610b421187ef0dee5584190875484cf000c16587e91e5d000e13380031c49099e38582310d92030c16382670e1a1fcc3f897650d560e3426bc7e51e0d0e362118429071a137c3e983b909ae1c4453f83970fca3a1226bce811d4e10b4211871112160c8c79f82fb14a50e363f28eea84cf000c4418d1f02c31f9469640c38fe61fc424f94a480071c3400188830e060b7c1c682671a0e344c0618d170be601ec4418cc92621)))) (q (q (ReplayFast.packedGroup 6 0x1cac60844d180721342255c7f32d9d02860f484d70142013c000949889531b243f9872d1ab10286298852f000205ac37380a1181212a4255880111063554679805d2e8e227648f90032a89220e000889c900300040b59431113a351c6aa88831a71028629785310dce0004a9d804f005613040b5851b03ea200405080fb03365a844788d471ac2355469c86bd1107019c25685631106350c81c8d5c91e30004680813b119f15946cb40a18a6214bc000804f014202dc0358883113b340471448838aca34c2050c0012a76013c0508695049d2006000958a8dcf000433744d783d200ac19780011822135c337c37d2b15135e0f4802b065e0004507816b180e54ec02784c10fe61fc4118866f0f1a2fbc30c861f18262cd4b9b8b8f0dce135c28d46e78c32304c50780a10b162bba050c41b0c5602848d680e3042d19be0f4800100560cbca9d87f30b5e3ca43b196cf1e6d16be7628001141e1fcc3f88423085208c436486ab0de61bbc1dc8e7d1e8a0e5c5fc44d78d9209a20f4c4d703d21fa46e944d7805636f4197862b0c72176436987df1b821fcc3b1872d1b8907a6015832f1b7a135c0f487db1ba507a60158dbd098205ac00087f30fe2106c21482311b9a0e240f48251002a0114355851b0ac61bb46e444d78002106c31584290c721b3c36995c91b8a37342ec852f18221e345f743539a460aa474e41618722176c4c4402b8b5e19bc28a835302c2538c2d783530dce135c358802b1106200476548838cde16bc28a8d2c90031b7c0b5870712324dc448d9307123e200477545af8cde145437384d70d620d4c015816b0f9e3b9c76385af1a565d1c401c91b1232247c98393711003211c441466f89ae0d4c015857902d600043f78e390d0219bc3e785af9d8e0aac14a82a71a5616bc740466f981e3034324866f1206241495392b91006200420587570ff51b9e3738e3091071b7c01994150bde59e49b985ab0a3a193447846e780561b9a3b6c05d005e077404b46e78f9638d22d7c5152e9a0534708435380561f5c3f48f4683d330243c68bec805705ac3f987ef0b5e00ac0f483531dbe1f6c3f497532906220a1a9c02b0fd207a401585af02d6106c21187ef1c5a1a0441084870eaa3854359876d1c1907a61a9802b0b5e1e740b084c102d600043198423085218e479287e91d7607a43738df50bf60eeca3c41e99d761e7421184291a3e07a4738888187720a4c9b64353805616bc3ce81610002108c3f784290d021f6c28a88210fd2184c23588811e4a3ca468f8ebb03d239c41dc829306a60e5c4448bfb05021e341ec48818b5e22043f987ef290638b2440c02b0fb65d4c3f485150b5e05ac4418881276a3b043b68e78910739943b68eae91030bc4706876d1a1e158414b92c112325d1a3b6c06912811d563f987ef062a1d323a1c11f0c3214a42d346e7808a14549f3402b8b5e05847978f431dd6251c79c802b0eca3aaa015c9471e721fbc97686b302d60004015954d1ad214dc68288bf260e4dc448d86e7277a38143a1875529723a123aac295052e3b2c696814d28b91d0e3f987f1002a01149ca8d2d052e3a12015c0010056093a386c04f2a1116be6fb84d68a13106c211848689af0584712442f829a02fa0b0c51302c10d4e14993a4830b1dbc7bc892482c305841a985a482c3000436494571c5a10b4217814500021b24a2b8423030a1bcc191816102d6384470682fb14662f8c1478e0c885f00043649457065738b42b78d7482c336140b042698e121aaa0c2c0012abd05ae134816b0002227426c95230a1a0caa0b5c26902d6135c13481850fca5dda1a9c0010c7a18ac4a38ee50abd0cbe000863d0c56156468085568657106c21487992d7909a61348e2484e709cc70e42fda702346c2728eee84d30614134827389ca33fa134c16b1c390616000804504960614035816b09b20bf419582730e0209a4364890d065e136c6c7856f1e250cbe6c3856f1dbd09a6a25826884e70bf40b582730d921b54a258ef2865705ac0c282fd084610b4035806f06421fbc3a8832b1dde362c2b38efa8657108c21683210fde1d441958d8f0ac6366a195c7ef0ea215bc2b28f1285fb05ac0008e1d05fa1374a9f8e1885fb05ac0c2806b00de01b4195800109b202fc0a68e1d084610b4190801d0fe61fc4319863904620cbc6fa8de10d921aac37786ed0bf61fac17e432f9c3a1fcc3f88231065e39c46bd86c90d561bb42b78e78865f3874211842d06421fcc3f88633085218e4118832f1b2635fc36486ab0dde1bb41e085fb1b3e5db46cd432f9c3a1fcc3f882311c4a1b2435586ed0ade38b2195c423030a01ac036806f003a05ac3f9842d0fe210a4118809d065e362c7348ded06a63bcc364832b0d560c8474886ef05f20f04781839b02062c1a1a9c18500da05ac6f6806f1cd201ac6c5809d0002108c214835303f23aca1a9c3c3052a0e541db810315d50cbe0c281d506ce01b4037832f09ba10bc1e185af0a12106c21483531bd116be20d84291cca0d4e0fa83528a130e5414a889e885f106c21481f903ea3abc1a9d3ed07110cbe1978e250657061404e806f00d61364000842d0836108c364890d065616a4b168352865f0614211806b0c6601b4037816b000210b431c8321065e389437786ed0bf60ffc17e8ea10ade35fa17ec4230852) (ReplayFast.packedGroup 6 0x54f2392cac102f2187c4e4452d8b5e1e843378ac12d021bf42968a2f087e195c013801d002a008c2ce8ab90a3a1c9472d47a18c1a1d563448e1f1c4219fc8bc47259296255441d90450b8222a2380c347254119be3098a2e8b5f183432b86750cde16bc296849d120a218c95c86e7208a3474963968302da034c3c187212d1228e2337c52d0cde241443192b91a3a14dcb41466f8c1a195c33a45af8c1a195c33a852d145e241437387008a5b28bc2968613147114b63aa860d0b5e28bc32b96810a5a167437e8675120a218c6b5861f134114b63068a2f0cae1c9433a8903120a218c95c90451a3a4b1cb4185c3115214b43374725945e10fc32b87248df710fcba445af8b5e1bea3aac60d0df712748ab460d945e10fc32b860d0df61c9630486190c3e184c56389c9158216ac392467f8cfe19ec96b4725a32a05e4384c86511d6172237dc6570e121bec9ba47098cae4dd42bc849d10c6347406992b92d061c842ad866f0e011bd6220848c8cdf35ac30f89bc8c1b28bc37a85790e12183433786570ce6241495c9683093a218c68e80d30e42156c380c613156518362bc860d0e022aca337cac11576197c3374709945e195c351869d0d2a1a9c37389050c3219cc78c47018cb619ba37ec98d069629da37dc43f10c64ae42998d1c8deb14c429785f88ddf4bacb4146e790c64ae482285c7258d1b4e3c1816d25e51ae63f7866725ad1a263408e370d0219e433e8e3925ad16be34085ae8cdf128424e96610ab21c8406985f9a7765a0a2d7c49d22bd0e9e27586b310050e8e1d383a28ad305ec0bb8b908a7b2fc45c68179165d07ce03781f28a33015c09484ed01291346960937129a651ba049c059012512ae7d68faa87b71ae4268437f8aca40b21a9c15d26ed0cbe14e8299229109a601f947082d7176c08f91b880031c04000404b887e4b74b41402b9a560e5c1ed4001809600ac34480010af20cbc3f987ef09563bdc3ac826880970004015804b1de60dfc3b18ef68097012c0b5835306fe1fcc4198f3286ff00042bc832f09550d4e3ae800082d7012c0008579065e12ac790404b9c4a1d8c000400383f202f2000c02b009637ac001800102d63bcc68f83530eb60dfa0b5c6891b0a345a000c0030056146477980010fce3c1a000c02b02d61c2400082310fe21fcc36486ab002a52620b5ceb30d9205ac00087f30fe208c429e96b30d563a441528a0a8a7b3acc21184290dde1bcc78188811cd1146600186fc89531d6c74c40039bee012c00184a90056387226bc06d0a3112a61bf894f1a4d0dfe27f94851c59000e6fb802b00063bec6f586af005605ac3b28f071d221d54734805b0fd23acc4a087cf1e05000e6fb8003129e1fa47a140039bee012c6f586af129e13ec381816b0002108c2148ec105560dfc0428003076e37ec73c8bf70732320a1bfc6ff0df639e46d18f3e86a700040e88e10858f0bec2b0426999e23bea0f4c28f025a016ca78972c83a313fc0a6900e80973b4c0158eef0d123c2c197816b0002012c6a884ab1e1e14dc0e88f1703d22f5a0e8ced30d6612540e88eb70eae3c4c13482a705560a5474a8d1b218239b20e8c7e91e39012e769816b0002012c9e1824f06ce1b4c78b81d106fa36f441887731e361f4478e41d180563bbc3448f0b0002012c12786d31e2e34047878ed30d661254197816b03a209a678e82690f9e3c6a134cdfd0ee61b7448c8bd713ee1c9441241d18002012c12793c3083610a475b95c905560a9c68d8e9503a2051c441402b80561b9a0f4c6d30002093c6df80451d6e0aac68d40a18fe61bb4163402b8fe61fbc2b48cf10ad200ac19784ab01423c840f487671d3107a63f78de504d102862b483530eaa00ac19784ab01421d8c73a8297052a348c75e81e9119d0d4e015832f095615a405080010fde0d4c02292ed049d0d4e3b1835284d315946c941e9808a07e448b40a18056028419787f303d25b3c76d41e98056028476981e90ec63b5a0f4c6c90056028476987f30fe208c43ac8edf0dda242c35540a180560cbc0b580010fe61fc4118837f01421b240f4852f04d2301a0f4c0a1005623c2050c37f014205b4015832f000218ac31c81e90da6176425487631e2e171c26b44a99e163ca429785c7182107a61bf86b9014200f4015832f092e05ac00087f30fe21fbc11881e91e1614bc5078a0d182a4dcc39186ab117e1d6436c92c11e4a20949ca86f51ce23cb43d0940883d30dfc3b1837f0d7200ac0b580012a9a35440f484d086ff00ac19787f306fe5b3c787437f814200ac197837f0a7a17e42d784ab09523c822d7c16d0002106c31580d30a6208646088b8f0b8e05fc0bc8f2917de2cd41ff85ae8bf3028429e816b1c025d1c2fc89248a7b1f6c3ef8f2f1c023ce40008d011ad10dfe015832f02d6000447c800102d615f4309860f181907a6983891b2e8d0286015832f02d6000405086e703d214c447c41e98dce00040f480a100560cbc0b588fd000219bc000953b124a240448985bd06fe184c400437f86fe348c29e8f2086ff05ac0008d0119e60dfc6aa492580023cdc6808d6092271acc35e8f2892032404254c6c900025534254490182d6000447ec52f11f3184c60341d1828e07421bfc37f28c909a6507826891e31f9478e40a181421b9a441c18d01ed1b9e0158e2089af)) (q (ReplayFast.packedGroup 6 0x185c27888d30c9220d446548d3893a2a4454c8a93094e1cac8ad48cb8c9210e4b3a87fa89e3118c50f41a18f2224ec2c4860b0342018c4fa41a18c2e29fc3388903256206849ac806313ad068630b8a7f0ce2240c95888ed1cbe187c34e8695093e009c00a8ab30f6e0fcc27889e713e2130c2d58ab70bca276c0d081a52c7e1c4c4e882510e0a280484a44f187e61edc338890911a62414431890311da4ac43c8861f0c2e13c455384c31196244cafe81a525322a62465ca6d087647e410580d3142202bcb1f8345034a232c0a74a1194da2a9c34e8695093e0054389825114221c14500d22f06d646f2278c3f30f6e187c34e8695093e00542d596a7156e29a426185e5034a58fc3898a0104a21c148de922f053e13c255bc3f30f22187c48995fd034a4a642f284c315212ace03189de94ff192c32289f094ef16642cb89869433127c24e8a191fa61374529c4e51f89287e40d962a8f23187c33685a90c16007401181150f22262c2c48ed88f23287c011801d022a187c33685a90c3e127c2c48a5310362a443c8898294a7127c82b926d0206130c4c3479182061e4250fc6170c16287c30f866d0b52187c24f8a39130e16249b34a39889e597250fc98b157e040c32294c29433127c24e92490e4a499242ed19502f2217241ec83d2e0d26f62278649156e26f4507c1ab1f2d282e0138015093a128c1fc87e30fae06645054a0d8e7215c2505c5d90c4e097a471c64913a228144cd8a1308aa238c50049f782f65cd24f1c1fd0cc64b5a4e4c46707da1edc7958488931b116447149898afe1474ac749738f1a41f24a7c0ed0ab1251e2bf95fa92771a8c34a84a1093a198c076872f0abd24de4109188926b009c00a81a10c2e0662499d68325d2588a418cf951062093a498c66301da0862496c3e1233123f622088fc924b198cb19491386b2119c6a4490b89be3e12480c43d25b236ea47ec35907c20e2247cc439288d23c61ac83e108be0eda46dc3f92c2d20ce24f916d106613748c048cf956605e44de48cb81fa087a462ce391c6e4b5a461c5990ce9220ea68972691031a8c34a84a1093a21f6397855690cb4ae46dd483184d60bba413c4672989200603189e28d7307f432e86b88f47236c49647a180c6279a3c7cf211e661d7c74e46fd823e1b9e00e8023022a507a2e3c56f20bd16b600e80150172566c05e42cd859a1c4a296c6bb26d5147e00e900a8963119c3d143d98f922042197c4551fd10a0603181df05021a2430c81df0d461a744f3865d0d722abc1ec832f0e96124e39e917287b31ae455786a30d3a127c3a5873d22cd0cbe0ef86b9155e15942b192ac8593196cb30428183fa18644f341df893e077a031c49f0a5a018c0efc1df05920a0470d84db0ea90b2624f8e1d09ba20cc71242818cfe20043aa41df893a38648af8e170cfd018e29684d90d3a1a5424f801d002a1274418883303be45548ab915909ca3dfc14087a10cee241443192b9208a4b1c01a806303aa07e40f79143215a12bc88e82c90176093ca50814d220e0e44898832f11410b2624e81df093e45542968831106645643d08677120a218c82284e51efe13648ab828125724b1c3c1806303f2450c0f790ad095e44741b7816d05660e2c50f4063806a127424f91550926007400a80b9017a05340a19131203e018c06283d9059220bc0b789a0859308ac11482c887b3222c43f8d8d2d1a0b2688e82b3220d0a060ef849d093e45542968831106645642728f7f22ae136400e80151a3a3fd44318869029224144ab943b017219dc963907303f21bf41b7914283bf14b4418883309b2007414084df09ba45bc7c282c92292077c06981491a3a50ec431886920f224144ab8677258e0dbc37e41df8a5a0a0426e8831106613648b784df1f0a0b248a48027003a00540118ffb00720f6428f943b28aa02e483c90b303aa057425889050cee1bf44c68ab92d02077c56044b18dce1e5446284b08a3f14b414084dd106220cc26f8f8522de050c812814d226e3fec1ec80390d461a7434a86a70e52213446184b1120a19dc78c44b1a5721b9c96386bd09610f6635186950a5214dc396917a8593007400a81f9017202f40a6814305920af489b9025221a5d3c89142818a5a136424f883122c220cc8b1916d09d63e0424f801d002a1f3c3f487db22d645148b48281017602f4a24814d0c2e41d489985c7054e2842140c7730dba1acc101849f004e0054141886522120b141599133223e0e5c1ec80af05020d9c1b7819920e90f6624f801d002a50eca2a9075095e42ba140c22b0d66195c24f84930292050c7fb90210072031403082f91bbe517c44288890a3e24d441382810f1e16b43b2889107b1219624f8027002a00fc1b6950110fa24dca28878f119641d2419c49f10661f948b648339066136434e869509be1f947c787d30fbe1fac8c991910e26454c14182cd0582445c896951b007e50249619500906712743f2915e906314b4412c8010fca200e24f849d1006455427091589007136c27391629003127c24e915f09b645b2392c4eb1f99077e10187250fb6077a3d0c6a30d3a1a543538f188e4b128424e84a30cbe17642af816d0e421bbe37790448cdf08b4117882a8c1b1164b9e45af866e4d0229cc6570a725a0a296c66f0b5e1e843068a2f040614b439290770c3e) (q (ReplayFast.packedGroup 6 0x1a8c34e872f13f63e44b9087130b3a59d228fc01d004e005401184a9068e06fc249814d0d2a093c202851f08be433cb1584150772265c3e98f908a3f124c254814d02960074013801500460d1c0df851f080a05143198027003a16b2319c6a30d2a1cbc1e7849f25fa59d482f92930ade49da2d6c9352ad9147e20280150d2a093cb0f8997299e454a289c463102112a630f8a2f0d2a1a7438986a30e5e0f3c25192fd132e1c148be917b0eb644da251c49303ee168a249c1f7148a083c52481f7148a0f3c2c484928943110c8d2449d9fb60a248f2432b86563872164c6330c560b243f288c485931a8c34a872f059212741e784a109523c92250c3cf0eca1d5c750449d879e1e3a164c49d0592051428f449d8d461a5424f849d0e6a59d477b83cf1e6615bc6cb449d8942127c164862b03ee1274251899b0abe3bdc344849f079e3bec2d485130eae3bca251c63309420f3c31586a30d2a128c2d693370e5e365c6d087e50eae364a2d6c4a1059218ac24e899b0abe16b4344c41b0846052c24387e9091916b600083cf0ade394c164841b085207dc01380150b523d0c28985150fd21f6c7928d271d820e1c30f86130546067c52c42c98d461a54315849d094221f40fb8a450d461a5439a85892cea3c3a0fbc81f03ee196c35186950e5a26c20fbc61d0c3216b40fb8689059220f43d042c98c321a7434a87132b361bf44ba41f78d461a5439781f72b02005401180f5059219e446241f7888656040fb814b0d0618cc33295b10886569400e8027002a008c1a481bf0d2a5604aa6814725fa1a8c3989675079e123c34e86a70f8a461c30c8a110e2611e47c88a1514261e9450241f78886569423b81fd003a0054011930b0182047421181f725ae19e40ab8619080602f241ec49d1079271e32785ab02f657e24d2d1cf051647c24c3c61d148925de30c89868b0715f42c18aa2925b3afcb8348cfa46a48a426e922c9103110449646b99f9626947e843cfaa821ae41e746e78942127437346b992ee15e4aa086b91102233c2bf89ea919f1864aa089770c3a1ae424f849d138e163c30788cf2a7a41cc26d9074938f25dc2bf8aa2937b206434148818cb622024d8d6752311269626e8fe293371a8c34a872e932f018c4e8423f80fe08fc7074977aa82083c3aa8a44929f118419084172c41238eaaa938704c520f650c8833aca2593a40ac40b1cb51b9e331894e8bcf110c24343cf948a083e00e81a1004e083c0e489d710290d96b548e5e841f0f3c1b286e70342119c10783290bcd20c6b8392b32ced1f563ea9706900706ac85d480187e258fa107c3cf06ca1b9c0d0820f0bcf20042f38439087a298a2f3c5e72e9226f4549480180c61924418880113ea17ae2c4883c8bcf128424e80ed0cc6157c2ac87210af21f82107c4a3093e1edc33485fb034a00541e78027034218040cf87db0fca1fa430483650dce1fbc336849d041e17ac321867312064ac441989e30b12168c83b9177228e455c8ba88030bcd20ce1b29299100117ae24f849d25ae11dc4bb87a0841f128c24f86690bf6119c40b87ef0cda128420a8419077217ac22389e3041e1a8c34e80230e9e38ac2d1831502a9200e401849f093a455c8b084dd22dd0f3e0d086a30d3a1a54013801d002a0f3c209844511c61edc1f38913268a072c334935d0c02205c3ed819b07165044127483180c6265a1e7c1a106ca009c00e8833079e1a8c34a8027003a005401184670f6e0f9c489934506b2072c30087db07120e1cb38883091c706841b28027003a0f3e0e489d7079d20ce0d08365004e007441983fd07ce07244eb88e3003a068401381c913ae236c00e81a1004e072485d48e3936a26c44cd89c7067a39bc6a0483386ca0684013801d134a20cc23384690392275c471801d004e072446d90ba93af127c25189da934b06841b288330892119c4d089d71349276e33487b50bf5275e19689c38c9210e49aa49aba5664d024d2ca7b13031924b8c48e3804e00740e589b5138e26c44d281b9066e436246dc1a903562a22419c1a1004e007419481cb122620561b283cf8b120f3a3ead3151a890f3e324867512064ac41e789c71cbe26c21e7d35b1302113c53d43658dce118c40d8365068e1bd440d86e706ca0d1c06087ef0dce118c40d81a1004e007419481cb106628441e18a0b079e271c4d889c3135641544cb43cf8faa0f3c5448a8514ba06ac21d960c8fab277c4ed89f713e10f3e325971886cb206c23188db10361b9cacd81a108c60ca4013801d039620cc3f786a30d3a1d3c40889d7102a18d498c8a110d2a0054353836504a2287c47183cf0faa03021e7c47f079d275e013801d0396275a1e7c0150d2a09443e991b1079e288a50fc6a300460bbc2184a118d46009c353802303fa110cad2848b07f20976177825c93af271c4d8898b837242ea4c0d35b1a6e2a22373c58913ae1b9c40d8a288dcf16244eb81a1004e0074373898308c60ca40e5898b10662604b2c8e5e9403240c33b483388c61edc1f683bb082a20ca4ebc9750682232e32484392e7520ce40d86a30d3a1edc9a483ed09124e741de4791893a20cc8af41a183421e4430f86a30d3a1a5424f849d0e5a232c4eb881b2b3a1c4cb3a916522b645ec26e8a2e93af018c40089eb11a710e4ba448cb83421a8c34a872d0c3e) (ReplayFast.packedGroup 6 0x47068e091c2a35d435a8061128209ca138c8c51362099c4e18703000209c416e8e391c1a38543c782738f9e38d2138c8c51362099c4e187031c72000420d842900d609cc16c944904e109ce03588c5028250ec000842908360e147048e151b4e0dac6184271870a2fb43ed836e84cf099c4d8870304e225d4708427184e220fa133c271118a4fbc211842904ce01bc15c90c113be0cac0f7935284cf2314165827304e238e44d893ef0fb60004214841b070a0dbc63c87ef19661d3413380790c4a0a0ca0d874513051d36000842908360e140fd8dd716b633fc0eb8da68c4b00043128eb31c923bfc7818db913a237f2312c98700024ef448d932f0c4a340c687936119f118963a2883f14b23b02165ce39118a000420d84290f220b2c284c7db070d0b2e71c88c5136209c416587db27de1c0c00093c51c3a382470c89b911910b2e9f78423085201442ea84bd0d1e0b2c9a1801902c64c643e783ba859700040ea8e1d1c122b9c67f427384e223144d893ef0e0614241398423085201bc15c89df03de230421782ca8a1314241388e3913624fbc38187f30fde236c340860f12ee0b2c3a6937d0d9a189246dc41b118a108c24389f4907f1fcc3f7874c8a1338e446289b127de1fbc17e86810a122082193ce1d09c23882138c271062a4fbc189832a84e338e446289b127de1c0c20d84230fde09c4243832729ea208400084290836231471c87db070e26c4340861d0c0a183c17e8b33181630244e38bec8ab3193cafc43278846231420d848704e200042148e390fb60e1c037944906de18f431587ef10421a0430e80bd008e01042ac88db136a38a2138ce39118a26c4136826f13c610b4211832713e21c0c00082e104d610a420d87db070e18ac243827103ea50ec09d8217033a183c4fa4271802a108c462841b090e03f43f887f304661aac00084291c721f6c1c389b127de18f4315836f08ee27d430e860f04e21b3402380b9126a12e2138c70300021fbc36b82cb0e4232cc6538baf08ae10fc138883e93eb38e43f7882093e3106c21187ef2ef5278e00a87f10fe608cc13789e30d5527ae02384b893cf0d0c41049e38fde4bb24efd041077609e24edc0011c11275e77a894a93ab058c0f3804315a9274699a9360938700044e889c31c85274600082a1052a38f24e7c3c52d49270e150828b1cc126e670a836d1c6126d63958c32936338943f28e38934b0f34b62436f800226947218e5706de36aa4d2d37f06da0dc46d849a18d861cba4cdc6f3058252824cbc1d916ae06e45af47a180a21e82345c05b0d15086605c8043043126460a39402930f000435a86b11cad260e0008e530546349a165d44b059525de74c8e9509c23a424bace2d0ebe389249dc10315e524d609d855c8c4b0cb4138862491b718f43158dd0918b1fa471c487d8e821cf4651483d8e823262134c03f260e4cbc134878d048120960a494ea8f4317540cf479180de0ae4a24478f884610a43ce83b926d91d561e988308e6b118cb35466b802a0394ab24569802a03a4a40453da1563df40eb9070850315a429e41a18ad241ac83e836d20e1007600893dc802b0a04522801d034200522c1d62725524d62031c3e52961005600e861f002a240c3358281148a007403189e70c2e2a9c32286750b0624ec53b456d8ada42fa398c2290d8200fcafa4015802a5b8c524466b904a00541408a450d4e29220efc4352bb9005600a81df1542007422e861d148a185c54c86450c162a742d590bf2caa15b499f420f8b3219d4b63890283bf00741078986803b19ac52287550b1a19ac52281df003a25da335c731002a083c550801d1306166433b8903254e1cd433588048e6b0054107845d15411cc6373801d041e28e44c846fd8f3a4b52373c4510c9210e43518673267e241495c875b0ff51a9eb718a008d4711444e1469586824d5233fd0bd12090f3e21a83d308e1009e45d84652cee0f0c207401d802a00740138a45041e20843c8402783be0076013801d079e291430c860513722aac0e581ab1baa375c33f90ba8a3f199c40743cf802a147c5488015041e2a841e7859d1526127e3238d78879f182400a89b5079e127c013801d03962a740d5934a8a3f147c1078aaf002a19b41e7873d1042463228fc6130d2a1824107867312064ac4953851f0d3a5c1c566469d8b121cf4a7b4695ade229fc2ce86e68cd7005439e8aa08a3f00544da8521139d12a62b19176839f03f40e744a38c9635e2249c33f011204da0dfc45f037d0b261f0934483ef44ac8c583012059073e9e39502802b018c00a89d4837f0f84a7e40238686179a00ac01525fa124c0fb82c913c616a4522820f0c1219aa00ad67503ee124c0e785a70d461a5439784a30952124c013801d002a008c0a68349068e052c12789fb037e5d14b9083f9033d073e0fb84930b46110cad996750d461a5439784a9004e007430489a1039e236c85a44a38a3e184c251468988ba34da319d45905120a8c8f4451f8c264bf428f45ada18a16b414c829d050a47722d6c9a5050e55da254c61f0952147e24981f70b5112a6254959d080202bc1a48695002a147cafe82530fca0b8228fc4a92b3a1f942548401015e0d2434e8695003a005417082df04a654b498c44a98952147c242801d004e00540118347037e124c0a68695049e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x440c3ec87cd227a296c89f4a07880e10145034a15815e465a4f6c2330026006c11894392c0527664f68a151585238e22888e29327113c471497b88d21d3a471cdbb259a0f3a26bc36d25e50cee4d3968113250cd60bc817b13b1083635280210cf257c20e1c231038605ec106907509be41ca106cf591eae3d4c26e8f5d0fd61f7c7aa836d1ec1070e4bd89d901165a6a092c1c32865044e0098025046e08c41c383850f32066a003c11f0466004c00d8237046200840038125067608343c1833509ae0ee41db8113070e24d41c5844101e2079c7f98aa10171227e37088e28227044c50e44d7822608343c1833b04625bfc50e4113867608dc119820d022611941dc87b7024a0cec11b8aa2822708c408f8113020640741b69016866b0cec092811f046208cc16b82dd046e135c1a884650669135e119823708be0cd63e983b8841b0cec092811f046608c419a845f08ca292c092833b041a0cd422f8465023e08cc26b83bd0f922a4a26bca99023e004c00d80b903aa0e44003812506760cd4232841305061a7c11b823103ce070c1c284d509ae2a747f98fed1fee3fbc1b5889e953b004c01080f1238e03d226bc11f022608cc118911b2202406426b906c9533047c19a845f08ca0cec092871115270d44b014a91a04a45bc2b2916294970d4416b44d786d6292a19ac20d04660cec11b87cb0771083619d8007023e004c11a801b046e08c40108ffd1c5e453c718911301e2135c49a8a91227a0834119912908ca044c19a902a95230084009833b0036047c0038ffd01e224d471884d7229e0d4411891131c6238bc11a823708ca0836218820d20fa0dac50e4a4b8202292a19dc3f102490cd619a82f9149d0cc650e899f02ee274a092c11f000e04944fc83ed144e0cec54e8a90824b27e40098021024a03c41988e151512135c1aa43318026008407880f50cc627e4119801b0462534419894ff144e4c4c1e88a1c89af07f4549433183fa08cc00982370462117c221848b298e0ee41db92e109ae3824706802b19fe136414f87cd1c4909861988a88824b08cc1188fef1fe20a1c7f9412182423e3a003c12513f20fc454c811f000e285c08994d4800f08c454c91050466446c09289f90d4a1a5c11b839105e211946b383b9000e2214997949b0e5e452a003d40904c609848a286e1000e516c8a485051ef92a6609289f915320f0c11b823308ca0ee43db8aa3a79e291a54cc231142e040408f8113202e35cc6ba92f910da218c54c8a2708be4b84221844113a628741b590449533047c235833515312a861e1811f0036009411b87110f76580c1a881cb1acd2a661a8901a950b104c1db4125824a2a12549c45f08864b82542c283023e004c00d8a93150a2a6405b899f011233fc67e8a9d08be11fc9704a9d85060d5254cc32d07ca0fac50e8a27089e10d4b314a93823e2a2419f8a9184664464118910304664dbc14493d51ef52a261198231220a446c142912e824b0a0c08f8013003608c411994d10176034c0108a890506047c009801b046208cca6880bb00420a1c15091230a2e4484092811520310cc6119823106624462544d101052a443428b910b022a52ba542c28301a6047c1198013003608c401091b12e4e02ec28b81151e9d29fe2bf95c094f709ac9a24a778e562bf2536ca6d1ede43740ee906494db29b47ad81db210d29b60ec81d71f7929a616c85ad13f1298e9fe822094bb0d641f2838894b3193c4294a49898615da3a4c7b30e925c524dec6671379291698a88c290a311841a192a2826f214409b49d793ae36ea517c10d20b9008e2018022945310e4aec84729447191441ac8351b75287e333881d08c6204a50cc16d10c6411250ac451142710d432b92da942358741104a0b8cce1d42502c399072a475a501d0d7072e43324cbc36b132d280614793f093f71acc02d82972aae322a2eec0750bb9211601984e900b6211200ac0c9009200524fac69907ce0d6434d868f04ed27c61c5953f2d11278e3db8d6293bf015c50149d180ee4ca24e1cd8d272255ca4dcd177205a04a47c649b18ab60eac885498788720cf472349838c8a19ca005d045001634724bbc5ab0bc925d632d859f0d0525060de81c10cd5005600a92bc926b00548d648db802a4f6a464c0151df9231600a96ca907f0054b1247b9802a3a3a3c7c0151dd910ae00a842a8e9b005468646ab802a59ba13bc01504ed189600a87b8885300543554029802a00a214fc6e100b61ad414f8031085251bc312809707925084aaa46258d6a4ffa214c6e10d6a0a7ca3f40938066137c0494423aaa21a2a1b7c6690f6a203a195c14327150c9e038948c85fb07ac2f9807b27710b2e1f3934484e70abca9f41d1858a0742138d3732c7a51c2133c5d503d6420a04dc60f033900ae71c87cf013609c446289b104ce270c3818e390002106c2118429077209cc16c82cb1c1a00ac0359449070a369c7048e1517d638d2015c2fd2ac200ac276975a8057000438182d90852108c1dc802b1a1d0b2e71c8681118a099c4d88271013609cc211841b0fde5de2139c2730d025cba139ce0d0fb6385471883271c4201dc2768cff028252f4a1d8dd7095e369a04dc8c51362099c71c87db130e00043e789c31c1a382470a8d751c6a26e4030809b110a4cbc11e427184ce26c44628e3904e2) (ReplayFast.packedGroup 6 0x11243f4914d072e29e44ee8a4d02260edc19b8a8b0aa606c211bc82103421fa411882370a110c5e18b880d2d7125ee352869f08c64eaa18bc317046644b4118911722820a14078c07f144e03c44fc43178d4a1a7c18b874e92d300dc8cf936a85f70d5cb7541cf839e540c81482fb203122e639e8a5684c308cc1188261225a445c142914084c3098411982310fce4dba130c23304622a241308299051a44023a9c3370ea6589a409d2df22551b4e3258a210b16112c9ab468d8b765642318c5891195155e21b86550411154e21f8649206e0dc4ac341b18362297a240c233046a08dc705912d1c1a552222dc32d068a4d5c2cc8970883727e450b834300fd0fde3c587870d19089e1e5847083630fdc2de811313a629d49648903120a4ac4431860114de06c4b8389a6836325a411381d5089e088c94c805f0362002a1fbc3f713a5102698196a687ef2874b408a3682271814089433b865a11ca089c33b03422064333861d07ee3c9c08943f780260094118861d0c1e066c1fb41138226004c01282370462183c3f196ae87ef1f5c3e5838a86d70f8c53d433b86d611ac0d0833b07861874089841313a608c41fb8233046a0cb405196b906450fde32b96f32b5a1e0c4598a1907150dae0d0833b0786187408984130466006c012823713960f341b58a8c876f08dc11883870da60e1219dc61d03421a7c119801b004a1aa411b833b0f8a0f9c089841306d7072c1db433b83420cec4e9843706d6113c523847111624a9c6ed883113590dae0d0833b13a610dc5438ac92d8a271219dc23307ce03cc1de433191624ac4953848084d30f34761423faa36464a078c28300fe1a5c009801b046203c40ea8407142a580c8cb8711083608fc1b39417097a09a4a1d838a84d308cc11887d90f9247648d591f7244a480c1cb86c1007e53e211fc0f1080e580c3e9807f01e2101c50a96030836465c119823f03ce0ef41fb8a4b12f908fe0788407142a580c8cb82830aae01fc20d81d503de0daa078c2830466004c00d802504620084134823f13da03c41fe81990676154c3e887e705b602e426c833120fa41e4835907f1fda1afcb3d950a867700940098408847f09a40098025047e066419d823f046608c43f2960305b60fc4059845a8aaf1fa440945538fb21f74b01445b80fe068422d8556847f09a41fe96030e22154c3f28113082601fc119801b004a47dc11f950f2dca4d122a9c6a5022610cc209807f0d3e08cc11a80a306461d2c413807f0aa620642abc23f117229022a9c07f047e454a134c0130036008413483fd2c061f7c49a4269850608cc009801b004a08c4318897b13da155c8a09119227a440c3e887e70d7e44fc16d9137017213646fe891b123209a4960913127d650148548553226525ee0d08a4108b628744cf83d3046608c44bd960305b60fc405988b9944228b4b528597117125ee3f587e522a5204e3f29602901f08cc11b84672b8918c63f187df2c05155e03f841a89035a3cb39962288f706a4b06445b886a28721b5d1f7046608c486c91d923564214032839506d600eca2688a1244a1f24911441b944e0d044b8423f944e267c1e68a208147285c19b8a2680ff028c1fc80c100fe104c051823704620fe41c387d9047d0fde1fb841b1406434a20dc39b140a473a1fbd1f5140a435a19ac745021a5852051c07f08c6291c19a807f014656f422f8461149a006c01281c92c96268a051d627066a01fc22f8a2112c621cc051433580fe11ec1fb864908c2118c2248231148e287450b843d2c4e25744b192b910e61fec72d845b146225c497e833513a50fde0d08a4081474d6cade899e80ff01fc20d848d07ee100c3f380a287ef01fc20d848683871cac51840a3846608c49b789f880ff01fc11a801b004a08dc0e183f7254211044cf8a210862072405141c380fe08d411b84810862070c24644818902110c00980252b7a10260cc833b8662420203fc07f090e10cc2208443143a08fc06089d3046608dc118881f10361f345208a470772288422b83358cae2a4c4ae8905100a1d6433a423f846608c453441c38fce08fa03fc07f25c20cd435286970676070c352869704660a143979124867708c435286970e5e443a19ac9f90882100cb0186a5134208c48a580c1221e1f6450e836d2309070e39791388343187434b8013004a1aa450e860f0f36067c0d0899f02f628da0d0d07d0f1a28da079c01b004a072a05bc60f023e02dc079865d004218c430e86a50d2e004c01289450e5e03d433c85570c3212f2079c65d0c0a07f430e8013004a1aa43078683033e25142dd847708364d3432040b7816e047c012861d0026066434f869700361aa430786050c321e6c0d084d5017212f40798335038641f43c68a6481e72a544ec8a6a816f187408f80130036008433380b70d06186432d80b901e604547a541a18c3a0cec4df40b78c3a02dc4f186670c1e1a5c354879b0342047c009801b0812166c05c880f0fae1f4cb76480f8d4a1a7c4074409823e0fd630c85a4834300940098199046226644ff8409034102de34f8697050602dc30c8712816f047c30e801300360a0c05b823304620fd2407c81312f6203a1fad73f07ea448c144910c89af445c8a9836b09ad2a4e43192b90f2a4b448824a5b889e4b4a525c2330462001c8a0912f2232)) (q (ReplayFast.packedGroup 6 0x55840b0c4f301bf1da48bb40ad801245ac27b86c70de2016c14280ad205a53bcab09177231604cc9f8888b1b525c3c423907f1abe42e2056c00922d613dc37880312e1e42e471f87eb22a1027e17c800922d60a14360809f0a5a461c05680f922fe510c06f918b22ee13a42a940f9850a1584070d2c11229037e040800922d60cb411c82550de203e2056c5290aa221148bb409f85f2016c7198e3510ee21fc960884727e209944ef918b0db2136427491771016133ca90974b0a9e168a034c03f05f20a14abd80c5035e21da004c239013e02b426c80091f1a00c427184df22ee4574a8986c70a1a3ffc83f812d0fd63e34196825522a20b5c0ee94571c82462a004c0ad09b2027c3758069050a00248ae803f09b645dc0b093d522a2037c442932f2a0222f206fc2651bbe5324178902d217201aca3e9454801302b426c809f0dd601a414280471b021b1c25e85290b7a06cc08f816122ee4fb4286918f20fe00ec3bc887710f64b0442682651bbe51bc17b82f3205a04ec0358fff01c2037c10282070012215c0ea80bd05aa45441c988ad12ae07a63b387fa8367027c36380ad09b2011c25e85bd050a51549ea93ed0a1a42e48a8918f20fe00ec0ae81d910ad02b604f86eb00d20a140d98f8d047a45dc0b08517015a45742ff9513230e3ffca4d8afb10ee4b0419c8264815b027c0d98f8d047a45dc0b084c1050a02b434241b3813e1bac034803109a245dc0d98fff053604b40f486bb0aa60bc48c3903123151346018809f0dd601a414285630266462c34586ed1086210499792c10a5a09948c382f1282506ce018809f050a544c8ae81b310ee22fc2968dd9085b461c294873283671bac03492c104ca377c17881b32059027e034917f0d6a027c2688f8d0ed20a6c216917689a345fc04f875f050a08f48bb84d12d1a21dc43f876525824dc499891871b1a4e6c2ff915d1ce628f429a852b14fe16ac455409fa2fe1bac142832d0472095426c84e509c213747c6917722ba05842688047013e5a340358877205a4b046ef44d1a2fe0cb411c82551ffe10b426c84e509ba3e348ae816100821534b4a809e885b3ffc35a86eb00d20a144668f8d0062245496088ff0ac240b4178813f0192045c03990b909a210b404b491580621ad443b936a919b1ad414294e52582536c6c6902c847b08f4443c76922fd08f61428565205a01ac4438fff0082536c09d8877117e54548ae8511063a4fa48c382d50d7614b48a8803b047a41fc1b69511231d221e2b1918b0ed245fc37682850ece461c8c987170fb224548c788772a15058637582850292050c7ff902d006e377c443974f110a14a48ae932f1b02046c8bf40ad82c241fc05688bd8fbe463a0b0c6eb00d2275444288cd28de05849cd4685a2d64f5485c828522a21a1445e497d8266154e34593910aa5259e1558f8c9227244c8a849658a061454254916a92270a8488a8be5230e23ee86088b98eae462a44dc763230d21ae1509114907f41fc4ea891a901f005483f480d801a4ca2405c0cd0a8a4d3a2a4c4bb097a15242a085cd0c811fde2ea8eb88f570114a74479f8dda5aca3c0d3030b711dde227872525311d56329872b13121fea39dc43726a91cb63248d788e4b10e443692b1257222c448196e108e61d9c33a46e588ce1dda1b0c06506c10cee1f3833a8047118401146bf886a1d52343c81b139117be15585ee8c43139c39245f580b6519a2bac7b7101d154e02d8a008593117c164441f87ce244a0f9c2bd03e5098e20f82628a1320644f144ad89fe5212224c0011c9d10b6142957085ff0c0417f442b845656a213bc46504ed0ea621d92d086c30a54256433b88ca20fa14dc03705350cc63308fa2862f0fb444d4263885a10aa11bc3610f0107b6231881b0651072622686210aea0c1c472840d1cc506c67a08902824b4d7c45940a3866259da03fc233225a14248c9807f034a0e6c18b8465077a06c41f889fc80ff42ec0929153039201fc05141c9875208c488b8233225a006c01281c9140e07b41448f8e80ff01fc39c8237067622e2092c509232601fc39c8237046644b43728231222e11241e18287072e098c4428889265e23ec18b8465149e295cb4980a32562176c09288b10f56268c1e7868704790c5e284919300fe1ce411b8a4d062e29e2284c07f0e721a9434b87d30e5e3cc219dc43900fe08cc8968739089211a42328317232617d485d8509072a2a3497392ab12ca03f445d833b0649142603f87390892104c35286970fa64604798875d0eae1cb4758804b13a50ede14587d323010c5e21c8233225a112418b83970736298a18bc46500fe1cf454640a3846601fc39c8237225a1a7c00d80250d52028c23281d30f8a42ec8c9839b150e06ac2f089ad292645b2051c43900fe08cc39c8237225a1b94118911714ae06c452a873b062e028c433431793fa259c119879d0f4a1e7c526945f07e20ef435d86bf034a1fdc4359692846f11a4233836f149a006c01281d3131629520d8c231222e08cc8968283050a0d348a0407f862e46340d8847d00fd06c618b8233224e104c00d8025046e11a4233880b231606c41db83970736453485b81f103910ede18b8449082629e45268337087211cc89d88b32572396c5408d1906a106c618b8413046e202c8c5846708d208c48888233224e) (q (ReplayFast.packedGroup 6 0xa547c6911522561eac36a952303260942017c06b22fe014c8a8802f05060aac1508f8d222a011ca45402f807645ac043813f217202140299151005e44fc035917f20fe069c8c78949095e3e348958047218233d48c5814d0951069e043803b22d6014c8a8806b22fe41fc9f685d31f1a548c272876d10f24452043c03b22d6021c029915100d645fc83f84d90a1e3e34155876d108e247ca6c8161a31e1f6c8c9413f80a64544035917f010a04fc4358160810b01ac8bf86b50d624454042918e82c300ec8b5805322a201ac8bf907f027e44549b0887f108e05848c793ed1f1a13943b6416180a64544035917f20fe04fc88a9361265e246c01d916b010e00bc89f894929b23e34270804728aa05348bb413f807645ac0299151005e44fc035917f20fe25247c682c5118100ee0299151005e44fc035917f20fe13d401d911504e6548c89585d3231e12bc08dd775217100ee27a805322a200bc89f806b22fe41fc01d82a102363e3402393ed231e04fc85c84af03b244ac45086ff05725caa09fd4552e1e053437b9177025f1d748c5411b810e014c8a8806b22fe04bc895811b053d04be27a93ee810f014c8a8802f227e01ac8bf907f0dbe1b8436d916b2256462c27a82731b2235f48608315222a42e42ed8f8d261a4d8402c81d702ba0e440434053805e44fc035917f00a6045e36f812f22d5014e017913f00a644ac15b81172a7e445208bc02f227e014c89582b7027e3e34035917f0546045a09fc0470a1e07e4a744117822e1f8c8c74117805e44fc029912b056e01ac8bf907f0ef221dc42c811702c23e34023813e82c3136415b84e522d651d4a1a8d7d1c9a42e208bd07f0ef24cbc48d806b238245fa029c06b22fe41fc1158053222a0a2c0b081a71f1a016c0d7800f001a01347ff87e3231e1de443b887f2582211c132868b28da0bc408f8117205906be1158053222a01ac8bf828b02c2069c7c6805b035e3ffc0d9918f0da2174c25e850722ee55446ff41b380d645fc14586b5036641fa0d7c053222a01ac8bf828b02c21ad483f81af231e06ce49c8778835f01ac8bf86d10ba612fc25e854d09ea45dc8b5806906fd069e83f803b005e44fc023850f27da0b3ca4481f9118202f44c88a09231e40b485c80551ffe1de4062835282c3014c88a802f227e01ac8bf811b1f1a011c167813e82371364035917f05160954017913f00b61394276916b22ee046c007800d009a39547ff816110ee4b0413282f129da07da0b0d07f0ef2526c8c786cb230d046e6ad918700d645fc145907f007638cc71a811b10ee4b0413282f111721bdc3a784cf0d2217b42a44053805e44fc02986d50586093a09fc4d903f202f4217813380e245dc270916a825f1b8436d912b231601f415b941a824f0dfc8bb40f98542509a06fd3ef2255027e3b1917680070a0c1538002805f01ac8bf80df00d645fc0179115015a014c9c440858ba6548a017c02f205a01ac0428127230e3e34004912b22fe027c8b584e50ed201748bb8e3b0ebe3ffc8c580c9027e177204fc009225645fc04f86ff063e504a042d17f015a17fc06f402f81f200bc7c684f90a160212017c0f909b200bc88a806b22fe015c71d812b1ffe461c36685550132027a095c06b024f1d948bf40f9805e4454035917f01f23e3402b8765230e0c747ff8e3b024e1d7c272800d23164e348b540f9808e049c07c8ffe824f0a7435a8123018a25a43b28529292e461a07cc31d015b1d948c3402fa0fe1b540568035005e3ffc7c680f922d615948bb850b125502b636a8053015a3e3409382b3049d049e0568f8d0daa01ac8bf912b1b1a221442580f922d615948bb850b266624ac29487291ffd03e6035917f064e1bdc04f40ad8daa014c035917f20fe38cc71a8127055203e40ee81d722a242e4056912b1b1a222c42385192e5a45dc26c84e50a9245ac2f6957c815b0eb4158930500f2231c8b586f9015903e607c812b02c245aa095c0530eca15948c3938922ed03e615489c322564ccc9f7916b0eca15948c3854b22ed02b62b7918a810b45ac2b291768007000c8a8406b8fca464a034c009227e01a47ff80c9027a378c44d406980d23e34276812f084501a6004913f00d605042878047001244fc05d82cf22a24fb4a2a943b231e42e4257907e801300248b580691f1a02148ae8acf22fe037c0348f8d001245ac042915d159e02b2070c4ad013d021604280e122ed0216042902d00d23e34004916b0ec2462cab08505110d0386042902d00d23e34004916b29de02b6256917f013f1d7c8c54085801245ac0348f8d00e202140959177095a462c995875f22fd02160348f8d007e00248b58071010a45dc3b4943722fd02160348f8d010a3ffc03082f901fa00248b58071050a0cb412a84ff095a20940a4918b064a4fc45848885265e14b48c385511616129c58686032981021603086c100d23e34004916b050a55ec09180c510ee25a4960853127e245dc256918a80d300248b58031015a4574070917f0de203e42749177010a53bc85c902d013e01a47ff40f981c245fc056915d0d8200c402d800922d60a1414d8fff013e40b4a779177026625f4422918b0a5214bca219186813f049c04f40e1801245ac3b280f90ebe461c17881a7231502b602d800922d60a14056917f01c24fc46c6918b205a) (ReplayFast.packedGroup 6 0x45440369114808b00548c38003008a25948c5407d80d645fc14b828b05223e3488a8be5227d0116035917f008a44fc03e912b052e0a2c7c68be5222901f6022913f050601ac8bf8e331c6a01f403690c1222a0a8c7c64045850601ac8bf82a9053a3e346ab9114802b0a0c035917f0012457400a913f05520a4414e82a71f1a44ac88a9151008a3ffc49f875b205a40e48c54045800601ac8bf8e331c6a367413f918b008a45ac27f809e808b000c2b180378a2a45da00ac00300d645fc01b912b052e0a2c14a8f8d222a454402281f90a06145448b8014806f01ac8bf8037222a0a8c47d8f8c806f0a0c035917f006e506c45c407d80d645fc8a8891312cd00de141806b22fe38cc71a8017001a01bc7c682ab22a23664125824f06ee1a3c348831104f60bbc1d1400380063e3401b8e351c660a0c035917f055244fc1559151052e44ac151911500da461c3ab919323160c54ba0406d8d9e5654126800f001a0dec1bb895b06221a6417783a304f100de036803722d600248ae80031f1a00cc035917f123e211c042807d22ed02160428fff00d645fc004915d00063e34019891b260e34142948087227e052c2d24087923e211c48c92c1006e45ac004915d00063e34019806b22fe277c816956127a6462c37f82c722550216035917f001245740018f8d0066246c9838d050a52247c423803722d6528ca369177205a4f4c37f912b00b65cc404a4037801245740018f8d006601ac8bf805d2e8e246c48f9307108e341404a8529023e400c01b407d8a3240b4ab0812e80db00248ae806b22fe1acc9de870722d601a6035917f0dc2037a033c05b00b244aca3a90b8807f01ac08b917e800701a4895806f007e512483f800300da45ac035917f00124574ba3891b260e36dc0b0403f80fa44fc001806b22fe01b48b586df00d244ac004915d05660af488a9151007e5d1ca13883e807f0acc88a90b900ce01ac8bf86df001245743b2803f0d665d1c48d8919260e4cbc9b88dd9147a5a3426685290a3a16ac7ff93e506fe09c203ec06b22fe01a4895806d22d601f488a82b90dbe01bca24907f010a03e48a8408580d244ac15c806d010a45aa001c06d22d601ac8bf82830006445414e82a1227e4544042c1f9291210bc093400380da45ac034912b00de01ac8bf804500fa000c89f407dae9a0114491807c80db037c034c06b22fe01a488a806d052244fc5f29187010a45ac0e8809e810b01ac8bf806d052244fc14a91512806522403ec14d024d01b6034911500124574035917f00da461c5f2913f00fa40b43598d8d25822464aaa407d80da461c034911517ca44fc03e9177028616a4340919280fb01ac443406d80d24454022806b22fe00248ae87650ec644fc8bb82c503a20534217832b22d62bb405d902d00da4c1c1ed8fff2d2a481c989824a80db22140828dca80d301ac8bf828b00d2246c01d406980d645fc145800922ba00fcaa7403b801245743599554806f16948bb402f89be1db200ad17706fe45aa004c02f002a00dc004850f1f1900260178009002b14348bf4009802a45dc004912b007601f200ac507006d002601b8507002a00bc004911506fa0eaa004d177010a01b442092c10ac20bc400a8081001201a489f87632326461c242855502a20d42042c06d108e247c14b803709b200bc2eb918f0d625552036c03709b2020403691150d16141c8bb8069137101b600a803709b200bc36a870d058644fc2fa8fff005e00541be8b8b230e1b5438682c30eca44fa00ac297006e1364017915100da0a7c89f91150462021c0428fff075634448c786b106c242e400a80ad0a9a052ca97866101ed02b681691770aca13d48b540878dc200dc26c8133005d021602d84d91bfe04b2036c03709b245441558703010200bc19680ad1ffe01b489582df0dc20a7c2fa9115108e54ec042406d806e1364036916b00ba38ec0439114815b00dc26c80ad00da04fa056c32d0e0602048a8912b05be0a7c88a8d01015904fe043916b0ebe462c19680370e0602041709039205a1594096c50722ed021e01d913f055201b48b5805d0dbe00dc26c802f010e3ffc016812d012a04ce423891f29b234448c74087805e1fdc0564085923e53648c7403b806e02148c58507007645da042c06d22d600dc28384a880db00dc279917700da04ba03ec769227d01b601b84f322ee1da489f803bad9a226a01bc02f00a254448c786b10076021401b806d1f1a021c88a80312a024cbc48d81332bbe461c3ab918b027e4ef48b5807d271904fe27284ed22d612948bb41338baa00ba043c3dd005d01b601b802f00a217543c895df015a44fa01bc02f2a22463c04286b122561754a919115006e0d8414f90b91f1a079c0364037805e1754a9191152256021401d9511231e00dc7c684e5006245aca8082fd10ee42e4960903e806f44ac01785d52a464454004913f00a2577c8c38085007607d403690b9207e2214997949b006e3ffc0a380be80db014425e869702c601b40438028806f00bc0fa912b0baa548c88a8009227e0144aef918726a2021401d9511231e526c01b8fff017215340994037858a051c88a8fff006e5402043c05126a21cdc07d4085a2a2014e3f49192807700bc141803b22a2014c88a82a305163e340f9912a80a71b54386403b850600bc02882ab0542)))) (q (q (ReplayFast.packedGroup 6 0x8ce41c8a0d2c6d08c672d96e31295083619b84390afe1d0424842058872194c1024207892a126c32881790e1255a2102c72b115d07e618f83c083ef0d641f28df883e704cc47785e483e3125c24c85730445070e22e81c31a6d07460e8852083cf579c0e8c73d11c1072639e93cc838721bc41b8192836710e4b3b41af8ca61cac51441a7892a126c24c865311522354ae741a18e565a0a0c9c49b092e06ac2f2416ba4823f8c14991e882c311941358323014610941e193ce827f04fc92f84df24e904fe27584e5249d04ce24c849b10a504be232963a825b450c8a484dd228904ae21c8e7f2849049e03b939282435bfca87411b8a963fe208bcfb705264762089c33d23ed041617580d081f3206c28940f79032147a079c0f301ee2c9c0bf8b7681ef05dc0bd8bc081e72ebc5ad8179196103c61b891be81c30acc3d54007800e250206fc00713e9030e0038568816f001c33540ad800e030a054c0070675025600387b8810f001c3a6407d800e09da036c0070c49019e00384288053001c014406580ca502a003c067000e0982035c59d02b1019e00380f080b72264012c02523ce0a247ee402585460a2c7d24013888a3462003c0070d4a1a7c34b8233046200941a383490e9e016c009806700d201ac397871300da070c3ac859d093a442a033c007004a0d244fc401380b61a9434f8007004a0d1c3a783490d2e05340a0872f00ce004c4fc4067a5124a4c2b3905e8027009402d82330462004c209847908be288411f8481076e445a009c007029a004c02d80250386051c34b86a50e5e157431e8067046608c4970847f22a6445c143912c8027001c34b86a50e5e051c0a681c30ab6016c009865f097a144403e40678d2e1a94397862d0129016e3528007004a0d2434b8485090611f4033872f13f202a40a6814700b60254970405b8d2e1a9439782330c7a021c02d40a9846608c43f28f90812b18fc05480878aba070a012c025144d021640c9188804b021404380250129027e2c48741021a0724b244097a6b64acc94a4085810a0256520832d0c61009608988190cba07f433387ef000e004c012868302960834a2785cf1289021e5138a47065a4e8a042c1a12c6a044a03fd64f10664a142758fda80fb08cc118911723020a2c896406d846608c48f591cb05123f92035c233046247b48e682891fcd01a6319945923420a5c8e440678c5618b4970403fa54e4ac401f822080a719249808dba80434e3c320401b8e56575a003c05312e20d440338069000e0bc400982350036008405b807f1c722312003c05312e2289c21c800700d501a6033805306aa0d4403489e7144e1fbc0fe846925c210cc2ba897100d72904510864908961a52034c06700a60d5419680130036008403481a110320ff449a8661148e1e0c51b84510c9e561a034c053144d019e029835106aa25c403380690226289a034c9e70aea289c21c89d30cae2904510844b08b5019e1968a270872044c186800713a61b4c513405380a6110c220848308fe08c44e984d71439016e2248e75050e3af2029c05b00ce0bc41a1805325c238e4242848113b6385414389f880a708c42408e371c0e106c242805280cf016c4b886a50d3e1a5c3548ed5142e04046b98d7525c1016e35486970d4a1a7c2308ed508c625ec23e8971142e0404830873f148d014e1438e12808b3e84239403fabb64b9a01dd02f0242400201bcc05065e2fd2019c3b3076210c200ac7e522f100260ae805f1045000e004915d00d645fc00184d909ba139c275916b22ee3e3400a8033227e4fbc0e88812802b01ac8bf800922ba000c2758f8d09ce45dc26e916b095a462c01b911503a2005201bc05322a2000c26c800922ba01ac8bf84e722ee13748b5806909d63e340388033227e4fbc0a6912b287641fc9b088772582532408d403380d645fc004915d000613ac7c684e722ee1374070916a802b1d7c89f400380124574035917f006e3e34019806d22ee000c42193071a0a16fc216400380d6002401b800300da146c8bb915d1f1a00cc00a917f0a3240b403b803b00b644ac37f8044807701ac0018009006e01b428d8f8d007645448ae917f0bde42e42f98033002a45dc28c902d012e37fc0ea81dd1ffe03cc407403b80d6000c004803700da146c8bb803b227e45747c68033002a45fc033889d00d6002401d913f007e457400a93b722fd01b6004915d002a01ac8bf86b300da45ac36f92f7006e3e34036916b00ba0054004915d006601f404a806b22fe000c3a18d0480fb01ac8bf806d22d61b7c004915d002a4e12036c4fb000500ee01d912b00d645fc3af918b0df204ac8c3871700da0c7c3a7406d80d645fc001876922ee13ec8b586df23261a04095832d0012457401b8f8d0066005481689df1086210498393710ad60e3468296790a5219342d585a72a1a034c0a7404580b24c442f990b8807701ac8bf876922ee000c01d84fb22d500ee01b8f8d00b601ac8bf86e10012457401980150076246448f8e03074e4b049b88847217245446c69679012a07c40b5902c807701ac8bf8015007500de01b913f00d645fc3b491770a2a000a01bc003006e01148c580030a0645ac2b2940120590116035917f00061d7401b4015802a461c03680451f1901b603e912b050601ac8bf8e331c6a0aa415582a3227e) (ReplayFast.packedGroup 6 0x1874099408196023c3419d8c5118de04cc2028b010102036c2c58649027219d4481890525624a9c43192b9174634748229683258e28ec63880d501b21c9c39189212d1e5a4cb1187730dc603fc0ae837187660eda09cc649103619d408189032ca64ac40d28f77188a1edc9a483710d0d036e10a93130b32192433a8905257204e2040c13301022c042cc86490cea241443180db174502065808599080a085422189590c922c0433a890512124ae44278081027331a46dd8c3681030634b0f960b01a65a54b7e835902720204ab6435391864c547bb433b86fa2c041a9833b08ba108c324887d0b164d1a211d46119410d4e580881b06a60c3220dc2ab2cfd0df6672837d16010cee19d8cee87ef1cac63143eb817e3e42099c089087239ac5804009826600221f1c13307ed002e099800a87bb04cc39843db826610aa1e0c13310450ede09988f6876704cc4174205826624f2044cb47040a022462843ada90e072a044c089075a2e8a1d8c441296d0eb658083ad122231c21d6c60f0cce0c24634839318890e9e327878d0ff90e4e22a81a902f25c5a102cc5101122c041028443103e56c40e690bb035224446684391aa6e4d44a27438d8cae0d0423a437f8cae37ba06dc0db18c50226580808906fe2e14672834b089e32ec78283ce86ff2c043249739011231421bec60d191d0226637837d06fe2d1c5808089071a110c23095b8871b2d1c1c68089865a0d0c044438d8c922e8c2cc867512062414958886326b637bc62292a1186d0dfe3968c7086fb0d4c580437b88c6206cb08437786b235ba044c6490b3219d45ed890901123a1a1b0c26b06c10dc618a83bc86c312c407e880886a71834613433b8c1a328a102d5a12b0219740fe87ef0cce123c50f944510160814b0d8640865706fcb8282c8864f206cade43118e8a15f4ad542fd8e8204349ac92bf14fd0be619b844d26ad027e19b809e808b0cdc02242f7836235da179c463103a070c50f42c78e4a4a64111805f0c924a7408482bd85522412159c05f020e0aa643192b905510ac622c8589021a596a154c133087e195c822820b1cb6057401a94e0853f0d641f193ce8537117421a847311624a9c40292b12d1e159c4654291920635da144c41327c109fe40f95b084ef10e419b8490846b08d403342738f3223f2130c3452cd1094621b81b914c508d62da8f22840f1cac0f9c337145104969d9855c81df04941e7403f807e22c2073c0e701de00a20f8c43d2e9104ae1e2812a83cf5a44af341c1866e40120d6c1bd0382030a099c1ad026507464618f01120506b624c849b0c9242fa099c133148500feb74803f04d60d520d3c4432d91064e038970126f504ce0c9860504ee04cc0d681a7159627cc50f84630385069e0d681a683871f5cb0041ad838618140c981331596123c39c8273035a126c24b849914b2237c2b841c38266070c0f381d1035627320e8c1930266070c0f381b9151e117c0d281ad0ca209dc1f590cf082a07441dd41e7835a19440f841c3835a194413f413383ce06b40f98651026621b411a886104ee064c30c845d1a6e070c4db8e5f2d4e29f4b048a66838707cc22e81e7035a1944099886d1a6e08d447388d1040609cc0c984950936125c27781f10386172404081a503721e740b68261080a07ea0f9c1e7034f0a240d3861d040d069e0c981a70cb6531c0b6828904a206b20d3c289034e27a432e81f2834f09cc0d342898c9e06b213bc81f032509ce0d6864f0326207c30286190b0a2aa41448aad04ee181430c8aa90cba279430e82728513181430c8585155209fe0c981d1143d07ce0c981ad092a126c0f94277832606b424a849b0c3a09cc10381f3a98e05b40f94207840e2652139c193035a09cc0e181f108be0fb4ad8879d034a3caa139c4950936126447a81c311d61e942e48179135d09860c981ad132a26bc0bf81bf135107463ce81c2832707440c9861d1365064e0e8819313c206b4328817904a3125424d81f38b9207cc4734235893607ce24c88a8832706b424a849b03e6064c47788e90c9e17220c9c60503a2064c54d41f38cba06b40e8816d02f6391453041ad83a207cc30781ac840f06ac0f841c38936125c13041ad8c3a270430281c3158a081c4f78657157a142454181ad03e1081e0e184430c1e2b1450f881d08c656da102c6790cba531cac081fd0fde123c40585d083cf181430c81e71551070e30e86050c1e2af40e189c083e7183c54b41e7892e12642c281e683e3126c24b81f283a318740f8823503a209cc102865b0b3e18144de82511595081610289e90c1e081a139c60504e5081e1038ab084e7094430c82771551068e0d185e483a307c410289bb0b3e196c30c89b7137a074211ac205093608d44dd89251a3205b422289a90c1e15644e041d18b0a07444e642358c1e09cc30c8235154a2b1413bc58503a108d63028205046a181468c844504a2264c5384273840a199c40c89750c0a08d61288ab48467013496241f18c3a18640f8898512d616140e8898f0a1225fc2258619130a161424b8499046a07449ad898f10e2199c40c823283a3125c24c81d083e316340f84271899e4ca4347800d097508d611a897883e3113c08181f084c304cca9c42058afe125424c820484a3064c0d19706847f0cdc94f423d901a12e211ac10d03e1)) (q (ReplayFast.packedGroup 6 0x684339890510c6124a2e8c44107c20d646b793748b9f068463386490ab216fa2e4c09f18c516fe04f81a118c516e6430886310d24a9c48289572c464e0c33a437787ce0dda2dac3d3086a11b22d3c4432b4915d622095b086030c0485b457388c61edcad883ed1e5514ce43989631d9913e627c93228343234c0d042c9ad821d3c37c82c88713397c61e41a18b4e15d42b98647013e06842228673120a4ae4299835907ce107c413807927720e243c187f48a67191c2dc41a18c8e31443398905141e102c5cd92b910c6191c10585330341169e2d385758b6a15d22dcd719187916d62b9873310363ab2123c2470129169e1bd85728913206c24445818356078a2b9c09f093e31c43238673120a4ae440a8a0e8ab31174507421f88b2283a04fc09f043e2d0a04fc5590ae6087c04f85a70c9216022d3c249089e192421c8c3307a654c2124c7bb08ca07f422283e701be0d643d78131038e503403381c5015257241248029070e0bac1bc4027804e19ca2c9c44f04d1156610f85591899163632497191981160694e890f117623e4620457dacbe16e22b9c573013e087c2be85111792113c3da864908721c94134858925322ed4b9d81a5067a20045c74511886e192c22786732a6214447cb457d8ae61a743008bc28ae7156410f8bb92e6e180466b40279206009c48745598e5a07b410f8c668a2f0fb422083768927145c5cf429184860b820d0c647034219d210fc21f052207b42c486470cea241495c8475167d0a46148821f0c8e127c5ba8d77120a4ae423a42918b22087c148866d0b4e1ccc75242919aee027c48292b908c20d1c2b98558843f087c323809f0522164c33a890311ba171439c810314fd0a462c482910cda169c249421f8b120a44323809f0cea240c48792b1117615f410f935b189231543dd92990a6a06944008bde843f027c5828647043e19d22bec6470cea57ac48144938e6629dc8b843e984d60b7210fc59312064ac49ad86470ad21184484884f1206237495881030b02087c39c81a509262f7c1a183e904d640f46b3453188ca4e6228cc10f022200a2148cd770c8e241495c84750a62164414885188a6335dc298844f013e240c48792b111764a641e781a50f7620040988535179d04e60878111027114c62988291013e127c0fe857518aa11141f38f952c861b942e2457583e230ba298c291013e16346bb844f1206241448792b110c622ec9ad9299079e0694298857517321eec2be94b08b1b35dc0d0cb9b120a4ae40d0457d87ce2e5a2bac44f079e2e5a148c09f08c20d1c1488573a6161fa42f345699af23122148c09f068e1bec0f6829125624d6c5cc83ed2dd22e9a2b3c1a90acb11540d845179bde30ca04fc517013e1cb415881ed1939145e2be8647013e145c0f68d791855158e1a4941c8ac31be48d7455983422c8a2aac73d0e822d522a9cd7916a914460ec867e84a31154128403d807a510227cc3410a2113463b384d086f30e041bc433f88ca0cfa0c9c4f903250dee220837a86d711941b540df88ca037a2a7c44f14c50a060ea8280895f192421c9530836305dcb8b409f8b1206c404f84af0d4e30aa29ac33d1c9512be04f81b1191a127c649409f813e12ba298c43725360764b3b44af836212bc323858319b906c60d8844f0a62192433a8903120a243c95892b9117608840d285351a9a0f3c7498c85083e31ea29ac6490cea241495c8e9316a114c604f81b18c9206c46468b4d0cea240c958935b19025d240f8840b18ee0884297c1a5083d14ae0f88b588a33192433a890325622cfc9ad8c3c8a2f191c257c459095d144619c8c1e8a171ebc3cb806685b31fa43f282d88a0b1b1c2ec44fb887e082a266c4eb13f50a9633494230f8613ea147c08f10b9045e08b91f723c20a3c7e14117822e0a94266442f885e1fb20d8c1b10ced0df61be90de89ff100416f44fb863e0ef227bc62727f113d63349422846f16d43df8236883746c420d82952999106e8868287224505ae0b5841b1f860a5c8f040f1a2ae41dc88580f122e913ce0ed8f5089df1a3c81944d7a41e134493e875f250d13463ad876524fd13361468fa6838f09d40e3943289832d8c25dc1f1170112c69d795432789125e24b9180895f0434acf44a98eae4602252c66d0b125afa24ed3df01f509de3a0827689370f0442444998c9619145dd449789ba45b224ac905121e22ec19d4481808e525a23ed2850eae4a2223cc47908fa1374485447da2c613ac7c04479a2aa45642728f7e830306045718add02ee2c4a23ac72b2dc1116e38d80cf0a4d113622889031aa6243a20dc41b02d504de09b867688971f6c3f4838888931f1c3e8838886f300041bc44319fa618845299248827f04fc35c442f8d1e1e6a216c435139d10ae6dd8599260110a6ae6962f0e690c4622c810d0621108e21e8ec8876f164402943b3803200340cf437d83ae422219fc26b07de5b0a0b4c64b2e7104e61af802882671df40b485ba82630f9ca584123886a08fa06dc4652c0d020606d8c6f02722c04099808102620cb4230833f0802179c5d1833f0c920cb40918ee90b161054081965b2ca611540d296dd1889048e0918c70867f0cfc5ed41318672309a091c64908ba3ec468e813102463e7a19dc4390f2a59da09ccb0101020d0462840ff8d26527a040c08101b7) (q (ReplayFast.packedGroup 6 0x1cea024d3bf0092010c0a7412f889e24b2088c26b08ca0fc43db87bd1d3e58fc09795c5012a043c08881670e1e00a405382de84b71164add400f84c60c8a004c009001e0d1c614858318e506f66dd878d02fe0dd2004cc39001e0d245ee832d001e002497e834704b603f46148ba50e82195c0f6828b18de317417285850e0a06f2145c00f00124bf45d281ed18de263430f8b4884b7003c1a38621103640ba106d4130d1e4b920dec7a30edd003e0078c52828306e4b33904c821306f4aff40b5889e4d0445888b32562088c1598220801f30e4227832d001210d423988b3257236ec08f80b518d6353c5a486bf001d02d621a8473116619bc45892b1174a00e611082230037042402f82a8801f18046374009807200241a48bdc8013003c1968009197232bc00d8cbe801300e4004834517b900260078009065a0b3c63296d3016900e60078039068e30e46328c29084631ca01cc283001e0cb40048371007232e46578cbf0872194c3958f3480730a0c0048371001e0cb4b698c6518e6314c21e8038816b10f432987fb1296255c95388bb04b63244b138ce68073194c79a4025802200340e9400f841a0d1c1a48bdd001e514c0a0814d00720092007c20d069202d4ac1800f0e665b4c1a397210de609ec8d7825d903615ca05ac20d103602d2114c29704520a541558fa48453479c1498fdc816b003c10696d30e660d241a38bdd007202d4126868f0d221d3c28987b7096102d68d991c505563e62007c7eb001d00960f680b4801f08341a38349090a00e45ee847f2da61ccc00794530282053405a935d0852009201ccbdd0452319461486210071009620281ed039a333c05a90d1051643da007ce2708c61fbc012825d00b60934125868f0d22003c3a782ef074a144a12ec7ef075e0e8c289871d273d009671387ef2952009444c824d04961a4c348800f00220972106c2b700121ccc196857b068a0b4415d871105a65b4c18387b7077a168c10695050a723f0491b84e324610c1eb698009060e452a2bdc0090e660dc42bd96d3229515ee3f582b6852f48f47e0829723bd0adeb6987330af6002415b834522960dc63128371180915eeb6987330fd2462215bc2b72da60024399832d0a72452a183c603060e32ba29cc62d059f0f4c62942c380f6072a15bc34d0e660adc16182cf0a720a0c1f8857a8bf31b743b985f91bf915eeb698009023e168c0ea84d90c12333c0e690d1218e3dcc87b868b0d6a555a29cc7e9069a0fc416782b72da600240ea87330c7e083432387b5230e14e4632857b23c63f5493e839b09ca43cc2f992668c8f333c0e690f321ee13b47b9463f87e2182466781cd21f518f6007800d275118ce007969c8c5b31f48028cae8c4b0f541eb8cae841b325c674820d19a918860868c288c1b058c9cb422f845e32441998c048a7314e46444199801a0662301c3cd07a632b22fcc91d0f5114e617e8ccc88eb1a3c9768ef087df07ec05794dc878f1054542437187a62fca19fd3c328a6053a183c3c919890b9e30b8c6a85cb1614524425b88de25342288ca480130024632425987ca0372123c34507dd089e39595e4844b1cfc19b922080130024629415f821a00e619987410afe1474395865308b229fc18388df11ca103417282e711ae4ae44298875112e251cae895d5044a0c1401c86bd0eea057c12c825b06e107ce95f904c82570f44480403d889e28a2004c7332da624dcb69844f0872194cb70895711760024623803d044e2f7201ed6d30ca65b844a988d9010a00f40578345128e034c025815880135b4c32996e112ae22ec4a988d9089e021401e80d700122f745d2894703be034cb0f8c388217027401440dd86b25a1a06bc3f30f6e0f1c05783451d3e09acae982d7067e04bc08782470051012e30f85a2807b0834614400b8e22168a004d6d303e61954227851d0afe28fc23a88911296255451485f9009614e4958883b065a0cf406e80d707860884111855717ba06940af80fd021600242e0839d10aa002c623803d02550fbe1f7839c83e71954614844f03e508be19e833717d108b6116822f114d17fe08096148beb194caf242dbad160b6a2f7c4390ea917b619b8b3e8bbb073486c45d996420f4459245338a66397a1f1d6972df50c9619284ce85d30ba41f145d7868a34922e9c34115a5174699393d32cf90c964e886f727de0c92042cb4916860214399881f1d59173eacd94b4810b2d240428b428463057400540858462142411880850872396c4ab88bb0b5e2ce44a592b1167a397c40c9643168d16fe40c9642810b08c45b98b6f0e561ccc042423184622d2a2c6c91115b108c659f8b43087208c22a7c44f087209a2249c5bf0c92174c0d0c1a106f6173a0d3c1cd100506860d3809f039a173c0d0854f0ba206ac24986bf0b1917464c08ca88a9f332c65b843d03520f242a78cd90927206c85d43e18c925b820d3c3e1034e173c0d0809f083e19240d285d30eee33621f0c5cf034e124c22281fd1f2a0b261f0881b0f6e12249a496ad0e3a0b220d3c649013e06842e784930ba2069c2e9c67312064ac40d085d28ba3069c66c8cb70a7f1924227853f079d132e0bb81791969132626484cb06e1124e324809f0342124c2e8867312064ac42e9d7071899174666c85111789124e32481a1092617445cf44938c92) (ReplayFast.packedGroup 6 0x374ab680410c3e02ea0f4c85118aa535c14f8c3c82e71cac633413787ca06b2031c1a500c5023609b808d0c9201b40b98adf174e57f45cd84390d460cf45c4829f1732113473d81e90ce905ce046864902e604dc324806d043657f46bc8c548437023409b84a31609082e1c48c50826f0234324806d026e2b7cafe8b9b089e1c9494c81a507fe107c5cc85891cbe232c5d1832d067a1ebc2e28b89012a02bc0fbc70f1ca104de0468649026e05ce227843f0ce6530c7cb890500be218c33784b1041504de21f808d0c9201b43398903120a23b443192b90412082c3fc87fb02da00d43c186b703ee57f45128c4f0c161c8c0da81730f0a170c6288c3d14b2107c063813683ef25bc57c81b511fa2bda06cc21b015315ac2f2408d8c9219cc48192b100da047c0468ba101522e9c22e8d332d261e740d28063173206e428940a98ce6240c47692b1023e0a540408e5f0b562e64454841f034a17942b591d0811b19243398905120601b408f83ff02d2023414a808101520d6428b846527c23152054c67312064ac472f80a9189102360b486490ce6241495c8863120623b4958811f03ee020472f808d144a313c61e84fb258e5a0c82285ab083e036406a87890f0a1c8c0b98137834a13242f2408d8ce6240c958811f02d207dc0408e5f08d201b422095b907620cb42c5810323a204dc0d2841f17a2187c0468c3e852b182c03641f780da07b40fb8353187905ae0e9816b00f20b3a134c34115c909263248f9708ba1154600416ba78a4ebc03c81d3118e0044a5540e5884a105c22540a98ce6240c958845d267e34ccb4783c12d2501b603680a909262cfc21c82d081530dec14a866100da14941b383a508c20fe42498b4b29ae2cf41ac93e11206260c2b9406d80da09a414b80a9167e10e4330844f168a1914987818726360d9c1d287250d2a2d1c94c8ad30ada0694068835907ce57dc01440a980da09a414b8367074a0924072826900da004c32485892b3e040c569406d852e19b4134930f056e1924b8c8187263611140fe8367074a0b1c232835907ce50340548531070e0bac01482752bee209c16581a51b6620843ce806d0fa605ac9e8824517bd0b1e324867312064ac4622970718790ade1b383a504d20a5c12480130c92260461e973915ed0a5e1348297056e11fc98d82c706ce0e9423083f9088a07f41ac82c9281a02a447e853106560bac3ce89352bee06949e88b4a858f19242a98589065e2cf215bc29703da180432a8b4a852f09a414b847f25fa19242ac8a0f0ce65c642058903120a23b495c87f90f060adc0cb83f115ed0ade0d582b7059223f463686fd06550ade15b8c42852f09a41b383a503da092432497190ad109a61348649052a2c8c59f899d089e05a41634269852a09a4324852f052e2e6c2f58ba2852f19241b383a50a225cdc62a8c4f25921e64b8c8905052e30f2297c6490ab22e8c32485590a22314214bc3e70f6e0dac14b43ef8f6e0daa134c2950c921cb41f78b9b174e10e422782690e4a4a642978b9887df1444b9b8601189d0a561bd82950c9235e45a54295888215ec14a83ef174e4b243249719120a0ddc62443ef8c9215645d183ef02da09ccb8c8c44852b19243358559052a2e9a335cba32e6e31a22bdc72d174e5cdc3008c6c87df192421f83ee87c3124c04f857b07c119562118b448a4b124c04f8b4681cb113c22a8b6481a30bac087852501ca0342328d5590179193694b874a8a630d642988001070d191e39589468c7f523c48243b190360ec2137c26f0e160b7a31ac7930f1d18b6a0680a886e31f7c1c54291814e0a42177c37105dd18963628f1e89e707642794621967a376c5a546038e7a338a2efd0f52476076484d45b982ae15440a745838d261a3c3e242c988821fbc1644535916214d22bdcb6929ae2e022b6c6450ad915ce2498d7716f915b67cb855383722cf229cc4630de911fe97e808087df16e410440a5814a042a1f0c49316fd0e9615883a2857b05b450841078c9611647cb96550ce6017c08382bc87470e8c60d406b816201aa1d1c3a3074a0f84615858908ba192433a8d2f12061e749589693034a182c0df847e87c30dec1d2437d8b320df2164c41f0612209c1648635006506d622a86490ce63e5cb2a8905036a218c15480c51a390e961d18617074614e41d241ad86b211140c6961f035a0fba1d2c5530872192461289832782241495c83a507c1154e3968c928a73307c22786490c16309c29c96ef083d126e24d87288a733e5c0dc8c1c8a27182c040423180be08c410444b1818a0aa223fcc271cbe3072214c59106f9032eb4f80cb01e90ade2d581ab0c8a16243388903120a4ac44768853056e59b21d1c3a31835108e3228d7887e32914abc43a387460fc4324837b0aa50fc61bd86492e3219243398903256230ac22e8d332d261e740d281bf18390e8e1d18b388783177c2b643af8c0202021d1c3a30c9219cc48292b9183e10e41f093c1074b1d6c3b394f718550e8e324867312064ac41d1841f034a4a6460f43a3ae3230721bec1b9065d0dd61e094de86e30df40ee81db20d10c1e2d694531f390bbe7ba8fc303b23d92168d74916850b3ea4c8882856f15ac4bb4297a572218c21f8d1d208a1fec069816d0e4227c214ad73718d90a4e0538158851717848b641678c96))))) (q (q (q (ReplayFast.packedGroup 6 0x364b36409f882a5c2a03bd4c1265201b603b814e80c7188c2b84027806a043c04f8b47021e00d45a1803500da018c013810f03e235dcba4890308164ac41108e5f034a09745ab4063806a027c087806d00c6091c5af4063806a01b4087815d004e018c1a3846102462d745b184291aee2d5c48183ed081d048e08780350976009c031834702d2110c0b395b3024505a6087803503e2128c5944063806a01b4087816916ba018c5b14169821e00d425d8035021e2d0c01a810f0622089a091c3c3021e00d45a5810f05f62cf2013c10f006a01b4013852b16dd009e01a802700da043c4698b5c804f00d4087815d0246009c21a8247017607c45b4811102d22cd419e973a8247043c01a812302ba01b41d18b5d087208c2091c035021e089c0b481e8804f00d4087806d098200d40878027093e2dba013c123006a01b4087815d093e2d741f0843505360cb40134123806a043c124803500da043c111849f16a2048c5ae424997020bdc5aa424783e21722118c59105f1089e0f88b5084472dbc1888b4c84370cdc05a41f383e60b920f4c649089e10d4b24973b0cea0bd4482890f10564ae445d942506d259da0dec1a504b5050622a814083430a0c183416b887606f2088c345022105a62c4808482cf110cb10416183aa06820aec6490109054e1d18c7c82a30754036410f83aa124a083c46906c103d62838548806b185c01a40538286529a01ac05301ea2bfc0178c35006a19b42cc86490cea10f4ba487e1120a31843908107174213c44888c6c820f30d495c88631a3a0ea406987ad136103d6029802f186a00d421e80f525fa3184221840509e258846368ec9184903d60298ba1006a10140298649023e28d40838673036a30944818c43068e56f4b74881b18d9014e0878053006a13c407a810b0c8a10ac582410f80a6043c07a8035080a110cb1092fd02a2191421e822682a3275c611410f80a600d497e80f509e20edc63340f5806a13c4322802f187603d41078af481eb00bc01a84f11876110c20292fd2c4230cc031c3110745014e07a8035080a043c231881b091610cc03180f500a6165c30f8b9c821f03d42048ba7021757b46dd40f5805e2e5c322803501ea2bd41078c3b1036187c25240f5805e286c01a811f084630ec40d95bd068e041c1d140638c8a05fc31f8672806b018c469802f006a30cc511861718c100d601a8063805e30bc51180f4806b185c01a8063005e042c95888b114b610d461a8599124d042e770803480c700d49e58902806b00d457f8645253a00bc57a8865120900d601a802f1a9e018c3248c2f106a313a031c0351a32105c21989250306062c0768d4f0cc6113c324806301fa1464111959f256215e44588473065a01ac0ac809d2bc20472031d4bb00c600a42bc809d26ae0cb40a74063a976042c0a84035806a018c0178c2f081203d630b8c4e81af49f49288537200d018e5cd803580c600d407e864b2985018e01a80fd005e018c5cb8435256e2b7a031c03501fa113c111887312c64ac4458802f172e10d4216967708e60f440318b8901ea035c5cc40f5889e11cc031832d17322e9c072d6230e72058206ec0af04c100d63368035005e0374072864b15f230bc2c4929d0206241481188630b525a9c30a8c4e81cb2e6c06ec035005e0394325816901ba2bd2072c02f15be13f45cb40dd892a4a7201ac617006902ee1e2836480bf0cf45e7403580be00d45e1802f0ce6241443180bb189e5a9c61740bb9736017e01a8bc3089e19cc482890f1176017c19d80dc80bf2f0c339890510c600bc33680bb02ce5be4196833d01a62f3c057804b02a500d601a84990ce62414431805f01be5a9c62740df805e30ba02fcb9b006b00d4227852901be192c0b394c30ce63e5c482805f10c64a6cb7c96a702fa05c40628a350935037e06e8645174100d62278529005e02ec3258167298619cc7cb890500be218c94d96f902ba00d40628a1b09350376227843527823e5ca9881a5078a0f440318b89048e2e6205dc02f172d018e19b8b9480834c4cb0f96952dfa4b2c313818d088a0ffc23480632ada010407a903505d64fec76880952c6e1f3c40b4023804602ea055c28906ed00be1b3802f074902364a58955256220ec11092b1044608b41184037868a0fec1ac826b2ba6551c0558029021e0bac2eb402f80da185c036808d005e0a54031803700da063449280dd00da063449280df11a6310206fc06d2596190c227919a81bb234c6314037811a01b40178063052a0204324844f1f2e06e401b4063831a11140fe835908ca18b452e403794722bda017c66d00da02341ff818d088a07f49d080632bfa587c96589250c1606b407180e90c560374234802f1d160d6c46d809d03f606940b5861f006e5ca4601402f87fe02bc1a2802f0fca039416f826d11910376031808d00da587c07480e307fe06b4305818d124a57f43368445104200bc745835b11b602740fd81a502d60922017c3ff22a642040ea8367050602bc1a293fb0c3e0f7c0fd8f8f04de12fcb8188a522be45b4423802e80c701b404693a100c613c4305808101ba2be41be8c3c81bb11a43f783ff031a11140fe835901be2974ae4863480c701b404693a1052a0234040806d03d202ec62a845d1a66535c7cb879d00c630f205dc3ff031a5d1498996952dfa) (ReplayFast.packedGroup 6 0x7b460e8081127607cc30c8c208933244457944958d1e559a249d0a321fa076492344918a7a3d9c0ee906280af015c02e905289134c7c3264453858228ca226cda519fa075c6ea437387920d5c1b944498862121489c4431a2963e1c0ee907a885f111449842d1804e47da11ac2450469081e168829b1e22081a216d16d1f1e137c8af442b8e5642d2214c4d109ae1d843b4928c806f00dc1b48e5f01bd109604e80af04f9108e9ac8294845f1f948c64027804e08ba004c0270011021601380848823009c667440f804e5b7a206c0272da5102e0138b368813009c51f43fb804e2d221f8c027161d0f960138c2887c3009c5a943df804e33b21e0c02719110ede0138bb6875f009c65643a9804e33321d2c02719890e8e0138cd28713009c5c1437d804e33821bbc027193d0da60138c6e86cb009c5b94361804e2a7a1a9c02719b50d2e0138a728673009c5b0432f804e32ea188c027195d0c360138b6a860f009c5c34303804e2caa17dc02718c90be60138bf285ef009c5f442f5804e2f72175c02718090b9e0138ba485cb009c5de42d1804e2f1a167c02717610b360138bca8597009c60c42c9804e305a163c02717250ade0138c128563009c64d429b804e2eb214bc02719410a560138c908513009c6734261804e31ca12ec02718b90966846909709ba424a031c80712be258441b883900c6178a124c7c11145091e2c2843084631fc43f98066844f11a4ab1422380e2135210fc0272bdd085e30b9050841f047c01a420b8d920b320fcc65d1c8907c62c7849083d3009c30e81e9187100e645888b3256200e200dc01b044107a630e8027174a079eb4081d1804e0b9a0dac8b1130d069e0138c470f4a31ba0cbc0272b8e31ca022c44f086e01120b0c0230c0e0202085c027187236ec63540e788d213d43e181f88083198c073802902c2085a01ac513004700d40858023004e042cb1a8197006a07f4020951e832f009c08596351605057674b886c82171874013810b1871043e013843d188e31ac639878d0c9e065a085c10f09e2009c10a8c73021631aa09ac0270619043e03e84fd00bd022626786f1021d00d630e8027011200d40a98b0f0203009c1a54035811200d40ae802709e207540d393132c3e034c0da8101234e1cfc2ff8ccc8203009c2298cd319d60404826886d10e2235c95c884f112624a409a41b5804e2c64a6b8b1e834f009c58a8cad197e0404b5b4197aa0e1fe20aec027011205741a5805e826b0ce42ca872b1cb604d429d8771081a1334181405f804e2c0a01ac08907e600d422195b108be1284065818d06b2410cb0f805f04b21124b9995c48197009c61c4035804e02240ae8445031a065c52e878301960d2c0138b1b163e2c7421c8034819711141f9835903fa3e54b0f9313019505760138e831629048e3958c60811310f40448e6b0245054621e835708224132091c0270c3a2c0a06fc027188d02ee3958c4c811318740138c29004e022410a8c52811301f4278802f1b76009c4a592a72c4e31ca03ec02718a5017e25084052e8a07ec30f87cf0e3e0ef201ac64f2b4e589a017cc6b004f00bc01a84a3004d00d601a80ba804f017c01a8649004e35e45d940358e5a01f4325857d006901f60138ba700bf017c373808880bf01f402f81510175022604481e900fa037a044c64900fa017c0a88089041e02ee0138c3a8113192403e805f02a2009c6bc8b1680fb017c29f858903ce01f40f4805f1446075405d8123011218040138c6c8247048c02f40bb83d2009c582407d804e315202fc72d006b00d45a58027805e01f401380bb006a4f240d3815d089e164c3ea85891196596c0da832d00be30b407e87b51d3d057603e8027185d02ee1d2807d817614fc03e40bb806a02ec0ae8601168d057601a8a23168902ee03e843503e2113c05d815d006a01f459e8111165a0f44257415d82ba00d403e81d10ba618c20e8c6bf075d057603e8649089e07445118afe80fb0574300807c82bb057403e802718a2009c01a8b3f0c9219cc48189072562217c10f8027041604445e983d50b02023c3098c4a843f192410f8c1e82c3105ca5d415d80fa1804013808102ba2be432483f1167d057630b807d804e288c6274027805e057401392fd00fa05845cb41b5805e30da0b0c16102ba009c01a807d005e069cb9b843f0c92206c3a4811f0ce6241443192b91a3a08243fd87f901a605b450d8c350e421e0cb4481b505da12d461680870b66019a03ec2230c9210f45118781253a19240f6881b02ba009c97e8161068e00d4481890525624ae43fd87f917421c843c1935b0cbe0bb45cc8489062e1a1c18487b707da105413a93b90c5e16cc3f6850500f9088e2c4815d006a009c0b081ed168e4bf4324881b005e19d448189052562218c95c8e5f14462c8c59e8b450f2a0ea408883ed2dce46da0d3c02f1675057611181d502c2206c0f6815d034e0202111c161006a206c3248ad302ba074422a8b3c82c30e940f8816104464bf4113823103da0ac45d542318f0207c2113c1f102c2088c97e87810c92087c5ca422383e207b404081230c92087c57941f1856200d459c41e9a5fa009a0b4d20729d5057623183ed26921edcac695b1062a4a92091c64907e1043e26795af0d3610ba06cc43f035616ac0bc91952e2e218495888ed2c82)) (q (ReplayFast.packedGroup 6 0x23625a808c874f5a9c97583a68213043418240a98b56579c084895d12be296441b80a887a30edc12b829a867f10e403e4325864a0c4421b82ce864b10d421d82e485c70e6c809421d88aa229c171821c852711a404a800e846b11140fe835908ce3e543e184f5292a0eec37c83d10e3a01e413e850b046a0e1a140c81f01ad04ee053955c816f03446f980b7052600a206bc3472b7a014e2308347091a105c06080070c32100c02980d70276167c3eb860f143e11d425b413f8c1e12e209dc461068e123420b80c10806186400387d70c1e287c0ac804d08ea12f206bc0470ca1026e22884e709c24382029c3470182100c230848d082e001c029865b0b3e25d427b89bd092a1224778405388c20d1c39980850182100c30c809b091a105c37a930b000e18143f5860f039a0c94079813f294e04ec02982810e0a035c22882a7835206ac66542818e660a0469090912132139c84e40f3839a03cc6639062813711841a386f52616026a118c2310f1d001e00383ed068e51ea150d2170eb24862003c3ed068e001cb1084172b4603f423284150776069408483470182207c00380f904c10426b0995e6800f0d1c00380c080934f341304007868e11942f387012c4210541dc83bb04d60c7c15080d1103e001c02482f507f6032c1ea907102ee01ba003c007021202940a742a1903e1194b108415077209ac17a83472c421ccc206870108ca10541dc831f04d60cfc3f2829d853a0a848d482a723890a861508299242d0a768f9923d053a46ca1e8c31b29290a5617b815307a20a5223ecfe50eae3f9a185c30b08fa1d643ae928e89ab1354278928309b64972278c4e109ba495a26ad26b249a139c93944cda11a076487143eb85060faa264c3cd07a60eba260c31106fa27dc1d244bfad020c0c4fb83b681df194c07744bb86220b94b40837c86e705ec1b941b590421d440da44b58ca63a4c4a988d90e5615fcae8851d12aa20ec2ab85c111210ace39f9627279a4ab4159895c81af1c1406b44b1a47212c49218763247d12c691c84b10eba48f2258c759247112be38d855c86a70b941a9837d0e5605e437744a5904e2082251c2950a9e0f02236c44f087211b445992b91d26070415842c785d60d84163829489433cf430c9456893f140ca60449b8baa183224ccb590f1a2dc2242c60f0c324df431e84bc890700749f3445da16a11747c3444d9b8e113222ec1d720f5114687890eb09b64392224c44f07e110ae181836507e310e49b441f1887207c206bc58f01ad0c4e227845905290c2e94992910ec64a2a163c15f06a5011617582f7008a0b1a173c10d2b6a096a13fc629299503de26795af0dee03da134d6350026021212fc44304fd08fe17a833d00f9089603e833707c9079e24a85ce836b0f94130822500f906b6b0283a4834f487c90a921a832f0174048417f86660bd20aec40d0e66168c2c292888263167c4de40ab881a462201fc0ab00de111421c8451047e00fc09881b308e6261c1e1832d02fe06b468c8085032e309c611815d0d11065eb74829f12963a4c5eb417f82fe0da4a6b80de82ff1114b1a8d19039a1ccc04283cd188a31040d5842a826310e411f844508a222c445992b1254e4ae411095f31d2606943ce817f0262069cb1a8d1918c606ac042417f9a32308a01fc439047e02ac03787ff08d60204a6b802302fe56b445892b1254e1a243108b3907ce00fa0bfc46b068213e40bf829f15ed02ae21c845108d6079c0cb80ab08e613e414f817e832f079c1f3811f036a10e411f83e708a202ac2398987065a097c14f83e50c3a065c59c425f979a0bd4b7488611296411468e8e93258e5a0c0b680d317ae1e0c390838b2a7e167c2ad40ab87ce0d6445880ab116506d61ac8a3b0436309c232829f27c206d45ed41e78872079c1b48c45134a08a630e8b4683cf4e8ca6b80df0c3a2cf40cbc1ab2e0e4f34436875b2e4905fe19e8268807f113c01f95ac82d74d6c06f406f85ce01bc30e8b2280df0b9c3028ba3035601bc0e48ba680df05ac5cd81ed00de2e8a0b5c2e702d62e8c0cb8ba7103205fc1148ba0832f079c0cb8b9682d705ac35f8ba703ce2e5a114c5fd05cd065e17386bf174617f44718ba082ff07542de8197174e05fc0f3c439047e164c5ca8b9908ca0a7c1f3835917124f8429a419785ce05ac5d185bf03822e520bfcb97033a5ac20b5c2e70cce2064ae58b992e0e0f3495888b1036501be17386671032572c5cc935b10de20dc0dc825f0f3a4b543078ba0800307cc1f2817f026a08a400083fb00de05ac40d82150216252c953826108ba065a0b5c00107f603c617381e7019501be080817e80030d1c000816b026a075403787e50c1202fc9e2406f83aa04d404081ab0f9e1f6c3f2800308364f1418a8313017e5a8403784d90a2a143c281942f039603c4548875d216d08a60f982f482ff12641f2416b868e05aa000c347000205ae2428033826a017a000c3f1093204d4241877f0002564c17a94532b16560c11c840d05ce032cb73802f02d61e34a16817f0556427a000c499026a0fc4b0784832b160cb4a2984492c1e389ca29958b2b06000417a83fb045207ecb32830b006512661a3805e87e30d1c184c10100bd087e1bd800883e70d0c1a481f307e204d440d821e83e70d0c1a484991856123c33387390612) (q (ReplayFast.packedGroup 6 0x19a412485c50e8e142c3d780950f6a07b403f8469016e1ffc41380450c161f94030824505b1018611f840b23e21c1417a40458d5a0bc42ed8345061e0c64305840b203a384c001911b229e0de411586e900c21dcc10287a912862234132872308365aac8a5401f8c0a05b40f687b50c16026c18481950c025a640d393ef25fe4e3499388270d1e12740ae801f008a073c9bd814d028e12542ad401f8c66007c0cd415d89460f82022c313275e011416f832d0856128c0ae810d05c5069e300807f0c16065405b8207034e0d6c3f293972b8611e2103c1950c161ed4300807f016e119ca7e81c50c1a570c3f28478834f5a640f686050cd21ed40d3849d08260e042fd892f0fca16dcb7d841b2b864aec02241a7893a17ec3ed83e2832b181404d8013061102f6a9180e48137182c042860500fe168c05b816d0cd207b43da82070c024d440d38235030e065425187db017a0394a79809a817b168c05b8585017a1ccc206925324fa13ac7ea409b8b0a1354467809b07320e9413b83a8817b134c03884ef0dee02f440b80e3058a5bfa103c7e500fd069e0428353089e081c822843710c622cc112847282bb0e941f883b680ff18143d7866903da1ed43f7836f2c860ca420e84130842057403f81a70dda019c2d1871b044a16c430585a90b4602dc8a080130f3e2434b4c970d271a10b20d3c36f0f6a01fcb21935d0c0a07b43f6860b1b5a0e0c2d481a7207602dc0a6847927de0b720d3c40b069a0b420aec6c51df101fe1948413083a590c1b7860503da1ed417587ed1df2544409a805f016e01fc972815d044a5c8c0d342eb8fbe0e1c3cf822522810b8e17582e3202a0e5482742e3872e0b8a175d01120910abe1f383ff078607b4300843f0c0a0d941d2847b06f90a86307867d0cf254a2137c59d0b36017a0c8c60504be07320c6c73d0595022e04580b680c718140c6819108ae560404280ed01021e9430c80b70b0a1cf4261806283f7161c05b419185e62d2a0c6c25f16790476a07842281d317b459c40e38852135c15084d70eba1d8c90e408d8e7a1d045884087835621f200fc01f0032047203dc58f016d00de03d803700dd01ee20380af2c3e187c989818d1a761f943ed81fb01c603a4a9b80b7126a01ec23c403788d620841578407015e0d1413781f70cae0d9c0ea808d01a20bac96396e10f061c840c882ed010e019c3d7835d06c600dc014886d1b8635ba175c94b2562182c01b408d8cae113c235833f081a0bec0469682855f102408f821b07c9062601c89868167040402f83e71042107c2ed84a500f24ee4059818900fa03861eb82f481670abc837912f03ba3dec05980e12a490abe157952485531fa485d4189831201f212ec0b7092e457a12cd47328d20c82123c4c3016d06c629c832707f6032c09a805f0362001c231930b00de159c06f41b1864e07b414184632616091c20881cd295206c41e08567053506c619990cd07a211640d84247a6920c5c2b0868684130404065417782ee05e461a420387ce5c32047c08f016d070e18683c50671039628d8247016d035e25380b7816e070c5a0820301ca01bc06b8d6b18b1080e307825c81af2184958825d0412207c10182590102035c9ac8c9484b3397c34482a88407097440f81c316f2080c72f8c3f0a120962154cc3f0a12317a12ccb7b1cce2b6a104c60504b9080e12e81c301ae4d645a741c38c3a0972072c25d016e0bcc12f80e5103e181462f8c3f08fe1e940018533107a11840e140e584ba039440f80b7816e312a083d6bb2281039639991890e56315a05bc2090406097407288b111664ae474980b7020d0826037820904b9006e227801b1ced090e333881d12e9005e267869b0d324ca400b80190d1904b629e84f3092103ce0ce81cd077e04b4079418f835606a45fe412d8136063c0ec812c831f063c12c41b383660f5c1ea831083670bac1e982f8831f063c84a84db211d063e270818e8137026c87890e309ba43a20c7c4e72115062621c8830820f4ac45ce8c57020e3b8457d4107887224940098c311b7631640c785fd1682316c1e9812e816f3a4c1968337259e0cf45ce8c5718422f542cf8925002602dc61881891b763162072c44f087216bc0d9898708e630841e18bd5173a0cb4967824318ae1ccc749872b2312252c95892a7055230fc072810718bd0aa61e288f904d230c2121c3c30b3e34644928013016e1054618816303060f141e98d6716cd0826227843904860824239424386ee047c5158039889e00e2104c33d17aa0cdc610832d087206cc1e1820912ba21b41218c3f0552039462f810726b9090e47c861d168108260d983c306ee195c21c886325720cec1048d1d1d265a0c9638c3102da034c62b87210f060e2c12182450b3e156c30784bc86ef113c21c92cf1e122bea154c61d06ed06de2278439256a11cc45888b3256208b443182211a3a06dc062810305510dde2278b4106ee0f3c6188509007e317a1bbc8b125625c1c62d42b18bfa12e214bc45107c20a5c30b8376852f11d4158865308a20f841f9844f08d610f41b396811b761e3414d894b12a2255c01a92b111d622ec2388295015e182c14b85ab044206942e581fa88eb113c235847506ee193c3c682252b0d11d61b3845107c207a46a7803488a31afc14b89930c020dda21ac81b0de9) (ReplayFast.packedGroup 6 0x207c07987eb061503ce00483490152207c3998069040e0d1c3a881a30c0a1cfc30c81ed0fa6560c07995970406110cabf813d028e0814a68914c84070024302861d069218640348207103e02a439983470ea2068c0f687d301e6073430780850e7e067424940f38c1e187440f845f04be56c4079841509060eea0f6c009103e1ccc03483470ea20c2a0d1c44107f2122c20e81ed061503ce0428733033a03cc1f687eb039a1174690872b016e2e7c15384cb20cd03ce39984311a4226d404783d51f8501a6004848f0e720d1c1a485090cce118cb51837b0c1e0bcc00d8a1f0346186440f80a9065a128479e824d096e01a40a6861d010a1f5c0794069840601a469042078e66002430c80a9068e05cc103875103824a1c0a28a2e840f1d0405441a3801218140d142058e7e1ccc6908a2e834702a41968741021a068c12b8305112a21cc12d904d035208a400441a3815204340048619069208140d1860f17b108161a48bda834716ac0dc824703464132101c1c1021a2f4462280b7048e1dac3d1857683ef133c07240a9815207c6302800881530d1c61380090c3a0d1c59c81f1015200241a3860f184902a61a38009138e02a463f850905e631d41c98ba883e3002430c881f06920d1c220857507f20dec0f881cd091610740fb879904062f9c05b81ab21f1080e004837b103e15d41a38c2b11e630720fbc7ed0b063c7a0f8c0090882207c1fc848b083a07b63ef862483d7183c30c95de837b007490383ac826f09e410b8212807b022c7b34039886e4a7c5a540098072002409b832d05f6193c395803c80730024204807d05f60d2401c800082bf037c1e582f482131bdcb81403982be0bd2004c009007207b4130962712c621cc4b088930e7e07ac03e834905ea042412a825701be06f44784109865a04220f6c1eb043e01f20f5c03903d6047c1968409016a01ba01cc1eb039e047c19681ed1c8e102401c806e83db000403e41eb8026002209bc02f026e0cb41a480090cc2047c204807d00de10e4227803908e5078e03e80df06d2094403741d1ae2645b20e7c43f00dd04de09b8601005d04de0e881cf026e10440e6840b055242aa0e7c00906f60004004811f005e19840e741378012047c09b8001005e198430b827306561edc0e7c06f08120acc130413780120cb41a6813708ca01f4017861700de113c21c8473116a217c45b888f1166218c3cc83e70cae28a48228d1d0e4205b4069838b047254fcb448613010a0bd404783d7055a56140f1413780120cb4330813706fa0b241c4833f07ae073a0efc14701c9073e1be812f07bd071e31984bc815306ac05440b78e0a02da0e1c4eb016d07062c280b6835f13a405b41a789ce02da0cfc4e5016d066e27180b68333138405b419589be02da0c4c4dd016d057626d80b682ab131c05b4151898a02da099c4ed016d04569928258820b0d6410140f788aa0542073c3fd03ed014e40f80528137194c3234083803603da03fc1eb093501862fb8132806b1974a2780431289007e00c819880371814300809b003e017c00d81ed0f6a176c3ff8003068201fc2e28739006a040c041403583da007c02f809b068201fc2e28319226a007c990801b006a20a40cf81ed00be026c030834100fe171418c81350cc61cdc23b8115082a01cc07387e9018644ba041c2f100be04d480d808306aa04142d48ea8820b0a0c26c8711204a17e481587dd0d42407481383970d5e227a03fd5e300bd00d604d801f003607b401a8061864a39ac02f401f803607b4030801f0c0212ea00fc44f0036047c00f806100fe044408281ed064a05540ef82f482ab113c45888b3045a4ae46dd80390c020b32082c34b059e062417c407f83da006c0308325003e11a4004811f0c1601fc22780c308e222c49588105075e4d6c19c4105889e11c4458822d020a0c3450983b6820b0d5c458821d00720c0a03fc311074a0d942b382e480c3006c0f680610c02182c03f83fb0a9e037a061c4c9038501fe260836480c3007cb2187e9003e04442e287470cd209242349643003600243da81c700c2071c0e280c300121f9430487db046e019c03f841507720c7c0a781552862430c2d1407f9a321dfc10887332a321b5a030c46907760a9420a835f0186053c0aa896d0421007e3058061003607b400f81c100c1007e1f0801f0945018600d81ed062218041be8dbb12964ac4211401f852e054a00dc01b07ce0ffc302801f089e10e41e1847111624ac4022c16b07f5007e302801b03da007c15782e4803f006c1ff860503da0d9400f83e7074a06a422a83c3008a0af42174045808a18140f6801b07fa11a4163404580361fa4194401f8c0a0c2200dc6050612006c082860503da089200dc10500fe1814305811f003e01142278439003611ca022c2350089006e45892b1116610e42278061045a006a022c44f085e0112082c07f0c16181400f87af03da18242e280b70c021ce404a93fb047e10e40f883fb05f600bc17a842f00de0f5c147409b83da01f203fc1ed0c0a01f2030c1c10535007e304801e808b02140d7846d079a0ea200fc605061201fc3f2860b003e1714022831b063e0c540f6860527de19a43da8601016e01840e38d25296208d4a24823f0c1a12aa030c061052209b498b85fb0c6e16dcb7d802901860412022c01f0c0a)))) (q (q (ReplayFast.packedGroup 6 0x8ae90681892405086600480c083e30f4c06541e5a9d608620dbd25f036e3f8a01fc03f22e1035e5eb80d717b107868f78fa9033e47c20bdc2d305820c8a0bcc28d053246720a6c6ed0e265664a4887d300d1051e0a3814b8fca46220a3c4ad0a2a456c8bd818922c904c6004815881371d6c04d409f813e3f5a04dc09b23f504ae11b9258819f00c474d95008193033c064855e81df0074a2a40d980623a6c296409f829a495204dcfaf032a4812034c51f044e3cf2021c03f0ece1d6490081af1f6900fe01f815d03363f1a01fd24b035e3f3a01cc681025d004e32e8039007e004c97d80d318e2318cb23809a8027004c628403f80264bf462840138026167c631803f0026167c1fb84390be900fe01c8c708027183c01c800900d234640768925002608ac2198159008618743e787e92426027c5a3803f132631a2034c619072231a4631807b01ae1ccc1fb9252807f32f44d28caa8073197409882f3007200fc66c403980720fdc30e808518c6113c077403f8ca600e41fb82f30c3a020c21e860f0a12337c1b98cc2807330dc179946b01a631442f78c62801304ac06c81f100d231440048179007251ac0a581f101b219744de803f18e100e611a844f007207c406c8009065a30dc0bd83d30b6a22d442f81e103ca06a4622814717b60d1461387530a1231c211ac1f101b231a20bcc23503e203640378039065a11240bc8c68846b03640f8806918a1086e7bf81a71f09079e7ae81991eb1077e0f381df035e069c7df41e7a4523ef40e1923483bf3ee4099922a836f065493a4187a1e206bc872414d832a06bc93441478c32023a07dc1c103cd03662ed823504d203640a3814d00121864307823501b21ccc01c81ab0bb6061c0ea90b5003a342407d8430830f00e40ea800903f20cc40c390b5058609620a6c0090c32183c06c8733007206ac2ed81d5029a27ac0db90b522e2456c00e93e7034e0b4c8bd41b781b209a411a85db028f06dc01f817281b304ac00482350026167c13480390bb6075414081df028e036410d849509ee25d430c97750fd24ca4079969908ba1d6453642298c3208a20a3c5db050200242cf81470ab64c2430c849f0a46268409741df8012167c32d92ed09124b9437b86ed03be156a140c5db01b2002410d868f0c32203425e421b8c32133a06cc0d904d200e40d580690e72086c9e68c5481b3002430c8235002600e4196820904d200e40d5806905020364301824722cd0a060e48bbe8453156c984849501fe148c267822900cd09de3f5837084d30024333881912ea176c01c81d5001214240e681ab0e6609a40db90b484d308d439982770bb600e40ea80090a12073409581ab04d242d213bc0090cba51ac0a589bc84d35c1c436886300de55a40914235865a00e400482090c1e08d40348c4f138e00e211ac069185d086e01c832d04135c1c21c82088257183c0044039801218740348b3f089e0024196821b068a020c3078b45165a00e4037826902562cea10dcb390012183c10f811f133a2d1410d962700de257413492b9046908ae2cf892501da08aa139c27302ba066c7e542739fa206bc9274265a4fa06bc7ee425b834e070c7ea40a98ec61d5c05442599f0e456c0ca916484af3e3c8af819522d908e67f29277032a4982104d2b11162391a102c24724ed06de03480ba836708147c1417782ee01ba0d2d53713d605620a9c0692a5904be11c812f22b205748b1412f834e06648aa411da28a450c0c49148816701f4059801b044a01bc0db8368816701bc21b80b3023a04440f4841f05ea069419e9364823b006c037805f01020d040db40b380de0fec03e80b300be0e3410440b380fa02cc1fd801b023a0c94037811103665a14459886310620dfc197411d81660c2400483ef07ce0fec17a823f225e0f5c03e40b387f6006c08e8309001208941b480b32281047609783fb00de047403783d30696082410d815281b3195c06c411d86ca0c4408e837e825f01bc00d807d087e08941fd812f06d1094691a9229031248b2126d3630fd909264888260848b06a406f424384860c0c1c496810671090e0178243075e0e4c1674243897e00ba11ed203241a06547db4239a2c2455c0c4916e846f3f6c0ca926c845b08b45a342359b762cea116c3fb010a08b41218b4b00d20a0459c83352b122cf2116c21f12222b4a115c65b0d0609fc9d3930900a207aa114c6c301c9087e5a5821787f6020e3338819010a25d400d80810c32020c40c8213848e45b2108c2472419081e20994288187030c1d283c90621068e2e98b3e81e34bb425e40238c16047c011861d061203c2011c023010102f620080bd09fd033606681a2840b45bc0e1915683ef0b7c1708d7d2a4607460e881f684070b7c05ec2e11afa02f20fbcf7f1f0a06247c041ed868201f20f3c2470aed07460e89159032a458a0e8c19f038645520d1c5450a4d0616305823c828b003425e413da2f2457c0d3815d03a24602079d14d1f12076c85b40eb9fbe4a040cd927081533f5c93f819f24d101a60048619103e0d1c034859f048625d4302827f0ea2183c054814701d603cc27b84bd0d8e0c2a079c49503ce577c0fb40a98cb6167c984855d0d9a1212034c0090c3202a41a48347065a01a4103873f0ea203cc2bc8145040a02dc0c240f380d20d1c3a887330012) (q (ReplayFast.packedGroup 6 0x6fa018c00b0de6231c03c802507f61f9412290ba804b187c0188055004a0fcc0058a330c3e1c3c3f28617038e008c02f80090182182c0058d7d08a6017202ac00b004a0fcc02a802300be1bcc212861f0012053c0ab95130c1651cc3f280c100bb089411e40558c3e00c600580250c1651cc135802300be001c004823f06d21f9410840258fca008c02f8025001256f2012c00b1336029c15a813b00ae1f9401894731f36432c8e180250e1e1c440ca90c9237500c609d8057008a0154234800b014e0afc141899b03aa008ca3980311eea437c877805d019e036487f807521f5015e06f81b906d100c6005813b28e6030c4cd802300be00c47e880571fca10343b383691fb616741234057808a02ac02a4031801604ec022805528e611a405382bf0506075401180312466017406c8093248900c600580a700aa09b409d81d302c60114234828303aa008c02b805d0062033c06c90a100ea429202bc00b0276011402a947308d2029c14181d501b6015c18f809081b711a401180cf01b249ec03a9276806300c40ea8023032e210c9978de68187002c0538055008a04ec4cd81d50046017c00487e528e648347db802300be002400582b522060a0c0188197108602ac997852d243d02ae2348093ad5602463e9881080eb5aac1ec40558016029c15a828313360754379802300be00249869319044a015403c80752206024c0f483670fca0894011805f00123edc018809110864cbc11d40a7808a002c4cd86f31dba50d4463823f00f2024c00d800e81270754011805f0012055c0a780ed2a26103439991ff24123ecc86a921f01261f348c3400f80fa057c0f1400b8046017c00787e52b36002c00782d50046017c05780c301b6029c00480ab01fa06d2055c00b001e0b54011805f015e030c06d80a7001202ac0e287bb01fe146474f40ab81861f94005802300be003c0578db3296607fc1af80ab08ca089408140ab8016003c16a802300be02bc06180db0fca1c2c3878d85077204d43e4812101fe08c4131844702f62494b5580aa81b71edc233801b01b60ef2061c7e50016008c02f800f015e1c2c16a870f001203e402287ff0036087c0808411039a089486f846905263c5406140f98fca008c02f959b001d036e1dc835f296501260598820801f1f94011805f0012003c0b087eb23ed003e0ac802300be00240bf800f2b7a036c3ad82f507ca0fec0d88007048a012206dc02300be0564004800f2b7a1f4c06d8317003603e420881cd2d5643ea06dc17f0046017c13083e507f6001c12281c8801f05fc0b080db00de05640058d850046017c00487e71036003c0b391b30d865aac39787192c620f920b3c17f0046017c00487672216050c4a783e4801f05fc005802300be0024007876705ea0f9414291db0286253a007c17f0046017c0048171050a0f948ef84610d86003a0b0c159001605843f2816682e30b2c0c6893282cf0f0c6c2802300be5c740b3910b0ece1d848e596ab2399059e14c82f482c3002c6c2802300be002488183c302b20bd414391d90fb247541b680cb08825bfc24340db82b2002c6c2802300be002497e8443081a1cccad980db078603040b387cd230e05848e9839701bd05860bf817905ed036e011815900be4bf4399840d001636140b0817f02e21f9c2d391eb23960a1406d41718046017c0b391b323be0a1417b41618046017c004921f0fce47ca0acc23f02831f9408140ff8046017c00481b4801f1254b5580ff001d028e19f802300be002413080a300f902d6011806f07ca01f420480b4822f10fc1e48357043a0dfa06dc40305ed002e3f581590282008c02f8009022e0b5c00586c30e16008c02f800927ee595c07f87190526036c02241598282008c02f8009036a0504011805f0012045c0058733044a16e4388801b024e05840ac854b0fca08f20b0c551063a052a08bc11705e9002e08b800b0046017c00482d705e9002e011805f001250f43f2811700160bd43e9802300be00248a0912d22a6000c112839706d6037a09dc01b0089002e00586c90046017c00495830756094c006813b04de4cac3f282568283008c02f80092879002e08b81410e224ccc011805f00121c44385800b02ae4f4c0a5c7e50255050615b872b0295045e011805f00121f943f5811682430e2c6d981208273107478f41358f625b0a08fc06f06fa0e9c18840fd8012359c09c839c806700cc17c404581fa182c02240638b26037a022c11f00c6258c4398044823f0a241d1854f060d040e011805f00124502080c02300be002420885dc81fb037c13094d706d103de9d680478012011c11b4023804604d440d824881ab03f421d835723461e941d0825505fe0c841f24023826a047c011882080c714840d640339b760b22000c0010066018c08f881f0c0a064440180808067000408f816080030004a30811f0066206c130404f85ae0b7c02796388047008c02f81ed00be083c1fd801b0102082403e40238036017c080806f016603541a08023074a0c441b284110ac9035602f810300be040419280b300de006c04092b506c20e941888e5f037211541ab80f710da5c5c43192b90f2a05f40b88d1d258e5a0c1cf814101aa1e1c3c587230f4e0f6c1744259a5da038a095c273025508de0268158846b5a64a1d421d843a21820d4c1a905cd) (ReplayFast.packedGroup 6 0x65492f40ffa1ce057487a409f838245e204dc44d0109010e021809f007e010c04d40fb81f6425a07ed0e10332439207ccf6f1ed6069c7b8403989de03e424080330fca088c01c40f981f2008c02f801f0fca3fe40d940f980be002427785d101f21f9401c40fba126062484640f9808e525a076c009297e049c0ab40e9adae117c9524007829a001a034c069000d004e009800681cf51ac00340398072001a070c229000d037e0f5800681bb06440034035806a001a06dc2a1000d03669d8800681ab0ac400340d3827e001a068c25f000d033e13f8006819707e400340c9844e001a063c2f3000d030e4de8006817b147c00340b78a12001a05aca1f000d02ce50580068163568400340afaea2001a055c61b000d029eabf8006814b560400340a3a8ee001a04ed44f000d025e2478006812b199400340938cf6001a048c679000d020e2fe800680fb1844003407b8c0e001a03bc659000d01d6333800680db1684003406b8b3e001a033c819000d018e341800680bf1a04003405d8cfa001a02bc65d000d014e32d8006809718740034015842e001c00a8009010a167c5a5806f255e03b4b264015800e012c21f8b4b00820054042859f0382014c59f929f0eca45ba029c73d1265012e00380530095015600386f90cb61aac2578066802b002402a8057002a1d841174015800e02142cf801480af001c042859f000e1bb4042865b0c32183c04180570e964c7c9d6871b2ded015e003865b0dda1222025c5550ea2002489d918d01d2012640f8006808b01140248fd9034e3f82024c1c3035e4a0a022d25d1f9204cc92b40418c32001a01bc0070c3200aa019c605000d00c60a580e4805f06ac040402787ea001a012d0e321d20624878402383f601ec57e401f8c1e001a007c6f700174c9c004807100d9001e00f807d006200dc019802f004a003c0ea800b0046017c004800708c2100c022881b1dd2006c1d8841708220734013811521f643e4877875f0ed2184c87e90f50312067c9d9971d1f9500c6012802300be00c40038041008b00cc007824500de00bc20782212e4a21b2020c00f03aa206c00d8100806f00cc037802f004a008c02f823f000e5a0c4a592b102d6003a019c02300be00c4004802508c2179c3f485a68063007c03e402f803e008c02f840d005e4bf403e402f80de009400f800f0046017c004807d000e118412280df0392045c13084350195009e012801f001e0754011805f023e001c121402587ca102400f807d0046003c02f82fd26b204343a082fb10da21c497e8863257220e403781cf06fe3474b4192c7208a465406580d30e421e0c0b6816f02ea00bc47e968901be12cc0e081a90aee031c0a88374803f007c00d8027089e009400783e506d226ac69b4027803e11ac007802300be009c00d8369067e04440708830804f0094007809701bd0096235800f067e018c2358225047e007c011811100bd007e235800f008a098400f823f044a09ac14f81f10145007e235833f253e0982007c3fb003e003c005802300be00240128d4f2626062c33180ed124a01ac0c180270062053c28c820d1e7a12f4019825301920b6a019c00b0046017c004823f049640e47c982f48063008c02f8925030603b433180a5006e034410693d8804f003c011805f004a24940c18d1908660024076806b0cc6062c9898d4f003e009c0fa823f00fa008c02f80090496113c005814f006214641e183f308de58a44598f93257200ca01bc9250306062c04e8143008100c611f802300be0024005814f0a3206d400d807706d2078412382950e82482a013c02300be0024035800b015e101c0a782e105be1464b458d3f2a460322012c02300be002400580250e66012c071402580461ccc206805f001244e400f823f044a101c005802300be0374057800905be55ac0259046803f003c011805f25fa0214202861f0c16110c011805f2c424bf4206821500124694012801f05e90096005802300be002405785a30179003e005802300be002400783fb07e6009402480b300fa009c06e81b4804f002c011805f00120bd411f8113243602dc15580b11f6d0096011805f0012182c19382610046017c0a9800707ca1cfcb13836912ba258495c88390216185408680fa801f0094007821f045a1ffc022400f8046017c004800f004e0c9c06f83e504c20cd41b44027801e089405a400f83d2003c037802701be0114234802300be02bc00480e700ae00c401b83691cbe3c5430b886f012a00bc41b86fd2e2900c603e802781be0da4011805f0012101c19395fd2c42105c230805d04c1003e011805f0012009c00783272bfa0da430b803080bb008c02f80091bb6258c4398057019603548264031821e032a013c02707fe07a2013c031004e02d2018c2f50016008c02f80092b7a00c40d08f9d08824b8c058809d083a5124225403184f604dc347844125c61f6c09c401f8016008c02f8009003e09ec13c868f092a0034127829c803f002c011805f0012007a012c60b07f5007e2d68f9d0162355c05b91e7242e0a3491e400b8062002c0228025003610440e687e52175002e00f800b04d600c4112814080ab1f948a040318fca007c011959b00bd007e012800b0de6008c02f800902b200c422f800707da5c7c13e91af0bce015400f87e505de0fea02ac8810f9a))) (q (ReplayFast.packedGroup 6 0x740e683b5258a1fb200ac01514da075c0ee819b21b50056007806314da07647b881991ed9002e019800a801f00d400a90950336425a005c0750212019c460800b0fd2003a005c01f00ea019c036800b009a03c2005c0671182002c015801f00e601d4025807b021201b4a91800f0fb601bc03f92ef25da00fc02a8b4b07d62cbc56896b5166101ee02480cf00fe014c09240758096007c033802b00e6548c03a806f003a4b1203ac075003e019cbba802b00e601b4460807b0fd201243ed807d000e00fc5a584b101521344075849917fe176201fc1c1007d01fe0428023007f00fc7c1407d80ee019a03dc0672eea23040074077803a037a03ac01f00ce00ac039800b0162027418e835501c501cea91807f04ce1114082406f87ce0e2a00ac035002a04cc849406d816e00ae019804b0399002e03388c1003e04c402684bd0d264e3ca9b806d0012055c01580731cb2151c03a8093063a002a036c5f32e061a3c02c406780ce07bc24185f3025d00e601c80fa80cf5dd4072406581f2061c0e1813321c5003e033800f00ca066c7f14067a50a49b40cf8fda80cb066400740639f7a3eec0cc8fbe80870944021815d034e48ba02dc0050012080a02cc005008e12f2021d22b0332489a01fd07703ba451a003c059000e010c01f801f105a014c9d6804d274e018c3f280598086001c02c8fcf1faa06647ee405980b204cc0cd926e80b349f40cf92668087001c02f800500660814040402d806e0174048951900a217542a6854101ea042c349802d02ca01ec2dd402d80a205944a296fa800f01f4003802d00863f7402f847d00665272021c1c322f500b603e800704b60992003c077008601bc02c93ef0132019c00382832a7e016a003d3ef23ce389c03697751b1243dc8c3839b00ca2214444932f10b6001c2ed80950bd2020c6ca85472a46427480491c51b5200b4356868f04824c9c1b383b2800f36248c393ef23ce5dd487b80651116211c713800724fa01ac4e885d520b242740948d5e80cf019c04cc04324b601f6019971280ef456c13880d5001a4c9c3478083096d01be7908edb0d8e02b2033c6c72e264bfc00680830979010e02180599f8e00cc03740438266010c02c806704e2389c003806b0baa42640eb977521e5019e02c81331c4e17cc033800722e1019ea8c845c80b304cc7138067000e01b403785db010617c42f99523230e43cc885971127de016435a82a323c60e6c032888511124cbc42d82411b2a06ec1b3909902b61e82037c01f00d74ca403584ce80db01ec03e80ab265201ae347814480cf021403e8184800f01740488541000e042c2f4804fa652133c00c96d4808704cc929805f24c100e601c8199034e422a01cd09502ba423a01ac1e71eb5006e002809e80170014976800900161b1c021400b80124bb40054015833e06647ad400fa4ea04cc7e8400b819a035c088400780ee02442e6810a800b007c025806d001600e400380c900d6002400281fd00ae027405380e72db64d3c0078143058200d410381650166042a007c0390192039c04e806d0016001c004814f001e1fac027400faad60c7c05b8750800b00540648009001e5a64002806d001600e400380d900ce026403584b70142051c05d806f024655a443092b1254e5c1c29083f7003605ca050c00b0072028403580c90012053c22d805f0fa600cc05e80da801f01b401c806700d612dc0078101021a01b400580390dda082c13b41018202005205ec0bd25dd04060bb805f210100e601c806b0e6500e602f810100720024036806b00ce12dc11e9221241a050c2b7904a820304043ad918c820300e4036806b00ce12dc8c1823924ee050c2e3403980160324004940729de053a005c0090202002c01c805f001e033201cc00b020201b40358067096e002402f8039019a040c0878fdd24b60654937410380be01b40358067096e002c0048107028d00e602f81010012486a005c06b09de002c036806b00ce12dc04c80390202044c948410180da01ac03384b70012040401c84ef0132002c115875f020502660358098820301b408a8117028e017c0078100822f01b4004876500be003c11541158012045402f80d6822b002402f8111a5261d7c90f40cd81ae4a3a033c00900ce4bb402f80cd01ae1a3c036811125224a3c08d800b0227040493a81430ade416a088c00900ce4bb402f80cd01ae1a3c03681110ebe487c08d800b04550446004806725da017c06680d70d1e01b4949811b0016040e931818924f1035e06b87570eca488206bd2910eb6486a066c06700d6017c06681730e7a4bb48c640cd80be002406687eb01810336361805f00da1c3c00486c700d6498490f80d7067a5bd46264069833a04b2033c06700d2033403687d300d6012c1c787d7002a040c4f593510259040e036825c819b01b46c4400f819201b4007400b819201b400540c98122017403680c9019a1a640818033099d040e02f8149020601b412b4101820249d492781c31fa1032601980c9020605240369713021b017c12b40c9821a18ec31c8103029201b40e895210191043e3b281b68193133c994869b0032007c2dd40bd817a0324a1f4101820206240cf8fca821b042c02f8e36820701ac036892b2a6e01343488077019a02442e68103021700dc320410383fa140472c41019fc6) (q (ReplayFast.packedGroup 6 0x3400b820103fa07fc04d96990051000e00280330102010400087e90425000602080010016017c009825d0016002401980410002004c00a80110a8a003c002808100be012c00f8d7d093e5dd499489d12b5e5a641de8003025a00ec01a40159c46385c0c481c31c36127c67e401180260024005809100be014c00080410066007c085804f04b9003e00a80090016017c0fe8013000a000402080330096007c0088545014e1114044800f03a10056005805f002600040208033003e032c044825c8023002c048800900a6042c009803700be00cc00f801080271f4c019804100165c4c002808100be0004025800304ae03bc00c400f876650ea005c00b008200cc3f280010279002e000804100160394bba8065001e010401980010016012c03280e51afa077cad78045077a0e6459e400b80020104019849f025d002600080410066012c042800b003a004c004805d0036127c007c1df03b6086c7c14009801600cc24f8009012200dc00e80130016012c04280410066007c00b8e1303b633f2004c00b008200ccad78015003a004c0208033001635f402580850002007c007802f0012016c7ce8024803b0104bba800a80370104019800b272652fc025801f00ae0174b4c80ed00fd004e019801300825c4c0054015807a002a009c00b00020104019801f001e0194048805d006e375400b401181b60594b0c824c801f002c019849e80170104000800b004e004400787e50029004600780410002009c3f2812b001e012c04280110fca009c0058041003e006c11a80230bbd00460258085006606ac0098080801f009c0008041025d002e013804b008200cc00580ef0002010409787e50082006a005c04100620006015800f008200cc025801f0016001402f802d0102007400880010fa6000c00cc28b2175004604289eb02590006005803700ba024402f802b0066007c2a08641000200442dd96190ef61fb2000c00b006e00ac048805d0a82190400f804b0066010400e802d0002001402f84bd258a1a4c3f685bb0f3a006405c812d043e16340d18866803b00dc02e8091003a12f425c86930a82008201ac21f0f4a2b5a005c04b000200d401980810082003c00f9523007e1f943e78039003a0734005945507d20d440fb4039800600e42f081c122c100fe01a80330102003c0208212807342bc8598199216100d60048041003e069402980c3008e577c02c80f704b100ae015804b2676010400f95230066073420c8427070a37546d28e07132e384a015c1ff0842109c019804b006a072c03c802b077100d62108427077600ae3e78e36801f00cc00f804100d500060208033003e003c035803f0092086400080350056010401c8064807f003c01ec03300825c4a01cc0490432012c019802f0459003e0248219000200ac020812b009208640008035009600cc116800f0a1a0bba007c041003e548c0248219000200d4015804b006608b400780512a2212f43f6803901a2031c2c14039833a4e5c220942a804b01941de818e802b03fc8774001814600f4020804b017e00d40158033045a007c1a182d30002005402a849f007d005602b806c8003010402580bf058a0b4c1a1803500560124019822d003e1104040801500ae0294063800103ca5c6c11981ab011a01c43a890f9004a066487640158066010402580bf05a6007c11a849f006a00ac0258033045a010400f93fb26fa00e402181d9002a00940d3815d21d500f60258049006a010401e80be807f067401c8043030207640fd8024807b030415c803e806b01240258033008200d400e81cd0906158ca2a4035809603740158049008200cc00f80cf0182018c004819d00fe014c0de80e100ee1572015c067006600f402581cd003a01a420c8413082a037400f8063033a0104026805d012208b401583b90fa6018408580350a82034a015c03d00c600cc025801d0496001402480c1069e03740de81cd0102007c0ce8041009a5dd411683b529f609d4a0d81cb02b600ac3ef93ad14a2001c0bb906b00de023c0458af112e62ba2037cf4d1f163d7c7ac8f491ec63d5c3b986e30e2a055406283dc805700f4019804b003e0104024804d2eea00aa034c03d009200cc02595b10399019e025803d003e00cc0208049009a5dd40608067057600ae015804103a1019e024804b007a007c0198041009a5dd40e680e90fa60b7405781d0804f00140134063809200cc02585750399013600280ee807b01240258033045a010400f803d0182001423083432c02122c05f844100d100f600280410b4a01740258033045a007c033803d018e0dec04b87b3033a504c79e96d1025a4df40b4855e807b019c3e58033008256bc3e9804901820174002804b045a007c01e80bf058a0ae40f9971b007e0154031804d00db02c422183b303c9019e02480c1000a012c019822d008202d401e80bf057200fc033403d8ea203cc043803d0119019e05a80050082169402480c1006e0174048804b006608b405f82d30572127c0f987ed00aa018c02681fd016202942a2936301b5013600280410096007c11a804c80c71d4408c811d03b2429c180900c809b00cc040804b009a08b202ac0490066007c9be93ed0d261a3c79e87ed012e1f12026c1ab20c500fe1e396d6806b04b4bba81d0802b00e426681d901f9003e00a800e8057) (ReplayFast.packedGroup 2 0x300021fa43f580410066007c00291792302069c099915f03263e3a002c00300021fa43f5804122f246040cc916c800700043f487eb008200cc001849f293a001400384a92319001600f804b00660104048805d006e000c000849f000a4ca400684cf0d1e12f402787eb0a8600540854005a652)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36895 : (runProg 6 (evenMask 217) (s36895,get4 s36895 0) p36895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h39 h56 h62 h64 h79 h80 h86 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s36895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4264,Z7648,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1456,Z5362,Z1456,Z1456⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6286,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩⟩,⟨⟨Z141,Z3496,(R (R (R Z7201 u16 16) u64 64) u80 80),Z141⟩,⟨Z988,Z4478,Z7805,Z988⟩,⟨Z1645,Z5521,Z1645,Z1645⟩,⟨(R u108 Z2478 108),Z6444,(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨(R u15 Z308 15),Z3756,(R (R Z7398 u16 16) u80 80),(R u15 Z308 15)⟩,⟨Z1167,(R (R Z4807 u22 22) u86 86),Z1167,Z1167⟩,⟨(R u108 Z1852 108),Z5974,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2626,Z6594,Z2626,Z2626⟩⟩,⟨⟨Z483,Z4004,(R (R (R Z7478 u16 16) u64 64) u80 80),Z483⟩,⟨Z1350,Z5028,Z1350,Z1350⟩,⟨(R u39 Z2034 39),Z6126,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2942,(R (R Z6784 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3314 u120 120) u126 126),(R (R Z7073 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R (R Z4322 u22 22) u86 86),(R Z7684 u64 64),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1491 93),(R (R Z5421 u22 22) u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2299 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z174,Z3582,(R Z7286 u64 64),Z174⟩,⟨Z1004,Z4552,Z1004,Z1004⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5572,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2515 113),Z6480,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z354,Z3800,(R (R Z7415 u16 16) u80 80),Z354⟩,⟨Z1195,Z4905,Z1195,Z1195⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6010,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2734,Z6656,Z2734,Z2734⟩⟩,⟨⟨Z510,(R (R Z4064 u22 22) u86 86),(R Z7500 u64 64),Z510⟩,⟨Z1386,(R (R Z5095 u22 22) u86 86),Z1386,Z1386⟩,⟨Z2074,(R Z6168 u64 64),Z2074,Z2074⟩,⟨Z3012,Z6809,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7093,(R u65 Z62 65)⟩,⟨Z907,(R (R Z4350 u22 22) u86 86),(R Z7722 u64 64),Z907⟩,⟨(R u93 Z1527 93),(R (R Z5445 u22 22) u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2328 109),Z6358,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z193,Z3633,Z7310,Z193⟩,⟨Z1025,Z4656,Z1025,Z1025⟩,⟨Z1765,Z5654,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z6520,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z385,Z3855,(R (R (R Z7433 u16 16) u64 64) u80 80),Z385⟩,⟨(R u56 Z1221 56),(R (R Z4956 u22 22) u86 86),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1951,Z6050,Z1951,Z1951⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6698 u64 64),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z546,Z4095,Z7535,Z546⟩,⟨Z1412,Z5150,Z1412,Z1412⟩,⟨Z2145,Z6212,Z2145,Z2145⟩,⟨Z3042,Z6834,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3451,(R Z7169 u64 64),(R u1 Z100 1)⟩,⟨Z957,Z4427,(R Z7762 u64 64),Z957⟩,⟨(R u93 Z1581 93),(R (R Z5474 u22 22) u86 86),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2362 109),Z6408,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z273 u22 22),Z3684,Z7353,(R Z273 u22 22)⟩,⟨Z1041,Z4755,Z1041,Z1041⟩,⟨Z1824,Z5733,Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z6558,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z429 u13 13),Z3884,(R (R Z7453 u16 16) u80 80),(R Z429 u13 13)⟩,⟨(R u93 Z1293 93),Z4986,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1976,Z6092,Z1976,Z1976⟩,⟨(R u56 Z2850 56),Z6761,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4147,(R Z7587 u64 64),(R (R Z588 u16 16) u44 44)⟩,⟨Z1440,Z5328,Z1440,Z1440⟩,⟨Z2209,Z6248,Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z6872,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3242,Z7022,(R u1 Z12 1)⟩,⟨(R (R Z694 u13 13) u16 16),Z4275,Z7655,(R (R Z694 u13 13) u16 16)⟩,⟨Z1460,Z5375,Z1460,Z1460⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R Z6296 u16 16) u80 80),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩⟩,⟨⟨Z158,Z3503,(R Z7247 u64 64),Z158⟩,⟨Z992,Z4492,(R Z7811 u64 64),Z992⟩,⟨Z1654,Z5527,Z1654,Z1654⟩,⟨(R u49 Z2496 49),Z6452,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z3761,(R (R Z7402 u16 16) u80 80),(R u39 (R u15 Z315 15) 39)⟩,⟨Z1173,Z4816,Z1173,Z1173⟩,⟨Z1856,Z5982,Z1856,Z1856⟩,⟨(R u124 Z2662 124),Z6606,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z492,Z4016,(R (R (R Z7482 u16 16) u64 64) u80 80),Z492⟩,⟨Z1356,(R (R Z5073 u22 22) u86 86),Z1356,Z1356⟩,⟨(R u56 (R u39 Z2038 39) 56),Z6134,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u62 Z2963 62),(R (R Z6789 u16 16) u80 80),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3320,(R (R Z7078 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4328 u22 22) u86 86),Z7689,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1495 93),(R (R Z5426 u22 22) u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2315 109),(R (R Z6332 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z180,Z3591,(R (R Z7295 u16 16) u80 80),Z180⟩,⟨Z1008,Z4567,Z1008,Z1008⟩,⟨Z1729,Z5589,Z1729,Z1729⟩,⟨(R u113 Z2519 113),(R Z6490 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z360,Z3829,(R (R Z7420 u16 16) u80 80),Z360⟩,⟨Z1199,Z4912,Z1199,Z1199⟩,⟨Z1924,Z6020,Z1924,Z1924⟩,⟨(R u56 Z2746 56),Z6664,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u15 Z518 15),Z4071,Z7507,(R u15 Z518 15)⟩,⟨Z1392,Z5102,Z1392,Z1392⟩,⟨(R (R Z2081 u103 103) u120 120),Z6178,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R Z3020 u60 60),Z6818,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,Z7105,(R u65 Z66 65)⟩,⟨Z929,(R (R Z4368 u22 22) u86 86),Z7733,Z929⟩,⟨Z1553,(R (R Z5453 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6368,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,Z7318,(R u65 Z221 65)⟩,⟨Z1029,Z4690,Z1029,Z1029⟩,⟨(R u39 Z1782 39),Z5671,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2552 113),(R Z6530 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z392,Z3868,(R (R Z7438 u16 16) u80 80),Z392⟩,⟨Z1244,(R (R Z4961 u22 22) u86 86),Z1244,Z1244⟩,⟨Z1961,Z6062,Z1961,Z1961⟩,⟨Z2831,Z6714,Z2831,Z2831⟩⟩,⟨⟨(R Z559 u79 79),Z4104,(R Z7556 u64 64),(R Z559 u79 79)⟩,⟨Z1416,Z5164,Z1416,Z1416⟩,⟨(R Z2158 u44 44),Z6220,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u124 Z3080 124),Z6846,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3458,(R Z7187 u64 64),(R u1 Z104 1)⟩,⟨Z962,Z4432,Z7772,Z962⟩,⟨(R u93 Z1594 93),(R (R Z5488 u22 22) u86 86),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2420 109),Z6416,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z284,Z3708,Z7362,Z284⟩,⟨(R Z1065 u22 22),Z4786,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1831,Z5756,Z1831,Z1831⟩,⟨(R u49 Z2590 49),(R Z6566 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3923,(R (R Z7458 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1311,Z4993,Z1311,Z1311⟩,⟨(R u39 Z1989 39),(R Z6100 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u56 Z2859 56),Z6766,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z594,Z4155,(R Z7622 u64 64),Z594⟩,⟨Z1444,Z5335,Z1444,Z1444⟩,⟨(R u108 Z2217 108),Z6256,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6886 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3259,Z7055,(R u65 Z21 65)⟩,⟨(R Z718 u80 80),Z4288,Z7662,(R Z718 u80 80)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5383,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u108 Z2281 108),(R (R Z6304 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩⟩,⟨⟨Z162,Z3525,Z7252,Z162⟩,⟨Z996,Z4516,(R Z7839 u64 64),Z996⟩,⟨(R Z1658 u80 80),Z5537,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2507 113),Z6460,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3765,(R (R Z7407 u16 16) u80 80),Z332⟩,⟨Z1179,Z4825,Z1179,Z1179⟩,⟨Z1860,Z5990,Z1860,Z1860⟩,⟨(R u124 Z2674 124),Z6614,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z499,Z4048,(R (R (R Z7487 u16 16) u64 64) u80 80),Z499⟩,⟨Z1360,Z5081,Z1360,Z1360⟩,⟨(R u56 Z2044 56),Z6146,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u124 Z2975 124),Z6793,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3326,Z7082,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4334 u22 22) u86 86),Z7700,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1499 93),(R (R Z5433 u22 22) u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2319 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z185,Z3614,(R (R Z7299 u16 16) u80 80),Z185⟩,⟨Z1017,Z4595,Z1017,Z1017⟩,⟨Z1737,Z5610,Z1737,Z1737⟩,⟨(R u49 Z2524 49),Z6498,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z369,Z3840,(R (R Z7424 u16 16) u80 80),Z369⟩,⟨Z1207,Z4941,Z1207,Z1207⟩,⟨Z1937,Z6032,Z1937,Z1937⟩,⟨(R (R Z2783 u86 86) u120 120),Z6674,(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u15 Z525 15),Z4076,Z7516,(R u15 Z525 15)⟩,⟨Z1400,Z5122,Z1400,Z1400⟩,⟨(R u109 Z2110 109),Z6192,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3029 124),Z6823,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,Z7137,(R u65 Z70 65)⟩,⟨Z933,Z4382,Z7742,Z933⟩,⟨(R u29 Z1557 29),(R (R Z5458 u22 22) u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2336 45),Z6386,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z244,Z3652,Z7327,Z244⟩,⟨Z1033,Z4735,Z1033,Z1033⟩,⟨(R Z1813 u103 103),Z5697,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2556 113),Z6538,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z401 u80 80),Z3876,(R (R Z7442 u16 16) u80 80),(R Z401 u80 80)⟩,⟨(R (R Z1251 u86 86) u120 120),Z4970,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z1966,Z6072,Z1966,Z1966⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6749 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z563 u79 79),Z4128,Z7572,(R Z563 u79 79)⟩,⟨Z1424,(R (R Z5315 u22 22) u86 86),Z1424,Z1424⟩,⟨(R u108 Z2175 108),(R Z6230 u64 64),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3085 124),(R Z6855 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3464,(R (R Z7191 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z971,Z4447,Z7784,Z971⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5498 u22 22) u86 86),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u47 47),Z6428,(R (R (R Z2457 u16 16) u44 44) u47 47),(R (R (R Z2457 u16 16) u44 44) u47 47)⟩⟩,⟨⟨(R Z294 u86 86),Z3719,Z7371,(R Z294 u86 86)⟩,⟨Z1148,Z4792,Z1148,Z1148⟩,⟨(R Z1843 u44 44),Z5954,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2604 113),Z6578,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z465,(R (R Z3990 u22 22) u86 86),(R (R Z7463 u16 16) u80 80),Z465⟩,⟨Z1327,Z5005,Z1327,Z1327⟩,⟨(R (R u39 Z1998 39) u47 47),Z6108,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6773,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u108 Z601 108),Z4164,Z7637,(R u108 Z601 108)⟩,⟨(R u124 Z1448 124),Z5345,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u108 Z2223 108),Z6264,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6933 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3296 124),(R (R Z7069 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z722,(R (R Z4316 u22 22) u86 86),Z7674,Z722⟩,⟨(R u93 Z1487 93),Z5411,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R Z6312 u16 16) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩⟩,⟨⟨Z166,Z3566,Z7267,Z166⟩,⟨Z1000,Z4528,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5550,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2511 113),Z6472,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z3793,(R (R Z7411 u16 16) u80 80),(R (R Z350 u79 79) u103 103)⟩,⟨Z1184,Z4844,Z1184,Z1184⟩,⟨(R u108 Z1864 108),Z5998,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u113 Z2714 113),Z6622,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z506,Z4058,Z7492,Z506⟩,⟨Z1370,(R (R Z5090 u22 22) u86 86),Z1370,Z1370⟩,⟨(R u56 Z2050 56),Z6154,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z2988 124),Z6801,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,Z7086,(R u1 Z42 1)⟩,⟨Z883,(R (R Z4344 u22 22) u86 86),Z7708,Z883⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5438 u22 22) u86 86),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2323 109),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3618,(R (R Z7305 u16 16) u80 80),Z189⟩,⟨Z1021,Z4602,Z1021,Z1021⟩,⟨Z1760,Z5620,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6510,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3848,(R (R Z7429 u16 16) u80 80),(R Z379 u16 16)⟩,⟨(R u56 Z1211 56),(R (R Z4952 u22 22) u86 86),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1945,Z6040,Z1945,Z1945⟩,⟨Z2787,(R Z6688 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u15 Z531 15),Z4084,Z7522,(R u15 Z531 15)⟩,⟨Z1408,Z5139,Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6200,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3034 124),Z6829,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3422,Z7158,(R u1 Z90 1)⟩,⟨Z942,Z4420,(R Z7747 u64 64),Z942⟩,⟨(R u29 (R u15 Z1567 15) 29),(R (R Z5466 u22 22) u86 86),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u109 Z2356 109),(R Z6398 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z258,Z3675,(R Z7342 u64 64),Z258⟩,⟨Z1037,Z4740,Z1037,Z1037⟩,⟨Z1818,Z5719,Z1818,Z1818⟩,⟨Z2575,Z6550,Z2575,Z2575⟩⟩,⟨⟨(R Z405 u80 80),Z3880,(R (R Z7447 u16 16) u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),Z4980,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1972,Z6084,Z1972,Z1972⟩,⟨(R u56 Z2843 56),Z6755,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z568,Z4138,(R Z7577 u64 64),Z568⟩,⟨(R Z1435 u60 60),(R (R Z5320 u22 22) u86 86),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨Z2187,Z6238,Z2187,Z2187⟩,⟨(R u124 Z3089 124),Z6861,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3489,(R (R Z7196 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z983,Z4470,(R Z7793 u64 64),Z983⟩,⟨Z1637,Z5511,Z1637,Z1637⟩,⟨(R u108 Z2466 108),Z6436,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨(R Z298 u86 86),Z3737,(R Z7387 u64 64),(R Z298 u86 86)⟩,⟨Z1154,(R (R Z4802 u22 22) u86 86),Z1154,Z1154⟩,⟨Z1848,Z5964,Z1848,Z1848⟩,⟨(R u113 Z2614 113),Z6586,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z472,Z3995,(R (R (R Z7467 u16 16) u64 64) u80 80),Z472⟩,⟨Z1341,Z5015,Z1341,Z1341⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R u113 Z2921 113),(R (R Z6780 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4254 u22 22) u86 86),Z7643,(R u108 Z611 108)⟩,⟨(R u124 Z1452 124),Z5354,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2235,Z6278,Z2235,Z2235⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z6938 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3234 u47 47) u61 61) u64 64),Z6950,(R u1 Z5 1)⟩,⟨Z671,Z4265,(R Z7651 u64 64),Z671⟩,⟨(R u124 Z1457 124),Z5363,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u108 Z2272 108),Z6288,(R u108 Z2272 108),(R u108 Z2272 108)⟩⟩,⟨⟨Z146,Z3498,Z7206,Z146⟩,⟨Z989,Z4487,Z7806,Z989⟩,⟨Z1647,Z5522,Z1647,Z1647⟩,⟨(R Z2485 u80 80),(R Z6446 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z3758,(R (R Z7399 u16 16) u80 80),(R u39 (R u15 Z309 15) 39)⟩,⟨Z1169,(R (R Z4808 u22 22) u86 86),Z1169,Z1169⟩,⟨(R u108 Z1853 108),Z5976,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2628,Z6596,Z2628,Z2628⟩⟩,⟨⟨Z486,Z4008,(R (R Z7479 u16 16) u80 80),Z486⟩,⟨Z1353,Z5037,Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z6128,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,(R (R Z6785 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3317,(R (R Z7074 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R (R Z4324 u22 22) u86 86),(R Z7686 u64 64),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1492 93),(R (R Z5422 u22 22) u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2306 45),(R (R Z6326 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z177,Z3585,(R Z7289 u64 64),Z177⟩,⟨Z1005,Z4556,Z1005,Z1005⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5576,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2516 113),Z6484,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z356,Z3823,(R (R Z7417 u16 16) u80 80),Z356⟩,⟨Z1196,(R (R Z4906 u22 22) u86 86),Z1196,Z1196⟩,⟨(R u109 Z1905 109),Z6012,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6658,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z511,Z4066,Z7501,Z511⟩,⟨Z1388,(R (R Z5096 u22 22) u86 86),Z1388,Z1388⟩,⟨(R (R Z2077 u103 103) u120 120),Z6172,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3015,Z6812,Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,(R Z7094 u64 64),(R u65 Z63 65)⟩,⟨Z923,(R (R Z4351 u22 22) u86 86),Z7723,Z923⟩,⟨(R u93 Z1529 93),(R (R Z5447 u22 22) u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2329,Z6360,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3635,Z7311,Z194⟩,⟨Z1026,Z4670,Z1026,Z1026⟩,⟨(R u39 Z1770 39),Z5657,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2549 113),Z6522,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z386,Z3857,(R (R Z7434 u16 16) u80 80),Z386⟩,⟨Z1232,(R (R Z4957 u22 22) u86 86),Z1232,Z1232⟩,⟨Z1953,Z6052,Z1953,Z1953⟩,⟨(R u39 Z2803 39),(R Z6700 u64 64),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z548,Z4096,(R Z7538 u64 64),Z548⟩,⟨Z1413,Z5158,Z1413,Z1413⟩,⟨Z2146,Z6214,Z2146,Z2146⟩,⟨Z3044,(R Z6838 u64 64),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R (R Z7173 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z958,Z4428,(R Z7765 u64 64),Z958⟩,⟨(R u93 Z1583 93),(R (R Z5475 u22 22) u86 86),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2364 109),Z6410,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z275,Z3686,Z7354,Z275⟩,⟨Z1042,Z4761,Z1042,Z1042⟩,⟨Z1825,Z5737,Z1825,Z1825⟩,⟨(R u49 Z2586 49),Z6560,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7455 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R u93 Z1299 93),Z4990,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1983 39),Z6094,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2852 56),Z6762,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4148,Z7607,(R (R Z590 u16 16) u44 44)⟩,⟨Z1441,Z5330,Z1441,Z1441⟩,⟨(R (R Z2210 u44 44) u47 47),Z6250,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z6873 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3244,Z7039,(R u1 Z18 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z4276,Z7656,(R (R Z695 u13 13) u16 16)⟩,⟨(R u29 Z1468 29),Z5376,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R Z6298 u16 16) u80 80),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩⟩,⟨⟨Z159,Z3505,Z7248,Z159⟩,⟨Z993,Z4494,(R Z7814 u64 64),Z993⟩,⟨(R Z1655 u80 80),Z5531,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2497 49),Z6454,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z3762,(R (R Z7403 u16 16) u80 80),(R u39 (R u15 Z318 15) 39)⟩,⟨Z1175,Z4817,Z1175,Z1175⟩,⟨Z1857,Z5984,Z1857,Z1857⟩,⟨(R u124 Z2663 124),Z6608,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z496,Z4028,(R (R Z7484 u16 16) u80 80),Z496⟩,⟨Z1357,Z5074,Z1357,Z1357⟩,⟨(R u39 Z2039 39),Z6136,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u62 Z2964 62),(R (R Z6790 u16 16) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩⟩,⟨⟨⟨Z35,Z3323,(R (R Z7079 u16 16) u80 80),Z35⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4329 u22 22) u86 86),Z7691,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1496 93),(R (R Z5430 u22 22) u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2316 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z181,Z3595,(R (R Z7296 u16 16) u80 80),Z181⟩,⟨Z1009,Z4568,Z1009,Z1009⟩,⟨Z1730,Z5592,Z1730,Z1730⟩,⟨(R u113 Z2521 113),(R Z6492 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z363,Z3830,(R (R Z7421 u16 16) u80 80),Z363⟩,⟨Z1200,Z4916,Z1200,Z1200⟩,⟨Z1931,Z6024,Z1931,Z1931⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6666,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u15 Z519 15),Z4072,(R Z7511 u64 64),(R u15 Z519 15)⟩,⟨Z1393,Z5109,Z1393,Z1393⟩,⟨(R u45 Z2084 45),Z6180,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3023 u60 60),Z6819,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R Z7117 u64 64),(R u65 Z67 65)⟩,⟨(R Z930 u86 86),Z4370,Z7736,(R Z930 u86 86)⟩,⟨(R u29 Z1554 29),(R (R Z5454 u22 22) u86 86),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2333 45),Z6378,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3642,(R Z7319 u64 64),(R u65 Z226 65)⟩,⟨Z1030,Z4691,Z1030,Z1030⟩,⟨(R u39 Z1783 39),Z5674,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2553 113),(R Z6532 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,Z3873,(R (R Z7439 u16 16) u80 80),Z395⟩,⟨(R Z1248 u86 86),(R (R Z4965 u22 22) u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨Z1962,Z6064,Z1962,Z1962⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6716 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z560 u79 79),Z4118,(R Z7560 u64 64),(R Z560 u79 79)⟩,⟨Z1418,Z5173,Z1418,Z1418⟩,⟨(R Z2159 u44 44),Z6222,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R Z6847 u64 64),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R (R Z7188 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z967,Z4442,Z7774,Z967⟩,⟨Z1606,(R (R Z5489 u22 22) u86 86),Z1606,Z1606⟩,⟨(R (R Z2433 u79 79) u103 103),Z6418,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩⟩,⟨⟨Z286,Z3710,Z7364,Z286⟩,⟨(R u93 Z1082 93),Z4787,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5810,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z6568 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z455,Z3975,(R (R Z7459 u16 16) u80 80),Z455⟩,⟨Z1321,Z4997,Z1321,Z1321⟩,⟨(R u39 Z1990 39),Z6102,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u56 Z2863 56),Z6769,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R u108 Z595 108),Z4156,(R Z7626 u64 64),(R u108 Z595 108)⟩,⟨Z1445,Z5340,Z1445,Z1445⟩,⟨(R u108 Z2219 108),Z6258,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z6887,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3260,Z7057,(R u65 Z22 65)⟩,⟨(R Z719 u80 80),Z4292,Z7663,(R Z719 u80 80)⟩,⟨(R u93 Z1484 93),Z5385,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z6306 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩⟩,⟨⟨Z163,Z3540,Z7257,Z163⟩,⟨Z997,Z4520,(R Z7845 u64 64),Z997⟩,⟨Z1659,Z5541,Z1659,Z1659⟩,⟨(R u113 Z2508 113),Z6462,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z347 u79 79),Z3767,(R (R Z7408 u16 16) u80 80),(R Z347 u79 79)⟩,⟨Z1180,Z4831,Z1180,Z1180⟩,⟨(R u108 Z1861 108),Z5992,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2677 u120 120),Z6616,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z501,Z4050,(R (R (R Z7488 u16 16) u64 64) u80 80),Z501⟩,⟨Z1362,Z5083,Z1362,Z1362⟩,⟨Z2045,Z6148,Z2045,Z2045⟩,⟨(R u124 Z2976 124),Z6794,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3328,Z7083,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4336 u22 22) u86 86),(R Z7704 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1500,(R (R Z5434 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u109 Z2320 109),(R (R Z6342 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z186,Z3615,(R (R Z7301 u16 16) u80 80),Z186⟩,⟨Z1018,Z4596,Z1018,Z1018⟩,⟨Z1749,Z5616,Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6500,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z372,Z3842,(R (R Z7425 u16 16) u80 80),Z372⟩,⟨(R u56 Z1208 56),Z4942,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1940,Z6034,Z1940,Z1940⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z6676,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z528,Z4079,Z7517,Z528⟩,⟨Z1403,Z5126,Z1403,Z1403⟩,⟨(R u109 Z2115 109),Z6194,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3030 124),Z6824,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3410,(R Z7144 u64 64),(R u65 Z71 65)⟩,⟨(R Z934 u86 86),Z4384,Z7743,(R Z934 u86 86)⟩,⟨(R u29 Z1564 29),(R (R Z5459 u22 22) u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6388,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z247,Z3656,Z7332,Z247⟩,⟨Z1034,(R (R Z4736 u22 22) u86 86),Z1034,Z1034⟩,⟨(R Z1814 u103 103),Z5701,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2557 113),Z6540,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z402,Z3877,(R (R (R Z7443 u16 16) u64 64) u80 80),Z402⟩,⟨(R Z1252 u120 120),Z4974,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R (R Z2838 u103 103) u120 120),Z6750,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4130 u22 22) u86 86),Z7573,(R Z564 u79 79)⟩,⟨Z1425,(R (R Z5316 u22 22) u86 86),Z1425,Z1425⟩,⟨(R u108 Z2176 108),(R Z6232 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z6857,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R Z7192 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z972,Z4449,Z7785,Z972⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5502 u22 22) u86 86),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z6430,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z295,Z3722,Z7372,Z295⟩,⟨Z1149,(R (R Z4799 u22 22) u86 86),Z1149,Z1149⟩,⟨Z1845,Z5956,Z1845,Z1845⟩,⟨(R u113 Z2605 113),Z6580,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z466,(R (R Z3991 u22 22) u86 86),(R (R Z7464 u16 16) u80 80),Z466⟩,⟨Z1330,Z5007,Z1330,Z1330⟩,⟨(R (R u39 Z1999 39) u47 47),(R (R Z6110 u16 16) u80 80),(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u49 Z2895 49),Z6774,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z605,Z4167,Z7638,Z605⟩,⟨(R u124 Z1449 124),Z5347,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u108 Z2224 108),Z6270,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3297 124),(R (R Z7070 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u15 Z741 15),(R (R Z4317 u22 22) u86 86),(R Z7677 u64 64),(R u15 Z741 15)⟩,⟨(R u93 Z1488 93),(R (R Z5418 u22 22) u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2286 108),(R (R Z6314 u16 16) u80 80),(R u108 Z2286 108),(R u108 Z2286 108)⟩⟩,⟨⟨Z167,Z3572,(R Z7271 u64 64),Z167⟩,⟨Z1001,Z4531,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5554,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2512 113),Z6474,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z3794,(R (R Z7412 u16 16) u80 80),(R (R Z351 u79 79) u103 103)⟩,⟨Z1187,Z4854,Z1187,Z1187⟩,⟨Z1867,Z6000,Z1867,Z1867⟩,⟨(R u113 Z2719 113),Z6624,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z507,Z4060,Z7495,Z507⟩,⟨Z1380,(R (R Z5091 u22 22) u86 86),Z1380,Z1380⟩,⟨Z2067,Z6156,Z2067,Z2067⟩,⟨(R Z2997 u126 126),(R Z6805 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,Z7089,(R u1 Z43 1)⟩,⟨(R Z904 u22 22),(R (R Z4345 u22 22) u86 86),(R Z7711 u64 64),(R Z904 u22 22)⟩,⟨(R u29 Z1506 29),(R (R Z5442 u22 22) u86 86),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6350,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z190,Z3619,(R (R (R Z7306 u16 16) u64 64) u80 80),Z190⟩,⟨Z1022,Z4604,Z1022,Z1022⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6512,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z380,Z3849,(R (R Z7430 u16 16) u80 80),Z380⟩,⟨Z1218,(R (R Z4953 u22 22) u86 86),Z1218,Z1218⟩,⟨Z1947,(R (R Z6042 u16 16) u80 80),Z1947,Z1947⟩,⟨(R u56 Z2789 56),Z6692,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z536,Z4087,(R Z7530 u64 64),Z536⟩,⟨Z1409,Z5141,Z1409,Z1409⟩,⟨Z2133,Z6202,Z2133,Z2133⟩,⟨(R u124 Z3035 124),Z6830,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3427,(R Z7162 u64 64),(R u1 Z91 1)⟩,⟨Z943,Z4422,Z7754,Z943⟩,⟨(R u29 Z1568 29),(R (R Z5467 u22 22) u86 86),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2357 109),Z6402,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z262,Z3677,Z7344,Z262⟩,⟨Z1038,Z4741,Z1038,Z1038⟩,⟨Z1819,Z5720,Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6552,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z406,Z3881,(R (R Z7448 u16 16) u80 80),Z406⟩,⟨(R u93 Z1286 93),Z4981,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1973,Z6086,Z1973,Z1973⟩,⟨(R u56 Z2844 56),Z6756,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z573,Z4140,Z7580,Z573⟩,⟨(R Z1437 u60 60),(R (R Z5321 u22 22) u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2189,Z6242,Z2189,Z2189⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z6862 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3491,(R (R Z7197 u16 16) u80 80),(R u65 Z129 65)⟩,⟨Z984,Z4472,(R Z7795 u64 64),Z984⟩,⟨Z1639,Z5512,Z1639,Z1639⟩,⟨(R u108 Z2467 108),Z6438,(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R Z299 u86 86),Z3738,(R Z7391 u64 64),(R Z299 u86 86)⟩,⟨Z1155,(R (R Z4803 u22 22) u86 86),Z1155,Z1155⟩,⟨(R u108 Z1849 108),Z5968,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2615 113),Z6588,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z475,Z3998,(R (R Z7474 u16 16) u80 80),Z475⟩,⟨Z1344,Z5020,Z1344,Z1344⟩,⟨(R u39 Z2031 39),Z6120,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2927 113),(R (R Z6781 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4256 u22 22) u86 86),Z7644,(R Z612 u80 80)⟩,⟨Z1453,Z5356,Z1453,Z1453⟩,⟨Z2241,Z6280,Z2241,Z2241⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z6940 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z3235 u47 47) u61 61) u64 64),Z6951,(R u1 Z8 1)⟩,⟨Z688,Z4268,Z7652,Z688⟩,⟨(R u124 Z1458 124),Z5368,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R Z6292 u64 64),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩⟩,⟨⟨Z147,Z3500,(R Z7237 u64 64),Z147⟩,⟨Z990,Z4488,(R Z7807 u64 64),Z990⟩,⟨Z1650,Z5523,Z1650,Z1650⟩,⟨(R u49 Z2490 49),(R Z6448 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 Z310 39),Z3759,(R (R Z7400 u16 16) u80 80),(R u39 Z310 39)⟩,⟨Z1171,(R (R Z4812 u22 22) u86 86),Z1171,Z1171⟩,⟨Z1854,Z5978,Z1854,Z1854⟩,⟨(R u56 Z2647 56),(R Z6598 u64 64),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z488,Z4011,(R (R Z7480 u16 16) u80 80),Z488⟩,⟨Z1354,Z5042,Z1354,Z1354⟩,⟨(R u56 (R u39 Z2036 39) 56),Z6130,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u62 Z2952 62),(R (R Z6787 u16 16) u80 80),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3318,(R (R Z7076 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R (R Z4325 u22 22) u86 86),(R Z7687 u64 64),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1493 93),(R (R Z5424 u22 22) u86 86),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R Z6328 u16 16) u80 80),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61)⟩⟩,⟨⟨Z178,Z3586,(R Z7291 u64 64),Z178⟩,⟨Z1006,Z4563,Z1006,Z1006⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u113 Z2517 113),Z6486,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z357,Z3826,(R (R Z7418 u16 16) u80 80),Z357⟩,⟨Z1197,Z4908,Z1197,Z1197⟩,⟨(R u109 Z1906 109),Z6014,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u62 Z2742 62),Z6660,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z512,Z4068,Z7503,Z512⟩,⟨Z1390,(R (R Z5097 u22 22) u86 86),Z1390,Z1390⟩,⟨(R (R Z2079 u103 103) u120 120),(R (R Z6174 u16 16) u80 80),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3018,Z6813,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3355,Z7096,(R u65 Z64 65)⟩,⟨Z924,(R (R Z4352 u22 22) u86 86),(R Z7726 u64 64),Z924⟩,⟨(R u93 Z1532 93),(R (R Z5448 u22 22) u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2330 45),Z6362,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3637,Z7314,(R u1 Z195 1)⟩,⟨Z1027,Z4671,Z1027,Z1027⟩,⟨(R u39 Z1772 39),Z5658,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2550 113),Z6524,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z389,Z3861,(R (R Z7435 u16 16) u80 80),Z389⟩,⟨Z1233,(R (R Z4959 u22 22) u86 86),Z1233,Z1233⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R u39 Z2807 39),Z6704,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z554,Z4098,Z7552,Z554⟩,⟨Z1414,Z5159,Z1414,Z1414⟩,⟨Z2154,Z6216,Z2154,Z2154⟩,⟨Z3051,Z6840,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3454,Z7180,(R u1 Z102 1)⟩,⟨Z959,Z4430,Z7770,Z959⟩,⟨(R u93 Z1590 93),(R (R Z5476 u22 22) u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),Z6412,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z277,Z3688,Z7356,Z277⟩,⟨(R u29 Z1056 29),(R (R Z4784 u22 22) u86 86),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1828,Z5738,Z1828,Z1828⟩,⟨(R u49 Z2588 49),Z6562,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3886,(R (R Z7456 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1304,Z4991,Z1304,Z1304⟩,⟨(R u39 Z1984 39),Z6096,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u56 Z2853 56),(R Z6763 u64 64),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4151,(R Z7611 u64 64),(R (R Z591 u16 16) u44 44)⟩,⟨Z1442,Z5331,Z1442,Z1442⟩,⟨(R (R Z2211 u44 44) u47 47),Z6252,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R Z6877 u64 64),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3246,(R (R Z7053 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z714,Z4277,(R Z7659 u64 64),Z714⟩,⟨(R u29 Z1470 29),Z5377,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 Z2279 108),(R (R Z6300 u16 16) u80 80),(R u108 Z2279 108),(R u108 Z2279 108)⟩⟩,⟨⟨Z160,Z3506,Z7249,Z160⟩,⟨Z994,Z4510,Z7833,Z994⟩,⟨(R Z1656 u80 80),Z5533,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2505 49),Z6456,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z3763,(R (R Z7405 u16 16) u80 80),(R u39 (R u15 Z320 15) 39)⟩,⟨Z1177,Z4819,Z1177,Z1177⟩,⟨(R u108 Z1858 108),Z5986,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2664,Z6610,Z2664,Z2664⟩⟩,⟨⟨Z497,Z4032,(R (R (R Z7485 u16 16) u64 64) u80 80),Z497⟩,⟨Z1358,Z5075,Z1358,Z1358⟩,⟨(R u56 (R u39 Z2040 39) 56),Z6138,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u62 Z2965 62),(R (R Z6791 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3324,(R (R Z7080 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4330 u22 22) u86 86),Z7697,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1497 93),(R (R Z5431 u22 22) u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2317 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z183,Z3596,(R (R Z7297 u16 16) u80 80),Z183⟩,⟨Z1010,Z4587,Z1010,Z1010⟩,⟨Z1735,Z5593,Z1735,Z1735⟩,⟨Z2522,Z6494,Z2522,Z2522⟩⟩,⟨⟨Z365,Z3831,(R (R (R Z7422 u16 16) u64 64) u80 80),Z365⟩,⟨Z1201,(R (R Z4937 u22 22) u86 86),Z1201,Z1201⟩,⟨Z1934,(R Z6028 u64 64),Z1934,Z1934⟩,⟨(R (R Z2781 u120 120) u126 126),Z6668,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z522,Z4074,Z7512,Z522⟩,⟨Z1394,Z5110,Z1394,Z1394⟩,⟨(R u45 Z2090 45),Z6182,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3026 124),Z6820,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3375,Z7120,(R u65 Z68 65)⟩,⟨(R Z931 u86 86),Z4374,Z7739,(R Z931 u86 86)⟩,⟨(R u29 Z1555 29),(R (R Z5455 u22 22) u86 86),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2334 45),Z6382,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z7320,(R u65 Z227 65)⟩,⟨Z1031,Z4692,Z1031,Z1031⟩,⟨Z1789,Z5675,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z6534,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z398,Z3874,(R (R Z7440 u16 16) u80 80),Z398⟩,⟨(R (R Z1249 u86 86) u120 120),Z4968,(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨(R Z2835 u120 120),Z6731,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z561 u79 79),Z4119,(R Z7563 u64 64),(R Z561 u79 79)⟩,⟨Z1419,(R (R Z5313 u22 22) u86 86),Z1419,Z1419⟩,⟨(R u108 Z2164 108),Z6224,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u124 Z3083 124),Z6848,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3462,(R (R Z7189 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z968,Z4444,(R Z7775 u64 64),Z968⟩,⟨(R Z1627 u16 16),(R (R Z5493 u22 22) u86 86),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2435,Z6420,Z2435,Z2435⟩⟩,⟨⟨Z288,Z3716,Z7366,Z288⟩,⟨(R u93 Z1083 93),Z4789,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5838,Z1837,Z1837⟩,⟨(R u113 Z2602 113),Z6570,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z459,Z3988,(R (R (R Z7460 u16 16) u64 64) u80 80),Z459⟩,⟨Z1322,Z5001,Z1322,Z1322⟩,⟨(R u39 Z1993 39),Z6104,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6770,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z599,Z4162,(R Z7629 u64 64),Z599⟩,⟨(R u124 Z1446 124),Z5342,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u108 Z2220 108),Z6260,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 Z3100 124),(R (R Z6902 u16 16) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3261,Z7066,(R u65 Z23 65)⟩,⟨(R Z720 u80 80),Z4312,(R Z7666 u64 64),(R Z720 u80 80)⟩,⟨(R u93 Z1485 93),Z5389,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2283 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2283 108),(R u108 Z2283 108)⟩⟩,⟨⟨Z164,Z3542,Z7259,Z164⟩,⟨Z998,Z4526,Z998,Z998⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5545,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2509 113),Z6464,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z3773,(R (R Z7409 u16 16) u80 80),(R (R Z348 u79 79) u103 103)⟩,⟨Z1181,Z4833,Z1181,Z1181⟩,⟨(R u108 Z1862 108),Z5994,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u49 Z2682 49),Z6618,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z502,Z4051,Z7489,Z502⟩,⟨Z1368,(R (R Z5088 u22 22) u86 86),Z1368,Z1368⟩,⟨(R u56 Z2046 56),Z6150,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z2986 124),Z6795,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3331,Z7084,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4341 u22 22) u86 86),Z7706,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1501 29),(R (R Z5436 u22 22) u86 86),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2321 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z187,Z3616,(R (R Z7302 u16 16) u80 80),Z187⟩,⟨Z1019,Z4599,Z1019,Z1019⟩,⟨Z1755,Z5618,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z6502,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z376,Z3843,(R (R Z7426 u16 16) u80 80),Z376⟩,⟨Z1209,Z4943,Z1209,Z1209⟩,⟨Z1942,Z6036,Z1942,Z1942⟩,⟨(R (R Z2785 u86 86) u126 126),Z6678,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R u15 Z529 15),Z4080,Z7520,(R u15 Z529 15)⟩,⟨Z1406,Z5129,Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6196,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3031 124),Z6825,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z7150,Z88⟩,⟨Z936,Z4398,Z7744,Z936⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z5463 u22 22) u86 86),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u45 Z2338 45),Z6390,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z249,Z3671,Z7338,Z249⟩,⟨Z1035,Z4738,Z1035,Z1035⟩,⟨Z1815,Z5712,Z1815,Z1815⟩,⟨(R u113 Z2558 113),Z6546,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3878,(R (R Z7444 u16 16) u80 80),(R Z403 u80 80)⟩,⟨(R (R Z1253 u86 86) u120 120),Z4978,(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z1969,Z6080,Z1969,Z1969⟩,⟨(R Z2839 u103 103),Z6753,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z565,(R (R Z4132 u22 22) u86 86),Z7575,Z565⟩,⟨Z1427,(R (R Z5317 u22 22) u86 86),Z1427,Z1427⟩,⟨(R u108 Z2177 108),(R (R Z6234 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3087 124),Z6858,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3467,(R (R Z7193 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z979,Z4450,(R Z7786 u64 64),Z979⟩,⟨(R (R Z1631 u16 16) u64 64),Z5509,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6432,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩⟩,⟨⟨(R Z296 u86 86),Z3733,(R Z7376 u64 64),(R Z296 u86 86)⟩,⟨Z1151,(R (R Z4800 u22 22) u86 86),Z1151,Z1151⟩,⟨(R u108 Z1846 108),Z5958,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2612 113),Z6582,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z470,(R (R Z3992 u22 22) u86 86),(R (R Z7465 u16 16) u80 80),Z470⟩,⟨Z1333,Z5011,Z1333,Z1333⟩,⟨(R (R u39 Z2001 39) u47 47),(R (R Z6112 u16 16) u80 80),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u49 Z2901 49),(R Z6778 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u108 Z606 108),Z4168,Z7641,(R u108 Z606 108)⟩,⟨Z1450,Z5352,Z1450,Z1450⟩,⟨(R u108 Z2225 108),Z6272,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R Z6936 u16 16) u80 80),(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3300,(R (R Z7071 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z4318 u22 22) u86 86),Z7678,(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1489 93),(R (R Z5419 u22 22) u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6316 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩⟩,⟨⟨Z172,Z3575,Z7278,Z172⟩,⟨Z1002,Z4532,Z1002,Z1002⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2513 113),Z6476,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3797,(R (R Z7413 u16 16) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1192,Z4884,Z1192,Z1192⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6006,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2720 113),(R Z6628 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z508,(R (R Z4061 u22 22) u86 86),Z7496,Z508⟩,⟨Z1381,(R (R Z5092 u22 22) u86 86),Z1381,Z1381⟩,⟨Z2069,Z6162,Z2069,Z2069⟩,⟨Z2999,Z6806,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7091,(R u1 Z44 1)⟩,⟨(R Z905 u22 22),(R (R Z4346 u22 22) u86 86),Z7718,(R Z905 u22 22)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5443 u22 22) u86 86),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2325 109),Z6352,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3620,Z7307,Z191⟩,⟨Z1023,Z4651,Z1023,Z1023⟩,⟨Z1762,Z5642,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z6516,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z382,Z3852,(R (R Z7431 u16 16) u80 80),Z382⟩,⟨(R u56 Z1219 56),(R (R Z4954 u22 22) u86 86),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1948,(R (R Z6044 u16 16) u80 80),Z1948,Z1948⟩,⟨(R u56 (R u39 Z2795 39) 56),Z6694,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨Z541,Z4088,Z7533,Z541⟩,⟨Z1410,Z5143,Z1410,Z1410⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨Z3038,Z6831,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3433,Z7163,(R u1 Z92 1)⟩,⟨Z953,Z4424,Z7757,Z953⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5468 u22 22) u86 86),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u109 Z2359 109),Z6404,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z265,Z3680,Z7345,Z265⟩,⟨Z1039,Z4744,Z1039,Z1039⟩,⟨Z1821,Z5724,Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z6554,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3882,(R (R Z7451 u16 16) u80 80),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z4982,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1974,Z6088,Z1974,Z1974⟩,⟨(R u56 Z2846 56),Z6758,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z579,Z4142,Z7582,Z579⟩,⟨(R Z1438 u60 60),(R (R Z5322 u22 22) u86 86),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨Z2204,Z6244,Z2204,Z2204⟩,⟨(R u124 Z3091 124),Z6869,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3493,(R (R Z7199 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z985,Z4475,Z7803,Z985⟩,⟨Z1641,Z5516,Z1641,Z1641⟩,⟨(R u108 Z2472 108),Z6440,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z300,Z3739,(R Z7394 u64 64),Z300⟩,⟨Z1158,(R (R Z4804 u22 22) u86 86),Z1158,Z1158⟩,⟨Z1850,(R (R Z5970 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6590,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z476,Z4002,(R (R Z7475 u16 16) u80 80),Z476⟩,⟨Z1347,Z5022,Z1347,Z1347⟩,⟨(R u39 Z2032 39),Z6122,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2933 113),(R (R Z6782 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4258,Z7646,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u124 Z1454 124),Z5357,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u108 Z2269 108),Z6282,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6943 u16 16) u80 80),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3237 u47 47) u61 61),Z7010,(R u1 Z10 1)⟩,⟨Z689,Z4270,Z7654,Z689⟩,⟨(R u124 Z1459 124),Z5373,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u108 Z2275 108),(R (R Z6294 u16 16) u80 80),(R u108 Z2275 108),(R u108 Z2275 108)⟩⟩,⟨⟨Z148,Z3501,Z7240,Z148⟩,⟨Z991,Z4490,Z7808,Z991⟩,⟨(R Z1653 u80 80),Z5526,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2492 49),Z6450,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R (R Z7401 u16 16) u80 80),(R u15 Z314 15)⟩,⟨Z1172,Z4814,Z1172,Z1172⟩,⟨(R u108 Z1855 108),Z5980,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2652 u60 60),(R Z6600 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z491,Z4012,(R (R Z7481 u16 16) u80 80),Z491⟩,⟨Z1355,Z5050,Z1355,Z1355⟩,⟨(R u39 Z2037 39),Z6132,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u62 Z2953 62),(R (R Z6788 u16 16) u80 80),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3319,(R (R Z7077 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z830,(R (R Z4326 u22 22) u86 86),Z7688,Z830⟩,⟨(R u93 Z1494 93),(R (R Z5425 u22 22) u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2313 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z179,Z3589,(R (R Z7294 u16 16) u80 80),Z179⟩,⟨Z1007,Z4564,Z1007,Z1007⟩,⟨Z1723,Z5588,Z1723,Z1723⟩,⟨(R u113 Z2518 113),Z6488,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z359,Z3827,(R (R Z7419 u16 16) u80 80),Z359⟩,⟨Z1198,Z4911,Z1198,Z1198⟩,⟨(R Z1920 u103 103),Z6016,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6662,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u15 Z513 15),Z4070,Z7506,(R u15 Z513 15)⟩,⟨Z1391,(R (R Z5101 u22 22) u86 86),Z1391,Z1391⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z6176 u16 16) u80 80),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3019,(R Z6817 u64 64),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7099,(R u65 Z65 65)⟩,⟨Z925,(R (R Z4366 u22 22) u86 86),(R Z7729 u64 64),Z925⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R Z5449 u22 22) u86 86),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u45 Z2331 45),Z6366,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,Z7315,(R u1 Z201 1)⟩,⟨Z1028,Z4676,Z1028,Z1028⟩,⟨Z1774,Z5666,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6528,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z391,Z3866,(R (R Z7436 u16 16) u80 80),Z391⟩,⟨Z1235,(R (R Z4960 u22 22) u86 86),Z1235,Z1235⟩,⟨Z1957,Z6060,Z1957,Z1957⟩,⟨Z2828,(R Z6712 u64 64),Z2828,Z2828⟩⟩,⟨⟨Z558,Z4100,Z7553,Z558⟩,⟨Z1415,Z5160,Z1415,Z1415⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨(R u124 Z3079 124),Z6843,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3456,Z7182,(R u1 Z103 1)⟩,⟨Z960,Z4431,Z7771,Z960⟩,⟨(R u93 Z1592 93),(R (R Z5480 u22 22) u86 86),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),Z6414,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z282,Z3707,(R Z7361 u64 64),Z282⟩,⟨(R u29 Z1057 29),Z4785,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z5746,Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z6564,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3919,(R (R Z7457 u16 16) u80 80),(R u65 Z446 65)⟩,⟨Z1307,Z4992,Z1307,Z1307⟩,⟨(R u39 Z1987 39),(R Z6098 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u56 Z2856 56),(R (R Z6764 u16 16) u80 80),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z593,Z4152,Z7618,Z593⟩,⟨(R u124 Z1443 124),Z5333,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R (R Z2212 u44 44) u47 47),Z6254,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u124 Z3096 124),(R Z6880 u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3258,Z7054,(R u65 Z20 65)⟩,⟨Z717,Z4280,Z7661,Z717⟩,⟨(R u29 Z1474 29),Z5381,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R Z6302 u16 16) u80 80),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩⟩,⟨⟨Z161,Z3512,Z7251,Z161⟩,⟨Z995,Z4511,(R Z7836 u64 64),Z995⟩,⟨(R Z1657 u80 80),Z5536,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2506 113),Z6458,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z3764,(R (R Z7406 u16 16) u80 80),Z329⟩,⟨Z1178,Z4821,Z1178,Z1178⟩,⟨(R u108 Z1859 108),Z5988,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u124 Z2669 124),Z6612,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z498,Z4047,(R (R Z7486 u16 16) u80 80),Z498⟩,⟨Z1359,Z5079,Z1359,Z1359⟩,⟨(R u56 Z2042 56),Z6140,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R Z2970 u60 60),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3325,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4332 u22 22) u86 86),Z7699,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1498 93),(R (R Z5432 u22 22) u86 86),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2318 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z184,Z3613,(R (R Z7298 u16 16) u80 80),Z184⟩,⟨Z1016,Z4588,Z1016,Z1016⟩,⟨Z1736,Z5603,Z1736,Z1736⟩,⟨(R u49 Z2523 49),Z6496,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z366,Z3837,(R (R Z7423 u16 16) u80 80),Z366⟩,⟨Z1206,Z4939,Z1206,Z1206⟩,⟨Z1936,Z6030,Z1936,Z1936⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z6672 u64 64),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z524 15),Z4075,Z7513,(R u15 Z524 15)⟩,⟨Z1395,Z5117,Z1395,Z1395⟩,⟨(R u45 Z2095 45),Z6184,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3028 124),Z6821,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3395,Z7126,(R u65 Z69 65)⟩,⟨(R Z932 u86 86),Z4378,(R Z7740 u64 64),(R Z932 u86 86)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R (R Z5457 u22 22) u86 86),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6384,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3649,Z7323,(R u65 Z233 65)⟩,⟨Z1032,Z4733,Z1032,Z1032⟩,⟨(R Z1812 u103 103),Z5693,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2555 113),Z6536,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3875,(R (R Z7441 u16 16) u80 80),(R Z400 u80 80)⟩,⟨(R (R Z1250 u86 86) u120 120),Z4969,(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z1965,Z6070,Z1965,Z1965⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6733 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z562,Z4120,Z7567,Z562⟩,⟨Z1421,(R (R Z5314 u22 22) u86 86),Z1421,Z1421⟩,⟨(R u108 Z2166 108),Z6228,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6851,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3463,(R (R Z7190 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z969,Z4446,Z7782,Z969⟩,⟨(R Z1628 u64 64),(R (R Z5494 u22 22) u86 86),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z6426,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z291,Z3718,(R Z7369 u64 64),Z291⟩,⟨(R Z1091 u86 86),Z4790,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨(R Z1840 u44 44),Z5856,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2603 113),Z6572,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z460,(R (R Z3989 u22 22) u86 86),(R (R Z7462 u16 16) u80 80),Z460⟩,⟨Z1323,Z5003,Z1323,Z1323⟩,⟨(R u39 Z1996 39),Z6106,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6771,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u108 Z600 108),Z4163,Z7634,(R u108 Z600 108)⟩,⟨Z1447,Z5343,Z1447,Z1447⟩,⟨(R u108 Z2222 108),Z6262,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6932 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3263,(R (R Z7068 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R Z721 u80 80),(R (R Z4314 u22 22) u86 86),Z7673,(R Z721 u80 80)⟩,⟨(R u93 Z1486 93),Z5398,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z6310 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩⟩,⟨⟨Z165,Z3543,Z7266,Z165⟩,⟨Z999,Z4527,Z999,Z999⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5546,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2510 113),Z6470,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z349 u103 103),Z3774,(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z349 u103 103)⟩,⟨Z1183,Z4837,Z1183,Z1183⟩,⟨Z1863,Z5996,Z1863,Z1863⟩,⟨(R u113 Z2708 113),Z6620,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z504,Z4052,Z7490,Z504⟩,⟨Z1369,(R (R Z5089 u22 22) u86 86),Z1369,Z1369⟩,⟨(R u56 Z2047 56),Z6152,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z2987 124),Z6800,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3333,Z7085,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4342 u22 22) u86 86),Z7707,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1503 29),(R (R Z5437 u22 22) u86 86),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2322 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z188,Z3617,(R (R Z7303 u16 16) u80 80),Z188⟩,⟨Z1020,Z4600,Z1020,Z1020⟩,⟨Z1759,Z5619,Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z6504,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3847,(R (R Z7428 u16 16) u80 80),(R Z378 u16 16)⟩,⟨(R u56 Z1210 56),Z4947,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1943,Z6038,Z1943,Z1943⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z6680,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z530 15),Z4083,(R Z7521 u64 64),(R u15 Z530 15)⟩,⟨Z1407,Z5133,Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z6198,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3032 124),(R Z6828 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R Z7151 u64 64),(R u1 Z89 1)⟩,⟨Z941,Z4418,Z7746,Z941⟩,⟨(R u29 Z1566 29),(R (R Z5464 u22 22) u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6392,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z256,Z3672,Z7341,Z256⟩,⟨Z1036,Z4739,Z1036,Z1036⟩,⟨(R Z1817 u103 103),Z5718,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2574,Z6548,Z2574,Z2574⟩⟩,⟨⟨(R Z404 u80 80),Z3879,(R (R Z7445 u16 16) u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),Z4979,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,Z6082,Z1971,Z1971⟩,⟨(R u56 Z2841 56),Z6754,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z567,Z4136,Z7576,Z567⟩,⟨Z1430,(R (R Z5318 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2182,(R (R Z6236 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u124 (R u108 Z3088 108) 124),Z6859,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3488,(R (R Z7194 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z980,Z4452,(R Z7790 u64 64),Z980⟩,⟨(R (R Z1632 u16 16) u64 64),Z5510,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z6434,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z297 u86 86),Z3735,Z7383,(R Z297 u86 86)⟩,⟨Z1153,(R (R Z4801 u22 22) u86 86),Z1153,Z1153⟩,⟨Z1847,Z5960,Z1847,Z1847⟩,⟨(R u113 Z2613 113),Z6584,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z471,Z3994,(R (R Z7466 u16 16) u80 80),Z471⟩,⟨Z1335,Z5014,Z1335,Z1335⟩,⟨(R (R u39 Z2002 39) u47 47),Z6114,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R Z2916 u61 61),(R (R Z6779 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4253 u22 22) u86 86),(R Z7642 u64 64),(R u108 Z607 108)⟩,⟨Z1451,Z5353,Z1451,Z1451⟩,⟨Z2231,Z6276,Z2231,Z2231⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6937 u16 16) u80 80),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u124 Z3309 124),(R (R Z7072 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),(R (R Z4320 u22 22) u86 86),(R Z7681 u64 64),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1490 93),(R (R Z5420 u22 22) u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6318 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩⟩,⟨⟨Z173,Z3581,Z7280,Z173⟩,⟨Z1003,Z4533,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5567,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2514 113),Z6478,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z353,Z3799,(R (R Z7414 u16 16) u80 80),Z353⟩,⟨Z1193,Z4897,Z1193,Z1193⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6008,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2731,Z6654,Z2731,Z2731⟩⟩,⟨⟨Z509,(R (R Z4062 u22 22) u86 86),Z7497,Z509⟩,⟨Z1383,(R (R Z5093 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2071,Z6164,Z2071,Z2071⟩,⟨Z3011,Z6807,Z3011,Z3011⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,Z7092,(R u1 Z45 1)⟩,⟨(R Z906 u22 22),(R (R Z4349 u22 22) u86 86),Z7719,(R Z906 u22 22)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5444 u22 22) u86 86),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2326 109),Z6354,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z192,Z3632,Z7309,Z192⟩,⟨Z1024,Z4652,Z1024,Z1024⟩,⟨Z1763,Z5646,Z1763,Z1763⟩,⟨(R u49 Z2531 49),Z6518,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z383,Z3854,(R (R Z7432 u16 16) u80 80),Z383⟩,⟨(R u56 Z1220 56),(R (R Z4955 u22 22) u86 86),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1950,Z6046,Z1950,Z1950⟩,⟨(R u56 Z2796 56),Z6696,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z542,Z4094,Z7534,Z542⟩,⟨Z1411,Z5147,Z1411,Z1411⟩,⟨Z2144,Z6210,Z2144,Z2144⟩,⟨Z3041,Z6833,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3434,(R Z7166 u64 64),(R u1 Z99 1)⟩,⟨Z954,Z4426,(R Z7758 u64 64),Z954⟩,⟨(R u93 Z1580 93),(R (R Z5472 u22 22) u86 86),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2360 109),Z6406,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z270 u22 22),Z3682,(R Z7352 u64 64),(R Z270 u22 22)⟩,⟨Z1040,(R (R Z4753 u22 22) u86 86),Z1040,Z1040⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z6556,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3883,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z421 1)⟩,⟨(R u93 Z1292 93),Z4985,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1975,Z6090,Z1975,Z1975⟩,⟨(R u56 Z2847 56),Z6760,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z586 u16 16),Z4144,Z7583,(R Z586 u16 16)⟩,⟨(R Z1439 u60 60),(R (R Z5326 u22 22) u86 86),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2205,Z6246,Z2205,Z2205⟩,⟨(R u124 (R u108 Z3092 108) 124),Z6871,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨Z139,Z3495,(R (R Z7200 u16 16) u80 80),Z139⟩,⟨Z986,Z4476,Z7804,Z986⟩,⟨Z1643,Z5520,Z1643,Z1643⟩,⟨(R u108 Z2473 108),Z6442,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u15 Z305 15),Z3741,(R Z7396 u64 64),(R u15 Z305 15)⟩,⟨Z1160,(R (R Z4806 u22 22) u86 86),Z1160,Z1160⟩,⟨Z1851,(R (R Z5972 u16 16) u80 80),Z1851,Z1851⟩,⟨(R u113 Z2617 113),Z6592,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z478,Z4003,(R (R Z7477 u16 16) u80 80),Z478⟩,⟨Z1348,Z5023,Z1348,Z1348⟩,⟨(R u56 (R u39 Z2033 39) 56),Z6124,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u113 Z2934 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4262,Z7647,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u124 Z1455 124),Z5358,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u108 Z2270 108),Z6284,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3211,(R (R Z6944 u16 16) u80 80),Z3211,Z3211⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36895 ok36895)
