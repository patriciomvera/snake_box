import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s34969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375425) (lf 972868784883105830) (lf 57349)) (node (lf 15772000427) (lf 11543412780) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125705) (lf 8265042163909842763828) (lf 119310502125705) (lf 119310502125705)) (node (lf 991333) (lf 107762542051396) (lf 991333) (lf 991333))) (node (node (lf 1122313) (lf 3342697) (lf 1153040265150922822) (lf 1122313)) (node (lf 8929043885775664726162) (lf 14362001486) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 1144024264971288648) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 666607514862911496) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161436819) (lf 1335374) (lf 14161436819) (lf 14161436819)) (node (lf 516123) (lf 8265060166213724373022) (lf 516123) (lf 516123)) (node (lf 1117015867454570696) (lf 972852292208517128) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1693419988264583256) (lf 6051198666989325418510) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1351843) (lf 107214463991860) (lf 1351843) (lf 1351843)) (node (lf 17248559293) (lf 8264925065921484406828) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457348688) (lf 1130537656821645332) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1157564758855778496) (lf 1153051256911921172) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1597579) (lf 3260743) (lf 1153052357631524902) (lf 1597579)) (node (lf 130304812884133) (lf 138550143057966) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679437) (lf 864791189248278582) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 972886377069330459) (lf 1941613) (lf 1941613))) (node (node (lf 13624270987) (lf 3424633) (lf 1153052360986968152) (lf 13624270987)) (node (lf 12148056213) (lf 139653010145376) (lf 12148056213) (lf 12148056213)) (node (lf 48934106488855) (lf 9298167931624653324364) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104933028069) (lf 74772159791112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 16912769148) (lf 5838659603) (lf 5838659603)) (node (lf 2056363) (lf 9372062969021915398174) (lf 2056363) (lf 2056363)) (node (lf 679963) (lf 738675560435449868) (lf 679963) (lf 679963)) (node (lf 2072827) (lf 1153012773601722382) (lf 2072827) (lf 2072827))) (node (node (lf 125905692565637) (lf 117653516173379) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943859833552900) (lf 8265060173910305767468) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925349) (lf 90170355744804) (lf 1925349) (lf 1925349)) (node (lf 3211529) (lf 1071939182068629526) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3391829) (lf 129749620490288) (lf 10000343173)) (node (lf 91277957943850287122169870) (lf 12214452278) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990904631520952460) (lf 9371954895824997842998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298226494919463764140) (lf 138004682096720) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891447050372) (lf 3441023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819292327) (lf 6715389548831227346974) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415255) (lf 1117010363385823316) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826975260727) (lf 1153040260990173192) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 963870385950048390) (lf 878296496611885096) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1135012671898681516) (lf 819747496795750440) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 9224371956932425629850) (lf 1130537656284774412) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445872513900345131196) (lf 1153052356020912142) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 127005338443943) (lf 100066161770526) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 864786791201767470) (lf 127008023060679) (lf 127008023060679)) (node (lf 958565) (lf 137999850012710) (lf 958565) (lf 958565)) (node (lf 3490079) (lf 7969741127546529169444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 140753998102576) (lf 2617368583)) (node (lf 35737416622121) (lf 112163608428616) (lf 35737416622121) (lf 35737416622121)) (node (lf 44535523156041) (lf 1116998268757901376) (lf 44535523156041) (lf 44535523156041)) (node (lf 909421) (lf 1071986464089030764) (lf 909421) (lf 909421))) (node (node (lf 11745353871) (lf 12080930868) (lf 11745353871) (lf 11745353871)) (node (lf 12953493673) (lf 8264952079822667284510) (lf 12953493673) (lf 12953493673)) (node (lf 66526963769431) (lf 698139315229851656) (lf 66526963769431) (lf 66526963769431)) (node (lf 135805995245751) (lf 747674509326467084) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960965571011592206) (lf 878307491996762156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819292335) (lf 9150503887250951602216) (lf 12819292335) (lf 12819292335)) (node (lf 6510338079) (lf 1071941932995690510) (lf 6510338079) (lf 6510338079)) (node (lf 9445881521099733975230) (lf 1098959680723877908) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26940786647049) (lf 109962437656616) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120453641) (lf 1008901980485697582) (lf 44535120453641) (lf 44535120453641)) (node (lf 909415) (lf 118757658394672) (lf 909415) (lf 909415)) (node (lf 3457327) (lf 7969885242734605287460) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155659) (lf 3506497) (lf 1107976775717486630) (lf 155659)) (node (lf 8633859947400709554314) (lf 138550008840236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 110514207752328) (lf 8265060178308352278580) (lf 110514207752328) (lf 110514207752328)) (node (lf 598057) (lf 1130533261996294212) (lf 598057) (lf 598057))) (node (node (lf 13490004103) (lf 3285391) (lf 1071975465952673872) (lf 13490004103)) (node (lf 64324987297813) (lf 17046683726) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327403610181) (lf 9371954905720602493000) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306159701) (lf 675614716265152520) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5704425491) (lf 688195) (lf 5704425491) (lf 5704425491)) (node (lf 1564861) (lf 963857187447881758) (lf 1564861) (lf 1564861)) (node (lf 1117015867454570696) (lf 1130533257969762312) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 17249018103) (lf 675618014800035854) (lf 17249018103) (lf 17249018103))) (node (node (lf 1351717) (lf 918841539252813888) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 7896017206044386557996) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 747682760361295894) (lf 15101321433) (lf 15101321433)) (node (lf 3195139) (lf 7231862349700968775702) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1062957271447273520) (lf 1089541)) (node (lf 1062944631225090188) (lf 109963242962996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 900819986267308086) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 1071965573368102982) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 42334217674763) (lf 3187075) (lf 42334217674763) (lf 42334217674763)) (node (lf 9002857884217955877012) (lf 6346436652957855711262) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426780905495) (lf 136347495596110) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863588) (lf 1098953083654111240) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 17046683715) (lf 5838921751) (lf 5838921751)) (node (lf 4362575925) (lf 774711500521963560) (lf 4362575925) (lf 4362575925)) (node (lf 1810635) (lf 85221546786828) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1107963581577953294) (lf 2072701) (lf 2072701))) (node (node (lf 8412490009117514285188) (lf 117660831105108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311429) (lf 1135001672419491884) (lf 125907840311429) (lf 125907840311429)) (node (lf 1925351) (lf 1130512369127571492) (lf 1925351) (lf 1925351)) (node (lf 3195149) (lf 882787995705966614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3359063) (lf 17180524592) (lf 11074117765)) (node (lf 105015105872015) (lf 136351656640566) (lf 105015105872015) (lf 105015105872015)) (node (lf 1062970472097415308) (lf 918839882334961728) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523735087) (lf 138005219033168) (lf 8523735087) (lf 8523735087))) (node (node (lf 43433863536651) (lf 10940039198) (lf 43433863536651) (lf 43433863536651)) (node (lf 16577388711) (lf 7084333437505344225310) (lf 16577388711) (lf 16577388711)) (node (lf 122609976533143) (lf 1144050653250650196) (lf 122609976533143) (lf 122609976533143)) (node (lf 113039213253971786519461942) (lf 1153056753664835592) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 5972877321) (lf 900812289282998307) (lf 5972877321) (lf 5972877321)) (node (lf 4362592287) (lf 864783492666884136) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 698140415144149006) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 1153003977911222292) (lf 2089087) (lf 2089087))) (node (node (lf 6715398561535624495238) (lf 10603839518) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1035945575462789314) (lf 9371810776238875213870) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315693605) (lf 1098969578946330662) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 891802890870849572) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 972885277557784644) (lf 4765048839)) (node (lf 3288703017) (lf 123158724870216) (lf 3288703017) (lf 3288703017)) (node (lf 5436465225) (lf 9150548936441364922432) (lf 5436465225) (lf 5436465225)) (node (lf 909361) (lf 1099009161364930670) (lf 909361) (lf 909361))) (node (node (lf 9597722761) (lf 12215148598) (lf 9597722761) (lf 9597722761)) (node (lf 105565331554472) (lf 7527091324072197799966) (lf 105565331554472) (lf 105565331554472)) (node (lf 66526963769429) (lf 747682759421771784) (lf 66526963769429) (lf 66526963769429)) (node (lf 135805189939383) (lf 140746883989516) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546511) (lf 1116987276527599660) (lf 10671546511) (lf 10671546511)) (node (lf 17114325167) (lf 1144006672785195048) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 698140415546802196) (lf 8523604047) (lf 8523604047)) (node (lf 141304359002337) (lf 882786896194338836) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 11342766245) (lf 117659019165736) (lf 11342766245) (lf 11342766245)) (node (lf 48933703852101) (lf 9150548926545760272430) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449927751) (lf 138004547862576) (lf 7449927751) (lf 7449927751)) (node (lf 3375413) (lf 1062939679261327396) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 891803991053746214) (lf 1204357)) (node (lf 59926672416805) (lf 105564793733166) (lf 59926672416805) (lf 59926672416805)) (node (lf 1663051) (lf 1135006070466002996) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261412394) (lf 1130537660042870852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13490266249) (lf 3482023) (lf 1071986461069115472) (lf 13490266249)) (node (lf 11363716799950764670996) (lf 16912449620) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135043605) (lf 1008918473160114252) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305913909) (lf 7969732104954111623176) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966046916740) (lf 14362894422) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056381) (lf 1116979577060229150) (lf 2056381) (lf 2056381)) (node (lf 761931) (lf 1130537656016338952) (lf 761931) (lf 761931)) (node (lf 16712114393) (lf 7305649321597894688782) (lf 16712114393) (lf 16712114393))) (node (node (lf 88255274414891845003001860) (lf 109962102161480) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630403) (lf 819749695416352812) (lf 1630403) (lf 1630403)) (node (lf 17248821469) (lf 891797948437413910) (lf 17248821469) (lf 17248821469)) (node (lf 3326211) (lf 9076536757075279380502) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3457359) (lf 108857020432432) (lf 4630585349)) (node (lf 1433647) (lf 117659824472116) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 8265060179407863906358) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 140750777180230) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9887797121270128132100) (lf 3416479) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11437260579116744491030) (lf 7379454321087469649950) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 103367511432038939215052822) (lf 1117010363385823310) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 7969876220142187741192) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 118209782145171) (lf 878296495940796446) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389107765) (lf 7379481348182792060968) (lf 8389107765) (lf 8389107765)) (node (lf 1827019) (lf 85221547048972) (lf 1827019) (lf 1827019)) (node (lf 14020088513050138345532) (lf 891790796914212878) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 30239724216359) (lf 138549404860500) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 8264952088618760306734) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990891) (lf 1130533259848810532) (lf 1990891) (lf 1990891)) (node (lf 3244303) (lf 1071939182068891670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3539287) (lf 1108004263508508720) (lf 13221798021)) (node (lf 1071961176664260774) (lf 112163071557696) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028331806735) (lf 105558754050112) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 17181925456) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448981879698046982) (lf 11274838056) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 135801968320663) (lf 7895990176750040891422) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061571222) (lf 9372062999808240975958) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905775538391) (lf 666609716033650700) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 153937533632520) (lf 1116985077504344104) (lf 153937533632520) (lf 153937533632520)) (node (lf 8523341879) (lf 9371810772940340330536) (lf 8523341879) (lf 8523341879)) (node (lf 15101305037) (lf 137998239137806) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 738671708118220820) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 8486322024707295297670) (lf 136350046027806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 9371846805035894243374) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 107762541953072) (lf 16443613413) (lf 16443613413)) (node (lf 3211559) (lf 1071946878650023972) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355786375) (lf 3539297) (lf 1153040265016705092) (lf 13355786375)) (node (lf 1466419) (lf 13690847308) (lf 1466419) (lf 1466419)) (node (lf 6510223437) (lf 918844280381472840) (lf 6510223437) (lf 6510223437)) (node (lf 7315529777) (lf 140753461534830) (lf 7315529777) (lf 7315529777))) (node (node (lf 9530605704) (lf 12886237248) (lf 9530605704) (lf 9530605704)) (node (lf 136352328220840) (lf 9297978755151535980574) (lf 136352328220840) (lf 136352328220840)) (node (lf 6510288969) (lf 882780298318929928) (lf 6510288969) (lf 6510288969)) (node (lf 9150697582724241866934) (lf 8707754992490189996044) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 122608365592727) (lf 864786796906020910) (lf 122608365592727) (lf 122608365592727)) (node (lf 1441187619047702576) (lf 1134999473396285480) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 17114603743) (lf 882790749048438804) (lf 17114603743) (lf 17114603743)) (node (lf 141304358772929) (lf 891794095449096212) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 92919873962120) (lf 139649252048936) (lf 92919873962120) (lf 92919873962120)) (node (lf 48933166948361) (lf 7379517383576880857140) (lf 48933166948361) (lf 48933166948361)) (node (lf 6912794663) (lf 138005084799024) (lf 6912794663) (lf 6912794663)) (node (lf 3359031) (lf 140748494864420) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 140748629082150) (lf 1204359)) (node (lf 90673421238059478307651620) (lf 11677630510) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15772262603) (lf 9298122882434240004148) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 140750642700356) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 3252619) (lf 140753863868496) (lf 9597722763)) (node (lf 134702322573477) (lf 138552827412566) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 963882476215369804) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 112434528969722038816768052) (lf 7969741112153366380552) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 98966046916740) (lf 15033983072) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056383) (lf 9371909846634584522782) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 698136016963354636) (lf 1007711) (lf 1007711)) (node (lf 1024123) (lf 747675606690611214) (lf 1024123) (lf 1024123))) (node (node (lf 125905692598437) (lf 1117002671837872200) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 7896071249239915102252) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 1098963531296833558) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 882787994900496406) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 1098987168514752560) (lf 2483200005)) (node (lf 61026184060943) (lf 139650057355316) (lf 61026184060943) (lf 61026184060943)) (node (lf 130306960629957) (lf 1135007169977679926) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930598604) (lf 138003205521488) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 11437512784544503480342) (lf 9150341752166807830558) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653084887) (lf 1135030259721961550) (lf 135804653084887) (lf 135804653084887)) (node (lf 69827109511223) (lf 1153030365385375752) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145159) (lf 1116982328389730334) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980123837) (lf 8264925063722461151272) (lf 16980123837) (lf 16980123837)) (node (lf 2056403) (lf 1062934733606715404) (lf 2056403) (lf 2056403)) (node (lf 141304224719037) (lf 140747018469390) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88859811120682653817520134) (lf 92369580261406) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768226848834) (lf 819750795330633774) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990819) (lf 137999849750566) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 1153040261929697302) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1543577607) (lf 3391835) (lf 140753326932016) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 123158187999296) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929465414) (lf 1135012667535769664) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877742) (lf 1071975468972752984) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10671480971) (lf 13087637548) (lf 10671480971) (lf 10671480971)) (node (lf 16711606453) (lf 7084360459103108497438) (lf 16711606453) (lf 16711606453)) (node (lf 1777753) (lf 130852286586990) (lf 1777753) (lf 1777753)) (node (lf 136905775440087) (lf 7305649320498383061004) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 878297596391964716) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 7896107275837910876200) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 85221681266702) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 81369229557780) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 2751782949) (lf 95668786282536) (lf 2751782949) (lf 2751782949)) (node (lf 4899528773) (lf 9150503890549486485550) (lf 4899528773) (lf 4899528773)) (node (lf 16443547813) (lf 5369102363) (lf 16443547813) (lf 16443547813)) (node (lf 3375405) (lf 7305793448880598712356) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3342691) (lf 1071965570347958342) (lf 11208417415)) (node (lf 16308936883) (lf 136353133035596) (lf 16308936883) (lf 16308936883)) (node (lf 5839167571) (lf 1144024264971239496) (lf 5839167571) (lf 5839167571)) (node (lf 7986913395) (lf 140754334679156) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013707411) (lf 13423370312) (lf 12013707411) (lf 12013707411)) (node (lf 499739) (lf 8265006123018195828766) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 891797947497889800) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147509) (lf 140746884251660) (lf 8121147509) (lf 8121147509))) (node (node (lf 1843393) (lf 1116988376039227438) (lf 1843393) (lf 1843393)) (node (lf 175926223011888) (lf 9150593959243499175976) (lf 175926223011888) (lf 175926223011888)) (node (lf 1843297) (lf 137998642053140) (lf 1843297) (lf 1843297)) (node (lf 141303956119745) (lf 1098959680724140052) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 7181017131) (lf 105564659515436) (lf 7181017131) (lf 7181017131)) (node (lf 5436416009) (lf 864790090139303988) (lf 5436416009) (lf 5436416009)) (node (lf 16577781959) (lf 17181925424) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 1153051257985663012) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 90117) (lf 3408193) (lf 1062940778772693030) (lf 90117)) (node (lf 11745452171) (lf 117659287601196) (lf 11745452171) (lf 11745452171)) (node (lf 119310502109321) (lf 9298059832039456702516) (lf 119310502109321) (lf 119310502109321)) (node (lf 827433) (lf 138001863278660) (lf 827433) (lf 827433))) (node (node (lf 4899282953) (lf 3359083) (lf 1153051260267364422) (lf 4899282953)) (node (lf 1482805) (lf 15033172046) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 8265105225299742343240) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 666607517010395144) (lf 16577880243) (lf 16577880243))) (node (node (lf 7748434236364146507923) (lf 639043) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1007679) (lf 9298077834343338311710) (lf 1007679) (lf 1007679)) (node (lf 123159866687688) (lf 972862740790706184) (lf 123159866687688) (lf 123159866687688)) (node (lf 141303956300021) (lf 666610815545278478) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 1368227) (lf 1116991674574110772) (lf 1368227) (lf 1368227)) (node (lf 17248559293) (lf 6715425585324827770924) (lf 17248559293) (lf 17248559293)) (node (lf 1585320401457315920) (lf 140747891441684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1157563659344150720) (lf 1153055654958497812) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1335443) (lf 3293511) (lf 891820483057057840) (lf 1335443)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710789) (lf 864791189650931766) (lf 59928551710789) (lf 59928551710789)) (node (lf 8389501005) (lf 972886381565771846) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 3449251) (lf 1153055659521900632) (lf 13624500363)) (node (lf 16443154597) (lf 138555109113976) (lf 16443154597) (lf 16443154597)) (node (lf 65426915254295) (lf 9371954907919625748556) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104933028021) (lf 972852292208689160) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 3691241495) (lf 16912449603) (lf 3691241495) (lf 3691241495)) (node (lf 2056347) (lf 6420241649148895789096) (lf 2056347) (lf 2056347)) (node (lf 104576584825608356753915930) (lf 1130493675819008012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 78070694674446) (lf 2089211) (lf 2089211))) (node (node (lf 125906229436549) (lf 117660831105102) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840344261) (lf 9150503889449974857772) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 137999715532836) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1107967979624464406) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3424597) (lf 130849266335792) (lf 11074084997)) (node (lf 96218744414351) (lf 12214501430) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062962225558880396) (lf 900825483825446976) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1135037413527748780) (lf 134150821412944) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 12819292311) (lf 7084324430306089467934) (lf 12819292311) (lf 12819292311)) (node (lf 135804116164807) (lf 1117015860944044116) (lf 135804116164807) (lf 135804116164807)) (node (lf 65428660084791) (lf 1153051256106614792) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 963870386419851398) (lf 783718705078321192) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 1810525) (lf 1107970729880502284) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345000124) (lf 675621311187435540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 100617059360903) (lf 105563719991326) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 7896071250339426730030) (lf 118210990497927) (lf 118210990497927)) (node (lf 827461) (lf 972868789379727398) (lf 827461) (lf 827461)) (node (lf 3522847) (lf 9002758795676143108132) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 891820483728162884) (lf 4764852231)) (node (lf 3288719401) (lf 13422411848) (lf 3288719401) (lf 3288719401)) (node (lf 53331750412365) (lf 1135012667535818816) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 1130534364192292972) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938911371) (lf 12080144436) (lf 96217938911371) (lf 96217938911371)) (node (lf 16711688373) (lf 9150395795362336374814) (lf 16711688373) (lf 16711688373)) (node (lf 6510288983) (lf 698140414741495816) (lf 6510288983) (lf 6510288983)) (node (lf 140204310323415) (lf 891789696731316236) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777399830) (lf 900814494413422636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12819292319) (lf 9298077839840896450600) (lf 12819292319) (lf 12819292319)) (node (lf 6376054863) (lf 1130534357884059662) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099197104318) (lf 1107966880112836628) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3288670245) (lf 112161460944936) (lf 3288670245) (lf 3288670245)) (node (lf 5973286983) (lf 1116988373153202222) (lf 5973286983) (lf 5973286983)) (node (lf 974951) (lf 118755510911024) (lf 974951) (lf 974951)) (node (lf 3506479) (lf 8707755005684329529380) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 140748628820006) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 963869282075787316) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8120770601) (lf 1071964473856475204) (lf 8120770601) (lf 8120770601))) (node (node (lf 11342520453) (lf 3375473) (lf 1098997064119550032) (lf 11342520453)) (node (lf 11363464594523139899412) (lf 14362001492) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 48933972254741) (lf 9372062992111659581512) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 1153003977105915912) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 3556941829) (lf 1597524) (lf 3556941829) (lf 3556941829)) (node (lf 1548467) (lf 1116979577060179998) (lf 1548467) (lf 1548467)) (node (lf 136354476007624) (lf 1071941932593037320) (lf 136354476007624) (lf 136354476007624)) (node (lf 16712130777) (lf 6125057700878335901710) (lf 16712130777) (lf 16712130777))) (node (node (lf 29140078370853) (lf 105558753960000) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 9150395803058917769260) (lf 614467) (lf 614467)) (node (lf 17248821471) (lf 85222217875478) (lf 17248821471) (lf 17248821471)) (node (lf 3219847) (lf 7305649325995941199894) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3457357) (lf 1071964470836232240) (lf 872488965)) (node (lf 1062952877763674252) (lf 112162266251316) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 8265042165009354391606) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639757) (lf 1130534361642156102) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 42334217674757) (lf 3219847) (lf 42334217674757) (lf 42334217674757)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151174) (lf 138546787287118) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298276040563618513076) (lf 140746615554056) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 47832447049751) (lf 17047249022) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 7895981175048344272936) (lf 4362575917) (lf 4362575917)) (node (lf 2056413) (lf 137998104920076) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 140747018207246) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526037914533249156) (lf 136350381572180) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026932878649893058) (lf 9150548925446248644652) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1990887) (lf 90170356006948) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 8781532967083465801750) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3408215) (lf 1062968266563715120) (lf 13221601413)) (node (lf 131404458746023) (lf 138550679928886) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 7896125303430559924288) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449731119) (lf 17180524571) (lf 7449731119) (lf 7449731119))) (node (node (lf 43432789794823) (lf 10603749406) (lf 43432789794823) (lf 43432789794823)) (node (lf 16577388695) (lf 7527055295275178770462) (lf 16577388695) (lf 16577388695)) (node (lf 135804116066455) (lf 1144052852273938516) (lf 135804116066455) (lf 135804116066455)) (node (lf 113038991888536552793096246) (lf 6051171644292049518604) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5972860937) (lf 92369916117032) (lf 5972860937) (lf 5972860937)) (node (lf 8523358271) (lf 7896071247040891846696) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 738675560569667598) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902529118) (lf 6125057704176870785044) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8486322024707362447522) (lf 10603888670) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 900815588220796974) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7852564549) (lf 1107976778201088038) (lf 7852564549) (lf 7852564549)) (node (lf 3309861) (lf 90165322580004) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3473761) (lf 1098986069003206724) (lf 9597689991)) (node (lf 4362477613) (lf 136352864600136) (lf 4362477613) (lf 4362477613)) (node (lf 6510223439) (lf 9298167925027583557696) (lf 6510223439) (lf 6510223439)) (node (lf 7449747505) (lf 1130537662861443182) (lf 7449747505) (lf 7449747505))) (node (node (lf 1171597) (lf 12214362166) (lf 1171597) (lf 1171597)) (node (lf 136352328237236) (lf 819741998834958366) (lf 136352328237236) (lf 136352328237236)) (node (lf 6510288981) (lf 1130494775062216712) (lf 6510288981) (lf 6510288981)) (node (lf 9372063017957968363734) (lf 882782498147827724) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12819095703) (lf 1135014320024813612) (lf 12819095703) (lf 12819095703)) (node (lf 17114325151) (lf 963862685006069800) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 747682760227078164) (lf 6375989279) (lf 6375989279)) (node (lf 141304359002305) (lf 7969876226739257507860) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 92919941079177) (lf 123156577386536) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436416069) (lf 9371909855430677545006) (lf 5436416069) (lf 5436416069)) (node (lf 7449927719) (lf 130852286480432) (lf 7449927719) (lf 7449927719)) (node (lf 3391797) (lf 1071946878650286116) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 972868784883367974) (lf 1335429)) (node (lf 59926672416781) (lf 109962840309806) (lf 59926672416781) (lf 59926672416781)) (node (lf 5302231115) (lf 1008905279020630068) (lf 5302231115) (lf 5302231115)) (node (lf 16040960235) (lf 1130538759554515012) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812293645844612) (lf 3195253) (lf 1108015258624950352) (lf 900812293645844612)) (node (lf 12148170917) (lf 17046683732) (lf 12148170917) (lf 12148170917)) (node (lf 102762974726248130400632900) (lf 1117004865827618892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300533) (lf 1153011673687425032) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10000416900) (lf 15033172003) (lf 10000416900) (lf 10000416900)) (node (lf 1564851) (lf 1134993975838146590) (lf 1564851) (lf 1564851)) (node (lf 1007709) (lf 1107970729612066824) (lf 1007709) (lf 1007709)) (node (lf 17249018073) (lf 738668409583337486) (lf 17249018073) (lf 17249018073))) (node (node (lf 88255274414894044026257412) (lf 109964249645128) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 9297978762848117375020) (lf 1663171) (lf 1663171)) (node (lf 17248821465) (lf 85222218137622) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 747680004737122326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3490127) (lf 972886377069330480) (lf 1409392645)) (node (lf 26941189349415) (lf 123157382692916) (lf 26941189349415) (lf 26941189349415)) (node (lf 130305886871749) (lf 100061195911222) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 140750776918086) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1207006484530044938) (lf 3441021) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 11437512784544503578662) (lf 756691604051656734) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748167) (lf 1135024762163740750) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982748852) (lf 1153029265873731592) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 100615985488007) (lf 783715955963707422) (lf 100615985488007) (lf 100615985488007)) (node (lf 8389107757) (lf 7527055300772736909352) (lf 8389107757) (lf 8389107757)) (node (lf 2056415) (lf 137998105182220) (lf 2056415) (lf 2056415)) (node (lf 114852565098911132447113276) (lf 972855590743834638) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 30239321546759) (lf 138551552344148) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026932878448541828) (lf 7084369475098456277038) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925315) (lf 1071946881670430756) (lf 1925315) (lf 1925315)) (node (lf 3375385) (lf 1098960780235767830) (lf 3375385) (lf 3375385)))) (node (node (node (lf 7231862348606289805445) (lf 3211609) (lf 140751984590896) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 12885540928) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 43435743043599) (lf 963875879145553984) (lf 43435743043599) (lf 43435743043599)) (node (lf 140203773452463) (lf 1062968269717995608) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9961593097067773902854) (lf 13087604776) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 9076653868811560468630) (lf 8264925058224903012382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9372081019704308629600) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204444672231) (lf 6051207673089068548108) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1269787) (lf 1134999476013858856) (lf 1269787) (lf 1269787)) (node (lf 4228243487) (lf 7527172394363048755240) (lf 4228243487) (lf 4228243487)) (node (lf 16980386013) (lf 882790748645785614) (lf 16980386013) (lf 16980386013)) (node (lf 115457101795695841518534718) (lf 747678905225494548) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1384489) (lf 138549069316126) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 918829986730311726) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 138001863180336) (lf 15906676933) (lf 15906676933)) (node (lf 3227943) (lf 1098968476816900132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134610055) (lf 3162467) (lf 1153051260133146692) (lf 10134610055)) (node (lf 3691421747) (lf 13690896460) (lf 3691421747) (lf 3691421747)) (node (lf 6510223433) (lf 8265060189303468556360) (lf 6510223433) (lf 6510223433)) (node (lf 663601) (lf 140754334629998) (lf 663601) (lf 663601))) (node (node (lf 1204243) (lf 12885450816) (lf 1204243) (lf 1204243)) (node (lf 516157) (lf 9371765731446508404766) (lf 516157) (lf 516157)) (node (lf 8120967257) (lf 882790748243132424) (lf 8120967257) (lf 8120967257)) (node (lf 9372063017957162926262) (lf 972854491232206860) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 8191210140077751713934) (lf 918841538044854318) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028284) (lf 1144006672785244200) (lf 175926223028284) (lf 175926223028284)) (node (lf 17114587351) (lf 1130511268542185492) (lf 17114587351) (lf 17114587351)) (node (lf 141304224751841) (lf 7969885233938512265236) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 1400875) (lf 95669054717996) (lf 1400875) (lf 1400875)) (node (lf 4899512329) (lf 819754093462863924) (lf 4899512329) (lf 4899512329)) (node (lf 16577847527) (lf 135250333057072) (lf 16577847527) (lf 16577847527)) (node (lf 3408183) (lf 8707836070477622345764) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 8781623047872106397734) (lf 1335431)) (node (lf 95119232770189) (lf 117659421818926) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980235) (lf 9150593965840568942644) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 140754334285892) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 3277175) (lf 140753998102608) (lf 11476770955)) (node (lf 12685058213) (lf 139652339056726) (lf 12685058213) (lf 12685058213)) (node (lf 102762974726248130400518164) (lf 1117004865827668044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104933028083) (lf 1153012773199069192) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12080816260) (lf 16644333688) (lf 12080816260) (lf 12080816260)) (node (lf 1466539) (lf 9150593953745941037086) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 698139315498287116) (lf 778267) (lf 778267)) (node (lf 1040507) (lf 747675608838094862) (lf 1040507) (lf 1040507))) (node (node (lf 125906229469349) (lf 112161125417036) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926090784102505085681668) (lf 8265006130714777223212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843843) (lf 140747891458070) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 891795194289455126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 1107994367903711280) (lf 4630683653)) (node (lf 25841409253391) (lf 105565330604086) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 1144014369366638646) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930598572) (lf 129752774836304) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11610988677) (lf 3359103) (lf 11610988677) (lf 11610988677)) (node (lf 12282388647) (lf 9371702681051725103134) (lf 12282388647) (lf 12282388647)) (node (lf 122610110881943) (lf 1144037459110920270) (lf 122610110881943) (lf 122610110881943)) (node (lf 66528440279095) (lf 972852292208951304) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 819742003734659206) (lf 1144003926154002462) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058221) (lf 9150368779262130241576) (lf 12685058221) (lf 12685058221)) (node (lf 1728667) (lf 1130533258238197772) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 8707836058382994440206) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88859811120685952352403462) (lf 94568603549726) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98530627489893313900199942) (lf 7896026214343152943150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8929278100447367282850) (lf 882796796832153638) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 747687701318516772) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617319431) (lf 3440987) (lf 1099009158747635760) (lf 2617319431)) (node (lf 26941189365801) (lf 136352327729216) (lf 26941189365801) (lf 26941189365801)) (node (lf 100948774286038799349235726) (lf 1144019866924728384) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139654017663150) (lf 140751985139800) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 11745222795) (lf 11678277678) (lf 11745222795) (lf 11745222795)) (node (lf 12953510057) (lf 810734799580200990) (lf 12953510057) (lf 12953510057)) (node (lf 53332287348821) (lf 17181925403) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775308983) (lf 738667310071709708) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1269899) (lf 810742501865848876) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 9150485872852442087464) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 137998239399950) (lf 6510338135) (lf 6510338135)) (node (lf 140204310388959) (lf 972858889278455828) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 26940786663433) (lf 98967321215016) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 9298077843139431333934) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 10402529328) (lf 15369543845) (lf 15369543845)) (node (lf 3391789) (lf 882795692287361060) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3178857) (lf 1098987168514834502) (lf 13355901063)) (node (lf 12282388627) (lf 138552156323916) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 963880277192114248) (lf 16309215443) (lf 16309215443)) (node (lf 16577896691) (lf 140753998405750) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 13691543628) (lf 14161191059) (lf 14161191059)) (node (lf 1007677) (lf 8265042151815214858270) (lf 1007677) (lf 1007677)) (node (lf 136904298930391) (lf 1130512367248523272) (lf 136904298930391) (lf 136904298930391)) (node (lf 66528440393817) (lf 8707836057283482812428) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15033958558) (lf 1144009973803499566) (lf 15033958558) (lf 15033958558)) (node (lf 1581247) (lf 9298167911833444024360) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600517712) (lf 1130522263658627092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1157564759124410560) (lf 140747421122580) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 7181033515) (lf 109962706092076) (lf 7181033515) (lf 7181033515)) (node (lf 5973286921) (lf 8265006135112823734324) (lf 5973286921) (lf 5973286921)) (node (lf 16577781927) (lf 891820483057057819) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 882796790993518630) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 1071947978161651750) (lf 155653)) (node (lf 15772016811) (lf 123156845821996) (lf 15772016811) (lf 15772016811)) (node (lf 118760746303684) (lf 918833285265195060) (lf 118760746303684) (lf 118760746303684)) (node (lf 991305) (lf 972885277557686299) (lf 991305) (lf 991305))) (node (node (lf 9740205152082650513412) (lf 3391851) (lf 1153052359779008582) (lf 9740205152082650513412)) (node (lf 29140480991253) (lf 16643981390) (lf 29140480991253) (lf 29140480991253)) (node (lf 46734814781461) (lf 9150548940839411433544) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 1153002877594271752) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 1597518) (lf 1220629) (lf 1220629)) (node (lf 417835) (lf 9371864810638310735902) (lf 417835) (lf 417835)) (node (lf 136354476007638) (lf 1130522262853320712) (lf 136354476007638) (lf 136354476007638)) (node (lf 16712130805) (lf 6051207674188580175886) (lf 16712130805) (lf 16712130805))) (node (node (lf 1400995) (lf 1135006073083625524) (lf 1400995) (lf 1400995)) (node (lf 2105537) (lf 7084360466799689891884) (lf 2105537) (lf 2105537)) (node (lf 1585320401323098192) (lf 140754333892628) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 6125057705276382412822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3342663) (lf 107757508788272) (lf 1597587)) (node (lf 846771849111306380) (lf 100067638165556) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 59928820162629) (lf 7896071254737473241142) (lf 59928820162629) (lf 59928820162629)) (node (lf 8389500973) (lf 1062958374113345606) (lf 8389500973) (lf 8389500973))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 1153056759033544792) (lf 7453250302387237781643)) (node (lf 16443154581) (lf 139654620758136) (lf 16443154581) (lf 16443154581)) (node (lf 65426781003847) (lf 9298276018015710412876) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 1062924286098276360) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5838725143) (lf 16913031292) (lf 5838725143) (lf 5838725143)) (node (lf 9224227824150015983770) (lf 7379472340983537303592) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 972855590743572494) (lf 2056435) (lf 2056435))) (node (node (lf 6641602578041397330052) (lf 139646433083459) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 9298077842039919706156) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 882795697320525860) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 140747555078166) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221568645) (lf 3490133) (lf 134148203872304) (lf 13221568645)) (node (lf 131403384971431) (lf 117659958689846) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 900825484228100160) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 138005084799056) (lf 1957999) (lf 1957999))) (node (node (lf 25840603750411) (lf 3506559) (lf 25840603750411) (lf 25840603750411)) (node (lf 16577454263) (lf 7895981169550786134046) (lf 16577454263) (lf 16577454263)) (node (lf 118211661586583) (lf 1144037459110920276) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 1153052355618258952) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1543675913) (lf 810740302842593320) (lf 1543675913) (lf 1543675913)) (node (lf 4362592311) (lf 9297978760649094119464) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1130538755796418572) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513899808129212) (lf 675621313334919188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 127005875364007) (lf 109961766567966) (lf 127005875364007) (lf 127005875364007)) (node (lf 127007083520135) (lf 8265006131814288850990) (lf 127007083520135) (lf 127007083520135)) (node (lf 827429) (lf 1062940781927301158) (lf 827429) (lf 827429)) (node (lf 3178789) (lf 1153012775078117412) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617434119) (lf 3375457) (lf 7969885260326791331908) (lf 2617434119)) (node (lf 4362477615) (lf 13422461000) (lf 4362477615) (lf 4362477615)) (node (lf 5436465229) (lf 1144019866924777536) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 1130537662727225452) (lf 7449976881) (lf 7449976881))) (node (node (lf 96217938911367) (lf 13087703092) (lf 96217938911367) (lf 96217938911367)) (node (lf 16711590057) (lf 9297969747952281223198) (lf 16711590057) (lf 16711590057)) (node (lf 8120901719) (lf 1130485978969063432) (lf 8120901719) (lf 8120901719)) (node (lf 140204310323383) (lf 76971183046668) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10551960982613777399822) (lf 918828892922937388) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 17114325175) (lf 92364614516776) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 1107970730014720014) (lf 8523604055) (lf 8523604055)) (node (lf 9408965512754617893054) (lf 140747420860436) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2751766537) (lf 11274928168) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 1144009971320078382) (lf 48933166964745) (lf 48933166964745)) (node (lf 843847) (lf 138003205521456) (lf 843847) (lf 843847)) (node (lf 3522863) (lf 9076689887159191650340) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 882796791798988838) (lf 1106053)) (node (lf 26941055131685) (lf 98967723868206) (lf 26941055131685) (lf 26941055131685)) (node (lf 118760746303624) (lf 1008905279020580916) (lf 118760746303624) (lf 118760746303624)) (node (lf 13282196221107966115880) (lf 1130534361507938372) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 13490004101) (lf 3408241) (lf 1108004263508508752) (lf 13490004101)) (node (lf 11363716799950764785700) (lf 15033172052) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327403610133) (lf 112155823816780) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 738665108900970504) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5704425477) (lf 14362632278) (lf 5704425477) (lf 5704425477)) (node (lf 1548459) (lf 1144001175227056158) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1130534357481406472) (lf 778333) (lf 778333)) (node (lf 141303956283609) (lf 738668407435853838) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 29140078338053) (lf 1135012670153392192) (lf 29140078338053) (lf 29140078338053)) (node (lf 680003) (lf 9297969755648862617644) (lf 680003) (lf 680003)) (node (lf 141302345474265) (lf 137998776008726) (lf 141302345474265) (lf 141302345474265)) (node (lf 3293443) (lf 738672807629848598) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 1098986069003108400) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 12080234548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 918834384776822838) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639725) (lf 1098987171132375110) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1206988890263601156) (lf 3375485) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 65424633258023) (lf 6715371534432717832222) (lf 65424633258023) (lf 65424633258023)) (node (lf 103366625961301253300994070) (lf 139646433132622) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135043461982863540) (lf 7305793433487435923464) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 100615985488019) (lf 756694358199435294) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389140541) (lf 9297933724652820332584) (lf 8389140541) (lf 8389140541)) (node (lf 1810587) (lf 882790748511567884) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347516) (lf 882783597659455502) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 8412526040113556504708) (lf 136347495596099) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 9298167914032467279916) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892547) (lf 137999715794980) (lf 1892547) (lf 1892547)) (node (lf 3162383) (lf 891795194960723990) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3424599) (lf 1071975465952673840) (lf 11074183301)) (node (lf 131403384938639) (lf 139650191573046) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 8265060184905422045248) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826438324303) (lf 17181139024) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 43433863536647) (lf 13087522846) (lf 43433863536647) (lf 43433863536647)) (node (lf 100617327796375) (lf 783713201815928862) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571270) (lf 9150593984532266614870) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113039213253971785714155574) (lf 639588118269378572) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 153937533648916) (lf 107213658685480) (lf 153937533648916) (lf 153937533648916)) (node (lf 4228309039) (lf 8265006128515753967656) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 747682759824424974) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529086) (lf 738671705970737172) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8486285992611741450374) (lf 117658348077086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 900815588623450158) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852564517) (lf 140748629696550) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 972867685371478052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3490145) (lf 140750642348100) (lf 10134560903)) (node (lf 4362477609) (lf 138551887888456) (lf 4362477609) (lf 4362477609)) (node (lf 53331750395977) (lf 9371954901322555981888) (lf 53331750395977) (lf 53331750395977)) (node (lf 893009) (lf 1108016360619688046) (lf 893009) (lf 893009))) (node (node (lf 1171593) (lf 13087719478) (lf 1171593) (lf 1171593)) (node (lf 136351657132200) (lf 819741999237611550) (lf 136351657132200) (lf 136351657132200)) (node (lf 5973385289) (lf 85221278351368) (lf 5973385289) (lf 5973385289)) (node (lf 9372063017957968363702) (lf 7969876222341210996748) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14966579351) (lf 1144008874291871788) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 1008898681950863400) (lf 1581121) (lf 1581121)) (node (lf 8523603999) (lf 85222083657748) (lf 8523603999) (lf 8523603999)) (node (lf 141304358969569) (lf 8781532965983954173972) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342766217) (lf 136350717116456) (lf 11342766217) (lf 11342766217)) (node (lf 44535120437257) (lf 9371954891426951331886) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798663) (lf 138004682096688) (lf 7986798663) (lf 7986798663)) (node (lf 3424565) (lf 1098968476817162276) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1071947978161913894) (lf 1597573)) (node (lf 59926403915789) (lf 112161863598126) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 1135006070466052148) (lf 7181279307) (lf 7181279307)) (node (lf 15906726091) (lf 140750642249755) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 3309941) (lf 140753326932048) (lf 1138699)) (node (lf 12148170901) (lf 123159664394326) (lf 12148170901) (lf 12148170901)) (node (lf 102762089264516544363790356) (lf 1135019264605536332) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 747672308155727880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12080816274) (lf 15033720928) (lf 12080816274) (lf 12080816274)) (node (lf 1564843) (lf 1144001175227105310) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 1153058410315284696) (lf 8781388847497343172622) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99517413531813) (lf 109956800512067) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 7527136367765052981292) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 1062934734277804054) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3416479) (lf 9076545764274534137878) (lf 3416479) (lf 3416479)))) (node (node (node (lf 2483134469) (lf 3539279) (lf 1062958370958917680) (lf 2483134469)) (node (lf 26941189316623) (lf 136351522422836) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 1135007169977630774) (lf 112713566560397) (lf 112713566560397)) (node (lf 130307497500845) (lf 140754334302278) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1207006484530044932) (lf 3473789) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 11437512784544503578646) (lf 756691604454309918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441748119) (lf 1144031961552699470) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 891787498379329544) (lf 2023543) (lf 2023543))) (node (node (lf 118208171532423) (lf 864780749256523806) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559221) (lf 783718699374067752) (lf 12953559221) (lf 12953559221)) (node (lf 1826971) (lf 972862741059141644) (lf 1826971) (lf 1826971)) (node (lf 141304224719085) (lf 1071934784022380558) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88858040197222780681601030) (lf 139651063988308) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 7527091332868290822190) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 140754334023716) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 1107967979624726550) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1071986461069115440) (lf 1105927)) (node (lf 1071961176664260750) (lf 12885590080) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 52232104501263) (lf 1008911876090347584) (lf 52232104501263) (lf 52232104501263)) (node (lf 139654017663206) (lf 1062968267570511960) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 9961593105863866925062) (lf 11544059948) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12953510069) (lf 9150368773764572102686) (lf 12953510069) (lf 12953510069)) (node (lf 9076798002144061472918) (lf 90170356359204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204444672215) (lf 675616915288408076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 253979) (lf 1144006675268616232) (lf 253979) (lf 253979)) (node (lf 8523341871) (lf 900812289685913640) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 747678907372978196) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 26940786663461) (lf 139648580960286) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453701) (lf 918829987132964910) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676901) (lf 108862053597232) (lf 15906676901) (lf 15906676901)) (node (lf 3309863) (lf 1107975676205858852) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 972886377069412422) (lf 11208351879)) (node (lf 12282405043) (lf 117661435084876) (lf 12282405043) (lf 12282405043)) (node (lf 12396644407632502292552) (lf 109956800561224) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1657385143260282928) (lf 1108019659154571380) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1543675923) (lf 13087801408) (lf 1543675923) (lf 1543675923)) (node (lf 499763) (lf 864777995511398430) (lf 499763) (lf 499763)) (node (lf 8120901705) (lf 1130511267736879112) (lf 8120901705) (lf 8120901705)) (node (lf 9372058511608756486326) (lf 1062926485121794060) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1581215) (lf 95668451000366) (lf 1581215) (lf 1581215)) (node (lf 1441187619047702576) (lf 8265105207707556298792) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14967038111) (lf 891797948303196180) (lf 14967038111) (lf 14967038111)) (node (lf 141304224751809) (lf 972858889278717972) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 3154485291) (lf 98967589650476) (lf 3154485291) (lf 3154485291)) (node (lf 5973352521) (lf 8264961099116549947444) (lf 5973352521) (lf 5973352521)) (node (lf 16040911047) (lf 138005219033136) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 9076770951952484466724) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1153040263003439142) (lf 1597575)) (node (lf 130303739125925) (lf 123156980039726) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772246155) (lf 9371954894725486215220) (lf 15772246155) (lf 15772246155)) (node (lf 15772246187) (lf 108862053679174) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 3309943) (lf 8781713147352444665944) (lf 13624254603)) (node (lf 12685058197) (lf 136354475212896) (lf 12685058197) (lf 12685058197)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 136905641320629) (lf 882780298319101960) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1237015) (lf 16643981379) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 9371954882630858309662) (lf 2056371) (lf 2056371)) (node (lf 680011) (lf 1130484879725854732) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 7969741115451901263886) (lf 1007731) (lf 1007731))) (node (node (lf 99517413499013) (lf 112163272900684) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 7527172396562072010796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106994141370981130044981282) (lf 747687708499165220) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3383707) (lf 82468741185558) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630814725) (lf 3260753) (lf 140750776483888) (lf 4630814725)) (node (lf 61026049777679) (lf 109963377180726) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886822541) (lf 8265105215404137693238) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 138004547862608) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 12282388631) (lf 6420241643651337650206) (lf 12282388631) (lf 12282388631)) (node (lf 135804250415303) (lf 1144050653250650190) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440148023) (lf 140746615816200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963857191810515078) (lf 1144021518340046878) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 9371729708147047514152) (lf 16980091061) (lf 16980091061)) (node (lf 2056395) (lf 1071941932861472780) (lf 2056395) (lf 2056395)) (node (lf 141304224653501) (lf 8781623034677966864398) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 100617059377319) (lf 95668115193886) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217785703672605851654) (lf 8264961095818015064110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876069) (lf 891803996086911014) (lf 1876069) (lf 1876069)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 140753461166128) (lf 4764803079)) (node (lf 35737416622125) (lf 138551351017536) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 963875879145603136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654017630382) (lf 140751984877656) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10671480967) (lf 11677491246) (lf 10671480967) (lf 10671480967)) (node (lf 16711688375) (lf 810734799982854174) (lf 16711688375) (lf 16711688375)) (node (lf 66526426882133) (lf 698134917183275016) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204310421719) (lf 7969732107153134878732) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1302559) (lf 819749701120606252) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 9298059825442386935848) (lf 12953575583) (lf 12953575583)) (node (lf 6510338127) (lf 972862741193359374) (lf 6510338127) (lf 6510338127)) (node (lf 9445881521099734106334) (lf 1062930883168043028) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3288670247) (lf 100066832859176) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852103) (lf 9371864819434403758126) (lf 48933703852103) (lf 48933703852103)) (node (lf 1099008066820014244) (lf 8255045680) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457325) (lf 7969876235535350530084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3211625) (lf 1107994367903793222) (lf 13356032135)) (node (lf 16308953267) (lf 139651667968076) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 1008916274136907848) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 140754334695542) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 13690830915) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 918821190637289502) (lf 516147) (lf 516147)) (node (lf 136903762043081) (lf 85221278613512) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121147481) (lf 1153040261258608652) (lf 8121147481) (lf 8121147481))) (node (node (lf 303139) (lf 864790088797028387) (lf 303139) (lf 303139)) (node (lf 17248559295) (lf 9298275998224501112872) (lf 17248559295) (lf 17248559295)) (node (lf 12986944728738600517712) (lf 1062934734143586324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9482770506747171569856) (lf 9002983966861419020308) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125765) (lf 9150449850652492824628) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 891820488761327684) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 891803990382477350) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 1098969576328527910) (lf 90119)) (node (lf 15771984011) (lf 136350985551916) (lf 15771984011) (lf 15771984011)) (node (lf 972888033719779464) (lf 7896125296833490157620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 991273) (lf 1062957274601717828) (lf 991273) (lf 991273))) (node (node (lf 11342520455) (lf 3506539) (lf 1062968266563715152) (lf 11342520455)) (node (lf 64324987412517) (lf 16912449614) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135158293) (lf 9150593976835685220424) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 675614714117668872) (lf 2007157) (lf 2007157))) (node (node (lf 3556941843) (lf 1335380) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124558540946620442) (lf 86867056377886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 136354006221000) (lf 1062934733338279944) (lf 136354006221000) (lf 136354006221000)) (node (lf 141303956299993) (lf 675618012652552206) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 810742496161595436) (lf 565315) (lf 565315)) (node (lf 141302345490649) (lf 738675561106538518) (lf 141302345490649) (lf 141302345490649)) (node (lf 3187075) (lf 738672805482364950) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3375437) (lf 972885277557686320) (lf 7158066364012550996100)) (node (lf 1062952877763674276) (lf 105565196386356) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 8265006136212335362102) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1130533262130511942) (lf 7315497005) (lf 7315497005))) (node (node (lf 1155085) (lf 3539321) (lf 1153052362329145452) (lf 1155085)) (node (lf 134702322458773) (lf 139654889193596) (lf 134702322458773) (lf 134702322458773)) (node (lf 47834326425623) (lf 117653516222542) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664461493) (lf 1071931485487235080) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5838659591) (lf 17046986878) (lf 5838659591) (lf 5838659591)) (node (lf 1548349) (lf 7527046293573482151976) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1071934784022118414) (lf 2056427) (lf 2056427))) (node (node (lf 8412526040113757855906) (lf 117653516222531) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 963864884029276204) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 891802896575283236) (lf 1876131) (lf 1876131)) (node (lf 3178765) (lf 7305793441184017317910) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3539285) (lf 135247849717808) (lf 10000375941)) (node (lf 131403384971407) (lf 123157516910646) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854107422429315212) (lf 8265042170506912530496) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735119) (lf 135250333057104) (lf 8523735119) (lf 8523735119))) (node (node (lf 43432789794827) (lf 3539327) (lf 43432789794827) (lf 43432789794827)) (node (lf 12282290327) (lf 8264916051025648255006) (lf 12282290327) (lf 12282290327)) (node (lf 135804653068487) (lf 1135043453861691476) (lf 135804653068487) (lf 135804653068487)) (node (lf 113039213253971786519593046) (lf 1153055654153191432) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 5972877333) (lf 819747502097350696) (lf 5972877333) (lf 5972877333)) (node (lf 4362592303) (lf 7379562412976084877352) (lf 4362592303) (lf 4362592303)) (node (lf 6510321741) (lf 140754333827084) (lf 6510321741) (lf 6510321741)) (node (lf 9335178535360133824700) (lf 8781325800401094754324) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 127005338427527) (lf 112160789856286) (lf 127005338427527) (lf 127005338427527)) (node (lf 127008023044231) (lf 9150449847353957941294) (lf 127008023044231) (lf 127008023044231)) (node (lf 7315693637) (lf 1071947981182058534) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 882795691481890852) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 1153030369411907652) (lf 4764917767)) (node (lf 35737416605737) (lf 117661166649416) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750412361) (lf 8265105220901695832128) (lf 53331750412361) (lf 53331750412361)) (node (lf 909393) (lf 140754334613612) (lf 909393) (lf 909393))) (node (node (lf 783713206178758790) (lf 12214255651) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16711688361) (lf 7084369466302363254814) (lf 16711688361) (lf 16711688361)) (node (lf 53332287332425) (lf 738675560167014408) (lf 53332287332425) (lf 53332287332425)) (node (lf 140204310192311) (lf 972854491231944716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664369572064459407374) (lf 918841537910636588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819226783) (lf 1116985074618318888) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 140747891392526) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002361) (lf 7305793440084505690132) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3288670217) (lf 11274977320) (lf 3288670217) (lf 3288670217)) (node (lf 4899528713) (lf 1135002771931168814) (lf 4899528713) (lf 4899528713)) (node (lf 843815) (lf 129752774836272) (lf 843815) (lf 843815)) (node (lf 3211569) (lf 972867685371740196) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 7969876236634862157862) (lf 1138821)) (node (lf 26941055082509) (lf 100067235512366) (lf 26941055082509) (lf 26941055082509)) (node (lf 118760746287240) (lf 1116991671688085556) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449976939) (lf 1098986071620747332) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261111941) (lf 3457393) (lf 140751984590928) (lf 110512261111941)) (node (lf 11363716799950764785684) (lf 16643981396) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 51132995510293) (lf 963882476215320652) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 738665111048454152) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5704687637) (lf 14362001475) (lf 5704687637) (lf 5704687637)) (node (lf 1548443) (lf 1008893184392724510) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 1098963530357309448) (lf 761939) (lf 761939)) (node (lf 17249018101) (lf 7231862345302922264590) (lf 17249018101) (lf 17249018101))) (node (node (lf 88255274378863047984037892) (lf 918844288233209928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 7527091331768779194412) (lf 1614019) (lf 1614019)) (node (lf 15101305049) (lf 1130511268676403222) (lf 15101305049) (lf 15101305049)) (node (lf 3318163) (lf 7969732112650693017622) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 140750642249776) (lf 2483101701)) (node (lf 1062952877763625100) (lf 12080283700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 7896125297933001785398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 1107994370387132486) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1207006482449645572) (lf 3391869) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 65424633159703) (lf 7084306415907579953182) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 1008923970718318670) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1117027414004498612) (lf 882780299124572168) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 118208171532435) (lf 118208171532435)) (node (lf 4094074925) (lf 7084333443002902364200) (lf 4094074925) (lf 4094074925)) (node (lf 1827027) (lf 891797947766325260) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675216444) (lf 7969876223440722624526) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1368103) (lf 136352529055828) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 7527082325669036064814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 1062939682415673380) (lf 1892515) (lf 1892515)) (node (lf 3211535) (lf 972859988790345750) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 1098997064119550000) (lf 13221666949)) (node (lf 855780147877691534) (lf 109964048269376) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 44535523106831) (lf 9298077853035035983936) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 17180876880) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43433863667727) (lf 11275624488) (lf 43433863667727) (lf 43433863667727)) (node (lf 135801968418967) (lf 783713202218582046) (lf 135801968418967) (lf 135801968418967)) (node (lf 8191327264458147414166) (lf 9371954913417183887446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204444672243) (lf 7231790286609372577804) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 153937533648904) (lf 1008898686447255592) (lf 153937533648904) (lf 153937533648904)) (node (lf 4228309023) (lf 9150449844055423057960) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 85221681004558) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902398014) (lf 7305649324896429572116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8486322021408760414342) (lf 123155906297886) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9150485876150976970798) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 140754334040102) (lf 6778560549) (lf 6778560549)) (node (lf 3162407) (lf 1062939679261065252) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3514795) (lf 8781623064364780814404) (lf 11208302727)) (node (lf 11215908654132681343016) (lf 139651399532616) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5436448841) (lf 9372081002112122585152) (lf 5436448841) (lf 5436448841)) (node (lf 892977) (lf 1130538762373087342) (lf 892977) (lf 892977))) (node (node (lf 1155209) (lf 12885426211) (lf 1155209) (lf 1155209)) (node (lf 136352328237224) (lf 8264961087021922041886) (lf 136352328237224) (lf 136352328237224)) (node (lf 8120901717) (lf 137997836484616) (lf 8120901717) (lf 8120901717)) (node (lf 9372063017957968232630) (lf 891789697402585100) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 12819095695) (lf 819750800632234030) (lf 12819095695) (lf 12819095695)) (node (lf 1441187619047702576) (lf 1116985074618368040) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15101321431) (lf 137998641790996) (lf 15101321431) (lf 15101321431)) (node (lf 141304358969537) (lf 1153029266679037972) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342749833) (lf 138549740404776) (lf 11342749833) (lf 11342749833)) (node (lf 5973286981) (lf 9372062977818008420398) (lf 5973286981) (lf 5973286981)) (node (lf 7986798631) (lf 134150821412912) (lf 7986798631) (lf 7986798631)) (node (lf 3522869) (lf 1107975676206120996) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1098969576328790054) (lf 1138823)) (node (lf 90671650296583557193433100) (lf 11677581358) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 7181295691) (lf 8265105214304626065460) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 140750642962500) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 3211639) (lf 140753461166160) (lf 1006739467)) (node (lf 16443154611) (lf 136353804124246) (lf 16443154611) (lf 16443154611)) (node (lf 102762974726248130400632852) (lf 1144026463994495052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389332) (lf 747672310303211528) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 98966046916740) (lf 15033172035) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 8265105202209998159902) (lf 1564827) (lf 1564827)) (node (lf 778323) (lf 140747891343368) (lf 778323) (lf 778323)) (node (lf 2056315) (lf 9076536752677232869390) (lf 2056315) (lf 2056315))) (node (node (lf 95119098552453) (lf 963880277192015907) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 864785691690139692) (lf 1613893) (lf 1613893)) (node (lf 942181) (lf 1071941933532561430) (lf 942181) (lf 942181)) (node (lf 3449251) (lf 1153012774138593302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 1071965570347876400) (lf 4630618117)) (node (lf 61026184060967) (lf 138550545711156) (lf 61026184060967) (lf 61026184060967)) (node (lf 130305886871693) (lf 1144014369366589494) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127393965) (lf 118757658394704) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 11437512780695877238806) (lf 8264898036627138740254) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610110881991) (lf 1117015860944044110) (lf 122610110881991) (lf 122610110881991)) (node (lf 69827109511255) (lf 7969885227341442498568) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 118209782210711) (lf 107212987547678) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953559213) (lf 7895990182247599030312) (lf 12953559213) (lf 12953559213)) (node (lf 1728715) (lf 1130522263121756172) (lf 1728715) (lf 1728715)) (node (lf 141304224719069) (lf 1098956382189256718) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88859811084653856798556166) (lf 1135043456478969976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 819750794927980590) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990851) (lf 91269867372582) (lf 1990851) (lf 1990851)) (node (lf 3522841) (lf 140747555340310) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1006706695) (lf 3359067) (lf 1108015258624950320) (lf 1006706695)) (node (lf 1071961176664227982) (lf 117660629778496) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028197523471) (lf 1116998268757852224) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144045712696983726) (lf 1130533263338471512) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9961593105864873598982) (lf 11543273516) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12282405033) (lf 9371729702649489375262) (lf 12282405033) (lf 12282405033)) (node (lf 9076798001593970114710) (lf 16844718107) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204444672183) (lf 738667307924226060) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302683) (lf 783720904101576748) (lf 1302683) (lf 1302683)) (node (lf 8523341855) (lf 900812290088566824) (lf 8523341855) (lf 8523341855)) (node (lf 138553499295948) (lf 891797947900542990) (lf 138553499295948) (lf 138553499295948)) (node (lf 141304358887647) (lf 891794094777827348) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 22542605918217) (lf 94569274638376) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964805) (lf 8265060175009817395246) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 138001997414448) (lf 16443547845) (lf 16443547845)) (node (lf 3326247) (lf 140748494602276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 1062958370958999622) (lf 13355835527)) (node (lf 12148170899) (lf 123158993305676) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1117002666804363336) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 140753864188020) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 13422362691) (lf 10134659219) (lf 10134659219)) (node (lf 499755) (lf 7896071241543333707806) (lf 499755) (lf 499755)) (node (lf 103972048137830297584173128) (lf 891787497707888648) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2039929) (lf 1098955282677628940) (lf 2039929) (lf 2039929))) (node (node (lf 1843359) (lf 107214061289518) (lf 1843359) (lf 1843359)) (node (lf 175926223028272) (lf 9371909852132142661672) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587295) (lf 85222083919892) (lf 17114587295) (lf 17114587295)) (node (lf 141304224555201) (lf 1071938082557263892) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 3020251147) (lf 100067101294636) (lf 3020251147) (lf 3020251147)) (node (lf 48933703852041) (lf 864790089736650804) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 17181138992) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 1153040262869221412) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 1153051258119880742) (lf 1204363)) (node (lf 130303739125901) (lf 136351119769646) (lf 130303739125901) (lf 130303739125901)) (node (lf 1053954476615417994) (lf 9372080995515052818484) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224444023324234301610) (lf 138001997496390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476787339) (lf 3342711) (lf 1153051261475323992) (lf 11476787339)) (node (lf 16443220149) (lf 138553498501216) (lf 16443220149) (lf 16443220149)) (node (lf 65426915254343) (lf 9150548943038434689100) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 891787497708060680) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080563219) (lf 16644595832) (lf 2080563219) (lf 2080563219)) (node (lf 1400987) (lf 9298275992726942973982) (lf 1400987) (lf 1400987)) (node (lf 1007699) (lf 698140415009931276) (lf 1007699) (lf 1007699)) (node (lf 1007723) (lf 8781397854696597929998) (lf 1007723) (lf 1007723))) (node (node (lf 125906229502117) (lf 1135019269370642508) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 918828887218683948) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (node (lf 3178761) (lf 972859988790083606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3375445) (lf 118753162035248) (lf 9463472261)) (node (lf 91277957943850287122169894) (lf 112162400469046) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062970472097464516) (lf 9150593966940080570422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413930401964) (lf 130852286480464) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13758734477) (lf 3408255) (lf 13758734477) (lf 13758734477)) (node (lf 16577388723) (lf 6641602572536254922782) (lf 16577388723) (lf 16577388723)) (node (lf 119311441649815) (lf 1008923970718318676) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975260759) (lf 8781623031379431981064) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 963870386419851410) (lf 774711505823563816) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091053) (lf 9297969753449839362088) (lf 16980091053) (lf 16980091053)) (node (lf 1663131) (lf 1130534357749841932) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 1153040261392826382) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96218610196615) (lf 98966650126366) (lf 96218610196615) (lf 96218610196615)) (node (lf 98531217821732469624815622) (lf 9371765740242601426990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893029) (lf 91269867634726) (lf 893029) (lf 893029)) (node (lf 3473695) (lf 747687703466000420) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543626759) (lf 3490139) (lf 140753863868464) (lf 1543626759)) (node (lf 3288719405) (lf 139650862661696) (lf 3288719405) (lf 3288719405)) (node (lf 100949364644899552838074382) (lf 1008911876090396736) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1144045712696983726) (lf 140754334449752) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 11745222791) (lf 13087653934) (lf 11745222791) (lf 11745222791)) (node (lf 16711606441) (lf 7896017198347805163550) (lf 16711606441) (lf 16711606441)) (node (lf 5973401685) (lf 1130481580922486792) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421687) (lf 1153011673955860492) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10551816850382935736334) (lf 864785697394393132) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17114341567) (lf 918826688598081576) (lf 17114341567) (lf 17114341567)) (node (lf 8523620447) (lf 1062934733740933134) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099734106302) (lf 1071938082557001748) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2751782921) (lf 105564391079976) (lf 2751782921) (lf 2751782921)) (node (lf 5436416071) (lf 963865983540903982) (lf 5436416071) (lf 5436416071)) (node (lf 1892455) (lf 16844980272) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 891802891542118436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 140750776565830) (lf 7305658333200028598407)) (node (lf 16308920467) (lf 688206) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 1117002666804412488) (lf 16309182611) (lf 16309182611)) (node (lf 16443662515) (lf 6051198663690790535176) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 13691805772) (lf 14161207443) (lf 14161207443)) (node (lf 516139) (lf 7896125284738862252062) (lf 516139) (lf 516139)) (node (lf 136904298930377) (lf 137997836746760) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131097) (lf 1153051256375050252) (lf 8121131097) (lf 8121131097))) (node (node (lf 319523) (lf 98966985932852) (lf 319523) (lf 319523)) (node (lf 1581245) (lf 783720898397323308) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348696) (lf 1130533258775068692) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1157564759124213952) (lf 1153040261795479572) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11611234443) (lf 11543363628) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 9298023803242437673012) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 1130512371275055172) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3350935) (lf 91264834207782) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34969 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8dc0db52218c7616c4354521f870e172c244839ea43b3c4c90dc169027d468e3aa8ff089ab0e441ff91a289a7134c29784d4a25f01f4897521989160e7a90bc5d7234948561c790c8a4270abc363521187a60ff430685c31fb5483e017802b1db5471e2f684a9077d026e023801f0136471c192520d90c61e8a905c06d012548262fc8071079d481e02f809700151b1e0bf91fa8b2f22743ea817f0b2e180c36381b7240b1d24118865aa40705fc11a81b701a248063e987b191321ec28ffc011001a04ea8fec00d027947ee2f38065037147e633d87050de10f261c883c8a3ef01dc1e6511180fa44428fac4bd0791225e2ce86c710ea22ac44b51f3a3e62ffc1998b84a3e70cb4194832b1719050e295852506ca1d8209fc143003204fa359c18100920692356c6950d1e2a3a321c6b30b461ab231fc6430b4218fa8f8c55108911f7644887dca3df179430651ed83ea09028f5c5db035907461b1836703a147a62dc8026a3cf03dc09e51e588fe15028f1c5d321fd4786454881b237d477e2f285e72021063e0be8035042a063a8eec0f7022d1bce39187210ef91bbe37785ab0de5476e8208661208547660c191d78bf607428eac35b2245474e82286ff207d47461c785510765473e15a88c10feb228c3fa51cd8be61d5437651cb8dda1bac16884cea3932074449c8ab1125471e14a8110a38b06140ff8026a35b01748d651c3803616ea8e0c5f1237f0e241de51bd871201a41df51bb84ea0c928dcc1830bee16ea8dbd0af0f3d46d60f685f700de07323e3c0850f8e46ce45587a0a36342bc43d51afa32620da8d6c389077a021440d88a90f3d46ae0fe824ea353124c8d3c8b31087228c421488d8e3222328d2c38f0806468e02283b0a34316ec39286810a81467e1c4817f0f9e206c0dc86bd077d46764f2846b13d5466e0be9109032522be1a383708f2b22bc3ca88670afd22861a383728f2f1e5c4505199865a1cb28cbc5490e5546561c3839c9d9f00d401e8ece87730e241dc51939152206a8c8c17d031d1cb638c872ca31f1c64198872ca30f1c948c3518d870e170c1f5839ca3171eac3e451898cb207f4192467d8eae150433e86a8a30f19f42a051858b860fbc306518381ee044a217c4130a8e10ba8c0c57706d61d8a8bad1750afd45fe39185730dce1d828bec155069e048c0b1517b82aa0d4c0678164a29f0d1c8a75179866618a439851778b0245d61ba917390da21bc40447458e460d7c2b887710ec217cc19c85530e8a184c08a516f8ae245ba8b8c54f0c4622328b7c7230ee245b61af8762a2d712bc8b4d10b0f79459e2aa8744a2cb11ac3239096822b1c843a187450cf617442dd4009822a004408d40058012001421380aea2c7060402185d9054607bc0d5478b809e0eb23c4c00b0f161e228acc07b22b1458639186cf0ec214bc342515f8b021d448aed0b710c9456e43487b591461ed28acc391099617e41e8515786d21d928aac5c5031d454e36585970c19454613e8324a29f0cb41ba514d809e045a8a5c4bf07a1452607b81408ecb1c8c3b25147871e060402880269ac7174c21c83b2912b07f4112478f8f1e22526b0cd631ac215028a2c7cd10f9450e2ed8051075d450643188168f9b22ac3e347938f261f32052c15b014921564448854a27f0e441e5513d87220f3289dc7350f0544e62fa85fd04a144be1c8912ea24b0a642ec867f0d611ee689287b8a26f191412a513588b6430e3cc87be8f3b1e743dc472b8e321caa418d0c3106144ce3098654a2631c8c0e885f70bf61d92897c5fd079944b62fd81cea257060c0e8512981fa04ea893c0f70275449645e8864a24707f412a512187220f4288fd10d0b0144761c8911b8bfa0f4288cc1830bfa07423d5c8990f5520be45e882e8fdf1544220479b8f361fba88bc553067a44563908744a22722ac40851118bfa073a887c865109322f442447998f3220c23edc8b10fb51e763ce88650b0144368608866909f21bc427510b8f2e2132884c81710c61f2a883c555088d441619b90ea90a7204445588528ebf1c8c3af5103902222ac43e51018d1e0cc439750ff8c2618ea445c88b0ce943f63f688a3116543ee2f98654a1f307f412850f78b5616c432a50f58b3e168432a48bb8be61bb2445c8bb117a222a879c675111f1e64447474b8e3615a4323874aa1e30bd415a50ef85a60c6c12c50ed830a061c19250eb83fa08aa859c71b0c8e42ca874c7cf1152203a873c41b0a814396390833f0c6e1d1a871c345219543868678372a1bf433c1b850dd832a0cec11247eb91621faa86dc393072a150286cc479095d435e14990d0a1ab09d486850d3865a29b2868c1fd06760c92867d0c1100543363ce8849095d432e13982b4a193175c1d850c78f8a42be45487ce8cbb42bc1bb465b8cb616a432e50c590020dc2439c37110171e6c40547e58f361f923c3c78710e61672861c89111851f8644887e08fbf22f43ef488d8cea1cc444690c1916222ba85dc71b217542fe40090bd917a1ee285dc56b02aa191c1ab875102ca42e646287c190de1f0285bc8bd117542d619d8226a1670d2c2b4875121630dd4857c8bb117a2002585c55d0ac22c2a1bcc46b0aba16021bbc37905e60dda856c1550ac20d240b14585883210fa2c1c5850a1a160a855c34506ed42a623584711925) (ReplayFast.packedGroup 6 0x3e3403d84cb1fde1bf42cb814b1ea21e8c155912702ba05a47899203000602123d1c5e702fe06e43eb87ff1102227c8a945978bce079c3d287a30ffe218c440860d0cd2165c7f547ada222492204dce8f03a20f4424e914d1fbe0e441fd81e71b5a36ac0f8818300fa05247c684cb058e3fbc88c85e30dfa08c40a58f5101ee449c0ae816b02d23c4c02b87ad010a00a4907802701360a748ee47ad8f4a1e7c3ff88a911021eb48c280d11fb602540278026a4231bdc37f8fed1fe219ec8e692bea29b0fec0f383890bca01741df88231036218c454887f0f3e446c9338feca237170437f91ee87a33a3c0e883fb03ce48ac88d929b02923e3403d91111f7e179c1e887d70ffe22040a58f5101ee45241658fef0dfa46143068fdb0b823fb4152914ca223060c88843d18bce0e440f3921124460f4288dd22b072207c403e911aa4573a3c0e884d9081a48ac0f881e707f62d6426f8b56a45748e40a48f8d00f20b1c8a4522989420efa0e8cfe7245e0742911c5fd0bea3efc7f5878b82fe488a0e8c78b07223f9c74781d107a60fcc7ed9229097e3e340a28f51009e0ec42cf923f227948a67f381d107a648ea908c07d00ee3efc9278f1283a31e2c7f38e8f24223d440e884bf254107467478fe703a21e2c9088f51253600b40f381451f1a48ec9158fef2452021294dc05b2536060c7df52298f4248a43d2522b80f617e493c82cb06fe0bb40a091f901fa0aa2914c8ab0ffe20444409228909b2134451885aa4231e2c7f381d11d1e079c91584bd097e3fbc7c685e300b24b0c5ad92b524214b0e37c8fed1fe24aae152838505e148ae7f3878b1d1e079c9158f8d00f603dc0a082ab058e0b2c7df8fef02fe179c02d81b90fa21f5c45587ff10222204283922983ce0ff49558fdb08420e1c2e19228a457016425c8fbf24564ade2fa92bea457079c95b922b01094ad695a83fd1fb548ae2f387a310c61f548a5922aa56f00c47ed923f07fa44f294dc05b00b23efc7c69111858e4442927c5e7249d452e03b91208f173f9c74781e71fbe0f9c3c5870b0e223fbc7f692c310fe218c3d1914b00ba0e243858fef07ce079c3888fed258621ec454881b238e3e342f283bf093a21fc43187a30f9e03dc95a8fdb009e045c16c92b702823efc039922ba49e3c4a3c5ce8f1fbe01741f385e5071207440f3878b1f7e48ac24e83bf1046218c3ea929b24a14b0e2e086f923dd4b0633d85d724c11e2e0e881830f163e3403c82c7039e17dc95fc6691fd51e2e7ef85e507123a3c1f3805d245612741df882310c621fc0c181d103ce05147a8878b0812013c91f811b054a3fb42e091ef0df23fbc92fc5fb24bd4af633786691fd23fc47f592b98c261d5432a41d1a45e074295bc5e307120f9c02e83bf238e12747c68079028203dc8a5d2b71ea107460f881d11f1a01e495c83910bfa452a95cc1d11f1a07c47478fdf071217941f3805d253a102495c849d077e206c454879f256e3d4495dc04f23054ae6163813f02ee141295bc05d07ce079c0168084a47b48f47f741d183e23a3c0f3805903a201f42fe913d07a60ff47ed84b909f212f47f785e3256a484437c866f1fe23fb47f4913b870a44ea95ac03103ce4ace43f92af90c61e8c04244b980fa44720e8ce8f028a3d4402c811d03e23f7c1c485e507ce1e2c204804f2456127427c83bf103622a43cf81d10236044c17080fb02f615d426b41d1809e060c0f38dab0bf612e4042920f247e046c170817b01d607440b9478ba4764abc018920f1fb60e3c3c5843d256319bc7f452af9fbe17941c483e7093a0efc40d88a90f3e079c04252ada20647ba955c5e324221be433786691fe23fb47f48feb25531744263c6130e6a18e2261c4c709854a9e3eb859d0ffe21e28afc55f22bd4a962e584910d314a8e45487aca54305147c6529f8082024a94ecff10b26142a3fcc8bd0ff20c1a94dc2ab05de0e147f85299a34a3f6a94bc33b0551493e0bf81db249d4a2622b9289252b17a422b91bea52716c432c5291828e3e32947c1832221498e36592630fad4a361c783b0a51746fc944c0d50f62207a943c5a10cb14a1629b853109994a0e0768f12a5030c34127527f887a0eca938c38f009649c293ec29d05e149ee15282f0a4f30b2c1774295853a0a541925277854a002293ac5ad0b5e009a939c389055e471c9289231a462208a938c43d075d49be21d84350a81130e2618540a4db1b3c2dd467f8cfe0c92935c7350ef549a62c98782a4cf02140a4814b00523e347a882a523b949961618324a4c71ffc44f4875915621d42ce48178306073a3c7c78f102d498615286aea4bf0b240e7525d870e00c41cf525b8c26196292cc49d0556050292bc4c12291495633d87350d5146ce3aa865a8d9b081419246c9a36620422ccc6cd0b321b22929c031243d49460bf85f10371468e8d18feaa49f08d40db524d904648c40db524b81e60502924c1491f19491e0239182a48b0e242f6849f077d490e25492418cf21b2a864c00d003a432291fc00d0032044a915d22b0a0948f637b84c1247748ac284523982963d4291bc129077d48d6889881ca4670a9408b523190c61f52917c7131fe148b6298843ea457164c7f844bb8be61d5425d91cca45300c41ce52278b7e183225dc5b10cbd12d625d84b50a8148968c9887aa447)) (q (ReplayFast.packedGroup 6 0x187a3a1c7210e851d0639087408e7f1c8439f43cf87220f3a140c187050112061ca8480834b06040d2417382ae05ca3a3c7210e8d0ebe1c783ae87570e3c1d547cf80f244b21e6c36522fd0f2e3919180877b01f488c422f871e450a0e7c55521c9046e03180691e1500060008fdf039e018c7c640018136046c00086f7109a3f9c20088808003026c08d8dab1f7e4a4404d83cb07fe3f6c2008fe707a63efc2f3817f077a46147a8887d10f622ac45488110f9e08bc0008037036e3b6c7e5823501d23c4a1e5cfbf0722026c08d806d07960f3425f859f0bea3f9c7f592910fae3e3691c8f12910312fc91d47d78136179c0bf8061047a06dc3eb87ff1102461426a8fda9b5b0fbc1de4dab83da4442426c11b0dfa1bfc7f78fed0977132c2fc82cb23f108be08d80f70136010442641b98bce05fc8d881b8845308a4186822e8237026c7c6811b00be4a0a08dc4bb02363f2a39bc3ff227912ee7c6809b1f7e05fc03281cf00e212ec7f38fcb03ba36ac8fd87d70ffe220439b81dd039e179c04d83ff1fb6461437e8fef256e4af26d5c09b00ca073c0388fcb03ba12ec7f385e702fe0aac1578fef0bf248e47898235036e1f5c3ff8881227a026c1ff9211230a3f6a426d21f24663fb239bd2b7227912ee03284ba8237026c25d8fe71f1a36b46d581471ea201043348feb0236499a363c04507fe024a33ec0712279182e01d91d68977026c0e7924908020f4603883b18bea44f21cec401072212f490441cf81363f7c1d883d1039e0f4c1f183d91fce3f6c90b8fed0df248f20e7c3d107621bdc0e78fe70dfa1bfc7f78fed1fe20b2c33d924c839f3f2c1e883b124ae3d4492a8fdf0bca0e2404d84bb1fde1be47f88fed242e3f6c01d81cf1f7e0774334919f1fd622a4407839d0cde10849548fe8891f184c31c41cf87a20ec492b8f5101361be47f692171fb600ec7f8925500da1bdc7ef83891b5a36ac0c186c703da0b1c40e82ef05da07240e788ab06fa0e0414b85ab0b5a167c2d485f710220c947f5839d0406123c21086a9083e1cdc25a44bb87a20ec437b84c105961bbc33491a287a30ec437b8fdf0bca0e2404d8f8d07a23d4407a81471fce19f41ec860b1fb6485c7f686f91fde3fc495a8fbf02fe03b40778f131db600cc903878d1f96218c3ea84ba8cfb19f47e5481ba46a46fa33ecf8d07a23d440a38fe70cfa49a47df43d19f960ec437b8fdf07a20f4c1f1929d1fcd0f467c683d11f7e19f67ef81dd24e64a847f743d187621bdc04d81ed256a4b0c7f743b19fbe0ec47f383e3109a17946d68dab1f9607743348feb07a23d441de8fdb103622a443d860d244e446c7f885bd1fd23fb439a83850c261c3c31c877b087210cc33e481b87623f9c4268fcb03ba206c7c68fdf07c605fc2f2838924390f4604d884d1f96077440d8f8d00da3f7c2f283b11fce0f8c3348feb008203dc92c88a910f61834913918522363fc42de8fe91fb63fb439a8613071e18ec08b83d1257d206e7ef83b11fce0f8c4268147103649cc7a885c10b863fbc7f6920f1fb548de2e9927087633f2c04d8fdf246e0f647ed8045071e0f4c1d885d3256148de7e5809b24aa21340bf8fdf0bca07748f7887b11521f3c0db82352505206e0bf85e5071247bc43d88a90f9e206c91b81b8a1ab0d8486a484d9fbe026c7df806f109a0f4c1ec8fdb24fb01140f68092913b03f40a0484d81363efc7ef85e5109a3d4495a86c71fde208c431889d25823f9c24f927d1f96026c95a8fef03da01bc0c18ff10e1e3fb433c86cb0cd20aac94a8feaa4fb026c0f692b5008236b46d58ff124fa499c96291831f194b167f58fdf1fde3f9c24f809b023a134c0768f1308ae32c2960c09b03da36b46d58ff10e2649f4924926783da01bc0c191b50bee09141259266a4fb0e0493e52bf86764714112484d81363efc037818303da4afc7f3884d039e17dc92452bf9f7e3f2c934cff10e26026c0f6806f030636b46d5866f0cd23fa47f591b50bee091412581cf05760c941c0873d24d11b1e04d92b51fde07b403781831fbe17941c483bf238e12747c682c7039e07242fb848f1fd512ee36382ab09754ad603781ed24454a863348feb0be64af294dc7ff0fad4a663aa86eea4af026c020806d01ee48cc7f686f91fde0b2c92b525982fe0e243e7881b037249641df52958bee073a948c1dd1f9549fe20d8444a4cf073c92fc2bb0649495604d85bd0b864a62926d1cd24933fac3348fca897705fc0db8231046e12ec7f5523981da026a3d1c5f30f4548be0228403241548763e7881b037206dc1df82ab046a127490e484d858e4a42247c231027e05740708f13252a115c40f87b101ad12162b99156877b00ec8c2910323ad0e7e01d83890fa21f5c45587ff102220941ce839f077e0ef424784850ac6104c291884d095d46c68d8860ca25b060c168912ca4570b2438582eea453060c16485fb0395046e14e811aa447060c92f51f58bf247d290cc867108322c4420520f8e0a4b028ebc3870b8648628a9c389245145368c3854101fe120204dc09b1f953a3e1c3839e913f05fc0dc43d180960f423d6c17f252a08f492647a38eaa1baa2cbc07903060b448eb43d1871e17948f792270b7a49fc7f441d18ba2495204dce8f03ce07441fd83d1093a45347ef809b25361eb47df85e70292) (ReplayFast.packedGroup 6 0x3efc031844f076a19b43e98fcf0ba6224c3368fcf103e1ec40778ed7012e035411e8fd10c263f5c301869691273c4421083b28d2f174c40e88930f5211c4059820b0c7613ac394873519823f4c38486970cf23f527a5cfbf103a05fc031844f071201b4077916f1dae057404b91e7027a3d340798f4a915722ac06b4fbd800222c433980710cce265c7e84f4f82ba3c5e2bc817a9157057445581ba9e233b3c8d784749e1f0d941924f05a1ee1bd2780c5530e7d3b4e152870f05e13b2e2e983b296b301b48f349978bea448215ec2bd028122a60308fea8fa7470402f86731f92113c43c87ad0fa622a47e882ab1fae25263849298915301847f28feb1fa903d62a8843e818b184c39a863a800b00040028f01018a01bc45480f51e0a3c440f68093008a00fc7878ecb00ce460425492231e2d03d6062806f11523c04002800116b2017c76980930052011401f804101ea113c339881b9f8e206c76b40f580be3f6476c8f4f070e3214213809701ea203c40992a300161eac4cb894901620494068825b1f913b4e0f680c4990b00dc8724b5980de22a40f68093008a00fc769411f8b963a3a062c00122863c04002800122f246d47f780ef018a113c7de8fc91db245b42f3809716b2049444c40c59fde2d548b691c10712017c0bf85e71f7e45bc40e8821104a048c08f812510ee4a6c0dd8235018a3b5c3c4918100523f1c90a8fd3190a1bdc37f85071f9932166428fd70e1249047ea51b5a2f23c040028001236a113c45851b59fde017c0e980ef236a47043e9812322dd47063398fbaa36b3ef47e48ed90bce46c604b91a2a237025c44c4fef9f16113c7f751199f9a051c7a6510196b204945584f15846a06da780cf0100024464038911b0cce3c52780d10100de22a4000927d1e01455618482d2a20345e400091b522aa077488051558bce0004002915500be03bc8d89101012e11a48d151b587be3ef28d8c3df1db1468e11a8fe69feb12a47fa4f8f9f1e127c7c84fef9f0a01847c58f8703ba3fba8cfc27b0205460601b85e521ca3e2691a83be903700dc87285e510353b4e7698f8b1f1217942278063006e206c872517f8942128c7f2517b84d642ca8bcc071227d45c62bb8172a2cf106c0524da99b4e36a42a0515587be3e2a877c36121dd3c2e18d82d28f1b1e343ea40f7884e4652002c0f7002201b48b3814105564554163803f008a00a400080051e223b2c7878f0b21ca203c8578f8d03ba3c32002c44f1db23f647de8097070e43940bf8061101e204c00587ab0009455607b8001008a4554531516f80c63efc40f87b101a6035c04b82351dad45b67de81dd1f9145560369154a2cf01b489f5155a27e3c061ef83eb1fb103de036809300da44fc0008f0101de07b407b88b1089e450e3398f0c9e03074c036913f000207b40778469228503de0e980f70ce63eec8aa87d31e020aac8a4515582360e247868fbb1dae05fc76787d3012e00cc41282ab24961e428a6d0bd02c5450e1ef80f6a26317948df512d80c208d42f381b6a23717d41e7511987be3c42880c3df1f911f4e767859ba4623e320dac5931fad03de7888ed9012e3ef47e4823500c2166c06a80f70f6205043e982ab03694396213918c9fe3018c7f7c5f1046a3f7e7ef8ece9fdb174c1d74f4b80661e222cdcfc91e223ef47a78ed902fe08d40308033012e03543d787b10fa606d40db82ab0b36050407987889e03046c7a68f011e963fae7df85f1046a3f7a7f4d0f70dd53f9e06a9201036d3f7e412929b036d22f62fb81cc916319cc7e448ab855604fa454c5fd079d228e86d914c913717ec8e5489980c2480a448c71922e11eb62f487ac9113060c898488787c6446a442c057249d220e388926090f301a4939486f8712471a436c17d22a9218e38c91788e8b1d148b7442f88c610ba0afc15502bd05960aa81648e671c64399419382fa064a0c8c17d03210e6e1c3839a87430e1c1d0416782aa059a0b1c15502c505860aa8160837705fc0dd41b582fe06d21dfc389077d06de0bf81b68e9b1c6c3a647538e361d4a3a7c71b0e9d203638c91008e5f1c6439743bb87120eea398c7190e611d4638d87508c170fbc30541d18e0607423e1c80d0f851ede40687b68ffb21bc3fe484590de21b2419c86f108920b643788328fff21bc41647918ffe1e423d2c7ff0f491e36431878c9047218c411482b912220aa3f6c8a30fd9217e458885e8ff722c43fd478591621e12414c8b11051218645e886090af22f442b47f1917a1fc243bc889113520ee44c883a8f5322ac3d4400b9152002a308c8870c212186441861090bf2214308459d90f2167242ec8770b39148e430852290b7216c291485990ba148a42bc8570a451ff642f85228ff7216429143078ffa0c1a3c2c7fb060d002e3c2800a8f1b1e3400547918f22002a7edc7350ba248827e5c5b10c753efe2f88069089e46fa7c6c06924a13d461c891f69e2706048f54edb830646d20c7c5c9031d3b3e03491c09ac700e476748818e42459a426c56b22f52046391916c8faf0e3c6b1410382b2040a342c7250d0908260c282088ebb1c8c3ae47618e461d823b1c7230ec507360c181cc8397060c0e5441f8726107a0d6c181035906ae0c081aa834f06040d341a9830206a20e4c18303910eb61c783ac87670e3c1d9461f8e4e))) (q (q (ReplayFast.packedGroup 6 0x6048a39373004e111c6e881d3072210ac2e380371baa0f644c791950122206467687a526e14de66dd82351aa54dce0ac815b26fd47861e991e09a5b4dcc187831f045614fc0ac852d02b64de410882131a4206048a38027088e34b41c885a51a5e06a49bd8d3107aa263c0488408a36f056c0ab80e7046246da9bfc1a9030216940135379861e0c7c115937326f214b429f844726f625929bec34906e525960ac815b12ca259c013537ba6f610a42128d2ca6f734c42158e00a6f30c3c18f822b02b2056c1c788d5004d4dde0f181dd1b394dd61ff81f0a6e719cc71d537180ba021269ecd3d0cd234a24acc15902b625644ab8026a6df0844690536d824a05829b5c5fd00fa48d29b4c2a3034d4d9e2a490e10e614d961a282b106e64d8e3fa8804a6c31c9c30c8540a6bf0e94207535d825e04d4013535b840609529acc38f072610fa9abc54708614d5634f86a70b754d4e2af929922ba15fa9a8c5ab0b3e1aba94cc35125314d3e3dc8582a69b14dc29884d0a69705949a4c7b90afd469e1ae836b0f011cce2a686950e66469c9a253478c2a107a9a2c47909be125a995c35726554c2e1b492cd8daa095e2b9876084a7095c18a825290c7151c9668862a5ab1894135930aa5631d3c95892d4a623119498548b58d6e4c423f6c3690ec51f7634783330c4a1cb445988b50fda1f7499041cb8bf6072a9a1c54910194d0623e8102a67f0ce488a533d8a4e1342983d30711654cee324933986ae15b43a853378baa06a299ac0cf0fcb09043f2845ca667153c3985331858e01e4893532f8e024ac43a7532d8ea64cae85c8166a26f030c89b47d98ff21f6410c47e38fc60902994c2f505614c9e03c81c8a64b17540d353238dae1d823f1c7c10fc54c86134818b04320c14146531f8c921d3298ec27305194c6e2a284e90af54c660d385d90baa1d1a94cc55f25314c5e2748496a62b153c431531385fa0a3a218c41308614c4623c84dd095d4c3e3b9930d8d461d0a985c34b0c8e15a444553098ae21d92983c843092d4b5e2b292d6a60b0d2c3a753038c461cc296cc56925b14c0619886950e5d4bfe42784ae914b211445252f781764bda97ec1fd06d2095297dc56b06ae4b6297cc6490ea14bde05b8026a5eb14c422252f383fa039a978c44125df174c94650dfa1be1cba94ec56d25394a4e2a6870125261cba976c62306e30dc4975d0cf0e614ba6323888aa5cf14dc22252e5867e1dcc2a98742a5c71ffc21642b3835e0aca87ec33121fa1cba970c7f50f794b7e2fb81caa5bb42dc3a852db8386037c12748a79016229a96cc6470ea14b5e35b874ea5ab1a4438052d383620aca968c41308b94b3e03a8026a59b22dc422857aa59707bc8a952c9817e08aa963c07b224d222e4458750a58b430c22e4f058be63c12418c83108b14b0e8c386aea583193c3a850fda1fa0a3a30ed0c11019028e11580a30c3a107a95fc51709254af6154831b044d4ade2a6868d0e5d4ac63cb88c0a55f210c24952ad86b60952954c6c50e9d4a8609482b4a53b0d4494cc6b90e9d4a5607082548fcb1f9441a52938f2e22ca427c84f11891ffe3ff88b6a52317640d35283883e150293ec1bd049d49ce03d913ea4e3173c8e05269808606a2930c5f1036d49660188084a4af01d47de47c7805e1f1c90e52559f7a093409b80e6a4a3016c04243078bce016c294889f04e60d3412087e1060d112619782730891493e2b88760a49b01dc1d8524b85420022924c42713c5047e248811ea4834abc3ea4f8f80ea3e3a91ec5ab252548ee027928ca407176c90152398faa0f4c95752358bb601447fa523380f20b1c40b42a7809a176415381aaa463012c1d6522787fa4a32910c5d7076548762e291c0a423176c02883b2a41f186c10452098b62168435752078056015c042520380a24a3225bc4b709661502900c23d0a5147ee150811090b33a3c8ca854b08f220ae218882b10b11e2e2f5878aa3ef0a840d551eb8b9e465207bc5cf01ed472e2f4802b2395187e20c861ea3af20643d28084a36f02148db81b6a39711348d651c78bfa07328d8c0612361470601a820f232146d62ec81aaa2ff00f41ec8191228a47ba8b7c52509a145b62cf913ca2a7010c0495143867643aa88ec0bf088544660378092a1cb03bc222509390321e4c0c8505789420f741df4ff5902e07340d590d503513fbe2ed81aa9fd70c541154fe98bb606a27f2c04303491fce849867320ad14a62f381df036d11260fa834d0f0a1fcc15a4443888614a42244fdf8be201a411b844d1fbd3efe2e192ad19093ef612685f722553e3e12688bc9db73e3c2508ff49127019c8a947d38d3616ea06bc15d02f500163e98893000a035c000844f00c60f4c2f291bf103e1ec40778eda81a7048c0694edb8ce622c476b8edb012e08c406a4f8b8afe1fec4334f4b800222c633986671fa1224e000889311613c4610285ba8d97128c36548ab8b5218e2449c0d700de44721c0c29f07020bc240dd17f1f15035e06b87d3a286000234bc5f31fd1035e00091c1000a0f4c7de80011f7e209494d881f0f6217c4031844f076a1a5c11a80d7037622ac0918fee8d2f00141e98fbd0002018c22786971f9a100c077881a8d2f00141e98fbd00020ed47a58fef09b2101434b86fd0dfe3f547e9920f22311a5e02284a107a6) (ReplayFast.packedGroup 6 0xa9e67e83eb19e504660038d39023219a4685411987f21f1a003cd39054e34e408c81e7000e05640ad802b098e451c67084090ce638dc70e8e011c9a179402e85c30b2602143cf920d232621fc38191ef093a1bdc2804ce18a7e14b40ad8159098e451c220818f0baa04640158d3903ce001c1c88d0f0c2618e46898ce10f42444c67186731c02393408f87351c85344e3398e369a1f34e433987c78cd238fa263cd390232079c00387c71a26131c90e86691a1e1f2c906867319c238fa263c4c71a71345e92680f08f8f00ac0f3815b02ae179402e91ad0f8e00048e5844f1b66352c8db80e7049a3672689c1e70a7e14d4296853b1b521f1c334805b00ae01647148dbd1aae36441638fbc9a1f079c3e3866900b6015c72c8dc327063572671c15902b606048a38027009a35dc6428d7099c300ac903808500b601647128d892706352266ec5f325712666031928a9137078c90e4119912634e2003cd390232001c449c67319f9001e69c80070ce63802003cd39031e0c7c0ac830f02b6451c1128007054f19cc69840078ba6079c44982a7000d224e0ad8159228e131e3398000854f171490e914523d1001e01581e7041e48743e386690f921f2c003805d00b61eac90680b1084218f444986131c51046669c818f02321bfc37e84c703ce0a9a263cd0f1a2e074468942a7831e34e408c86fd0dfe1bdc26c8031098e0a9c40791930cd22664928889311361394381489b913638b2449c8930bea17e473649999a72063c08c84c70cd21bf437f85df0bca179c4cc489b8a6a14ec7148e2f1c6236f43aa867b113526660c788931331131e01886fd0dfe170c3d091131d1e19a426e8cdd0bbe17942f385c313320e442634cdd8cd233843cf91930e0633744cc4ce19cda39c40e88e6899bb17d430983910cd21e7c85787a12226170c263888500b606dc11893710cae359c3aa8d648e0701741df41198232079c66e87a1241a444c43f87032309337608c81e70b860a9c889887d0cd246148f491ef0bbe179c4498d2f1c5238bc6de92070592495c6ab489389b214d429d815b2242224c6e584d11cda350c92a92071ac9224e8ac8893257205246cb48938292366a153c1e700620e5c305921f010a0a9c02d8dc924ee35aa153c08500ba05240ac815b03060a9c0f488931aea014c6e6489382ae224a153c157010a052402e82a711274cc400482a51b310a9e6ba91111ad1046666e80370232074c0f181dd19ce33a4449860b243e33841538d0e9127488c68985e309b214d429d880f232619a468585f72466338c2688893224233e208cc1190bc6179c6898ce9244607a4673921d0f9645043814119806e170c0ac860d1b5a21f467091130f9a487c9388d0f19ce0a9402681189b9b0e4401347038bce17942f185e10bbe170c38184c71a16344c95c8d16898f00c492991950842131c7348e75257239da263c5d11b9a39b42638e7a9b9b174433d81d11ce237346cac613237126667178e3103a238b2381c4d9072236544cc8cf91c5e38c492987031c59394e0ec8da09b2b0e3c1c8840a9a7334e40ac81571b2a04f409d82ab058e0b2c6db8df31cc24e149b78e070dfa06e48f4805b10fa33b48898e529cc314ec26c8535099a0e446f986fd02b2056c9c48027030236842e281d90372016c0308ced01da353a6cacd391b1639846ca9274a7130fd46ed4e619cc234e29c2c3fb07de33b40228dd0a6df07640ef8da1008633b2730cd8b1cc2010493ac1471ad939867308d8aa3d3178c37e860c9cc305246764e53808a01046e8860b1ad938960ac8157097e04f2703c5c30b8a37440288da09bef06741124dc583a607948fb8da09a7334e46f04daf8922242a6cac159022535f60f888ce9abf05640ad85b723d134e66fb8d2d82ae164c1c2817a8b8f110431e442982b2056c93a418f9a5a341c2e38dd100a201146d08ced03ca34b46838de71a52171c6e880511b4208540228ced0052063c3e487cb0f5648346ed842907f202c400380848b8f341c6948de71a5a0c3c18f822b0a7e14b41cb85c70856111c69c82151b42010c0268ced1ada357c0a58de09abf01346b6804319da00a46af83f3232a203c8578d7d034e17646f7849114e535f60268d6d008633b40ac815703a605146c591ff027a07a415584bf1b6e3e346ea4d5f808633b41f98a61009a35b40218ced02b2055c0a28d8b23fe04f416a84f902f534e6296853f072e111c6838d291bce10ac187831f045627f2683c66f1a5a357c68380431b5e35f47038d390052078c6ca83eb1c75365693887cb228236526afc66f1a5a35f4703802903ce0fcc6af8dc50cd239826e2d371049a4e146e24d5f8cde34b46be8e071a720fcc0f38d5f240e1e848898c851c75365607b8e3a9afb00a40288045009e4dbc6d78d071afa07840a58e53028a365443687c5215e05640ab91ff027a0aac25f82c71c4a3e346e25387812e02c29c2c05b0bce46da9c1c15b02ae09340735381810203c29bfc7cd0fcd4dee16391fe9b0f05640ab81451b0e0b1c09d534b8ac24d2a9b7d37b26de34e29bdc20f042636ba9b9d373047208d46e353738a7e14d4296853b1a9a08dc6b0537182b6055c0734d2d861e0c7c115853f0a5a34b46f38d2926e211146d0821512ca10a46ed53719a52379c187831f045614fc0ac852d02b6)) (q (ReplayFast.packedGroup 6 0x382c437843d10da082c06048598ac6170c339885923292d5666c8563014e054c02580491c1636cc2e191eb0ce621662098858966726440ad80c1044600024c8c43d1c0122a66878029006200bc334886f82b6382c6718db28f5b1eb41cc89651a1e056c6ea8deb0bca21bc4c888938052347a437cdd5030601d45aa815902b600a40188027071e37423d6c39912ca343c0ad886f00b6179c4498dd51bd61eb46a788a9166646b468fc031005e37446d08ce3887a088c06048a980b6003401491b6912721bc1cc86691c52259429f85350a5a14ec71f88a901d63582437cd6b1b6d0e664b280071ad24e0403a8399112621bc6928dbd1b8e472c6df486fa7020e646b4889310de00ac69e486f8bce001c02a8965010a1e7c857852910de08dc6ea8b55966646b2437c00700aa25942f380850f3e42bc44f82ab23260c5c03985351c52365c5aa8879077e39b424e870b0dde34b43b143999ad2224c0038055001a259443787d5241a0e64042486f92ca35a49c0889319c6343c309800700e601d467c886f1b7a36449098e2e90df001c9c0807300ea01544b28d1f005602143cf919310de19cc6df8d9310f2391a437cd8b10de37ca68fcd1f1a4a350c1f38878873300ac1cc4d659aca17cc6cc8d669b37170c8ca4d998c261d5432b489387ce224a4c8c9911baa353c6f585e108ae46b26b4c007010235a26b5c6691b8d35a603b80f09aa7447c3984d4b9b7e08d46ac49659a1e258e4b281e712ca258c0e98d5319d2001c03c8d4a9aa7079c0f28da092cb25943994d4b83a6362c0f28da10baa33a4003800d1b8a05146b64d3185b204fa674c0491a61339e6748ce69a731b9c169478f8f1e4a92674c1df03ca3672673cce903b2339a698c5d5044606a2697c0891a3134a607480069a430bc439a82a892cb2594006803f000d346e08982a8831f05640ad818e9a2f0c3c296863f0c7a17443a1496592ca34640378d169a3303bc0034d17a6ee394c6db496583a617540d4822312ca001c04492ee99f317cc32c4965844633e4003806f12c933e629f852d0882001c03580711bb6353c6948dd11baa113c67c4d0f9a1e38ea689c15902b6060c03e80269a1f19cc6f34d0b81de10220ebc1d7010933e621383d5011231c2679c0a7270133b603c82c7039117ae11e85eb08a23f9a671c0df000d2e762b6816496ff01d40734b559b2e052472c4b339bb611346ea4ab1909a266e85f837293230f9c6ea497796aa2cc40678ab092eb01f48e34973889e2cd24b2c1dd0ce636fa4b1c1df03ce36da4a0c56d253a42e48be489387f2387239bc07501e11cce4498cec898f1b54266439982b200b426391fb1a35063e2d285a7004d046e03091a2800f001c08d818312c61cdc7008d0f0bee063c0ac85350a76056c4b288170732175402181ab004e0e4470e92232466458c15082d91c8e364c26b8e431aee12a437c849119810e6639b8d3902362594003818312c6380429f852d08820c7c18782250e6600040f18941164e023459283991651259600381ed02352566884919492970f7c1f58dfc8e6f19cc69c47339a62083c0004461821e1cca08dccf302360c3c18f8973044a25640038d39031e11844a5937712ca00d4107889b0f921f2c3d591410e6e32149bc47378ba601144a08091075e10849c38d57008a10a439b49659b3a08d46a5494b862e0c7c12788db12b234e42308317063e093c08d830f12e60894003853f02b214b40ad89630882252c671802726ee259410783eb1b4925960458b2292c705640ad838f008a009a4a5c9591a720c5c18f824f023625cc003853f02b214b40ad844119c6009c9bb808d01162cc2230c317063e093c08d897312b2001c69c8d2f1a4a346469081d5046a11822e3c7670e8511861c8815902b611842148027227a02444a144618a7e14b40228441011a022c59a8b3108c22cca08dc97312b2001c69c831f02b20c5c0ad85c719e6093c08d8d251a3234840ea844f046a2cd44ba808b004d046e18b831f19e6093c29f85c7061e25cc1128959000e34e40c7852d12ee252c2208b7f084e258c08d820f011a2e7208dcd9d0236352c2f8844f012e08d4945496382b2056c013896519f2266a4a5c317063e093c4bb815902b601140139377129602444b18cf91321252e49f894b19f3083c2278d4a92ef0f545bf804512ed2dfe6d28d531b76083c227823516fd25de1e992ee8b8f16cc187831f12e608940c785a50a7e14b41c785c692e725640038d39031e14fc18f8159062e14b40ad8181228e010c2208429004e338c679824f19f225cc92d937292e725cc4bb8427089e354a67ccd251a32113c11a897699e703b40034ce38722001c69c8d2f1bfa109c07683911b7a0c7c18b824f1aae08d44b94959800e05640ad8ce31c3a0e444ac81810086009a4accdbf1a62001c69c831f061e0c5c1128001041e0754076824f1ab208d4591808b12b1338e6df80071a72338c0ee8d31000e34e4679818e928305640ad893f1282009a679c5f100d2056c0ab80e71ab2025c78a91a30fa2115c3e68e3f0c2619642148043243a0002671c31f062e03b41274ce1844a18fa3e3d18b0161140686381b6898f00bc0158d2082331dac0bd40078232001c1e984c719fa0f7c68b8cf8898f001c08c83d307f20f9c68b8e1c854f0a9c1f983f91c01) (q (ReplayFast.packedGroup 6 0x43b413c85ba8fc721341a987e28dcb1b946f94f119c5a00340229121081939ee1288e6904a939de20c841b041139d6025840e9ce343b47888324977b0d1c5de4e6d823a06bc15b4e6980ea205a730d2e1056d39660ca81f0977b0d145de4e5384f20c92723c5a30b3e1bc2721c32521da08042dd4e0b8676382a71fc079111138ee4cd917c9c6342fc1b74e2f8362402a716c40f080a01c48904e2980de0722712c1fd0676026c86b82249c470c1411f4e1d813e0822707cd2519f20f2a705c2271c0f0a4c1924e018aee0dac3b24dfd8ca616ea6f9c6df0b7537be100861e9bd7202c1b94de7869205926edc6510c3d37561b183249ba31f0c68f4dcd8256159c0b14dcb8a6e10fa6e4c6232665371e0fe90b49b8b07f41134dc38e36457a15cc3d9057117ae03085ea9b7f0cb49b34dbd8a8a4c5a6ddc063251136de2e7917e9b670f7c7df4da987be4602696c35525f1252e2ad8d2c912717044a545cd8b9a224a230c33108c1369e23193569b4b159c9b64d9d80ce415a6ccc05b24010e06387838081ef00d407b42bd81fa0af2430c0611e291c7e38f88608c231c7c308485f8e3e217a3a7c56d0e9d35861a88d609a2f0cf468b4d97807a47aa6c9c5f31b31364603492609b1717649b44d898a9a4c0208fc3f124a500ee01d811e809f013c9134d8783ba44b26bbc39123e906b62ea81ac9a270e446894d7580a23fa26b8c0511e2535ae1ab90bd216e35aa6b6d2fb22ba0de26b5c56d0e9e058c35a811d09a135a61b48653038243e26b3c54708e216026b2c55f08d64ba23a7c3570e9d35862b292a89abb15c41b287609ab315442ca4d57a07e05247ce4d4f8abe15fa6a6c123215934de2358d429a6b34dc69a85408e9b45ac0b142ada16e1d443a6851b055a1fe26a5c3150612089a6a4c567024a058a6a1c4e30b0534f62b0871b0b02457c4328645217a475406181649a5f15fc8ae874e9a5b136c86c4d2986c249f2692c57706d61d8268fc4130a96148a68bc6a30e810266128825501324b3a671c32d256d336603a91d899ab18dc4404b558da649b2598c36b22e106b602482230359264621984390a810ae62f280310b860ae48f784ef09ca3e2474742b9806221f443d911323263a3c26f8702856f0ae417e82b68a53016c294497780da452238ec15902b61c724b9c6130bea19524a5c5e30df21832449c289032121e6006913c90df432489e473380e6039a04dc09b0e6621bc0358d2890df0c5c18f88791a3201bc127808700e225944378e231bc235746e1823512e638da437c8931a3201bc043806d00e214d429d8879099e0c5c18f824f12ca0fd470e886f1b26128459b489390f2259468c831f0a6a0c5c29d815700e20224037806d010e093c2678b312202362c6c482351a910e662e78398910b173c01e888490f3224c43c80711a3122a605f863890f3224c68c88a912ca343c18f831702ae01bc035824f10f238746ab89771666252a43cc9651152264418b806f063e01ac12785350a7e01b4687852d0a762d546ac8d4d1a920f7c7ef88791aca35825aac96511520c5c037831f00d6093c0ab89771a1e0f641ef8e011667174c8d24991862e01bc18f806b049e055c6ea8ddb1a9e0f7c4bbc08712ed22a66978892873300f41cc489381361cca442c11f0512424a437cd4b1bb521660a984088f5b00748e14399a32a44248c842a781d6001a04dc0811a1e0e6404d83d3246e0a9a38ec1810092009a0a9c5d30096224a04dc3990102343c0ad87ad02a600a4018802f13220304111809a82a71eb40a983990e3a216443783911a26012c700485992ca015403e88588e3b1eb40a989650e3a221402a885980ee376c42c8dbe910b1c743d6886f9b7e016c6ed89650bce46dc42ccd592482221238ec39902a60e4468980470f5a35dc4b281530732170c3d688590f42444c3e68e8f00fa0e4468980490b861c7242cc07d010a21649c18e3f0cd2376a42cc0571ab11eb633987ac8e3b1c746c347ad87321eb442c804b0092011c4b28da11ba2381c6b680eb1a9e015c04287a122261f3438e8e8e90b30e643d6885902a60e44689896510de343c3d091130ce622a242cc1530722344c3d6839912ca056c060820b10b221b43e5920d10df021402d805701d6353242ccd0f02b6030411186731b411eb61cc8d0f005200c4017802d16aa36946b885d504460a840d641538732343c3d6861310de054c0148031005e19cc5998d0e82a719cc42c89651a1e387402e80850f42444c0a984211b3626420a9c96500ba02143d087cd2226343c053815b0182082c111886d02a63b2c6d24b558ba6224e21e83b290b3343c30980bb017a0124023804b014e25940ab88590f42021402e805b00b236f49bd8d9090b3259468787cd10b235c46d285c5032218f414485d11c1d21663e6911312ca170c74781531aea369c38ec10f0321054e2e1838712ca054c02e85e5010a46b43cf9193077e216438e871f19aa05f43c3486f92ca343c0ad8dd500ba21bc04287a1241a444c3e6887f112622a4060804b008e381c6e88d6d23de047c37b8def1fb6345a454c421087a376c8c68dd091272594687820b044621b46d0486f82b6224a3d6c3990f5a22a443786691c5121be05389651a1e054c0ad805d0bca46b404287a10f3e444c3e69193077e19a466c8b5510b2) (ReplayFast.packedGroup 6 0x5147ad5441908a160aa1fc4e3198313cc2758cc09aaf355c75044ab8ab612aaa1ec4e309e631a2a1dc5b70b5a1bc2896d0b7217a07f41b0912c82bf0d4c0aa815ea5af0d2c85892d6a2ff0dac8bf54399b9a305aa1bc3531a9150ce12d9432a85b055ca168172a86b174431e543383ea08fa992c18b04d23d32359cd75264a1acc22153db8a5a4f6c4b253a5831609a47eb423b89ca04949bc8d4882bf42f43f887f902be08ec15842bb864a0aec1274aefa74a2bbaa0ac34f282950c62ec86aaa85f1764358542d859e0c92a15c66d209150a61b59207259a0502341c2cb05d50b3e1678682a7870d149e154278ae61d8aa12c6330d421d028bfc1570e4643b48bf468381fa1a0c14053bb869e4eea969c1b11c464b4aa11c155139d508686788ae848f048c123541f83be402a948d291264a1d02a08c6252821507611e900a851f0ca4147541b865a1cc2a0cc47d02060c742a051a18bf246829a2c10f2689505e8ec86b9282b1ef43fa91ea98830d3c1ab8c40a82707d41978784a8231a3c39651eb84e647aaa07c081029d4db61ab936d25ad50368608dc8a1df030c87742878fb61e141438218a81743fc30993e297432e84650862717592e863118ba099ab0cfc66a5409867e1a6c3a15407867e0c92a02c41919f1500e11286132803175431c53ff8142107a7dfc4e51f7d4ff632c8e00a7f74ee43a053ab86ae4eaa9fcc1bd06c248729fbc1bd27eb0d8487c539b86964e6a23fc47f0d094d961399364a7e70d9c2d785b50caa4e629f8cebd1ef605147db53ef8b5e16d432a53eda17a42dc89650fd8d2a153408790fca7d715942b48caea7d30ca49f053e7821e2a329f2c3311b914f8e2cf8656a39f04a48e753e186960dca3c6c3890f194f7e1a2834b18814f76092814ca7b315549ec50ef823a1ad432290eea7b7188499f53d98c621a8439f51b786ca46da3e9c55511021d0c31586310fa54f5e348828ea78b1a1c9e253d58c9611729e9c767240d4d5e1b19356a7a306f4877478d80d21e346c84247869e1fc485e82b102be06bc061824e813f091c04f53cf849e06bc15842b38d6a0aca8e7c3510d8a473c6b053cd86920dba9e5c225278f17549e342cd859a093a9e4c27b06494f1e02181aaa78b062414653c3a1c64d8c1b7512d86ae44b26e6c34f1b994f06456880ca77f0d4496c53bd80a23fba9ddc12b0ace0ad49708162a77308ac113804923694ede1a592d8a76b0cac10c4dfd8ca237f29d9c5cf12b14ec62b6835702c52e761ab8b9ca75f011422153ad87a6365a9d5c373217e47629d4c3c108194e9e0f98258a74b04a40918b16a74719140618252a74316c42d486f0a73f174431d539d80f2094a9cdd1710ea14e660c2818304a14e5e2b98764a72b4b841585393a1ea06a29c8c5d50c7507060e082528d9b1c9c366538f8b5218ea9c6c133025a009a9c5d20f271301e41274e538e4a394a907c255049e17dc40b45c7867a1a8c2e3495992b2064204fc09f241d4e162778cbea2ff1554440862b22fd4a8635e92a0a70711f42a0537b86560dd29bcc7bd0f6a05329bbc8ad0e614c8e1b2932282db05b44514dd584ea37529b9c1f50fc54ae62b384df25714dc619992b68ea723143a9536f9cee0c929b6c8c50f823522156c3550fbe0ab29b4c57502e54d9e1aa864904814d5e2ba813702e51f8e32587e2a66715dc86d53318d7a11e43a6c5670e994c7e33c878e9d2b3a540ef81e51f754c5e035806f049d4c0618d8299044d45fe3908d25079615dc2f9917ea5f31c8419d8e0b044e14b41518746a3170d348c5528986760a4c9444e959d1a076474a52f5876648440258224a5d316b42d98654a59f0cec35386330e814b062a6872a8d3b11ec368869d1f794ae623c874ca5530f2c70087090f05451e1ab856d228e4ce2749c1e31d254a961ec8eb4a43b0d5c90e529d9d360774755529389ea053a945cf65028a3e92742c1471d094a2610e8324a50f01b409d527d863608928e3d1c71d3549de2408540a4eb159c1ab8d610256451a936c06d028148760fe824f21f2030c322921d1739498696f81cb0ebd49560e28250a4a7095412785f724a301bc40b5241a09a1984825522787a6183290ed0b926711ece3f887b29be70da46f952078dae3492900ceab1c52402a8fdc5651a5947d61b390d0a1b3137c86c51eb82460ad28ecc56d22f9472e0e583bd039201e426951c783b23a4a8e1c34506e501d62bb836b00e946de3738764a35b06bc12951a38d6a1d3a8c6c32b1409462e35c931ea30b065411451818ca6455a6f9c6530ca237ca0a1c7670dae050c3a1517fa1b604527efc3690ca609442fd8e0080eb01d47ef8e008a0315a4960406580ca14028b8cdeb118d45ae89784d2a2bf4a3c2695147a172058a89bc1871e2544b699c91371739447e29292f4a2231c9c1008324855b0ab411f40e582b209dc86840e381ca038a86bc4c10a09431e34684ef252542b633c86f90f1d424e2ab85409987137c66150578ad645f27f4c6870e0122261a4899b1a9101d62cb888900ea2cc27f3c59f250d3f7e92b888900f205ca7dfc129029939c61d18e2c987b0c6c186831f1ce1038e071802695df30f40928aee9f7b09e4342478f8f1e00ea5d0c62517413e2613c869d22c13c562a78a76890b1b542424f1384ee009a6f9c33b21a2))))) (q (q (q (ReplayFast.packedGroup 6 0x390470f924d1ab51a26392872105461c44a184415a85e074c6a892b3082a21fc906951900b6074c6a892b310fe483443d91930f16361c2f3889f055614a41188e0d1aaa1a249098d8f00e6543c6ff91bd093a4524042802d1ae51a2670687270e46542470944159c22074c02d878b0bce227c1558529046219bc30686f70d12224c42e8031070e14a4132823303a6016c3c585e7113e05fca7387a1241a444c6cd841524b9217639287231c2622ec70646898e46196c73544158e421c8c348868d0d12217420a885f117e462c63782e1183d4ace2f3805b113e0aac39287231ba6170ca178df12566183444986f71bea486c37652b380624acaa17c7250e420a8ca174d5183a654746a89507243636646f8521b912637d42f9950c9b33176c392872105461ac26a8d5070bce016c44f82ab10f6464c6cc8ded0bea17cc6eb8df52262484c6c6921b1aa2113c6ef4d999b32354443f920d00b6021401580eb1a55547602d81d30f1654743398e409a67548c0d686731a65548e3398e3caa43176c3938721054606547328d41087a1902a8ec52904625472a8fc6731c915476391865aaa3720943d294e6aa3300c4a7346f3870a1bca32fc72706420c6439185f5249a093c32f521ba32646f424e921aaa2f1c9439186eb0dda127415595149cfb1adc73e532b8ada4caaa8ac59b2379544e03d84bf07fa44fa5e8c64717a149ce25f9272aa1f1c9c391950eaa2337040348e1eaa1f17d432f550d9bda199c6ef550b8cce375c2fa8decaa1317cc32f55078e4e1c940c0838f0bb616eaa82c6691cc538462e185c11c213b761088edcaa0711c4a80c6231aa553fe2e183d923dd53f62fb81f0a9f70d24194827306de057c40042cd86360b32a7cd17323850dd61a585491bd509061a3826506ea0bdc12054f78c92370a9b9c0cf26e553d619986251aa537ce3918df2a9e715842a49444a8bb0d84a2e530f867a154c98754f182464de48be43a18b9e0e82a76c33b21a2444432c529f80da4a7aa75d4eb29da3ae2a77d4ef29e242041f0908ea9e30f941fb907ea9df3b0475e83dd1d71538ea71907f20ce0fa484054eda0ce0fc484054eba9d63b041ed9070a9d70f5c1f28eb2a9c7538c83883d5211d538e1da83dd29c553a620c8444a9cb00aca7241d7805e075aa73c05b29cb076c04251bd8be246f2a71d06d07ae41faa70c67120a5537e1188d90a14741c485184911efd064e01e8192a2e345c498254dd8a5e16528cdc0ef08850e868cd83a0a9b701bc0e654d9817e08a2596c6271659535e19c8740a9ab048c1a7945ea39f09cc8e7531b84d64dea6f5c32d1a9e1cbe6f58870884713a4346854f0e3211e42ad931b10ca219c42090c109261cbc39582f90846215a975c32d04d61894975937aa9a71a8ca5354d18cea223c43554cf89e6160aa66c37328822022a65c3690ebd53268ae85828c3f18ac30f54c786520dca962c0cf258953163b583cc89c3156c270857e8fc7033c3f153079b121a54983542587e60f9c81141a7834a069c006859f102d0ae602e82b89e2b0cfca124ddb840a376a2e6c5491e2914061aa850088ff00e42e6427f84fe11faa61c31f01361884187822aa73300bc000430783be0c1a69ec3571a7902669cc8098a6430cbc9904d538a92354a958c34b256153060ef9000988b13c42758c44a97f151496ec55f25ba15fa63dc4e309e213ac63d544f86960d1c1a28bbea03713c42758b569e7b0fac7584f1da0363c7479e82371e49406e80d944f200152f6199872e8bbb068c2ee54bb8abe158455d54b9a62a27e2a5bc017001a0302a5ac90b124a1a3448f54b38abe15842ad8b18a9630d246a454afa8c21602a56c5fd0b7552ae27984f1191552a63e784cca923067c2ee4e9fa91e52447584e9983ce077474c4e9d9d3a0f6474f43cf8b3e0f3aa53c33d0e8d4b7696e8864a94b157c98254a38abe0d2c8bb54a18b06527e8b9837681f703ec08954938302524aa4ec409071e0e8c2dd549ba4221022a4cce951c0e33bc0ef8db8a92f0d2c6e1549587e641a26eac1571ba9524e0c28226a9230f6475b548f87ce0fcc832548d8a8e15145ea49b38a9215144d9548b823a134aa44c62101353bd6108820f1de9521e2a4854518c552161958a06a90713ac54950df8696437a419c833101152061ac835b077951fe2a3854514e54c0619d9300a8fb0cf49aa87469a5f157c697547b8aaa10faa3cc70f05511e762b0879d02c151de05e8026a8eb175493453498ac24d240b05473a45251ac1774e438676390aa38c47b0dba1342a37c5490a8a2a42a36d07507ce3aeaa35c3650ec94af619d92bca8d3174c1d5546786260c24154544b80820aa2554caa9289551961968372a8c70cac1968a08a8c31ee40b1545f8ac24d240b1545d8dca1d92703c29b1c0d3c3e39182751e1d3a4674881d903ca3a62748ce9103be3f02a2dc31b061a0aa2a2cc68d232d515e27984eb09e231fa581c5490a8e2c0aa2ac5490a8e313aa29d0bd22f93c4e8768f13064951468678376a03708e411a901aa89f08f4826544d8b56167c3544b1189e62c4286fc32d21bd2c462758b10a8972abc564825b15854386671832d21c1512677382151f99511e2b08349288b16043dc8164993b15242a3854519392aa6a228aab04ba2aa2a22c26104ce2af2a21cf9f1d46) (ReplayFast.packedGroup 6 0x23e4239832d29f2160a68ec78d11b134568ad814c9a2311ac4824d0d8aa24d62684c391071e0fbc8314d0587e64a9267dccfb1d5a0f747574cfb87d20f5c75a4cf584ca453a675c5930b12163c7268e5121b5131e1c88395098d33962c9906c934715fc2ae855b1345337e27184eb135131e627584f3135d31c62358471133931be391857121b500fe01f8e74887f170c1f9843f24b92efe82884a91f3d2ede0778ef30002083c81f46c987f2170c01891950d92015a160c2c124bd2d86309861704a92d5e2cf85a90c792d4e08789e680af015c1fc8084913f025c6dd485da84a3a723c6c3330c4a1524398478b88e211ac6384539817e35d21bac61327c618e218cd1150aa605ea0d6c03d1d1d0156028803b1a264daa01dc78b06ea0c6471c81ad00764ef414195070bb60154151804d1c8a35e42468ddf0b82217c2fa85f70be6387ca8885391c911e2e1ba83191c7200ec0d693bd05461bfc72246bf8db213321bac3231ca20c6601d85db071e1c9c3928375063119366eb8df5093e379218ccd330076176c18c91a50c9a19cc6f2464d8076176c0d6864d0f16013435f464d8076176c18c84d52a0e17cc0d693bd050601548b1864c8f170c642469163113d1afe3398d6e8c9b227c2e086ff0ce6193234cc069248919366eb8db91bea01a429cc679248a472434c4319863214e43398dd68a7300eca8385f51a650c66393803b071e1c942ed831906eb46e469943238b26193218cc78b0ce601741ba803b035a4ef402a87231bd236e46748d2b005634cc18c80850f3e42bca6f865a8633020419083230632079ca4c44159ce6113471a4375807618840d68d7506420c4411581ad007635d405f9210834b13cc1ba403b8a7200ec0d284150cda389a29cc5390d7e10543938e630bea1c363918654882b10543c646bf8cce069229cc66d034910fe36494e6834b1c9c39084150a7210fa01dc03b10ba1afc5a98e4516ae01540d68ce90baa377c0f381dd19fe370402192b5009a0694724870d1af12d5e35f85391c792d4e6ef81e722c633fa35fc4150f1a2d4c01d81ad06420c443918b5f16ae029c11586bf00864e4a35fc66d0d7d2d7e393832106321c8c32a865b0bee093a5abc03b035a3e3c5ab8b5f1b72079c0748cea96bf00ec0ef81dd01d233ba5abcd2b03ba349a5a9c667082a1e343368e628f1b1c9c39094008e1b0a0c856468980c6113c898403b8076105439387210d1250047044689807619b4701403b807619b401d85398cde377a01dc4150e4e1c8401d843fa80238f201dc68900761c3421f86f7035a14f4299852b0a7217946d68db31cae33a469a470d8d1200ec20a83b500aa06b4386878d092210145ab470d835a492201dc4150e1a1a240d6803b084e2d7c33984911be100ee34484150e1a2d4c37b8055035a1e3401d84910df2203c5af91930ce611946a28ecf0c1e36e25a9c0551b6653fc6a8878c8e1b1c9439085d90d521bdc3868db31cce06b46748d468f1b06b47328ce91a811a269258415076a01540d68d790f1a2d4c5af86891af6101c24491631b011a260d6872116c61a246c0868d16c21c4c6c2478d835a10942138d7f19d2347221fc5d9087d1afe68481e71bd1193638986f28c1f1c9439185fb05921bb2026c04d23ed10fe39287210d5101ae325864918f101561e9806b087e08bc02a860f07c20f6c701460f99fe0f5467a405580d60f4c21f822f00aa33ec6ff83ed1c3d10fe1e99203082b06b429e852b088233a421f406b882a015418c832100d601bc12787230cb6183c70f8dd70cd638aa307c3190642093c391865b07be217c6ef441587a6183a1e3c17f0f1901561e98055082a0f1a0d2c1ad06420c440d281ab0baa08aa20ac1ad1aa9015602a83d307f2480c70143c780aa0f4c637405587221c9c190853d0e4a0c8c29983190a561c8c18e8181070e170c1f984151a7e46842dd85df0bea341402a807b00ee01c41e38ce505a6096466f8ceb1a2a3434157823d02fe2eec5db8bbf0376193435f92a69a0b0fcc1e983eb19fe183e0d69152882b0fbc1f983d30bb217542cf85c3070e3d448b6805500f601f40388ce519d634146848d1119be179c32f8d0d0c1e08f46ad84151a29356e0bf8679055e167494d81ba9aab01c48a94d51a20600ea0d6c1e9035934fe3938725072252b2699c6730cce37b220ac7250e461c2c20a41ad835a36e43398dc098df480c67a41ad835a07bc3c5ccef0ce633fa20ac5f9097a1baa0d6d42f082a42bc43d878b07ce074c6378d330cde1f54906805b29ca1c9c3908e11035a224c6a08d551cc906b620a90af10f6074c3c583e723de1bdc02d8c6f1a6619a433787d5241a539441191bd093a1c8c6a88d450dde17cc16b9505035a34fa6a2c7270e421fcc6a28d5584464e426a8c7270e461954a8b8e6e9a670f9c6e9942f29fe37c437b86f92436545c6fa4c6f8f160f9c20a90af10f6074ca838d9918de486c6f84c6f882a1f5490690af10f61e2c1f38d99104646f424e805b29ca19bc6378d330dee1c8c16b95210dde1be4a8f4c6f83a647bc2e086731c89227e3398df08f171e2ca83889f0ce6542a44fcddf1c3e17d442fc6691c811e2e20a87d5241a074c3c583f907e6380a3c5c78b10bb374c3398e028f17016c92c441580b6074c20a83d307f20f9c6ef8d870f16)) (q (ReplayFast.packedGroup 6 0x2440d440218b66169431e8989070a00824b3d0910cd24102320c215041e4102010c015071e008484a80c10c82259c77c498f803a421c81f8665211126260bc8c71123125ae3ca873092cf08544b3496186423a72498c3df07f23ab246cc54d08f2043c983475781c24d5a233c467133a11b44c9446788c6119c4c745b79c6252c22c6c0c32695111e1088ede872b3f5c08bc1dd1f89009675983d91d71007601289191a220072012c01d25d2009447f8465120900962a88d0d291231ba00ec01d072a00949748d99002a0e4c1c78021022e163422380f5018116362a98f1f061e445208bc58d072a045c0128d9909b2191448c88d90b0621c44058867218234743ab8393071e23d4a3d85b68eaf23d4466896b0c530d2498d458d822e00949748d9909b219140bb89190b06219c8608e110c52155468e8924803b0e5408b802525d2366426c86450eae00742c68919098e1e0c2aa862991ea23642dbc99f0b59007639184d9003a00540108e1121b6343c9ac80c10c52341c3b489190b0621c440585b712c2189c4c445b791fe16dc31389308b6f0d249bd88d88b5b09ac7674395804a16cc2d2863b0c424ba41ca891901363c7a1cad2e9004a23947088f17022f4ba43918d9902f224642638117072a188428285730136436a1cac11702f20e540128d99123213649ac85ac822f4ba40bc8919098e0e546cc85a50b6e14946c086a9022d360697481791232131c6cc802511ca0d7c1ca85250ec21ad4733817509b2535c34389370afa21a43cb8701123d23962d985a511ca18f24cfc62711fd111e39185710b1e16cc2d2863b07260e3c86d84470c52343a1cac17525d21dc448c876b28de1d5c3aa876f1b3213641c883950a0a242c2c1891f119a135c433811d2182517c17992b7124918a66c0896b0c4e267a2d6c5b30b4a18f499f8628804b4ba43918d990b6616b42d28025003a00542db8ee31232131c77d81571c220dac0ba865903fa03841278b311ede34943c1833f0e76089c1928ff5032a0b341404efb9dc605ec81a92e906d21c8c1c8838f20e61024076833703fa3bea839c33703fa0da439188f91cae03b477dc0ef1df6093a81ac5b30b5a19627b7c4c105a250ea08bc11721313c7e2a98c6e9dff1dac66a4efb8b5a169400e8015000e03c411281eb1fe93b8e6758d989d9f53442c14e9d8076089a73ec35725b9342683683d920fd268e19e930c927b157c2b0893c922313cc84748e58aaa18ea263c91102ea23d447284c71a1216b41c78e2d11f1239648884c706d615dc2bc8391004a00741c788e50ece50a42818dd302e5239626389111c22150c26c89a310e2202c43390c1124a242c4318d8911da0b644724e75865a3722263c91106d615dc1c883950daa135c09b84c711d939ce19491c292233c5c171835f0ede4b3416e8937119a244447688e51216138c70b4e6fa81a200a735c905109a237a733c54512151c1e1e587071c01395e1c78e5707b239961f38eae9cc71d9c66a4e5787220e3c68290629c830db40bd47b989c61ee4a584e3d89c60494a2f4e359c5613cc2bf4e2b865a1cba713c3490e5d387e23185809c23055c7084e0d91f215e47064e1b86d64b3270cd0d71661187630e8866926f15742b089369c2f043ca7847b98f7215f270ac4f329a9384e01d8ff49c231c8c999408389da020c0a84e0d8a163422704c1510f6a20141b94dffa96204949bc443188ca10c26e9c0ed081137462b5815508f23744a584daf865222226c2c36921f1360e1968888936b15542e349af84e61af49dd48d387260e3c31b80bf220d1906836842b1df118a647f89250b66169400a838f0042030432088d9262a18a445b90731dfe2114213858290c70cb48e1448788c6218a08bc117090e15542a98025002a044c1c7890b123223fc469849120da118c48248d398e23dea243c117135e249448594b5090e1a5447c88e505ca007400a838f0126234c0418eb2890f0e3c2c78e15004a00540898f6f1c3213642a1890b296a246424384fd1222156c2bf886510ae0e3c1c8906720da112c48249af804a0054089890b0922163c48c8d111ef526a61aa92dc822f009400a838f022e436c70b81131b5e360a4c0c911024a233208bc38f1c36009400a81170922044c6c2494d83da205a2e5c34b1a5d045e1c78e1b0b96253408b89a9130212741c78e1b007636d401e83911c6a16b41ca81ad101e20648c987930322074c8de8dcf0c1e48cc26b49a9935e1c8c4da85ad0b6e26a43758e7c93030e4471a838f1c360f54728494d807636d42d6801d022e260416c82e5129a205c0ec8dce822f00ec6da8025002a0a0c14481171b09337e66f857e8af745742bd4dbba22a1cfc19e86ae9b6736cc22b844d1e3536ce80a844f1e3d366e2a985710ed216526ccc391071e101468488f89b1f15bc2664d818c4618944b34bbf977e40ca6bfc56f099d35e681a8fc9042a3b8a6a8c20f1aa249c269fc35b235534266848d791a7d342669f83d707d234226bdc3ef204535e61c8838f07c60fd48314d5b8ade165269fc38f1a7e356a6b9c0ed1e65356e1c8838f20ca0fac83a4d51a6fe09ba6a3c3d9204d351607782289a83083c77d4d3f87be0f648344d35a88222da699c3fb291d0e8601e83a09a4f15841a794ae898f4b34263876f0ece136427e88f5124a) (q (ReplayFast.packedGroup 6 0x5dc4838d2b1c4e1db447088f1119224844938d8906520d242a6869521be4eac9758265115a23a446a912d11b5389e2d385b91a561ac401180130222238449086951f0534ae69584fb120e13640bc81771ab624344788dff1191356e08788e0905705542b5882a9a57389c470890702f223c43b98553021e356c2ca85590ade34ac092890c9ab7137c6ad890c9c4f05dc4644e1984da42ca40dcedb10363f82415c4131055384645c880b298d38363b6817a9c0718944c24dfd900214348a64df58f0244526c0cd8106ed37ce2b0856d0ad632ea6f8c46525a134ce12a892f049d33ee6998cfb1d3d137626e93309337266c0b14de983d649426ebc7190a9a1fea30fc2050c3d374e1968e269ba31b4c32994ca9b8342fc42648af84ba22ba6d8c4e30afd367e08a87609b33156c63744978d22125a6cac47d025e13426c6c6e30dba16ea6c0d1730afd0dc61968370923f07f448f4d6f83fa448c48fc24f21d6247c1124d3b8e363742695c34926f2058a693c33d0e85348e85e884c9a3b15c42a98761022a1d8a688d2c51099343e194937c9a1b049495c4d0b90861ef2683cdab080933fe1638e2899df087411083248e0717c4a8d870299d715c432d4ce18e861494296876121da252a66fc2130161335e6ba94750885322e19f94091e2a445431685ba822b17cc88a861302291b5e36b8d5c835b173c24581ac98f301dc89f4c71865a09b49e64c6f8a8a15fa61ec32d256e433c4314beb88f2156c2564bdf8ac251842be46eb8de23c3c3754bd18096054c1d985d70e8d2f2e30a809d083d005600a945c96bb00547214b5b802a51f25aac015226d2d4e00a8f12936700549c647d3802a1f4a4cfc0151bf9038e00a80e2933b00546f9496b802a30f2372c0150dc9026600a8098929700545aa471d802a1c72497c0151b29224e00a935c90bf00549aa4745802a4bda386c0152389197e00a91b88c9b00543a24115802a04522ddc0150b75009e00a80268c1f15242af896a8c1b15349834529808a0eb223fc8ad231d0e6640591c286eb00ec1ba8da31a5608546f441d780b6075a191c03b03c607746cf43078076368a01ec399007a252ca868ddf060e0fd429443078076368c6dc81d91bbe1c94183865f1bae11fca8a849d0f460c8c326447f9bbe0c1c23f87250e460aac45d8df50dfa14a61918de488ff0c1c01d8da30b8a36e40ec85e70e462d6c645860d03e221ec857919308fe0f446eb447f8e4a01a41df8f8d093a1b143d18df4860f00ec6d185c51b7207642f386450dee1c3c384860d1be237d443e887b0f9a42bc23f92131ade36341838041253e0b948ee430790fe483443d90af10fa1f3401d8da30b8a36e40ec8cd70e2e1c8467781f1005e14a45ae805710da06440fa8333060d0e661cc85f70e4e1c321ccc03d2a19047e496893304b624ba01ec03d023e267a1bac03b06ea26746d843758422083c69d411f823e1c9c39085d30c75047e01d83210622089491b8960807b267c4a5803b0ce600040f1885f1c0600ec00087270e421c8c4d98cff07e600f4105863f28164e7c21082311c8a365c4079113215e21f429488931c921c24307403d87e600ec000803d0e4e1c84391839910da10843e287cb0f9a0dd431c90af228221f411885d10a52391408f88931c721c4c30749b3936600ec190853d062214ac390844119c126ce0748b5e933f19bca91460f9c92183c6e0499d8426348a4c7c98f0c96191c5f5498f996a19245ef406b80d62f445e5498183aa37e24a5ce510ce637e249ec35f272d1d6e3ad86ea80a301446ba91431fdd24de00a80b928ed24ae5a989da924b24945b684e316d5249627584df16e9247e00a85d51b29246600891fc8f171084236878a921703840bd49058c4e281247ac50121722132476c6b726092336400937c8e5f1ad44a545b381c20d9c89144c78a920cb41c8c72f0afd0e3e1a59464803b0d5432792dc802b00742d980151b32164c2c7858918de0c5c3b140158b66005400e8919098e0e3c3c183cb02f50e3e48c85b3098e31e400a801d02f60f2c708873b1a22383448c84c7003a38041c78e19131d0e3e1c8838f1ba516ce2d98d9902ee164c6cc801d072224ac46689050c8e33ac85d844f210916ce00a85b311e9237e1b392948b6700540bd89191cce055c46f87211256157c1a588ed0aaa436c2ba8cdf10ca42dc2d948df91be005447a48df923226cc485892b09d60d2c46f92dc91ff15c43ae48ed98e2525c46fc6471209234e1b287628f3b191c8504015933a234c0bc891902ea1e7449e858110ca42dc00a892b119a34b469e88de8f3b1e74469c01502f224642a4854711fe234c492479d82f224640ba893702ea23344ce81791232160443290bd06be131c0ba801d123e13cca6a898101861e742b987650dce23b24c0c015003a4754735479d93021e724cec1791a2224624c9c55f1a5926261aa94f692cf3caca0e905c91f30d6c87c48e58246349a3afc57b253118f63b588108b674b6448245a586ae3522233c54929790e4e0f291c680430d7c3af4015802a0e3c1c980210722342a010c8f908ce008472b4467802a03bc1c9c393071e11044728442804305e42398918802b05e448c801508ce16cc2d2863d004200744b340218c42007433791da802b16941c88015071e262420480210002) (ReplayFast.packedGroup 6 0x25561a791ea92a30c844b549458ae6455c30f8d8c927f15cc6c68760927715cc499c33906be20d213ec27d0d0920d63b58d9f0c791f961af876f259911761a3850d0a2211743f2883505ee21ca490cd2310c9236e3b48d1c91530cfc31b92c8823f047c0c2818711b60cdca498621013622a41bd892c8cc7198c7a08235204122a619b88a891e3099c47848db924223c413288da925b1c84a034921925a047c0c18185030223c419b89211a7d24b608f85b50b5e060c0c281870302099c390833f29260894310809b064a0da40758932924f0da4192492181d6089208fc11f12be0834136893e91f723ec9be48a98b6a169c0c28181044a22a4a4947c7806a1f1c8c8439583060e540f181d92015246e74e811e922b0d247188dcc921b099432e933a920f060c8058fa520c2259c157896e8d274c3c695468b8a920dc22cec6930d161672474d33d0b2923263b692cc8e731c44154426784ce249c1a5873884cf099c48688c912da23a41a287398e72256c48d48c98e72246c464834912b5099e490832d04ce2224464426782ee099a480c36d01ad23ee40090bd216e255a46ac32d26f91ce649082671a561ce41bb880321822354735941b0a9a241a46ac32d0e720ddc40190c11b9223ec0c28181067602fc112473984da0b94467426792420cb40c089150e72099413388db12a623241a485612a0623ec05f893b04511ce649089150a920ddc404884506f22402133c26711a9138688684e084cf099c10688ce88cf389c17e90fc863315848be420d8632246c08f88f1023e0b941068d2b02f6251446a420d86320834172891a841b08342d385b90d610c661068687023e169c2dc86f706321aac16b846711e21a1ca31834906e6200440190bd21822354474892122fa1434a5e446791e2518c464817711aa23a48e188032182248423389148e2f139435e870089bb055c49644478246137218cc9550e2e1c8437b820d023e1ce422382d7053e0c64310809b21da008c00d813b12a20da446488d511d2236c091825d1f491ce608f871702f61da439c82d712a1255e5ce93a32671254646488e91282249a39cc20d0dee111a38bc11f11e2055c37b820d023e060c0c08717125a0dac2bb829f0e721d8417582cb128e05ca4a7cec11f7205147bf471792a625c2106c957041a05dc48a420d8e2e083419e81870302253c154420d841a047c175895512ae254c4a8897191aa236c493825d06ee200485b8501120125464a8897112da24346a1846b120125c6438880b06e60d1c46d496d86c6060c0c381371a711c5e2bc895702ae083408f896d05d60d041b1892d21da1df438b496d92ae254c4b6895505ae395ca3183731012211449084f30a9215fc2ae890092db083448d44e989d231ba4abc8c9041a255c48d49698ac213cc2a4857e92bb1514a6a495792aa255c1a480130046061c0c0811305520cf44adc90721c224824abc95709de241a4abcd5b12aa25441a481830302382404081f092ab047c478423d847a08e47ff420d823e08344784953830606141b38ee2841b08341728d2b023e05ea4a8c3290656256a106c8d5041a25164a882e51a560b7c4a2891492a3060c00d802303021d9ca148b31128f03b40f8494586564fcca278373100242dc46d8993124d0836011801305ca04440ab8d2b023e16d42d38181068224b431d877f27e6083482f8f651fae41641448e02855b1c6c0fa86490559250e3858d24927718846df493989d631ba453c701114e0dda499c65504a524b6391836b21d9096e2b082158666540a106c20d12ae09ac4b8420d84be09944af411f842a0b8c4a28215041a0d6c1ac835f06ba006c011811f12da24ec4bd825b0276060c170894712a9096e12d82e112a9047e2dc820d06be0d642d786ed128a08541ad835d0686060c00d802305c204ec496811f0ada24cc4a189510d72048c7ca8235046e4cb2499c183030224cc35c81231f2207547ca493392d2096c4bc492d830624b449986b9127225e44a3c1b102463e4a499c18320123e8c0d88123126524b649689510d72048c7d14945842a08341ac895d128a0b844a3494f8026008c089494586b20d6c4b7825b128a06041be8fd6928b0d641ad896f04b607640c1837d2015238678c8f29055e3c1a331c64512ce08e411b8f20842b08341ad835906be0d741a188d5124e238446488e911b609cc0aa871b28261eec8ec420d842a198c10683850e2f169c2dc87210d5625fc73c420d842a0b9c1c2820d0e2e24fa106c215070a198c69582e705ba083438bc1830302373c4c08db4841b1c5c3908723030225144a98955129e251c198854904e60d4466d8db51bf2083410887f926ed198e1708215119e0c8e0c181810646368c0ec8db88647060c19144478b4e16e43574215842a23521c1c7510cc6160210ac983042a061400d81871a320c9210ac38313063bec0778181042a111c7748215830208541098fd693070dfc0c18185030e06041928ce71af925fe4bf89b7130a1a444d8497f935625fc34689829df7026c1bf90ec9dc703841274edf83ba3f021cac18303020e5276dc1dd1f8526ae347869513553a760c28187066e524ca4483249cd7248431288d49ccf11a496a4e57868a0d1c4b74e498eda386a722c27321f9390e1a58e279c223622695cd2b1ab7356c4834d2b82f2)))) (q (q (ReplayFast.packedGroup 6 0x4a823bbc80b0f364c4c1b743438686252c6cd877690970e241c5856b226a05923bbc9290686212c3bb88f312064bec463880b0c52191c8a3838b071215b4461879908be033c091890711ae237446893f911d5212e481894b0686154c2ca856f0ada0d5c425890f1a92137c4bf484b92960d0c2a985950ade0d5c42587c1118a05e49db898a909735244d34831870e0e2c332866b08591b6e9db86471061148e3cc84588687248c1a1890f1212159c0aa838d0716137c6eb884a868723344a5856f0b2a150c2938923068626940aa8909123a13bc49f43438ade248c38c894b02aa0e341c58343131a148c3e1917d11d61b6c268811d276224a21a1c56f12461c64466894b259a1b541a184d1023a26844d2c56b120526860aa838d0716148c3e18162919b2334491497f8f7a442c49d48cd92fe26340bc88f3119a1534484484b909624ea4bfc76d0e9225fc1a4891d21c22422466c32d0e3205541c6838b10ae23324cfcdd70f7526362b5856d1349261e2a788fc92ff23cc3b8892892bf1a342a691a919c5254e2b8876d0b29252e27c84d9121e159c49d88510f8652c44a589531252047c47949538ace24ec42887c30b49252e27c894b121e159c4848155071a0e2c6eb8922929713e44a5856b0ace26824a5c84b09b224ec487494586ca169a49fc387071a0e2c38c868d255e216a49dc38d07120494256449b866a46ea24cc4990a1e126a49bc33d0d46050a49ac1e31dbd086e10d895a9267038c0b9491b89e65282483c26d06ed23c61f983e720cd236e16382c92699233e1c5838d0ff5224e31581108c1b13ac6c4860d116e145c422893890bf154c3a346419dea190241ac64f1b8519fe1af83390aaa19fa3e9cd2324151a2e10180a4870720244228801216e0d2c2af854907061a2a3bec0e104a51bee3b688fe8727188c1c9428985124c7a365c6790df61b2a3a2c6850a4e14dc22292108ddb07ac68e46e58ba2185408846ab83c60642009c01319cd1a4e0098cee8cff004c41a4657802624ca326c013127516ee009893e8b73004c4a245b58026363208ac013022916be0098c8a8b4f004c46d44dd802624da00ac01300290dee0098b5a8647004ca4e4267802626ca106c0130fa5061e009899e81c7004c071418580261b920c1c01312950606009889282df004c42f416b80261d1208fc0130c99044600985ba804f004c013402399b606a200dc67f0e85004e0b5811104ce047c0c081831d2a137407780130cda16e2009c16f041a0c8c0b581d305e206142d7801b000e3c3c3bd80130046061c0c087351a35099e0b581d302de0c8c178811f0b6a169c19d833d04ce18ec4af898d0c4a16e2191c5af05b234aa088c01b02d6004c0c0811f03063a5419185af02de008c077800702f60d8c876865705b204446ad837a8caf05bc106816b03a6381c3c145af82d6074c0098181041a05bc177870f05d2008c0c385af0612346a2dcc16b030606047e781d9200516be08f816b03a605bc17785af0d2616e22d7c16b03a608340b782ef0cae0c8c38482e902ae3804876833d02ee1dfa08fc5af023d195e6f789530cae4fba349c69302f5195e106816b03a605bc70682ee8b7305bc4c3816b0306006c0118181027624d40918f8703b23e4a2d7c26902d505be0b5832302dd13760b58183030200041cac1d91ffd0dee0b5818303023d340ec8f52853b051c0a58e86841b0e540b5c16b070a05ac77d8df902df0dec48d416b9c063c0477d88cf041a16d42d781850b72061c0bd815712a60a74478833f125a13741b1816b02de195c3768906853b3c040bd8e030026008c4bf877d0d56137414e811092ff055c78088cf041a06140c391a712591aae780817b1c063bec467820d0b4e16e43be84dd06761aac6ad897f1ec1380e0c088cf03063c4c0c2820d1e0e089419f81f101da08a4780817b12a616d42d785a70c721084701870927fa1dfa701cefb119e083410581811dd23f5c79585c51c053c1e467818303023c1a789c2e7119d3c060c08185119e0834780833f044a060c783c0ef03e13c060bc88f09df7233c106820b023d3a7636a8e009cf30ca49d54e6b879a0bba72bcdc1229d2236312888c88bb11ac32580cf08ba511a718d17d217e42aa446c46b0a922232349c69304cd389e0fa93669c0f0cf41784915865224523e3c3170a6a1d8a2e4c0970b921f1a701c0970f8d37f61a292ea8727153c1b841df8726471c0ef8fc49bdf16d42d786589b9f0cec7874dc586ce24b26dcc1991b8936d694794a89b4715543a341cba5be072c3ae4d9f8ee63c026cac19d16a903de1ea80f69afb09ec9a04d6f8bb601326a1c0450806446269cc2a32369348e008800d0281347602191189a330ccc13594510e6134161a4931b1bfa4baa677c1590e8a530a673c36103fa093c0e18721067e339c3a281592791339e19f872106c207f4a6191511add19063208ee497d7136c5f54cdb807633ba223c34f088d23b62af88ec9797055c8fa49b787d63412166c313059926c612f93728d1315d46ca45cf87be1a220c9c5cf0325254618a89508daf1db436b49ab886e2f2a4b0c31112c126163178dee93070a740044287865e0a1a15dc361057526061a692d292f70cbca08497986524f0a4b8c32926c925be1a7941692db00ec944496baa0e48d24adc03b1c0d) (ReplayFast.packedGroup 6 0x8aa493c72303fa249a7f7d12f20250a062cf85a30b420a048c44fe18ac251127e5c99d01313f1630c93fe9f8733e43b14139827204c40134f0b845208ac0f48f0a9f833e3c7c14f9584c20dda7c8c52722dd3e0e13a82d29edf18d431781108f5b1ba437087ac9ec31a8c0e74f41a102414c80e81dd1fe13ca638282a89ccb26dc73290629e4304d40c0870d0149320627884eb190124ce1b389328c1b043c30648f1a11e3edc0a48ebc804b23c40124f1f8c661aba789c4f309d63322783c4f309d632a2780c27b12593bee19694a293031ae44c04ef583620ac276fc41f25853336a1f938519993a1e85e8329218903f607e824e871713bc087838a9cbb3c540c14e338306532a710c32914611b3e3b383cb1a4a4f6436746d38ece3c541e586cf1a4916be3b38f150b5e50240c386d32995125e27784968d9f1b3c0c34e11821e05326dec691021e36f2706c64b23d9381e2a38a749c0b18cc31681109c0750fc28290529bf71a44087828e9bf3192c6f84defa1ee0a026c6c5a31f95356e1d284429a5b1e345014d2b8dd60c6ca764d1b8ac2346a68ec5490b02443498a4d1b8aba2c22029c3a500a5346619d86ea9a0b1534a0d4d018246341267bc569273533c6392915099df0d2c1a48b188b3b1e441a1c3430b391e461a1879080170d0c0054875868621d23c3c3430f0d1e261a18788912f0d0c44b4ce7a2fa2912645c55109fe254a5adce5905ae01d20a0c0e521aa0502446c333111926ce2798cb0935b4434a6746eb9ca61baa4d2c9a5152d269e1989502934b203451849a18ad632ba30ec5490c3a25a24cad0b7234525fe2b5897e931b0cfc2d3497f8c96033c42690c31be1252ea0a917c91af0cf4310873511ad125e087849692770d2c13290b11a5924a60fe93f71a521914491c0c31be12476235890984ca246a07ec0fd1211245e1a5832b0a02097485847958f2a20321c1c265070633d248ad2b7221a13a2487c265068e45da484c0790281240e2f9872124b633e4a768d1704ea4e8247ec4630c9e525a479c46b0c8e525a475c46b29e91176132845c91bb0d4c23580cf29e5235e1548189276922461968265112117e62fc88d6861f15cc184830f0ec64d842dd48d7a242456403b8b308da31b643688110919f2d5c92d48cb86721dac3a1485186ca1b7c3b2484b88f63ef2419c6330e8d0f3e2ba818102e50d0e1a183ce906308040ff92828f873844a0d4343868613ac48441158eaa0452243c6251a31116e8b98862871b11aca6492fa87170ca4348883106e50e262ae8486870f4c5412e942086870d0c48b884b0686245c1c3855f0e360e341c5845b071205d4479445b8686245c1c3855f0f850e2642888ca870f0e1c4878343122e0e341c4838b125215cc22d88cb02aa158441988f306be235c46789230ed61d847c58e33097a3972467c929070e243c2b9883311e6235c1a1891708b6232c2b088ce91af0d0c48b85430a92195c491484b8a8a2422419c92908b6232c1a48343122e15841c4838b120611ac419858310962374432887101860da4417880b08b218a4322912311ad116e481845b068611ac48b445b870e243c0ba88f30686245c2c1890306d60d0c48b855d07120e2c4328871105e202c22d845901861914325935711ba23ac89183452636235a22dc3890716157422d48f79a4a13042659080919f1c6446740d981ba036401348cf871a0e2c428c1551f150e1e1c389088f870e341c5857f0f86219417d82f910ad13862a484e110191f0e1c6838b07220c041818f8a89ab09ac1bb44ab8aee19fa22fc7110e261d0a1c3c387079f0d0c48b438788be159424e8343070e0e242a284ab079e38146fd850308021f0c67843cf88be12ac2a28565093a0d0c1c484d50a0638841e787c31a01135622f84ab0a8a15941c484d50f8715fc1c3838d071221944338849108212b40a2849489ab1354710840319ed13561fe83ff1a010f3e03883cf09a912ae2a285650e360e341c58f8a88bf1f0c1a1838d07120e2c48b89291196156c2558d990d6a2194700882f10921914256811d1662030c22f890289570e341c484ab221e36623fec10f0ff91f0e1a1838d071605542b381251276214488587c302c60c0c42d8545122d20ce1a9897e86870d0c0bc88f2906320cc24c47fd8d2212621a1c8cf0c0a0d0a36dc0bf0c6e46121a1c91d02ee1b6c3fe895306851ff63fe855111f91b6e26c84fb10610d0e494834311ee240c23486da91c7012c90a48d18ee6335236dc56907120e2c36d48cf868623da418c8cb11c6243a3fec8310a961ff426c894b0686265447189a709f618144d647fd88421ff44a5483191a21c6c1c5838d129615b40aa8857104e233c45f9339106220041bb48e38ace24ec8b494b091a324a41a188f708de252c1a483890716238c132826d04d6237446888d706d207f4481856b1096030c8918d290c8a23ac22c90c322f9238e4a584210ffa0d2447183931245238e2b8834311ee154c3b48605123a171c99184fb11c623ac48a890e9317119422c497f819e212a3fec97f11fa26943fe8d9b12451ff60aa8343070e0e341c588f7121224a4237854b0e361ff442b88c5104e4ce4330842c930f0da42d3497f930e0cb41a18387071623dc47e8dc90c4611bc97143438686252e0bb88ca927f04a44bc48cd85ea)) (q (ReplayFast.packedGroup 6 0x8d479a425784c215cc3b5835f0ec21b74326852d102217cc3f283390e42095c92d85a10c36535c357829706493fa63b58e051fd2535a8fec17504c147762329248a3970564a0c48fd8a8e23f2011c5d50045387e2a38e1e9cbb47f48e54e2788c647726ccc7671cb923ae12f8e2689b7136c6cc47fd8aba23aa355c4ef0ff9126e2e286aa86b30d6424d52e3865645ea46cc4df11b11d6e2f9875aa1db0ca48764af386922bca694c1fd1a51350e0f68d4299ff07b467f4ce18ece33824cdc34913351ee62b387b8980713aca5f4bf1a98e300c4318bf0a5bf0cac1c84e358a9238d2962c4eb0a8a4b1296ac8d5150d4b4e2758a7ea5a313aca6a52c989e60e42961c46b14e109869618a7108d60982963c4eb258b0ca41c852c388e2098295cc4f325b94ade19e816f0e854ace2358a52a55f11ac2388c48a54f188ca0d52a586524e6a881c9f105ca28e277dc84d13a92286438880b11412c1e2c085830aba13ac5834bd583fe080420f49098eaa4b3c2da426184c23c5a241cf39203208d4824438f89d613cc547426184c22424241838f17b6440c5e9855d0b02219c43890c11016218c5da8bd519c618345ec82d9175d0e3e130890909060e3c448c55d14e10e3e64e83470b0221c4405946514f5098624189091122098450b85470aba387c438880b14420e3c51142618a8e0d1c9528a8715120cb477d855f253e09842c08a8513ca21c440594c705ca28b2952c3470a8e157447e8e1f10e2202c7ca94c7154e27c451c832d253e37c61728aa4912337c450b92a51d3a19144488a86a54b0d1c5438a85065a4a7e27994cc9be3151c2ae8e1f10ca21c4417880b1be249741328cf52156292a92eca2110c6283a484d25d0906242450a8a7114fa193ca3f9496a5330cac9f049098a8e49744848a17252b26245444909a4ba120c2a3855d1c3e219485b89092186151c2ae8e1f10e2202c1a388fd298e28e413282d921562932484c5470aba387c43290b71212430e9db8a229213151c48490c2a4bb49742418a1720c2497e4848a84a4bb49742419061142a242453c422d9a4a1b7437183cb06d641840ab833f236e38143a082570c3648248888299045949762a3855d1c3e21944178df110e2202c241925d24be283c4f992898656470a941c26b123549762a3855d1c3e21944178df110e2202c241925f24ba49c65078e73141949762a3855d1c3e21944178df110e2202c2099061143e46dc1b587210aea055c48d8a0f238609b417d82f913b2497442b525f890641842ae85471c3e21c44058865105e37c44848a4904ca42aa92ec477230a437430b863303fe1cec2dd52498c964922241c48314a520d62ae8a5d11d627e2241c83514a2120c8cbc4eb14a9120ea2a855d082615f443390c11052297452a8dc90c460be48cb842d0906375a92cc867218252e452e51b786d602ec05b80eb079d37c62ba91b726ae191492c483594a228446f89061106937c65088df1106b151c529883514bd37c65298a5b0a8e157470f886b111e192c9248865105e37c492e89f8a493189c924525d89e6030c598811d10d21ed40a7808101862cc409a812f02d603c241ac355106922be19588ae870f0cb41c3457b8af6140292cc0c323b9492612f86748ebf13cc2af875e9df7152477d52458d3a1a9408852358e121c4c269522d8e121c4c942521b8e121c4c26852158806110a8fec97524520b1c26951f783ca3f5a8fac96d05461d028f7c395000147b602283b2935319244d4443f806210fa8adc1fd038a456c16049678cde4252331c66312cd47ae1d28408a21f443c8244bcf89e213cc5e742bf8dc21ba415f45e1a09219a484b4065a092425c7db8ef92032000444d85e1046e01928eec55d25a1476e3868224872b078c1ca4e0b92c2382a8eac35f0b75326e27984eb1935472678681d91e313d067a08f3e84af196c67c8256a38f15cc3aa84d6994b13cc652473b8e7618b494151c580e644a287ec95b04490afe15f90fca37b13cc2758b6ea373149491651ab8636040c3864ff5a4b63fd28d4c573236d469e1908224a34711ec4c851a183fe02927facff50cb146463708110a31311ec8c445978b2e133a8c7c3c300fd35f611591190c7104c60988d7ca3131b8413e516f83e253f48954935926a3f340ec9000a2db41cc8275169a01607647eb515b8e4a3dbc4b051538a4e149435f5151880a10348a6c045244122ae2cf88aaa12342448ed514986b607f419b910522322d8431c50918cde19a484851378c2a18e26f7d0531d82076c80e465f86b60cdc8ea8d3f1bde43dc87a86cd0cbd37be1ad81fd241e475400c8deea26b3dd475d81451f5d44c62938f91258e133288cc22b0baa0892887d01903b63af2883ccf11edd440e2a4854717b543f68888110a1db0cc452e50df87f60fbc757479b89d6043c2be828b0f3621c286dc68d14b5435e2388988924324841bc50c5880a01142064dcb8ae618b4319899d0b6a455a656c5271b9526163aa898495e70d2c1a28af2986732b465492991865430e4798aa4a17f15541bd4985930a16d285cd10d06f142c60c385b8a15b15cc3b39322a10b151452a50739eb612448134dc583fa3712830c7671c35417e1968aa6a08301147f650358cc242526d6c1d91b5920ce0ac93828d430cfc3508832a0430ca44874ff58402) (q (ReplayFast.packedGroup 6 0x4fea380c33f06d207f407287010a5a026ca618621017642d43a38099033e1a7c0c3470186d207f46e59143216a02ec0cf8fca842b4efc55640f98ac22c0a041c0f90fca085438089d50e02157c4e9877505ce0b8c00489cb1ace26e44df84eb021e21a47bf87b509fa020c4e247018fca151c45282dd0a8e35b438048a585ba520c5dc470194824b4453f40f9842a01ac1ad854701f227444e9847109e61e2c4ea85730ed61d844e586b5160e21a43cb87010c0e1a444dc82e1137d1e2e23885470ebe270412dc60705b626e207cc21500d60d6c2a3856104b603e445282870f1613cca6a8bb90afe15cc3b588690ec2290c3cb86b50e02181c34889dd05c22892452c8a5298a2396552860705b627c2452caa714122a8c8d4862709e611c43228ecf04d2163616d89ee81f315842a3806b01f20a1c3c584f3177215fc452858c8f17151c524847111c90a1e5258e15154503e60fe833706b603e4a6280130186037c6b38a890d2621944968cf1105e09ec71381a10c8a495207cc337154e46a46b38a870c8a21944178e27018634fc8a481c30d2605ac49380f90261096e2b0806b06b6151c4ae825b10ca219c85e917d050e35b4520428783fa07cc2a382db05aa35b43c58a2d0c4e151c6b683570e3605544f287eb0fb60a1a3c5c5471ada27fa143c269050e4c8231ec0e525f21884319809b1c4a394c0b580df1a6516361ad85730ed618f43b086530d6a1b747f4425b8ac2359a10ac25b00d61f9410a89d50abe540c171878a842b15844d3858d217a45f416e821513ed269e2b087e506b607f4171895d134e28e24aec56127da16364328d6686b3118c4e4425b80d62f3c12d84f306b232344dd847112b90d66391835b17b6219c41490c126860d644df89c90c46369c0538e2486b30cdc0fe84f30a8e53541ac82d505c2181c4ee435989e62f6c43390c12686219485e87230b19096e1ac89d104b6281a1acc7230a8e07f458590a90b02219485e89d10c46269c8be809b146a0d645244bcf80d6151c5e784f317b2219443390c117ba4c5464689ba97bb43049a18bdd13aa26fc9a98c9385aa27025e7cbcf154a157c10a8a06991b13cc2a3896929aa219c8609315268627dc16a89f497bb07f41ad93ed17720b5451c458d8a8e26fc2b0917d1b92188c51282f30136163415d4bdb89e62f66238858297a74fb49e04bcf96160d6c5e78e1f15092f3e0fe8865154a4fb44e8488d8c96097c4464bb5869a06c4a194baf9066009a484c25f03ea0d4c209864b26691f660c587d8902315cc1af87610dc61b74326852d1022242470282011c152c1604581f0960713ac70b4acb9456385c51f495d9a6a1e32130c333122901ae0358261197a25745e98bdd0aba11ac3f28bd9299e219443390bd21822c0c5da817522fa2b2a581c7e517b253145ed934305aa2eba4aeccbd00d609845e781750a9214342a1851112ba11ac3258d11160a19345814bcf997a01ac1308bcf0fca325c1bc8865217a21346464bcf84c201ac65e8bcf02ea271a5e7c35302ba2f3c4ae80cf1fc24d2c616c4f32151257664a8c97298a25725e7c8dd192613cc4b494d510ce30b48608bce997b01ac1308dc317a652346b68cbc95fb150c57e8a7c9b8701ac130817514e223d44e34cbd82ea2b2a646c17516092bf63268c9c92bb2bf46468c2d09d62572602c7e514f92fbe32792b8979f0b549a18c04847b0f048a9406b88e201ac11e8bcf04c101ae130806b0fca08f40ba8bee986f15742af8b0c97df151c97b406b847a09845f7823d00d609840ba858310ce43044e9862313a251644e54be393a61e2c6e4423d847a151c2b0858110ca42f45f1856122fa283a5f1c26100d62f8c11ec5470ac2160443290bd04c2213411e87e522fa0b744c48c36847b08f42a385610b02219485e884d1e0d2b362a38dc3262a32f211ec261047a2b326e1d4d5186932f6a6a8b90847b08f41c283cc847b15842a3858110ca42f4426823c97df05d45884be385aa158451089a714192f3e0ba89bc979b274c98a89ba815b20743d480ac977353545264acd8a8e2b3258ad315150a4d0c5c34acfa9aa283a11ec547252908de79a823d1e4608dc78d4acd8b06219485e884d0f3b5354520478b866226fa12bc08b01e101ae3ce82570a8e01ac64090d709e213ac5e6406b8f3a1e2c130806b0eea095c2a381750cb6425c56682dd202a288a566c5471312160c43290b7159d01ae3ce82570a8e2b342388bcf29560d546e184f100d506860b58e05045608a4100870d034204422cbc59709992b363ce8acd04c12b3e4de92fb142d2b363c585790a160e14847479d88e2095c1308acd09fa47f43ba8b1505ba151c2af858110ca42f44c48acf09d61e7450b4acf959e47645dc479d8cb61e7258ac7751446151c544865b0aba160443290bd109a192c58a84eb21412c865448efb14452b3612b91fd164213cc5664b218a8e2c2c2c08865216e2f8c5908ad526722fba590c54713122c844bf8cbc959b2b345f2d2490c9619245444acd8a8e4c1c9868acd1cfa2f92986c58310ca42dc51192fb13794c1e2a3898925ee25fc54452f7931227525f1d2f715ae2f8c6b68beea5ef26243258cbca5d3157470f4ad7959a191c56b4239a11240fc11c8f32a493288c3238a16a02b26243258b0d29aa30da79ad043202a) (ReplayFast.packedGroup 6 0x2b4494c89f695a3151c2718d4f10e2202c1a5931b05b2151c27185cb0d6e281a4c4c891060201ac4c48809108a157c57e4989a532280a47ec4eb15152246180806b11fa26242a384e30b961b146a78865216e0d2c96e864515a2283c0fe88df11212b462a384e3135126262af854708e2359ca4b898910ca191450d90bd0b6625a667389cc91fb23f44be830100d6151c4b484e31a9e219485b85cb0d6e0db44c982d909c61c842bc87810a0a396c86a8a1e92d325a448382d713d125a62af8809108a359a47ec30100d6151c56884e310ea151c6a7887110160d2c96e864511fa0d2c1b9832d144216cc4e948fd8a8e23f44b48a8695a3157c5688809108a2e3e70f8939194d2bf649c8a8a95a30d2c1b9832d153125f6180806b12fa151c565c8f3145925f69f4855f1012211470f834b0a8e0ca41c884eb09c6329a4b4c34b1bd5257636292fe91f3071447c495789c64f72478cbbb22fa2b42180c30114be151c03581751536138c4ea8bb911cb0b74472478b8e420d6c0fe82e325f20e143108e250a0a03bc478430180d61e2c52b85470abe138c2bf8865105e42dc43384710602294a488c1bd0ef91e2e2af854702ea2444271857f10ca42dc448854710ea1e2c16e89d0922305d42af8547139a11c46b3898910ca219c50d90bd216e43041ad8d3d22fa255c9f68a031a5a29140de830d15320b541c289e914624a449d24141a7120502252c0910c0e27c2180c71b0826191c3a592d908b2129418087fa87132a1450383891545231e5258d1d13ed224643a8d61138121d61ab8e3c906b287c54b867713a11f9e0ba8a5e8cef0d4c71e460188e6160a2c0c647228d0ace3c183cc81070d2471d406b856601ac04185810fce0d9c070935726d204740978135106a19dc4fe86011006430443a878d14fa418453d4875810601ac3f380e126ae16041b39369023a04bc09a88350cee180440488450abe24e45394835947e07f40b5824f241e06bc86e897114551606041858114a10ace03580830b021f9c07093570566294433b86011012211496188348cef0cac4fe4601a38613545c742b380d61f9c159836701c24da409a812f26ae07f419f912302d6093c11285f70c010ace3f3806b01c24d5c0418581193a19dc43a88c709aa20244228891056630b42bf48c797462e7c5d28b8f0aba0d1471a4875989e2e543fe8c488cef0d9c0709369026a04bc9ab81fd02d619da41acc9b0b051f9e2c08f168e3f1dd44d1458182ea020c2c08c050106271ca3f80831ada29c2380c969221a1e322c0c58101064b0a2c0c7010106271c041856115fa16044328867217a45f451f8a7905aa430457e8a7d145653144068a7a8e03020c9618083138e29e4279858310ca42dc35dd2fb14e1116e53984eb15950ace2c085830a923292146c4cb097e1c52041c471010509bea4f83788107116c041854700d603849ab826f051a41841599463085e0d148e188031012430442285810aba307c5e78dbf175110be2178a410aba3474525442f97262e442ae9500856703845988135023a4d5c1b381fd236e483c12790dd035e0acc4b8842f10c628da217c5471006202486088450b0215749538c108567151c520855d1c3e219c860895c851b09bc041806b01c24d5c22d86bb051a4a0c542855d1c3e21c4405928914910a360708b31023a15d49ab849d140e13cc48d858310ca219c4348871105e1fc441487b51016053c0a6802d13fe157420989f7068a470c17a82b3056219141468459014e1c0c1ed842e8d77020c22d806b01c22cc409a817526ae0d9c0fe91b70cef483c86e82ea8c0337a4078426f88b6020c03580e1166204740ba860104de294c2ae8e1f10ce21a441487b514b613cc313814f19e6369a146c4f305191806041806b02ea116c8308a530aba387c43487b5232e20d40708b31023a46dc146d381029d09be22d808300d605d4463891113f201ac279858310d6223c43387eb10ca1fc40708b31026a04bc08e817526ae1c8c1b38157046207f48db870125fa0cfc496920f049e28ec322822521d6247c13881d3032e06bc0c486210cee0ac479082b705fe0bcc20886bb0e3e19d413786010df21f9c146897d10e924460ba8a5a918f05d40708b310af21e0c69284c11222296a3afc32f04e6043c9eb446d8ebe277222dc47100d6020c64b845b01c24d5c5f8836701c24da408e93570a8e157c1a594970b02191443288710fe2202c236931b13ed11b646381af0ef9116e1b380e126d204d409793570a8e07f4891816b049e483c32290dd192a11b422d4c958bee4da409781351929116e070935703fa0d9c9b4812f026a05ac90790dd049e06bc08e845a992f11c4041817514be01ac041817501c24d5c2a3855f0b02219485b8a3b277e294a64ac33f21ee068260fd315150d2fc6505832b149a0d141b9880929065102463c34b05620bd49f0475182ea294a236c55f0696525c3a8846d118e03c4405809117e1116e52689711512307c2ae845b1c3d323604880f097bb157c1a592c897b70d145264bd98c8a46a2159d1570566094a5e7c62317512c1e85b90bd2762255c08e915e96070d848dd4aad80161e7a4d3c0db01be009a041c0831e2d25769538a4a914b0cb44e9474791aa292a2ddc3690ae61fb432885bb0ec21b74329872103fa0cfc3808e051b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x76e78b80c782ea0c04054814100d6031c0ed876b09c615e4179842f07123ee40948c92885f15e427181250ed60bcc211cfb907130b8c28242f385aa04fa0edc54709c6156c2bf886721822f342a384e30ab615fc43390c110ca42f471e8dcd05e60b543838463085d031e05482e300d650fc2a389cd29aa0b5452240ab90ce43045019315153102a60a0830100d6031c0ba838914ae289c4fc85470ab6138c2bf88651092189c23888690f6a21ac447886710521fc452991dd1b4e284405480ab01c22cc408e8aad27a61d9c51d8d2507961ad4322814d029e12c415b8675020e076c1e340c78af2031c0bd43898a8e295c065c55b09c649642bf40c782820c040358389113a1dac2a384e30ab615fc43487b5018e0b7409f82e7106a151c271812529aa3e944fb826913b9031e44e854709c6156c2bf876b10ce1fac211813f05da1e2c0e980c7137627044df89d10ebe272a063c4e30ab615fc43487b510ca42f42bc812529aa36944ab814f1f72239c51280cb018e00b4284810707a626ca211c89d0ab6151c271857f06721dac43487b505b64a4421189d10b1b181c4dc442389c615e40928957029e1414701892b03c23fda1c4c06b060222742ad8547159e38f417984e329aa0e24211846305ba10ba211d503150d0e260358301113a151c5678e3d05e6138c2ad84230712540c303858c913b22743b588c691e328c40878a8a918f227419c8d1b11e20b6c9488a0314624e944f4489d939a15846b38867218234b454c4835938226fc0948e1113951e2e3ce89c88e0f2b344e444238a8e15fc43390c10846118c5e694d5118d108e58a8a8686b3219485e8422850f0d3477a414186b220d414383010a8e01ac78b878b14ae156c271857f10ca20bc51d81290e0e0dac0ab8723113a07f40708140913b0b9444e496986761c8c3b386a31a2e3c543168ce0913b01d42a38a570ab6138c2bf886510d220bc3da889d13be053c04089691a4a1c2c6f7496981021c4c74c94c08e0f2cc406192af14a63ebc71386450e0d1e2e1808f1706d6055c391806b0f1622860fe80e102822cc23c5c06b287a0c0478b854714ae156c2bf886510d220bc3da82ef0f16227608e812916622ecc0618df918411e2e0a7808116b50a1e0ba896900d615e409f889d050e11c43c5428785c60a1c0948471070a3eda143c54709c6156c2bf88672182270471e82f326060a1a44ec06b027e151c4b484e30ab615fc43487b506020d7c4d289c102520e147d282e1029e49844dc81db1f2d20d61ac830100d622842a38a57106a156c27181fd06d215fc43390c1147653544e1815701c22cc41278b9100f2227449648358a8e295c2ad84e3106a15fc43288670fe221248608a3b02522e4417587671a4a1ad486c8bf921960d3450848a186b222844b485470ab6138c2bf8865217a0cdc180835f00d615e40ba813f15a21dac5c78723024a36947dc80c325fa19442828f150e223382568c1750a8e156c2718acf1c7a53541799503149525a603581751a3623c66b38865217a25a2450c3590a8e01ac18088a115a21dac0ba813f11e22e3e23889c102523eda568c06b114226940ba8acf8a8e138c2ad857f10ce43045f149a58a8e23c62718677159d22860ba8d1b171e219485e88f108472a0442689cc86b322841ac806b14ae0c04211893712fb0b5c52d860713bd108e2388a5d14aa108c16c8a5a832b0654391833b1baa07fc1b2827502ae44440cf819d030a099c7008fc11661228616a835986b201ac4508a570a8e138c2ad857f10ce219485e897d018603846d289c292fb43040098b9091430d64180806b114205d4180854709c6156c2bf8865217a07f419b872312fa004c3b580c301be0a9c07682db1b4a0b04238910f137125f62a384e30ab615fc43390c110ca42f40fe833706ca2f8c6d280c3049e45240e1816b0d2609ec49348a1914205d468d48a18a8e25f44328867105e4304540846312520cdc16e81fd0e46269454c89e900261dac9ed80ed0582443a1acc30100d60d6445085470ab6138c2bf886721820d640ba8ad127a62e4651393e514b92b461ac8175144e2ab62a3855b09c615fc433884114b6262452a49b3955a02124c4c691268922860ba8a5686b3151c450883505ba0d6241ac9c30cee28421acc83506b2151c2ad84e30afe219c86089bd17c61dac16d89b904c6412241ac547106a0b6c2a386770c0e2762450c8a11a3625f62a3857f1c3e26cc16e8c529143219485e89cd14362134540489184062c0a2e5c4e307210c0603583010b96151c4488a9b0ab6138c2bf88711016135450548918a8e25f44488a9b0ab6138c2bf886510e242f43f8880b296222844ea8a23149a07f41b380e1068a04a412791c3035e4ca2450c55b09c615fc438880b10ca1fc41a38f9511420bd452689f1254237c2450c8a10afd224654d855b09c62f6c448497d8a8e25f413a8a9b0ab6138c2bf8865217a52c44c48ad10e4227545e58a2295a3151c2ad84e30afe219485e94b11312219c860827513aa288c5538bcb065a1cc43108960931315fc438880b1f2a0b5c4f8497d8a8e25f454d855b09c615fc43290bd2962288c4ea80e1002628e45538467152525f62a383471536156c27188918afe21c440594c71471172e1808989112225f42a384e31a9e21c440585cb0d8a) (ReplayFast.packedGroup 6 0x212417c442d885a0c0421182fb01f20d6402d806b14f2294422d850f04d627f2287c4b104ca285222dc6bd0252138c2ad90ab0a3e200428790cc88473c5c17dc17501f20e7c1ac876b28fe0e2402d806b0af204fc51f82fb09c61c1421142fb85f62bfa1cfc301193a0e7c02d842d14f602ac438880b00b6218c528439f873e0b8c07c439f80b601ac1cf8a75085a32740558871101621943f88a7903722942216c05b071228fa1cfc175193a01ac02d8389085a30bc64f84f329aa147217cca3f05f229ca07cc38906b2016c035839f01f2116c3b381751a4a1ad453a8a2b147e29440948e7326c6438a22dc39f0712016c03586d314ea28ac51f827314a20d14739880108b629e2284c5090a1e535222dc7f1254103e61c4806b00b603e42ad845b138d03e66178aff180e03e464c439f993a16b41c4805b060202ac438880b02ea29441cf8863147d1c16094812515d116b61c4805b00d6327453a842d89c6271ca6a8a3e87130d6402d83890b5a4f4c38282d508591c161c483590b5a4f4c02d86d3085b29e4528842d2586246a216c26d04d609944f189fd085a2852369c35900b601ac2bc876b193614140048f7f0d8b28ac0878a728b5b15e42d685bf85aa05ea2d6c38906b2016c0358a75138e51fc5158daf14a20ce43b5812509c619dc9a48a150186004c16d89fd25224e944f1438986b21c8c02d806b193a0e2453a80ab10ca219c43890bd2182202c53d8a512962271c0ab85ad0f1a33d44fe90d5142916b653d8a2b08ce29ca2a3c11d281d147e2798d8087130b54035805b14ea016c1c482dd14f114760ba8afe86b30d6402d8a7c86b30d6428f805b00d6147451f847189c6157c1a886c508e2143c69745218d6a436228fc51f0a420d6416c855f00b6294451583292736191c538452186b2016ca3f80ab10ca42dc53c86b711da1d2c624451f86b2016c035851d9896381c4798c8e86b305d41ac4509869e1af43a644719ac204a44ae446389e61e521dbc203004d0e2653d84e114550d66180805b28fe02ac43290bd138e169453e430180d6016c53a42fba5a2326217cc12921b10b36194836e83b70ca443940cb84e60a1a063c129024a2b9a055c55b1b6102a61358abc80b70c0405580c70ece02a402d806b01960cac1c493d3079619140ed84e308e2189c2d641db950229142ae94f91c3d032e3b38547140627fc2ad84631c3e1ee4432887113761fc440593d31a4a27dc35a8345025243c48e140c78152016c180806b0196151c2ad84e30afe21c440584d50a8e156c271857f10ca42f4a588871101621a43da8867105220bc4dd89ff140e104c231891b018e27cc48380e1166204740a6814f0cd200b423184130ab6389c22c8063076e02143cf92a301a2025c3378da6818f156c271857f10e2202c43380c705f60be43fd84791401032e54b8a031502118c94140c7868e22bc9648a06815702a402d854700d602ac2ad84e30afe219c43890c110160ddc953826b141102ae540855d0156387a054c06b0602016c1b680a90a8e15e4063855b09c615fc438880b0196076c0bd836b27a61b4c4b4927083b7151c271855b0afe219485e94b110e2202c1a38f95298e099485581db06d64f4c4b48a2483b726fc4e082d71371032e2a3806b0602016c05480c709c6156c2bf8871101621943f880cb120e0e240ed84b1143e276416b81b9141d076e1c4815700d60c0402d80a9018e032c19f81db03fa249c16680e105ef0dac07e8b30859b055c19f892703fa15dc1b58cf104f63f7c70290eb044e012449980e30599076e2a384e30ab615fc4338841141a287c4c48a1883730d1446691c28197151c271855b0afe2194438880b105e1f7c1a38f9508e2497c2098265121e192c6fc891b1d9e42ac17b8459019a16fc11f83b70371031e06380cb03b61b4c50d40cb8ece0cfc11880cb079634942f9925b0e0a1d02065cd1b06b2359a063c471018e032c0ed8a1b09630dac0ab87231141076e68d8a1b1ace219443890bd105e202c48389cd150227a46a689291489032e132891b152d031e0638347068a0d244e68a451436038400940c79c424a7c54b40a980b6151c03580c70ab6138c2bf88711016032c05481db085f241c17289ee83b7151c2ad84e30afe2194438880b105e0e7c238890703b62a1c49489ee885b038469441db9442408451b40cb80d60c0402d80c70a8e156c271857f06da15e43c1842d03b6055c1b583cb1a4a17cc06581fd1a320db42bc8783079619146928865105e0e7c5438e2701860b2c598442d818e02a62ad80a8873f21c44058a4b1ce628da1c4c1db00b5032e035805b018e032c51085470ab6138c1a38a871546104c96482fb05f23e2c23c8a908197151c035805b018e156c271857f10ce43040658a1f19c62862065c5470195076e1b68f168197156c271857f068e38aa063c0cb10ce031a065d0c101962a620a0c55d121d032e2a392a6818f4ba454040a9865a540a02dc141060201ac05480c703b6295c2a3855b09c615fc4328849019627e42178a3b0252016c52d87671a4a1cbc52a405b8252189c23885470ab6138c2bf886710d21e5c3da886b111e20a443288490fe2181c38b8fbf0d7a0e2415b814f095e12c402d85f11b221704302851d0a3e14841cf842c885f4f4c4be4389a3ba294a065c5470195)) (q (ReplayFast.packedGroup 6 0x50e1568675028631b49e98af88287002c19f8aa127a642b40a18b0f16022b845698b170d0e152c1328347268a076c4234675855a002c19f867518da2f145fd8c4d215a050c1a98c5f18ce1a6c62a86870a96049406793451a16059a33ac675215a1e5233acbed197625fc65142ad94b22a7453b8a1d14660d1c15694c71542002c403888f1506181c4f5864b08ca099433a8621139e0cfc1b287a7236e04dc3738f0a855b0ab444e8a1d10d605741948765150522760ae8c91181223345eb486b92fe30323d3ca330a0a00249f38a95143a13941328f5a8f2b1e54473474da316098c3a6478989ca330a39fc11d02524da4667472f86ae1adc68646cf8c8a46b230fc0db26b5171e41984dc86df273c4b78a9c8017002c0ba836e8017002c50242b5870a4e92005c9cf02f61b3c171800b056a31042e3861f187e47643e088c525b232da367c2b502f60ce400586cf0eea0b9c948800913d628cc9f393248d9f2a8454e861f9282291a15ac17b05aa0ad226ac4d51539171e0058aa0856b05ec51982db06720e1415a42d1824a451a005c00b06de1dac1af82d1259a2a7417084d58c0e27aa168c36f00160b441718a9c85a30b4437b889c86c7139466642d180160b541b7400b940a0d8c2aa800b05a213545fd8ae117ea19344658901182e2444343820d0f7a306c3cb871689ab05ec4e785550cfe15643268a47152a187c4a586bd041a2a721b7c00b14b10d8e502800b139e28cc1688a5914ee291c3b5835f0e5e2a0c2b5894b0d6a00843b086510a4a4cfca1a88ca85a328cc0058a5906721dac16d82b5a5224e944f542ad90d63132005ca05231a24fc72082ad001609ac8c682b514ee155410682d1067a16e48bf84d51002200c40287f10fb61ed43cb8a47153a2a540ebc71703ae1cfa168c20d148e2a7451991c310061fac1b141d7868a4a8418281d6855b002c8c682d1177a4c6c400826b154228741568a4685a30b44720800b177a09ac8c686cf06de200440287df0f6a15542e38bbd04d6244c50e8a47153a2574541864b018603240668bb5166204743028a8d0ebf13bc0a6814f021a04244d9473f8d0e529a367c2d10aaa390400586cf0ece418469283cb0be6496c8fc873e8d9f002c5de826b231a0dbc40187eb148e28cc54e83638ebe2a32168c2b514ed075e7df92a1020a09c446b400ba31a390415a8a770016075c49f4217840a43ea0ebc0e126ae0d8c0ab826b0aee2cc410b81d7067a09d478786cd03e6080c13382d105ae0ddc13a811d100620143ed87b511ae04141508041058e053474a892485a31554a5390bf0d4e194c00a41d784d6075c1bb421781c22cc41b1917f1a4a0c34168824e83af20143da86cf01c22cc408e9357152a2a7451984e527ce0532005ce41001609ac8c68905068e4c6c40087df11d6030c9ab8936801739042bb82b514ee46340058957067a1c842aa857702ae3c3c73b8541015e04dc0968480815f39dc2aa8b311c3a03ac315844480174f4c1358913143a28cc54e834703ea22bc4008803100a1f7c3ed87b51506257432580c90186033411f935716622a5408e84e5029a053c08581070f12002c3d087a7015e085c30281d69303062c55b490192022b824bec33d29a637d2475c8eb1c1a32ea49bcaa127d624da4aeca1d1c1a2a0a4abd23d10a124fe550917b150524de550893b143916e62dc862b0c6242c42da884b8d3e212a2dcc555294e376c85f86a70ca616e2494c163217a200498d469b8ace268230fca1d13622a0a106c3690ece4f64494820d06161a6c0c3861f02211a6e3b3869b22c124a62d486531c652446a1c8bf4921318ac3188184920b0cac5f6917b17c1240e192824505a524065d889b1181923b631890be856b2814313826b056a2a849888a829053200428c9452856b20a43b388ed1c8241841b58d2507961ad43b3826b06561c844808d17067a1a8c3098ce10baa1ad454a8a47151a04a41a284df06de200440287f10f6a0ad40a68271020a3ca2480c26b14662a5449f8a4691db4f4c49b90ad139e09ac473c3491466239c54a4829940a20a448088ed139e15dc135862709aa291c40088070fe2223c541846523ba19d450e864501c2455c59886b51cda1df2476ca0512022a74135862706ee201c4478a83139e11948ee86750c0e2874322891113d520a64148aa0822b04543b048e79d0e3522466c3290ecb37043b248c78626228618d82791a6522764e78a47153a2a342238a9490e7188c136837090d72f144bf8c54906b26545834829920a2814541826b26211ee6324826520b916be3b385ae81330cfc0fe822721d60da439180e5033e02643298651133a14b41bd472f943a28143978a828b5f0da42d785250fda1d843288d988f3f07f41b4833f002603ac06f82a721d644646788e05030e07146c2479584ca28723c5c26d04ca2ce23b2d37d06e60d1c569474d8c921d322d3c33d0b4d1d3646187e111821fd44c0472f88ca15ac4844707830a357228ec51d07911c1625c8252845b0dac1e58d2502ae4b3c4ce822d12051bee0c287648da74c049dc45ad85e22c0c177451d98f2116a287c1fd06c23c0222dc5f5225e094a216c00d01cd108e8178ee9084e41221c4c76d26150c0636a86fa85f3108c07c839f07120d6402d83010ab610b43b385c71a4a150c35a80ab10ca) (q (ReplayFast.packedGroup 6 0x285a11eca23143215144798a1683af097417c823d09d213cc0eb8637039e1a1c132891b06ee1a24401911d0a8a21041cb92bf0a3d075e19e85b722fe15542bb872302ae09940eb8f0f12ae02bc73b8519825a49da0ebc377100a1e5c3da88030fb620043f8891b08d62a0452081d713fd13a62db84f306da08f43508265067a45fc2aa836b0e460d1c0ab891b06ee2004401880510121f6c3da88450d1213a428c851b0aba27fc19581f50ff209c419280af1cee04740978135029a137408288d708891a262358a7e847b16dc1b685790dee1e0c69286b5068e172c1329463047a51bc86383710c4a28022e5c0bf067634941e585f31fe916de1ac85b706da1bdc2bc878119aa0e0c1a385cb14162a4c19585452591172e2e585451402245c53f45cb868e4b2495c832b0c9e27fa2dbc6f7068e0e0c48e85ca8707157c2ae8a8884bb0e0c12e439f867a0dac351876712d20e7a1c1c2f907061a242db836d017e18dc8c2863d0d422a5c4f680ab22e63e52350c0bf0c6e46142db813705dd1a261c184e7290a0d1c1328a850aba11ac31e917689cf0cf43518767073f1d041e5917f119d0e0e1cf838306760dac391836d02ae15e42738783079634942f98d2b1a4a0f2c2f980bf06da04dc36e8f6f230a0bba273c68909ce152467a8809108a180605583791501139e2a4834704ca33d41b888090c4221141bc80d914fe139c53142879c460a1a273c4e70c011a2616c8a4b04ca42ac404884509fb51bc1bc8a8687070d1ca31946f047a09941c191750aba4bac4ff438389d64bac500423da8de518c1a38265152213ac8ba855d150d036674e86d509fa1a2406c8b31026a137422183a50302106c8b38207088a08f432c40d981ba036426e8d5a826f0dac9ab91a90dce04dc7c182d71f1d097612e83828cbb155431b897c84bb09741b685790cba1e0466a82f88cbb3d8417c425d8cba0be41b685790aaa25f4505862104ba22bc544880708d6192c879465d8cba157ca42893a8cbb0cf435182f91b4618842af834704ca24ec6b2865c87070e0c5528aa70a920b645268863101221141bc8a888d370364078926d02e50e0e1c1855f150e1404462884512722a420d2ca21034a288a33ac549146d197e2ae846b121d197619589fe8c7b151454745cb950a38d454345bb8a924bac5c345b786d625a226ac555134510b62ad8345065a15242e54363869216da095c27303623734095939483930a240e442ad86164552144c3f521bd08b6a3683e31d69072679e8eba834326045634143801e10b208ac08d0112009a06bd04d0ce64222005c00b01ae04541c28cd4822b002c06b81cf19aa1c3c00580d7022a1e0466a41158016035c05f8637039e08a4151800b067e035c05f81cf0c6e43ac0bd8cd50ece08a42ec93510d5e3fd433d8e0081af002c19f872101ae04540ab814303fa237c07083671b8a394c48f824f01ca02ec0b585f7037e01e470289330da61494a534143822a05d40e480d7045a0b640d08289148e050c50e89eb036248048059327251507260d080d7045a0b64144923f0392291c0a18a1d1c5e27aa14ed443053a3d0c0a48e80851308b40d0800b01ae045416c81430d460cfc4f58363051248441d986a10c661494113831505590a2606b81a1045a0b6435181430ece28744f58a4703620a0c14482a109aa0ef40e48e2900f2217438992350816510c64184df18f9135637b90071ff63d4c3898709092240048048cc507de1b043c7428980160cfc06b81a1045a045416c86a3028628744f58a4703620d8c37b84d50e261c2414483bd1c5221742058a6885133eec8038ffb1ea6400480483ef051113568c18113003207248038ffb1f261c4c384812920021a242448cbe86c7003405d819d0392089418d82a900823a52156c229257a02ec156422d89aa068606b82e501ae06840058115045a0b5c5238a1d153a2964550918b04ca1972156d18301d605ca0d0ca9d0f02002c08a80d70c0a29a40488b5a822b035c005833f0e4205ec08a81fd06b618f208ac17b01ae0b8c06b81a102f6197c08a82e10b75045600582e1067e0d7c408811524c247d42828363055a24d455b8b7916da111c5ba43638a0a30fc5a183631269197e0bd81a101ae0b843ba876b0b77291c2dd8ad3163a2c6c3a68ab68b772a744a08aa086df17cc08841a182f60b5406b41438f162f141318b4c822b14b429a81150f8d035e0a180d7001605d40d0877505ce0b742d78aa1148e29dc4e789eb150637cc8ec93db0c8e1efc32f87991245068606b800b028606841b78bf518362b844a08c1d0ed616ec60b844718250dbe33a81a106dd19d60d081430016035c3b585bb153a291c4e789af1529068600580d702861e7c1ad81fd0026037c349833f0a1e2a8467881a1038a48744e7436f95420dbc523437383b240120a1c0d702ea29dc50e89cf12fe2a0a06bca591466002c06b86750b5e050c52393df03fa05ec46f80e106ce093c0d78c9506ce0ca41b98971100204a439f90b7277e32ba33ac0d702860baa0edc1af12e1050e005890b0025035e06b8a588147150439d80a281af28cc0a1800b01ae273c33a81db154119d63b3833f0e420dac2bb8d251b3218b4100942d01d608aa156c7891999050e0a182ea83b7076c50e414394b2050c50e8a3303b7099419490b31505) (ReplayFast.packedGroup 6 0x3f3401893b284af219485b8c33151215142be402993e211b44f64015802a00a412b828301f20964258851981c20d9c25c877d049e43dc87a85f512a112c62bc878301c22a0466680f684fb03841b3815703fa0cec2d980bf1ca6247a12cc2570af21412068cb61273d01ae0fe833b1bed00a600a828301f215e43c180290a3212c403580e1166234948ac80d1198203de79f9081089e423a068c28301f215e400a878300521412035ccb318a6121c5d3402981c22cc46929159079619441b3823100d613042da8135025e10842de84dd0a7a0f3c01483a903460344a2b8115080d03466928b310982057447b8f3f1dfa41c47fb8063012e03443d791130f52465407b80b1176e53aa00ac2f904ae0cf414180f901c215e42aa80150f0225f45408743199a14143158f3f02de1634847401584ae0a0c07c85790a0a00542aa94a71bb61a9c34f816f030e1a8200ac0e1166202bc19e917f0aee0d9c0ab87350c6218ac32e827d0ca6380400a85fb1a46096418d86bc84fb0cf48bf87350c6218ac32e80e1166202bc2aa836702ae044413c86bd017a348c484827d0a6e1b6e07886c1808a110235ed183251a0aa401181ef19f6299a32ec65d0ca61a86700865f8bf61df232ec0e1166202bc1b3815702223c4413c864c815f01ec057464da3060aa401181ef0819095e14180f906ce03840359369025e04d426e853d079e4d5c12b82ee8b1b114422790a10bea42022bdd07f1e723be444f90968a7b080c8b343598b46167c37a41a58c2e18ea07cc1a5003a097407c82e305aa0d621cfc4af150d0d661ac849d027e0d4c6a487c1118a19dc2a28549024a138c24e85790a0a3ee41cf876b0a7a47ec664453d850e4db461d439f998e0a1c61c43598af60d641cf89d105ae16321cfc54901562194424849d0af21414271813f073e2bb409483851f710e7e271855b08f227441cf89c086b30b5424e85790a0a0be4271855b027e14f42748b1f16262bc4055847906b114f627185551dfe1dac99f8fb90c4204a456080cd15d503e612e801d034a14f432680f9139a14644908a8081f3273417c8eff01f2147c25789a91969016e210805a8c9b007412e853d0b97273450189b1150115f65428a411e0e4d4a29ec1a50afa09742e5853d0c9a2374969464d8a920d4c9a580cf0cb914f629e864d019e158428f857f10ca42dc4c98a888c9b193429ec65f09d614f232fc06b01f303e478388f51e2519361a9851f2695172e3f285cb0c9a033c78385490cbb0b543ce464d8b961f941a9854926962484783460988d62a1a2e5c06b0ae619fc3f2835328de172c0678f0729aa0b5461a45cba6963f842358f068b6f192c3248b0c8afb069412e801d0afa1f9403580f909d227542cbc9a909d6272a2bec1a5003a274430382e1137115ee5888c37139227544e5846b0a8a15ea1dec3bd0b2d14f665588f51995147e2a28a9311ea29fa130cc5718b231441308b968a3715144e545198a922a62284c9bb0f1a274a274c5490a8a2c4a273c4eb135109063df90bd0fc2200412044af909a11ac9a7442d84ca097c56142f38a8a286211ec479024a13ac2a2856102aa11ac2be8bdf10ca219c18190bd10921fec11e8da484bb283412e82e30349097600e81a5143e26f412e82d5141e2504511425d85f626f4279857905e613cc12e94d505aa283a179c5550ed6193417985051f72049409182d517750a1e09284f30a1109762a4854517cd069600e8f16832b11ac50b413784d627ca07cc5550e3d00760ba801d01f2284200ec175003a03e451340d98d1a28ba064d0711fee36dc84040af8bf2265c700401d803a03e406480af0af205d419d82f9026e09743c180bf0c6e46140ca908501b104de35087830b9503260ba908505ca0b6406480d994a628ec52b89df0c960de41a681290362098c43287df0fe20a1a064c175232e0be4057875108d63a74322817501921884767826305ca277a064c0bf02ea461406c89df0c12293a057c2f9019215dc4ab8175026e09d41b5872302ae10b419e85551e1e069428c80ae819b11ac325825f1d9d03262578175210a294c4fc88ef14b6295451d837904be0d34303886510d21f7c3da8e0d018603240668605166204743af442d885a2972257c17509ce29740ba842d94a622344fc439f82521af4257435982521af4866886486ab15e4285945720a509761b581570796349467c85f304021baa11ec45317d5007607c817506b2297c00e823d14b629542a2835517de294a11ec55514be0d547b094d313f21884529825f1ac9007652e8a5f14aa13ac52985490039075e3258c5a834b14f49b740f9834a283407c891d034a28b207cc1a501f2075c11e8347034a097451a8a310ece09942ad8a2d145e45fc2358545064e45da12ed061146908f60d28a370a920cb432f8a2c83af069451c8347145a28bc3278c02834b075c11e82f909e6069412e8a190a8a0e7c50d855b0a3e09ac13689f30db627621cfc36d026e1a845078a1713e60d142ae92de84bb06941b68579144628642a28bdd065619744f941a594420cb40d28a1b0ab6245450c41a5834a28841968549026e283c1a292c90aba285a0cac195045108f60eb8a1f047a286c12e839f144210b416c8a0e84bb08f450d8a172186457469b423d85b208f48308a2124ba1524404884506f2)))) (q (q (ReplayFast.packedGroup 6 0x2f40778858817b0f4c11884db01da045c05e82f7080615142be846b08d9136e07880c303724d242a2863d0c0e279a0dccc370a3615fc4328257216e06e4235910e890b080c06d841b017202921e7c0df114109f606f827c82330f3c2bc80150232121226ac5450d1112c6860850886470c8c25e840e890b0e143c144738ca61b8c49e43cf8af20e143c043b789ba001a10ad4bb05ee31bc43290b7042a20d44f843598b3e168447642f796822dbc5b9894115690a362c28654842b2acc0dcc2151575045e8b481b9022d09f69568253038e254212cc623086106e60f1916883471c4c4a14015802a0be207bd08f1f6e128483f40c9a272452a05ec0f71e8102be29392e6802b02bc0648d25050603e40708b3106ce00547c483cb030e481c70d8d2323060b943e784d504fa1a942fc825927160c34154870b1aea05bc3e9826718f6428c05e40c9802a0b64064416f9aea10240b6c0ef19ad03260b7828301f2005413e82e5015e0bdc38a80c906b23c1407088df04a60c6c1869223001a48fc26d40c98e2a038417282e30dee0d9c141869d26d2034414686d927161f3c18d830d12a20edc0d183a90372099c0b680c885ef05bc14180f90af2005413e80e105ca02bc26a8367079e140c17b928f08e603bc9299251080608142cf863b088511ce2048d750cba102e20581e71d25102e8fb8eaa85ef09f407083670efa093c10282f701de100c22190f50c750bde13e82f6879f0a0c07c80e1002a0b941b39369026a04bc068938b09ba0c6c18680f1076f010ca2542f78cba099e94e81e7283d05be14180f9002a09f405784d506ce055c388829f052e1b349cf8267081605ba133c0e106ce4da409a812f01a213749d780f083c3414c7fb8f3f213e3bf410985c881a303841b39369026a04bc1e784dd0a7902f62588b64815f005416c80af050603e407080bd166200544da827d06ce03445b0939105ca4e2c18d830d0552460c923804101e105b6622901b04da3a52057c01505ca0a0c07c836701c202f4598938b061a00544da827d02ea1bdc2bc816d1a4602bc12c918303c2140c384870f2552482c15482451aea31ec74f82671d321972133c2671eb507860f080ef24a6335c186947883c31c4c206416d9bb62cc41b3869d090a04d40978653030e05b492283a90bb902f62bc81750efe15544be8631050603e400a86a3067a09f40708367114202f428c871305ca1c2423984f102e614c42ac81e104c303bc1db92f083c3188417b85770552041413080f1087a3a7c53389e1177e078440d457799d203c2278cd232306136e0d482a888e70a0c07c827d01c20d9c0ab840d218a193404080ef19ae05cc1548559020a0986130840b89c623f2130c1510f6a21a4637843f151502f614180f906ce15e40ba877f0e42055c19e855512fa18c407088a1064a080c31580150d3a4da436883cf12a204bc05e871304c2116c94286da876f02f436042f79902311480d84eb09e20d2c1368d6518e9099e813904f263e4142130c115275106e61b39369026a04bc265816d074a102a0b6c3b7241d04ce1028254825b3ebc2549074802b0a0c07c80e1050603e40dc812d002a12740998b310a320b5c377849d0af21414a1f826082670a0c07c8367002a1274096857903720b5c07e8d230a0a50fc701813323060f2c69280af0ca6391c378867b0796397c5e5816d067a43fc0b7d09f29c2423a0b6cf3f21020f2c72f81d306ce055c19282a9048a07bc80e80f729de3fc2099c2f90372005424e943f0af2141414180f90ab605b4a37857f287e15e4282851901ee095a096c28301f203840968b31037234940ba9278825b0a0c07c80e105f20a0c07c812d002a127428c816f02ea06e413e813284c33ee484084a9214904ce2ad849d0af21414a1f843f1f72420407b88650952098485b94a5151104b617c828301f20d9c096830d049e09542fb9232825b0a0c07c8015093a06e40ba816f04fa0d9c0ab85790a0a50fc1778e5f04ea04cc0968b0309ba080c0788267275e335c02080d1055105be0dc8015093a0a0c07c85790a0a50fc17c816d867a1c8424e83670462155444087430c56146434f816f2102177c17b816d02e63ee425490a50eb6197a0b6c15702d90bde8408f3f086610dca718efd01ee025c4cc41b983720be212cc31b04ea0bda0dcc28301f2038400a849d287e15e40ba87830aaa0a0c07c878104b2055c1b3833d05ae2cc407e86cd0d4e529c3188d2323060aa40f481ef0efa25240c3827f037210fe26d86890b0506e62aa828301f2055c1b3833d002a127416b8b3101fa1b3435394a70af21df43228d2323061414057886510e21fc4405843f08e611ac3268c4318ee06e4614443fa87e15e428286211d9e15dc0a990131eea422c8348ebb092210fa2bbcb311a4615dc34d46bda48219a4337909c8d4f1a9c34f816f030e070212cc28301f2038414180f90af205d43c08783067a10843798015093a055c59880af05de49e42d690d504ea04b416381331c02080c10280270ca605bc282943f09ba1af449a82a9257601042058e9f04b22c941358b468d7b010c07846a1a2363bca32ec9ef13ca1ff44eb40fd863603f22c6d10f005115f612b8d4f16d100560ba8014805351bc01444b196e21ff4594446d800241b477c904903c6354212ccea3204e) (ReplayFast.packedGroup 6 0x98611d801504c20a14a67828790ce43043c689f4850b00545c587fd181d09862be823b82ea08ec304846b0c3908ee0ba82610af62c2c11d426182ea274c55194cf10ca42f418c8a4b0c0e0b6c32e423b8af653d4503421989aa2afa0cac1fd066e4414a619106819b0e7c19c876b032a007412e82f901f219fc66a88810ae618840668adf0cbe2e22066c4e3019a138c2578a2c819b2b6c0668abe832b0e7c0ca84ab05f1065617d839f0ed60ce42aa867f0ae6335414185cb09c60654173843f2522219485e826108be3fda0cac39f05f6155446586870ed60ce4440862119aa138c0ca89bd139203344dd419589c6086450f819513e60a1c2c18a0f10ce0b6c3ed87eb2642276210cc15509c619dc1a984af0a26352454289ff0f7608ec197825f03ea1f6ca09828504310e7e07c839f003a09744df8a3711ba28b21cfc4e1073e1a9c3f28a1b02ea1f944e688dd15011a9e0ba839f0d4e1876542861d13911a9e2a4846b0af6287c49089d0873f138454c8a2102ea1f9455184f3073d13860ba86a70a9202ac353854909c2138c36089bd29aa0b7450746c190ca1fc433b82e705ba26e44e081290195138627086a7944205d4271839f873e274a2bdc9ad268513862a484e10af5172e2e58a1a8d4701b409e469b81da001232fc9b11815195e0ba8a8713a608f4548464d88d62b6a320cbf713622e121a6c0f91422296c52f8a2709c60be466a89f914a626c44e192071a4a28ec35a8a5502520d3470887b3219504ae1a9812a8bf33e1c0ee8f8484c30984a1b89bb031626e22eec10f14a917264fc8a270316277a2dfc2f9003a16dc271843e8b6f0ca443388710fd6202ca63837705fa0d1c09b8a21017e16da2dcc637223916de31b8229278a073a2c6c0bf0c6e0cfc875457d802a28da2bdc9d10cee287a2adc55b127215143489219268915de2a28a928a3b1c4c7eb41d78c92075a288ca532566248432585110a3915862a48a2d1ba60de204cc72306d201ac0728099134e188431988c70136434218dc31b0da514762b58d108a33159445a406b817601aa287c1590a1d03e614180f880cb045c03242bf8a8a1e6a05ac2c5057d02ce292913080371c9400d4003816a000c05945098c820002281c5b715ad13c6278944904263b72278cff31a82412a26dc32f03164c7226acadb0ffa2b9225ac46b170d095612a81c512a111ce08e899a88db25fc5cb442d901221141bc8ada882b09744908bf6879f2a4c0f0c1e1140102a621680a885a70d941694359945a4b6451c43559f3a40fc250903086473ed484684a120f90bde310888a84df09ac13742a7868a2fca14bc257149509f62ad855d150109864f9818b13b104de132813684af2a646b08aa6842b188404d8990840b49d461141e1a5c629fa0e3c453095906e686d8a5480e701cc9ce416f82b62242014c72306d2039419d80bf0052530c4934029867607f405f848500d608ac88c83cf004d005617c8579050603e400a802902f60cec0fe835b017e530c87e4119a5ba34bc9a590ef28bd02f61a584c6805300542bc802902f501fe1a592ea80530b8c17c80150af216fc2bc801502f6046400a828301f215e417080290a0a50fc09f8e031f7201fc05e851d210205bc32e81b90b3e071a0b7c3351102155432b83590a6206e4130910107ce3b0205ec015050603e42bc81191c0604fca1f850505c202f432e81b90b3e39c205ec3350aaa1d0c32b83590d3e0a5c15282a30a5e061c081827d09ba014a03fc029023250fc2bc8505002a0b84847807f28de52cca1f825680ff15e42828119287e423c7018359037215e48ce4029850603e408c82e106b600a4a13857308e619443b091d50dba01fc26c9457237a0e8c2028323251e03bc66b811680ff0a0c07c802908e616e408c82e10af201fc2858355038e197203fc119050603e41ad8029284e19448ea847305c20e8c0b7811900520a0c07c835b284e19448ea83a30ae61d8436e85b908e60b8419180ef19ae045c32e4029850603e408c82e1002a00a426c8b111e2620d47838865017a0d6403f40bda8de0de203fc2e11e263c1c19a88810aaa1d0c34f82a300fe24bc8b2407f822e46f2014c11905c215e403f850b06aa02f42cf83590052071e0ee81e7203a494476040bd82320b8405e81b9005319cc01441b983c6079c7fb92691d8102f608c828301f20cd417080150aaa1d0c151821503c63fda03fc28301f20464170801500fe167c87a8359074602f40b7d28f24a2102205ec1b904a501fe14180f902320b8400a807f28de071c947816f017a03bc20581e1005102f614180f902320b8400a807f038e4a3c0b7835b066a02f4a378485040a037c07682a7049a090c8f5840b0bc22d4c20a857c840b4a3c24280f1022a494c95a847d040a134c26b863b080646e20e3d46f0372071c07782670b1a0786235857c837351bc076858d08da06e20e3c42104a603c487f8cd7022e48540f040bda3fe0bdc0d490490002078c014407f850603e41ad833502320b841b68485002a1c8444085550e861884315869f052e0a94151809b256e0c941e080bd2682045402980eb09ba071c03f4053890a045407880df00a6009a05ec62101360f4c118811d017a24bc12182f7211e15ec21b84b485ef135417b846d8ac2095a17bcc3704af15fc2358256817b)) (q (ReplayFast.packedGroup 6 0xd4496e864714a5033607c805913aa1f9c0668059154e0cc42a4805302822932066c0f900a6016452689d507061f9c00e82f90b1a0164505832f068a03341c840f980a603e411d946f047908ee17c8555003a163407c80531e9e0ce411d877505ce0024948845f1fee414c7bf81e3125508ee11d8941071a2a1211ed4d504770e3452042198432291473c8a568433473c6d78a3a81f3014c02c8a4d063242f4432825d0b05014e029821901f205d411d89d2841b02fc88240f984320b74029820d0abe0d5ca37857f10ca42dc96c80f88433014c106855f28de046610c857e80a709bc16e805302ea096c4e8405384de007416e82f9067208f400485550b1a083416d931904fa014c2a28a01056a279a029c13106ae0be400e85791a5e517c08c86b5023a070c26e80530a1645aa13eca0311e24c944f4426f847a08342af801d1e2e1d5c52b834b15164b1452b423d841a09bc16e827d02ea08f44e8427d90ea4db431e426f85f200742c6820d0abe10fc4328871216e202c9f48a55256627e4529855b065e4b6452d82fd05be172415f420d841a063212ec46b1511083602c820d11ca297a106c0cd00b2007417c858d141609bc544418d80b22a4c3068aa682830d141c18390803b09741068141003a06342af827d27d220244228939143109f61068a10831b08340c642618c8e2f0207cca8701f22a1210cc87110164fa4130420d828205d41068141003a157c13e893914aa086453f427d90ca21c485b880b0a024fa4529425d82ea0502106c14102ea033402c8141003a2a4c52f834707064b1a0a0c141041a26f211dc60d1395083610681410a36165a10cc64f254908360a0805913a90506106814105e635b450b420d8282063602c8a228283050447a80590a3e139c53f414180b20d4c06694832696033c54440f98a92157c23140cd80b215da055c13909a1016600a814101f201640558675041a47cc11d80cd031a0de43fe887107322e0a0c6c2a70319033606680f90282016433a820d047608640709357050d08ee02c8b8d04de304210cc675043228dc1a492eb13e908360668059028219d407c820d01c228dc1968a2d06f221c440589072386276c6948a24841b01640a080f9146e15844df4141819a03e402c814108d628b20a0c2f90b1a01640a0826b13e9050617c820d00b2246c51a40f980b202ac51340cd80b2007412e80cd01f2050411d8ae50a9210b467a423b80b2097406680f9003a050413282f9068e08ec5718e63157e193456d832b0aba45dc2a28adc8477016412e80cd01f200740a082650c9a246a0c6c5bb1821050606680f900b2097422e8a2c819b016412e801d0156033417c80f915b205045ff8549082905067318640819b016412e801d015603e456c8bfd09e612bc5fb405984fa18342a480cd02820384598811d00b20be4106836b0476063453f81fd06f2093c43881af101625c44838a4305be279a13ec0cd02820384598811d00b20be41068a8728de2a441bc84eb021e34520a0c23b065209f42a4860d143229fc344814084fb09f411d82f90b6e13f213ec0cd04760be402c872920c216dc2df827d15f908ee17c805901560a14055823b1386098402c86f701561d243b39061069a295a11dc0ab05f2016411d8a11050b0834130ca5d0c1a295211dc0ab0a210636a37818d0c1a121c500418d950e09bc504405b84ca395a02cc0590c7a016c17c823b050606341428a0704de2a120c6c0590c7a016c1948b0b13a20d241c7839080b701640558a5a80b3033411d828305f20a1402c805b0d120ca4279810f0d22098428b8dbd108e19cc3bb405b865213cc94f858312360bf443387eb1bf609ac50040598156016405592b280b31774279805b0b0629544fc886710d21a4419786070fd621043da82910d5605340a8818d07e6365c02c91d6850b0cfc05f8637039e43ac90493510cb2380433d86af0bb208a2130c545065224e41c8886705fa1fac147423d8ab6272a11dc23b047a1834547423d8476152405584f3268622dc45c8845101615fc2c1855d14a619cc1bb423b850602ac2bc823b15320acc175423b847602ac14185791b5e1e0c4e98d250b7e03843418b30847702ac52e40cd9e2e02ae06682f902ea02ac05f80291dfe08ec0c1823d0cea26fc51a8e151449060e05f81fd066e08ac3178225223200a41af876f05ce060c3b093bd0a4a14c4220423d8156033417c80bf03fa0cdc115862102ea08f42a483310e6242e430e423d819a05d417c80ab1dfe02fc11d94c3066e0d7c39181fd064a09c43048a4b13a62a8ca67824710c908ee1af81950ca623e2055c2f902ea005411d867f0ae602ac4df8a2d146208f451740ab84760be42aa88cb0d0e1dac19c88810c4219fc2b980cd041a05d40558a9714062a044e684f308d6160c4328867217a1f6c3f583192642291416d89e881570be4066820d0aaa232c27180ab0a8a10fc434879704c102ae17c80cd041a155446586870156219c43488410f2e4d14130ca8f0d0e1c5c30389e705b6290a11dc01504761f941308675050a0a1e17d828701550bee00a8b890ffa302a142c26102ea005411d87e515ca304460c823d1829098611d87e504c21524306860110ce43043c68a0084c31f9432b8a988477005411d817504c2193425a82fb0e020a1217dc46b1821) (q (ReplayFast.packedGroup 6 0x282c0cdc56d033627d4194939b0c8e27fa0cdc56d05fa4c3ca31808305b227da0b4c199140e0bf42b8932302d227dc501838913e604dc0cd89f5261e282402d89fe8337048c1bb882929f506661a482030d6a0a3450581990336280a146c4ef06920bf43978a03051a27d40048329021e0e2c7bf8e0909f23dec1f689fa851b080c35c89f705ae181c4eb420385fa0d248708a090aa613bc37b8d0d1406081c505856d2562080c99742078692281c50090e1141213bc1e689f70246066c35a82fd040e04dc4c3832713fe15ac4cd420785fa154c453897904071a1c69389f483370f344fb82fd031a04dc718856b13fd066617e8d0d088e1ad46ae89f682e7043c6ff416985fa15c43b6932313ee0d3c2b394b1217a200446a8a09261e27d44a582cd0d6a063409b41358a9a0ad206ec2b30fba0ae2068c59f271d027e899828c805f05d4177800b02ea1e0c1e5836b02ae05cc017936901ba038404f80d105d500be017800b02ea1e0c692813502e60f2c1b5815705d633e430d80d192b645ba017c00b02ea1e0c69284c1099604bc0b4813502e61b741e5836b0e4612740ab8187005e137464680d1075253ac08c402f80161e0c257863f20b2420c84f8ec305d60f940a5819b1f023fe414a802f048a1c0c80f4173801605d43c18d2506d615d404080ed01de022c04881730302066410192b5049d06661b58173023a1e0c69283cb0332459c1038cf883330e0c40287b5070e0acc949819887070e0c1c3c46b05fa09841c382fa870711c421f88630705135619d832516a6365405d830a899f19cc848430b861649f20d0c56b02c5005600a81a08017005400544c7802a2bba25ac015284512c600a8c40895f00545d044ab802a2e0223ac01508e911c600a8ca088d7005454f4463802a324222ec01509ed110600a8a46887f0054618442d802a30aa20ac015184d0e7e00a8c5e8733005454a4391802a2bea1c7c015139d0e3600a8c6a870700546264379802a311a1a9c01517f50d4600a8bac869b00545634339802a2e6a18cc01516f50bf600a8a0485f7005452c42f9802a2a82179c01512250afe00a8a768573005451942b5802a2a32159c01515390a9e00a8b6c852300544f54287802a2de213ec015197109be00a8a8284c3005450e422f802a2f1210cc01519a506f600a8c88833300546394165802a321a0aec0151801014e00a8a4702f205dc0298a3b138205940ae8a0e80a700545268a4702f205dc4e0805304322914512936d261e2922029ca43002a291c0bb89c102f228ec5798a4d0332014c5204199802a291c27d84f9037a2922029c05325c627da029c01511ea283c523856f0ada055438d858d147e4b64323854b08ca104c45f88c3228e1fec3cc811d08ee014c22c415d82ba27dc4578801217a2134520415d82ca283c0ae836d02f60664525876919aa28fc4bf8a408333283c1968349156229020b2c15d06da05ec1b48199131a292c520832d02ca27744448a450712181c524419982ba0db40bd8369069227dc98d8801217a52c45228389149206642d38a4b21c2290a0ccc36d05d505960ae836d06d205ec2b58349131a292c0cc8801100642f486094b102ca39d452280c3147e0e2405f8a49191a06f63028a3c833305741b6817b06d226343a341978ada0d2409193ab22fa0bd49ca418593aa52c454d40c99c5a0f0c202408f830a02440de8261030a023c0fe90dd1a520d840f889a7293603240048130811f065c04781f0830b09849fb825d1a5206f40c28221128d06161308229045e06649fb825d05220cdc18894c31a523f14070828702f609f43288187030a09bc6ae427d85be34a49fb924d0ef6009413e4291832e06f4582428f9ed20f647b8428988de11a4538428781da34a2142c0090262141a13ec9c527f229ba137c5910b1647944d3426181d634a212ec1fd280643aa055c6e70155096e3719180847b029408a423b8f8215b43a9420d8aa61dcc2ca41e18e4a1c9c08841c98a9e0d14439418d86d2493a0a0c3091fd5046600a8a6881f3438453240cda25a200205ec1c905120fe4a4a4059a09e40b475482b92071014e1da84ce803b19241304015802a014c05e8053003a19d402c8acb14710076029801d017b289c0ba8053019a02f44df40cd89d628ba05ec05900a628e41c68a2c803b014c00e82f90b1a27d402c8a3925c628b2029c0bd00a613ac06683310a920be400e818d0abe29fc34487fd11e6354c5008a550c420832066c4eb152102f6029801d017a0ce417c858d019a1dd4173929109d6279c9d28a00819b0e3c02940bd817a014c00e82f90b1a465c27581e0817b014c02c948280a703342af80f900a60be400e8141017a05d44e984e90662183c2bf862110ce083425840bd80a603e406681410abe007487680bd06a211c411d823d06ce03849b4811d0232521c9cd86cf12e1046602980cd01f205042af8118847b274c26389c284772a642638a56817b157c52580bd147505060a0823b02ea146a11dc23b06a24b740ba8647139108ee0ba89c08283157c38d801d0282145411d835104e611c411e825b06ce03849b4811d210a0ca49f4939b12e2200432281af274e1fe212dc01d05f216344dd89c325c6272211ec2f9003a163452b8a0325c62a0211dc1410a8a290a0a0c55f0afe21c440593e91476) (ReplayFast.packedGroup 6 0x118c15d848d0dfe31fa0d6c72306d203940ac801f02f615cc12d881703d2074c141872301e20304210926f0aa202f420785950a8244bc20c8437250a1d542da85bd2122133c35e88b108c600e40c887c90f9620ec8a08475035a0916811844d205507262b982c706be0b8471f825b2465063e0cf81c90ae60b1c1af8e3f0e4601e41c2837f0fda1d8492b82450ca20b3ca1685b5064a47fc0c741c9833e0b1c17581c91c9203f20e4c57300f204ec07f83bd071205ea0dfc3692611067e163813f02cf05dc07e40a7876a0f8c0fd40a580ee265a04cc1550aca11e497d838d117e23046eb910b038d01f619d872300d60da401481fd013203944d3824f014a0c140df835300f22cc40b38179039201f452e8a4b13a627bc53d826d08ca048c7ce407d805202641b4806b0e4603944d381fd049e0cec0528305037e0d4c0b38179039201e4598807d138e278c5288a3f0ad609b4718407d8e3200a404c836900d61c8c07289a7224607f4127833b014a0c140df835302ce05e40e48079166201f498b825d014e153c12c89df1386188c232809b1056267423b819f14aa11e452b91c7081509662a782590ffe39d20e4ca7114a6279454381c91481059e035872306d203944d381fd049e0264014833b014a0c1403c8b3106a606fc891825d014e09bc15f846b052211041c7854f0c460d3c4b28431124e209c138812302cd0c1634984d485ff15b44cd41f582f60e3c220812303ea098418282ff03e60d6c0058167065e11ac3f482b30d1e136a197c1f504c20d6c220812303ee07e418282ff03e60bcc0c5832f001611ac0b387e909b60a2c28587f70f8235248ec83990fca0be20b3d0bd0fe24f3c06181670a2315ac137450b820e042c139812312aa0ac42f781b30b3906c622081b104c10ce619683330671140690881f088e30d3c0aa87f903e6091a22dc45b0cf9118e3368f5c845b08b423883f907be3ada20ad13922790e7e1f583df1f4d00860bc802085ab2a8c3488a90842f093c10b82528577199c82d419584d20662010c00b070a0084164819505b60b54164829104ce3f9408b419580420d6c19b81fd1a7e43e407585f3220a44640ca848e804305e4005802108d503762a9800a804305e416e838505660b5415c82db05220d8406e817503320e3c0fe833706a61a4c01082f9243a2f4c8ad85cc804307f419b836106a61a4c678872300420aec0c380eb22310e3699592fa86eb181c159437186e22cb45b143718c4a188c593435386c24b6a1a3c37503310bee2ee8a26847f29b45278a651c8629ba0edc1db1ece0fbc7b941db87c6076a0ebc1d70cce40d210cc1f1059233620fdcd472065076e1ec8f6a80371d0c88a801b1e3d068e1a9838d073e391420a416582ca06f435c842c826b18c444940fd8a0203f413084fd03b60d1c312817501fa068c10c813506e1076e0cc81a38a02068c07e84fd065a173413082bf04ca0d1c97641a382ea0bec0ed82b9067613f407e826104ca453c40087df068e02fc179832d02ea002c13790b30c960be49548ff50bbe16a42fb85f30bea383c3c184630dee1104172870f03460a440d8900720123ff411f90010c0619e40fd849f112d076e28584fc81fb076c0cc80fd0a0213f42d98645065a0d9e1378cf705f1076e28080fd05f24b8c13740fd8a26144428080e1166204741b38441033207f407e8ee303b60ae2289c50109fa144422081351bf9144627e85010a22066409a84868a2313f4280872302ae435415c850b88ce0ad2280c17505f513f6005846a89ef1884a6c44f38ade13ec10644eb938e52c453a44e993be27644dc890d13e1139e5be8ab9169e2cec02d8b6689c7140c2718b350c922da2271c0cf0c8e2cf2257c635095d138630c8444895f0e8c8f844ab800207940ec8e9688e30fd411642f5865a0bd2231c2d90f0508b611683fb28d910fe0678a10883b10048bc43cb955e2cbc5a488f516a10ea6154827505dd0e2e1778dcf05e10e1e1b286fa870739944db893086d7049452b43518e720bba17ec5d710bd0bd67378c7083af429c3369096803b00740eb8bc8852b0c7c41840a583fe02dc052841d1af90a362b8831503fa08047e1924e84fb1adc1a59170845f154c6934219845e0ce413284aa81fb2cc41b5872302ae07f4868938b21ba46dc07e420780161dfc103865b04c20bec3dc82f8840f002c3bf820306ce038413e90f521ee08640fe824f1a6644bc1468295040e425415f862308d50a5610194d90dda0a52146d12f04060a34a6c820720910a36376828c8433002c10c820284fb080c2d9800b0433086417d82f5033108661c6827d06a24b8c10c42f584de399c17c422f84be09ac11742cda856416214ac66f210619bc1f38ec2851b3aac1f3903c840f11a42378462840705dc08c419b8d6e1464427874a82e7137c0b9419982d226ec0bb82fc82d30bf40b4817913f105a60b48a070336282c0cc89f5128227dc16b89d7120e200485b93b713fd066e50382030336280a101c34905fa52c444487bd05ea0c9ca3187f5254225144fb419b85fa281c1a482070ed228248708a0082d30bf40cd8a0b0eda05a450041998ada0ca41a482fd298e020c4cd939b100227dc08e8645217a42dc5ce874f01861ad450081691c8628243b98a07127627cc30393d113ad05a60cc8a0702d2))))) (q (q (q (ReplayFast.packedGroup 6 0x48420decf751e8a0524741409d801603c40bb81fd03fe039c03b812e801f0374005833f0ee63c5497288d1222a05dc04e922102a647b400792f4813b002c3b9833f01ba117c07c817725ca4c3c00484f3017a03bc8b1809d044a0b7c0458087027e46aa05ec0bd081e00a204ec00b09e61dcc98792e511a2002419f80dd08be05e404e84b905d205dc6cd8595222a4f1c076869b002633ac0de81db03c619cc78184e31eed076e7ac86671ebd06f6005930f0ee60cfc06e845f222a4f1c46884f312561b14478893523de137c2328a7e813b454401481db037a02720e4c177001f003c00692f301e106f617d826d125506c62378028835b530c19f87210e6a08a40a0831b0bb246d434f8b5c834f2dbc1368c608347094c3318a1e833f34e40ef41979fda0bf41d741958a6e11f48d08026830703f40bd41698972452c127401585721f940e9835f0e4603f4005819f00423744263813f032e4a3c40b92511cd2006400a833703fa060c8918169044e4ef408c416992c60a04247401583a603f40d38015032a062c0b44195832a3e1a00ac1d3002a0d341348f86832f03f40cf802103a6002c0cb838f066212d438c8441069e09cc0cc82690c4a07d43ec41979a7e060c0758196833f1f940e9835f01fa0b74263813f24c2098413181b11f25065e0fe835b066e4414010825d115639ea0c7d1e9244a1a620b2c3491c11057627284df18c1055e6bc81571db208447784157841e084c7f1413380a208a2097c40d045a00a208fc07b132d04662048383005103e629394dc81c715bc47440a7814e0a3a070c1770015029e1ef80a681830e7c06040cd9e8619cc7a240c19f520f647d640a787d63d9a04ec0a71af607ea02ccd9f001500a60608a6f013a00a45368119023e293c02c8a6b04d609944fd85af1425030610189c5005229b408c805914d64c3c5148357013a030452780e1147a243413594c7142603344fd40e1805229b408c805914d64c3c51480c1149e0ca410193ab1389027608c809d040627140148a6d02320164535930f14520ca41b184f314cd01d608e829c80b304640bc805914de080c4e28075149e0ddc40090b725f6298a03ac119013a01645378941147a0994135826d142601d44fd4059823201640148a6d0232047c52787690dee03845148daf14ce0f3417540e1805229b408c811f149e0cf44a28987147a284c1328e310ad6298a060c179023100a608c8029013b05e452740798aca09f203ad3f913c100a603a8029147a1ca403c8a6b06da08fc16c8a2880f301d4537834b01f101d608c8029147a1b5c5358177138a0d2407c405982ee2712014c72921a6080c4e28029275629ba014c059100643040148a291b122992014c203138a01d453080291a0205a2014c203138a00a4509805b14c5016603a8a61040627147398cf500b228a40148a1280eb0d142a78e7507264bac45c826513f6202c5098e7300fa28a202cc62913f500be02c8075081e057404e81e10ba625842eb83a706420c44390831d033e0b1c03c881703d244ac01780c1025e05dc46f81750226191427e82a906720d9c0d140c180b201d4207815d013a07841d183a70ba60b1c03c813b003e25840608346813b0b1c02c8075081a04cc0cf84c50992103c03c815d102e07a4895802f013a038c8ff91290276007c0bc80e105d6055c07892570492090c5a9833d02ca264476541658ef6075a0abd26f0182054c6e340e182f2007c0f482e502ae03c493780c102a6352c0709123106643d48e8415789e609240758243064a0d0411489910ba618e48e886151065038e0bb809d858e016403a840d0266067c26284c9081e01e40ae912b013a0e949378157025e0604071853c82af0b1c0998079102e44ac8948165191904ce0ab91ff1a25038620f86190265027602c8075081a057416380792256027407880e1238a05961218164813b002c0cf805900ea103426284c902ba0b1c03c912b007e063c0c0809d2125063e1638079225204ec00f80c103fa05960bd837f29020c9203ac059035a44bc1638079005e067c0d7811d040601d435a89c514de28f42b68e6122f9057602c802f033e0b1c03c81af275217f42fd822d040601d608e813b01fe13342ac856f072206f421684b122fa1ef43fa82b705620594139815d05c6065c1bc4059833e0b1c03c92b503da33fc91980591b6a14cc29a856f0aea4a1c894912700ea05ec005859f03da0d6c19a82e301ca0c94934944d28b501d617482ed0016167c2d586b1070a1c5202cc2c700f200bc07f813b00b20b1c03c80ff0276067c0f692330b3e33fc6d590c51a0e060424283b280b305d40bb8206805f067c16380790ae6016412d894d005d01662b9807900ea0ef407f813a805f067c0c78573058e01e412d881705ca00bc02c41ada25e08b2017c07d02ee00ba02cc18f058e01e40cf857304b6205c17281e903a60da40e482830e4647fc893813b003e056407f80e5035a495c121876322ae2d4c265833d053e05ec116840d01d616442a082590c7e264430a84210b6a16f402c8245211219a481f4245848a22c46b18958848b19cc8134059845a016433980011ac606443e587cd228221f46cb9063110e41aa02cc22d00b209140008f59110a4092122c8b11ac606443e487cb1076450423a921f0489096684884cf0d7a) (ReplayFast.packedGroup 6 0xbf400041d5a0ea01a420285e503de00042e281d50f8a21ec913908f207e19bc8e090871de6174c6c9843d091e423439a823283df423c81f866f210e04bc0f784051c6e4ef46ba821d12b61d6432d43018b36096a17ec66f1136421c174c1531de508ce37c908a83ab464c857817d0be2097412d856303aa42240ec85c51f1a3644118865b207e19bc11a8233211e1d5484686c30f0e105c308882d27a90b7e8e8895283ab0b7c0ea903e85bf01a42f490af23263644325825a859f19ec1b742bb862a4f2c0a042b794fe2a148708a8682af1424278820102ad0a8e19d822a8533269c3454295a1da3862147c1e31db50a3649a81c123dd02161e9808485130f4c23a428187a63a3a13ec3d3073509c61e9919484bf0f4c22e425d87a60efa12dc3d3237d09661e983b884930f4c1dd402987e200a2122c3f30051090e1f78028847f11a4014422f89ea00a2116c3ed0051089e1f5802884470fdc014421f87ce00a2109c3e5005108461f18028841f0f84014420387be00a2100c3dd005107fe1ed802883f70f6401441f587ae00a20f4c3d50051076e1fd802883970fe401441c187ea00a20b4d13902d1063e1f1818e815715cc05540a986da02a20dec0dd256d06b606e837a834708bc005419f81ba529a0cdd30f0015065e1b0890282ef07845ae4137873205dc4e640e398d22eac66892e3196102ce09b84fb0eda15cc2ca8137060213ec2b986d50a4e15447c884cd00f60ec409b876d0daa13ec38a8e490dae02cc3f280e323fe0ba49108091081d05ae1f48028816702cc09bc7e5030502ce2b986d50eda1b5c27d8e49026e02cc2ca413789f61db42b98d590daa1f943b684fb0712232418a8e4906024c3c0cb82e50e2a1a940b5848f216a2aa409b8a1104be11b45ca419791920c54184831309f60e24180930f0dae1db42b986d50dee065c15486a505ca123c0e590b5033645340cf811706e1067e7ae87f32096400c7e790290bde36b20cdce9506e23d74825814b1d49065e27d86d502d71db4151871481c313b401440db8ee6002a05bcbbf0942127c7d140b59f362efc251903a814f1544222401b899e006a02ac1e900a9028e4258134810f02bc88f844509a210648c84041898a13244c840259d42199c753401ba122199c33690548033022c04380268023004400c8092802705ac8ed400f867e002c0098593003603bc0bb8179001e010411281fd051a028c04884f9014e0092051c00f067e037400580130b261d0c00d80ef29861c8466a8041044a2f5490b80290a0e12dc1448d0880830cfc06e800b0026164c3a191630035004e00d80130c6e073c8b194d88027002c009858b003603b407780dd067e1c8405b80410116021c0ca829503de0892020c0b70016004c00d8179001e010405a80a305dd02d600d80ef001605e4007833f008608a41858d208147006c02081310016162c07680ef02f2003c06e8721014607fc10082950e1a04e408a847b00e20eb426986e90f5a0bc470281ad2921028ea61833f0456089488c93c7016a256c16184d109a601c40ca40418016162c07794c301ba0cfc3908041022603ec00f80a2816f002c6cd80b7001605e40bb8d9b01b6038452f819714a6295c4e181250335065e62e936d15e9038630389e513ce278c4f889b91a7627a206dc00b1b36006c0bb800f012200a43028024816f002c0bb800f004b2a5c4e88a85154a04942c040138016006c06e833f19aa16542b78013011602440149179032e538a009c00b001e006c0bc817719aa0cfc06e87430b2a15bc88a863323da03b493d801b01de16e419f800b001e006c6cd80b701ba1c84a618179004a01b4905813f027a38b42028013003e03fc2d485fd0bea107c2a0858b0346029e30384e8813b13940a74025a986027403884b9132e094c05381db01b600943398f7681b719a47a340a7814e030605d8fb10cd23e7205dc6730cce3e82053c253028e3c7405381251556181c56a40a7966e181c5f4409d880a00a405380c1028e0bc417790d50cb6027205bc0bb011a010c0228919044a00a48bc81fd014e030432d8147013b009406b401b813a006c05e40a1a26a06f40a3814b1d11006e005801b02f2037419f8593222a03c411180bb0e86188404d85890e4226ac2a080fb001e18cc8c386af0c5a0444050809d016e396410f838b02ee067c27440b78bfa0462050c633067e004c463835129fa070200dc0b70142006c06f869301b607f404e85b9001e0374005833f017601ac88c90eb0b2618b476f8742816f006c06f80db001605e400780270a1e0bac00d80df01b6009c287869300160cfc0bc81fd001e1c845a982491cb20bba050c589001500962818125131d006e00580dd067e07d407080a10036039c03b81c901ba027400d800b0b720cfc39080eb0b261624a6191150c5a107c2a09187090213e401280288037003c06e800b067e056c05b81ff044a24b42c987430532006a050c0e10392027400580dd067e1c8418b81fb0142164c2c487430a82461c24084b7023107ee07080e700ee027408c41f58b261d0a0e4c01f0032039a04ec00b067e02740fd82030bae4bd40fa81c9076507d606e833f03e9081e05d88950285080e06e833f0e86164c00541fb80160cfc31b85931101027606e833f013a07d605f8bd0813b0cfc04e82251152)) (q (ReplayFast.packedGroup 6 0x88c100816b1d5906ce0d981c103b633f20d9c1b31a050a9e1a48928852301a4180428b8486070481240b783c617e205ac0b70169084e2a8927e83ff10ec2e341f58bde0aba014c02920d23abc1099062805307d401481ff20e907d675a81f51d750a1e47f818d1fcd09ce8178593204d05e682c85932095002e0bc800a84df2bdc0918c2484c32b1458492e31631091e2778b6a847f294c21f89c283f3153424341f781fa42ca0eac3a905e106ce0e58e368317519c7c1417ba0da091475e417595724b5c55d416381fa0d8a0afc2d5146d04ae2d5859f16ae36ea085c23f0362312207ec32b0331032e2848198802b03f40bd800b857e1104005846b002a06640b3838f01960acc091812b115a042a095c34f217a14440b1410ba6e20ad2065c0cb05c60ae2065c0cb021609ba065c2bf088209cc065826102ce0e3c1ad800b08d600540ea81990e320acc23888ad12f5042e0b3838f0ad60afc2208273019609840b3838f069e12d41ad800b08d600540ea81990e320bcc091894b22fa11c43dd87bd0fd21e143fa81f903ee0ac42f7829104e6062c26d81b305160d0c08581070f21032e0ba838f002a06644d8826e802b05d415f8441002a0acc19b800b08d60e3c4a082f906be032c13081fd00fa0ae4139868f054e091c23f40cb857e0a1c1c78441002a0acc005846b0e32032c15c827306621a3c0af87e9115a4c74406872d031213dc2e640cb85c20b6c00ac2e3057e05d415c801504c204ac17c80cb05230b9c14840cb88820e3c14391d925c2032a095c01504c20ae415f844105ce02cc0ba8291073204ac1c74015801611ac16e82f90ede0b9c00a829085bb0afc2208167071e0d3c143835b057209cc8ec87bd0fea0ac40d7921c85b70dd414842bf85b60a4416e8374854f1884311822b017e0afa143c44102460e3a140c309250109f62e18037050108ce07f928684330d840fe9316826704cc221410d821a3cca096c323025a128c24f8fac821b3cc42508f088213090c79640e99dd6090c779409581f215bc4c8946880db003c45540578b360972018c06d00623f3402b82cb012a1bf47ea405781d2015c03682ab07fe3f242f2800100623f341838da11f0e019c6ce8147116220947a6929b1306499c7dd81bb046200c4074805707fe00043368fcf1fae364c269869a812b01b415580e900ae0ffc7e485e504320004018802f05963eec7ea806904ba22c4410882510ee4a6c2cc9205037501b6074805707fe3f242f28045043200040188fcd060e368413e8f4d028e3e1c036802f04663eec410882502fe01a442a828704be1234084810d1fa61e449108095004e03fc3368fcf1fae264438783850e6a162c3c1428781d21bdc7eb838501220bba13ec00901d2015c1ff8fc90bca00040188fcd054a3f4c13e8f871b3a208c43f888703a63f5c1c282ef246a1a6a13ed2bb00af03a404880311f9a015c13e86ff1fa63f5c37e8fd509763e1c0a38f4d0dee4aaa13ecfc904fa17b42f88fd5256a3eea13ecfc901de3f1c0008ed7084e00dc02b80e900623f34119881d222613bc13e4233843200040748259089e03b4786405780ae3f1a0dac1b504bd015e10c800101d200c47e6869b01da03bc7868ed7012e00dc213824d1f9208cc4588813102a19b43d588551f9e3f5c058825f12e6082c24480b300ad0936031844f05d2092210cc49d0d3506d6429827c81d303a400041838b3e19f2074c03103823f3202bcfdb1fa500c60da803104323f1c000805710fa444c64280eb1dad015e01880e91f92000402b8fd5097a0294458405784323f1c2e18183049a000417e85e3244e1be43368fd71fa644ec7e74031830608647e382fd01d23f242008e8d0062170c00083071b423c34364805708421094906800b01e23f3c43f824d0a0a26ac2ab84b6849b0bf437b870b244e178c7ea418385fa03a47e4840103a63a544ba928f0042060a074c219076a046434d8219076a046417e809104320ed408c849d1f8e00040748f0d00c636a40778ed681d30bf424e85e501d23b5c6428da9101e01a48c98fbb04b23e3c2268fd08433147417e84031d1a0ff47e4805d0bca141424e825d1042209443b929b0f4a3d2c189828703e2093492b821905560b1c16b8fd51f0e0c147e9800b0c850a1e746805d05fa3e3c7dd8e95054e0a1c7c682ab05da002c18c868d1fa60a947a6802d01090c4e00080f10cda054c7e742fd85fa3a340e58000860b1be492142fd8002089c1018fc71f92485c0228d43073a01c47e980931f763f5437c867903a610742f3849d097e3e1c157d213055e498a174d1af05110036006928c84670ffc6428fc680d709d419d94c303fa01ac8a18361004608920f7c4ff1ab1028e05186e1026907ae8c4813483ab0ccc0cc4171a11e431420290750bca38dc09781d502e2404c2fb806f207e19bc84385d303de08cc00081eb12d508ce2e2922710fa1f348e082e883df074c0f18e13000105c60b881dd207d0756097860702e2404c95a8e371c72423437c81ed24ce0e048454171880a41d409781d5211e01a42f28231036e1f54411825d093a42bc43d87d10f9a38dc71c903f0cde421c2e9861319ba42342548faf03de489c2e285c10002422c39a939f091e10cc21c91251146336c0b88361027d07be337908719ba423437c908b22c6) (q (ReplayFast.packedGroup 6 0x106c07a80bd24d204549e3816704ee040c4b682c3027d03d60e9859f07820f14024804d001a03d46c586b301a2067616d81a281eb074c6748335083614dc310896500160bc4177819d12da0b0c8cf80268093013422180f5195a01240d7871d083606ac0d4800d004e0a4c10d81030586081c177439b83a60e441cd81110baa110c0d7840107330c9425c839887370c0420c858519d20cd21c8c1d307223554897802507330b6c1334391804a44bc16d8116871f01c4363438d895619cc74a438982b20eda1c1c77b08150dfe9be8801216e4edc5384029880e00a21bcc1471ef50cc6017829c86270c4c3eb82cc859f174416742b985724122168c3311321057e03480671f2503660af86ad01b228d215ece7514f10a6654c89d305a22a9a11ec0ef01da08f2110c0ef011a0a6408a41f1805e07c401d83790442087415e9265027d0de605e812f005e0104280435d82a6069a1a8d4b7132d0d364c883b2865f0c9425c43239442283c5088c3d14310c2652e8a2714aa118452b423b86ae08ec2d2428d8a9e29f2143c4df22d9090e1968aa2841b00341064235a0fe089c833421f8212083e0948125138100363898323065e083c10f82351d7a09140068350846b089c006822f83963aca10fc32f0839083e19181d705b6083c109d1a50ba60b32107c2db041e0c8c074420f865e0c8c006420786ba04fa101c6470c96288a0c9d3ad2212064a100c333064a0c520fdc20124e648bc16d80e883eb07d48f741d785b6075c0fd4201a4e608040ebc2db044e075a100d27305b607ee0d9835083eb078c11382031fb103a6074907f043e3af2074c20301d1075e1a881c18406419a0dbc309044e0e220d9c1fb20fd069e0d3866f05b650aa0d3c4d902f20b6c3399094831709ac0cc416b8df207d2006d13f0792167c006415785b63dea0a1c403008a469497782db050e0182074c1cb1d71018687a81d6809703f49cd402580c2480c0128061008a03bc9778025009645e411480e882130e3452240e982ae0662070c2f11f060bba03dc12d0ce602d2025c0250666018429480ef008a0cfc180928d25de168c2cf80af0426111433e922d05c60d9c09c91cd00350096030802501e203a4025800b040210d490188e3251a167c09781b3227a0d3489783c9247e01ec01e84c301c202cc178818b05dd0386012806101e2012c946923721ea006a04ac0fd111100960978c791ea2059c030859f251a050c8978077240607c42d4924d012a002c070822f004a006c0d3835b0c7607f41bc8206812b04bc04a8ea31d7649343358ebe812b072c097924d00c240fc8448665210e174c04a923b014102568438e3901d601dc003806118f20254020820e81d30c04918406181d2070407480bd00c203b408440e9817a01846b980bd00c203b41138f2e80c302f40b58071072203a412180610086024c0e981af06fe025c2f583b1044e41ba0d7c0ef01790186121839101d20e3c11a80bd00c206bc1c1828d0732177c0db87d10f9a226c077837e873302f433e816a87271cd49cf439181d202f40b5867d207e17d4334908881d303a405e41f58cf207d2145cf71028e3eb2074c1c102d601c414582431b0e1f4407792cb0f9a03a444d800084870e441c981c1048640321c9d12f02d50e460b58fef044e05ac897900e871f089c81341b98372297209dc27f231204ea1a6d12f0cfa07c20c6c34d031a48f21c6c129024627321c5c08103964fc21c4d0250406408a184d03103f6409215dc6670ce640aa0d8c1b10d8908b618482ba841f08b41074383844e3f721c0d03f1e66361c809437f844e3bb2116c2db0422080405e421180da19f2107c2db02d6410415f4201875614a41d6859f10f204ba0b5c211040100a6014816b0052083c75881e91d6d083e014820f045a41921bdc4190da10de6184841486eb3ccc3368f3a8423070410082110486418a1b9c30102b6439a1b8c12f017a1c8419993a9074a0f0c09a8d5f23450dbe199947084030804834820320c9080611381fb20e9005610080148427084c00a427384e60052143c28700290da688b801482f305e400a4095812a00520f7c1ef00290b7e16f801486cf35fc00a40a7814e005207ac0f500290d7e383801481f303e400a435b89e600521a9c4af002908361068014831b063400a435199ca00521a7cc8b00290d3647f80148697254c00a4347a49e00521a2c6d700290d0e67580148683366c00a433f9ab2005219ccd5d00290cde8e88014866b1fbc00a43338ade0052198c58700290cbe27d8014864b13e400a432389fe0052190c57100290c763b4801486371dc400a43198eda005218bc77900290c562ca80148627164400a43078b1e0052182c58b00290c062a8801485ff15b42b58cb480db01b45ab42fd802a234c309870685f34e843ae42cd859a19cc4b342f38b1200520dfc1bf00290bb600a8571235239c41c3422381de00542fb8551125e138408841db802a04e41114025804a072c0ed903e85d3452c38242e78cce0dca171cd8f002908161028c6485c33d6c7b1849f1ead0b764a782dd1d0a3a2a16ec14b02923d2216dc59300290b560388996857f00542c9812e8573199c82e42b580de22f2159c32d05fd0ac6174825a855f174c8f6422388fa35fa100c76d06920664975854d151d07ae7ed81ea82d7) (ReplayFast.packedGroup 6 0x3c40e485a909020d7c1b98b7f01cd0186002803f057e03a2022c73301e1010e190946a803b074c29c400582ce0012008c09f00850016008800b000a09b41318a10800b03b4030806f01120e24008803f003a101421080450572006c1828005013a02d46ef8355132203fc35140b5884200fc008806100de03b4022801d080a001404e82b9060a02241c48be50036035c6f690371322128424080ff017502764c78f27206e09348214005807e074c037840500360ae418280ed001602241c490c500221c8c1a7899105de1204080836528e6008c00282e723dd0116076800b03a6018403780890712004401f801d080a0e8c18082b506862d7c32d8315069e0d043ac804501da002c03790c5080a020408e86a301fe0d3404e8a9914ae2a044e68e571435027600580b5120e200440290bd0f6a52c404e89d0816b057411f8374812740cc07685cf1e49007616d80930d6a00440e9806100de100c07783350a62501400580b711a60ae41368263003a2f0c5e4823b1591024e00881d3001a0b6c00580b70672196c15c826d04c6181c5e3406f804a003428340618022074c01f806f001a002c16d8093166646940308fe723520bba049c32503ad01be012800b01de00fc20283a3218a0ccc180831501da0224037809306b602d438482e2816b14dc23e80af034a08f2049c03f03a6101486283a301de0ccc18080ed011201bc6ba83150022024c29b847d01f602bc11e830d0c2e044405a84d319fe074c2ff80c503a902d60e8945b0171024e0e9836724f20b8a037c33306020c5400781ab032a16a435f82e30b6a1dea022c7a301c10046076803f0022002c02280b504a60e8c037840302ce4ad401784d3043e0302037c25306c20952022c0ed008a074c0128093001a432491f806f24060a040ea40b581120e24242811500220e8c2018045007e0c040c380c7016a03240e98011090a04541b080d1060200fc0228403074602241c48187018e078c34d40c9860200fc0088045090a100c1d1811501120e240c380c702ce04fc78280b5001601ec07a40c7866611f40ed936105c61b4445d40b580220e8c11181d30022121408a8167016a04fc1b080d116b2031c1d181870806002c01f8421126a032417084df139603bc0768281123e038c16c816305f5038e27284df02ba33240fb8ca881a300ec9de80e51ae9032607680c8816b03b40b38011080600fc06380b50746074c118842101a20d8412580c91aea02fc0d585df026a038c0af825d049a209494d8112826b087c7ce411391c206ec78c40e3843e3e6a068c011080600fc05a81d307461084111824f03fa35d4064c03123de472412681d91ff9031e00883a3030e0c042f981112266106487240b983a60bc2008c00b00210086063826e8023074c010803f0022101405bc00d05dd00860e9801101120e242428115011a0d8413d80210046466a04fca9719de01268708a988087295c52f8a5b0e5e270a010c011007e101419280210d36078c0ec82db2015008607781c500420d84008803f080a0c940068443026a4ad402181bf0ef61a6c0f182b8808744cc16d83468023074c01f8011004a07ec00685070666010c03784dd066a14dc95a84d68087074c01f81b703ea010c049816d004a0034005821905dd00fe1c8809f074600fc02480b9022210640e9838f07fa0c041d181e1074a02dc25c8975090a013205bc1d3060211143108965071e3a4474a80f103c6452c1998041106602dc0898147029239fa05cc09f03a60e3c02485fd0719027e1c8803f0092027c2fa83c10bfa02e419a8531067e02f42cf8443083210840e98385126a06d406480e301b61c3c0688193045a43e40768009000a137c478898f03c63d7a0c9c30b04160a0c16c833b252e08944bb81fd02ce1a6c10f84df0326263c7d540e3870a1dec31b84df09de038a064c1d3066a14c419f80bd070a47bc21080c903de036c17882830d360aec0c9826905cd07be8f78c63116209b417340c983a60cd429884190b3e0cfc1c281b508861ca406880c904da29520dac319070e0bba064c0bd0062082c394833f070a10843bd816701920a0c69882d90742087c7cc40c98e5203220c0c377219e3412064ca7f145e295414a8a92817317f4200838c813f0e4401f83350886012409a8f6f0dca027c05c8401064a452c07840b9866a106c298853703a602f419f8e2d070a1dec177808d0155027e19a830103a600341a78e2d0192027c05c88db251d02e619a853103de0c5c00680bd069e1bdc29b921b011a047449a91ef093a0cd405e841b084204e40c080ed224e094c05c8289107220f4889885504be06d401893ad057506d6147826d091a122400e8f6c8173074c12991ef084202e4554826d003a451c52f40b9806247246b1845120563d7c24581b4807f0e440778399072201240778301017a00fc1d184350172013425c838c809b0ccc9d483c303c22eba024c1d3009235d405f81d3009235d41c883a303560f041e2804c83570c040888f6f29d101360e9804907220e941fe838f00aa44844cb84290099039e3bd8266809b074c6ba8d6f277a00ec026801f09020dcc1828266809b059c00580f101ce361486a813f053a3a6402680f584da295a026c4df139609b4102404983a60e441cd859f07820f1402680490c4233a44b283350a6e)))) (q (q (ReplayFast.packedGroup 6 0x36cc11b806915562cf459d936d009d015e01c812f256a009481f90130bca07740058025256a00e48098069207e0064003870901220bbc15582cb009e3ebc07680ef024a1a84086404f8be2015a026c1e3208900e601482db000e3af2016c01902b6056408a8cfc805300a416d802c80573ef400283b2805302040978019064a00a4012805d010204640b38061209204fc1ae81e705560b1c77c901900560132014c029023a020401c8d56809b48e47c6403985b64122014c1e7005100b6040812e805302040149399005a04bc16d924b1ef500a6040812f028a00940ab801900ba02143d087cd00120a0c150849b0001009601c80251d6a41d4014814902963eb495d8f7080730b6c83f4025800e0b6c00c840520ea0244818802503ba078c01c4025804a41ec2e09075009a41f437e85e3003210140489031244e21f443d87cd215e03b40778f311dde361c8e08039a02200040178d6f0515009683a804d20fa1bf42f18019080a02448188039277a00040f185c5244e21f43e6889b004900e61419075009a41f437e85e3206200648b182a500023dc40f185c50072489c8a2849a809b40c4027907b0cd219bc83c804d20ed013e83a86ff0b82006404480912062488c80891df03ba489c43d90af1b0e03b4798402581de3bba00dc01b004a25d49148ced087a00f40788e5d29b616ac01bc00500f627a2012c01b02a60abc0784019804a00dc01282db003205ec113822e807b03c401bc2db000d006600c802505b6001c0744019804a544c00c401f842a01b200cc2db0031001e00f800701de00940488037211e412477c803d00c2013c02f840520fe03dc2f2825d103a1f3444d80011ade0de201ec0372092001c847801f004a02348c18f7b007a0ffc6d5906d2032182c8748d86807b00dc83f85e5000e009420280ef1df202340b391831ef600cc08e801f012e412472880ed012203e401790190906077433791b1078e226484a845701e6041c8a385d3022a1a8c94389d913b627c419b830f02dd00de0038025011a03b400f80ef006e0ffc33980251dd240bc0328073007900de01284050ce640f42f2806b08420b3418982b900da44cc1908314803f03b479586731e71001e038807900de01c4201906d1ca239340038325011a0224048816701de0c1c179813d1df2007c07f8037085615042109347212901c6077808b00de100c0768070800f03b4045806100ce01bc201808d0112024426c808101de001c0388e4f1c9641b479c8ef90bca00dc210842b212a0274412881904b6097413e845508ae12a42538d1f212e426c3db804d213212440a8409da0924a6c3c98d871136406400085d500da384a01bc097006e170c8248271102620643d58793270e337c44d820b212a4cdc000407180e21794339842300d5022e037840120fe19cc81e406f803249cc0378397011607a411a406f81160064939806f0381022e04e808b20d9027600c92730365022e00c806f80de13040a1407981da3ce2038c6731e55013e00c80910016013c2f080658ce60ae2027c071059a17d48908973016639aa01ec0370ce6109c64282cd1e56204c04b87ab0162082c31f834112e5006602780ed009e03bc027807900e24b2c027807900320f4422d8975022e198c4ec401980f20094006803d009e01c4003830700de12dc1e8800b02ce0e7426c8081011607b41298065013a0b5c1568009050a004c00c841b0362042c7b280a901fa059204ec2cd001601e40128307009e01c4003803d07a207b4129800d05d6198c045806f096612dc0c18211083619f400c8b550b56040c44181a30646287a03cc02503ae013c1098024809f009403080e9009e01e475e82271d6603a400685072406127425e8ec9225e44f40ef8e9b219205ac763407980c209140e5906d1aee426c03c886f213101e60e5824520da480c00081e5001a141c24e912f02d64062027c0e9004a167c03c8245039641b4027838a80f303a42fa8ebd0cce3b12035c06300d501ce02a80bd05aa1012035c44f056101867db86731f4901561998325067d013630982ce807f0dac4e1401d93aa01e409b401783a600142d5803f002e013402a83a51aea4ef403081cd003a1cda030c12f000a09e419d81d305de34e4915915b0a761a12026c119065e02f200bc03f03a6001439282f105de0b1c13c82c9009a005c0e1838900c20e0c0c68043032e0a7c8c484b9057d01860e187250b6216ac34f81a3035a07ac19e827f097205bc8f58026802f01340e980050e4a16c42d5923d039a018400b8383041206b419e8963058101360028725009a48f403083830d3e073a026cdc712c6435201fc1d3000a0bc4177803f009a48f403080e70d3e0672030c32110a1013601f832503a6001417782f106c20134070806105b60632030c1d3000a0bbc1b082f10b6216ac32a80e705d24fd412880730d3e04646ba91e728b501361b080050e4a16c42d5867b0d021b7c34b80e705d209440d181ad02320c7c168403f807e00142d181d3017a0e9417782f10e4a16c42d58301009a48f417680e70c6e06b2026c2f1067604bc17781fd0b5a0d840b7853f009a05a201fc1d3017a35d41c64005800a018401f812e80c3001401f811902ce001416d840b05b60bcc030800d0016074c17882ef07460c94002803b1aea02fc007806b0356) (ReplayFast.packedGroup 6 0xb401b819900620494540403782aa003c05f80a7150e2a0420894b108f2159c4cf4031805a00c401993b1006b42f440092988067004c54d403186920d049758013153100b60058a530016059c4e18155004a0e5c180856b006242f4424884d22fa284451d802b14ae00fc23c84df005a35246d284ad10860c0c229885a8057121400c802507460e94017813901de03ac9d4802a8063002c0b389c3003200941d183a5072e0c0441f88ad006202fc0cc89b1142200b452b80330b02297c16f834114b64dc452e403381d603bc0058167138600641d1811d02464ea451d802b83c200aa016c00b02ce270c23c84df005a049424982fb0d0e067c52e81b901320d2c52f4031907e002c0b389c3003200941d183a5072e00c452b803f08f2137c016858109260bec52f8687033e0b7c0dc403180320c042228419082202bc456800b02ce270c2b5802507460e940178a3b024645f42c087bf14be1e6416f83410b6a29740dc82e325820ed4336866108b100be180927f088a04e404386e9269900b623c84df092900ae199801901de10d40ff81c3231d00a605f93f9026500960d784428047059c4e98a4b20ae2a1a00dc5ab000a01b200bc4df04d640fc0b380170026271c23289c88027159c009401782ce09ac26f849d0032006c0778017247e00248f38f9f024a07e420782a502a6067c4e9401784d6137c00d80ef02ce0cac24e836d00320a747ad813f021e005a00dc16709be09ac195849d06da006400d813f1232460c7ad810f0046005e1b181f9137e274c69882d70682005c0ba402382ce127448c91830602137c6f08de50416006400380910d460c1466b80ff09e215044c8841907260a1a00dc16709be09ac10580191f3e0494094801b053a3d6c0038091021e335c0fc89c113a626fc27882750e6a1cf4154401b89be09ac7cf8121024e3b9c18084211bc2379410580190036001c048808d01da0c1466b80fb1e4a150401884f1012e10cc0be80350f2209cc40c93ac8037002426f826b1f3e04946f2801903f2492c15284f100364d7c07d401b8012059c00c840f042a0c140d189d2802704941534001802600e40128019025e024404480ed01de00047998ef30bca018c04b825b103e20943d8929b01aa0e0411888bd0471000601280390026059c00c8405025e431407680ef005200640008ee51daa3b342f2802f00c6096c770882503ba4a6c43040018032179400d8dd91bba3c8c7ce8063012e00bc12d8fff103a207c41088250f9a1ec442a80d5004600048f780350b8a21b41488191031e1122011c02f1ffe05fc00c80890122458c6b7904523a63d64246825f006612743c880f30279006e2f280190122006c0f1802d000235bc015401b80320224048801b22c6000444d85c5004500b601985e50032078c0ee80010bb606a4105802d00c6025c056825a805b3c240178f1a8037179400c801b1e123cdc01788871e3621ec03491e08037179400c8063012e46c412d881f10461ec443f80d5110e08c480b88bd003500ae7a28f03005e025c7aa81dd023500a601c812f01de03b400c8091080a002c009802500ce12840a38249103e208c3d8887f005200048b18d6f1ef23d647818ed1110e025c13180d48053051c00c80670942092440e87cd005602440038ed3005100ae7ac889b1da100a60c4801900ce1284124802923de4ad4026802b03c63b92015c01900ce1284124882110ee207c3d8881d0f9a179444d8f23208e025c06986ca8053208c43f881d0f9a00a444d8887208900a64438ef6804717943e287cd232621f412c84e5244d007e1108018802700e4097804f0026007c000802302ce002c0778029072a00bc09684d3153600ac07e8e18805715a457b8b9906ae1424134864705ed00a601c812f01da002c0b380230026013c00c8091080a00a4015811d005e094c32289f10ad2451c0258aae805704b42698b2b16ee4b8c5a540298cb6006c1e58237167a4b8c5914023803e00e40978d45007204bc0778039002604bc00380230e1e002c9354023803e00ac01c8019080a43142e98337001e013c0978007005200b401183050a82085489b402b8622469a011c019080a174c09780890122431429b80ed2342065408a827f01fe00dc8f6401f8026013c00c8039025e001c0448091218a1014014802d00764ef46b791630bb635d41498337001e059c077801f004608741be877b05b200ac2978537046608f48e5812d04fe087c06692111f5e3ecc246800516d500ae014802d060a0d3200fd3bd052635d42ed829b00a205043a2822b0cb605dc38685ff0392006a009c04f003200e409780890122001c8628405005200b4391831906820c6c17882ef04ea059c021836501de004c6b791630536176c6ba895b00460144933870d05a604c407f802b09ce05c42728246802700e40978029005a006420290c50122001c18c831b05e20bbc13a804f00860d9407783210e46022402b833b045253b40099267003e03fc1694057807204bc00c84050122001c18c831b05de013c02180ef0682478c065404f803200e40978091000e10140128709256a015c00582ef05560b2c027875501da00e401280191b6608dc2f8806903761f54411825d0942043422b8fb0809f006404880070e120bbc162816705564ad43bd800f1aea47bc07682172366)) (q (ReplayFast.packedGroup 6 0x4400682db14b61cbc2238a5f06be28ea008c00b02ce270c1a08a5f0b02294a004c00300160054002800f02ce270c00c832500aa0d6c1a08a5b14be250451d8a5303d616041e086e929150016001800b0022296c0028a5d002a188400c801b003a0c9402a8a55258213bc45987b5001200c42e881d10d520dbc2a3802c80630064192904f0ce6422a004c00b05f600243218f7c803b000c005801d14a900961da844f00010076001800b0022296c52b84e502ce270c2b3803f000a297438c8155002a18842a692c108f222b442b90bd1092294c0e381608037000c005801114b6059c4e183010032297c3bd936d0402295a008c0050006002c52e80150c420c04006834b14be004445692c114a90046005800302ce270c1ab90b725b2294a002c003001629740b389c306020044006834b14be295434a8a2705ca277c0028a530d3a00fc2c040118006002c0dc4003803200441a7801b004a00543108167003a2a8c4e984ef0692000c105826b2636004c6c688011532001485e832500aa00c47ed904f01b20b5c01140038036059c00a8621004a004400c834f003a274c1a48aa309de10840cc80bf06a600cc40090bd29622a641928037207e3b9c00187a910720a2442681a10046288408e91a906de061a01bc019002a1884012801100360d3c00e816713a600cc40090bd29622a6402a80bf06a62614192826d04ca00c45108c8d1ad201f406f8f6f0c8604ec1b7403382ce274c1bb8d0f04ca28dc03e8a20803b059c2338d0503f2060445c819904ca202c46a89bf00fa26f2008c01b004a0064180800b02ce00cc3bd8201002200dc1968889003a274201bc1671546274c3978aa68067003400c803301220b942078037001235c4097819926ea09ac19840338036009400a8621006600c201bc0bf001a006400a86210136059c04882e5191a0024097807703e20284339829c8067006c01280150c42241c1368801030242dc55393b7150d00c60b389ef13723414017d0cf11a9006e019831d060200bc00780310332006c55292e31509006e007819904d600cc18e8037002a1cd416d8301003200940178031084213bc81f904f0d2200e400d92e3051220dc8c9803b01220dc201dc0150016006417882ef06e2024c1e080a280370c7400a816713aa28e4091805301460b5c00d89f080730054019873505b6413c0128377100a1ed418e80370e42188404d814f1f3e0534040810520e60104097403386020064012802f00620054318816704022a5c277803305e600dc17e813f0212018201bc00f005e00d607e819900722a6a019c00f0316414a018c00f01fa059c006834b06b6066c06d826105fe0024003847305b900be00a8631004a00ae007802b001a005c0cc402b801e03f4015888902ce274424e80fd02ce0072015c49d02ce0c8418e82fd027e083c030402582ce00ac012800f012a272a012c02b02ce00944e5402d85b60c1400a86210136002c0b3872508f61a746c6827906e613443bd80bf0676249c022402b805600645458a91064a003c1a083ce8057006400a8621060200ac0168a8b064a28bc46a8801100642dc86091990d5a0d2c53f92fb152500b60b389ca8057059c4e5832d002a188454588d51002200c85e90c10e624664286868722fa290c8c4800505ae279a00ac1a70016059c00a89cb14aa00b4545803114fe0d042b58a91065a016c0418a190056290a016c00b002a29540b389cb0026066400780259b062a4200ac025072e059c00a854d005a00bc019813713a6005c0078198806700941cb80150a9a00b40178033153205cc0098a37033202fc01b9143054628840f982650fc500ce0128397002a1534016802f0682003c0cc803301fa00e401a94b0807345ec540402f8016059c4e18a5d14ae0d0426f8a5f0b4a1cbc3dd8a5b108201640cd868705f61262016c0150a9a002c0b3801900aa00b44e18a5d14a6003c18e835b0332297c52d89b1128228440158a3a805b006402a8333002a15342868025005200c40178723007100a60b389c90092274a00ac167003200b40148055002a272401d8049801e0c740cc92e313a900ee00a8029005a059c4e98467137e00ec4e8869d000a0b944dc403b802a059c4e9801900520154199802d004a0e941cb800b0dee13bc4af8c3d0ef611dc4e0872306e602aa00ac02900320ccc016802507460e941a480310e460b7c1a082b70ad60054870802f007303bc05f843503fe066491f826b00ea0a9a017c031068200640128349074a0e8c16f82b70ad600bc5258e310106099419380fd21d6288200ac019004a0d241d283a300620b7c1a082b70ad601545518243002a020c05f802f149100c60188a89006200e40158a4102464eac15980fd001e2a1a01cc90d142d00c62b58031007200ac526808320be003c07e403982ce080c5118b21019e0902018c01900aa00941d1800b0c8e4b8c8a38199023a003c05f80a7269a0dec3bd4029805a006401283a3074a059c0188039069200ec0248a9b0c8e4b8c8a388f5033204240148a1a80930b7c1a08049152d00ee018802d007215ac0aa94b108f2137c09287bb0f7a442c25683b50002112c3fd8de30ce2395201cc025072e0c040b3813708f2005c26f85630332003c05f89d3114a23644af89bf13a2450c1a589bd12762752018c1671392) (q (ReplayFast.packedGroup 5 0x24059800f002629f414682f50c461f0c8814013801e0cb4002800306fe0014007832d00364eac1a4854f0c4600543e18a2d05b22902007c01b00120d6c0598003154e29ec00a8a868013006c002801d003e004ca588199217a003c4008009065210bc51b4009800a007c0098199001e159c00e801b00120d140418a4a8013001400f94b10f82231485e8801002606640078567003a006c0b38aa70532095c14b8daf120e24ec322800927ee288200fc01d1532003c00380348037007c00e801a803f002c011801b0e521dec19680050692059c00c8333064a080407c8021056e14ac296854308ce00a42b592eb115a020c0cc90bd216e35ac526835921aa2c8200dc023000a000c00f86290332003c53d8aa7002a006a00fc023100242dc01280270056007c5528015150900ae00c832506660014005877b154e03e46b5401f804642dc013800f003d009e00280030d7629f200fc19900320c9485b90bd00460014013801f15122f9499c402784d6008c002834900324edc0d08465023a12946ab401f833209ac07e90b700460014013801f151225040294027800a191499c8a88803f0d8400c8325066642f4002861f15124ec45ce8d6b11f60474061853708fa070c00f8027053a011c0784025800a200485e94b1216e008c0b38185152e15b44a093b1173a4c1499c933b148a047406186b50c8a286c9e8860713d1008e0028023000e009454c8889296203f485e880100650096011801d8006059c00e8801100642f48608e7509d5008e002802311aa001400c83250682008c31480330331008e00c832506820084002800306920adc2b58801100642f441790c11bce00940148a7b004600465ec80108053000c67182bc804300140018a9114e600bc73a401d91aa001200dd2d50009005e0b380011f5e04fc8ac811f00850056002856d0c8e4bec85d841308ca230c01285228023104c4c5400d8016059c05983450632008409f806080132cfc16c8b44800f0c8400180dd001e083418e812b000e00241b481bd0c260be2004c00b05d5001e18e80070682003c190800311a6069c17e85d3023202941a8803c800b059c4e580030016270c4e3854b000a06640048017026e00344e880b306b6275403f89d2801b059c4e580050332002c4e1800904d613bc0fc802920a5002600281990016059c4e1826b0006271c31389cb0a96006426c800d064a0b6c4e889cd08f207e41bb817913a6200c036802b1082168424b81bd137d00160b3800f13a6002c4e188a50006271c6e488b91016241c4318cf51372270404789bc8007000c00a800b02ce270c00286310c5629540048a57007e) (ReplayFast.packedGroup 3 0x300160024528800114be005452940018006002c0048a51000a00345138007068229749f288ad217a20bc0078a530ad611948be800114760ed4008400f801600240068013000f00240058019064a069c003862106110036004800d0006002c528800502ce003c52b803f000e159c52e854f0c46005c16d8a5503720184395813f115a0ce44248520802f003c004800b0027003452d8a5709ca002c001800902ce00fc5288a5308ca005a007c0090016003452d800314a2001400c83250682294c52e897f08ca188c508807d0c7e421c2778a548013001400183490036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34969 : (runProg 6 (evenMask 217) (s34969,get4 s34969 0) p34969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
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
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [12] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h52 h56 h64 h72 h76 h78 h80 h88 h92 h103 h104 h106 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s34969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3614,(R Z7571 u88 88),(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5095 u14 14) u78 78) u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1853,Z5612,Z1853,Z1853⟩,⟨(R u56 (R u52 Z2639 52) 56),(R Z6538 u104 104),(R u56 (R u52 Z2639 52) 56),(R u56 (R u52 Z2639 52) 56)⟩⟩,⟨⟨Z141,Z3800,(R Z7781 u64 64),Z141⟩,⟨Z1304,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1304,Z1304⟩,⟨(R Z2133 u106 106),(R Z5773 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2933 113),(R Z6752 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4158 u14 14) u78 78) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1475 29),Z5280,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2289 u106 106),Z6001,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R Z3075 u28 28) u64 64),Z7039,(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4444 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u92 Z1645 92),Z5426,(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6224,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3315 u120 120),(R Z7286 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7629 u64 64),(R u65 Z30 65)⟩,⟨Z1139,(R (R Z5113 u14 14) u78 78),Z1139,Z1139⟩,⟨Z1924,(R Z5655 u103 103),Z1924,Z1924⟩,⟨Z2734,Z6573,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z233 65),Z3860,(R Z7829 u64 64),(R u65 Z233 65)⟩,⟨(R u92 Z1347 92),(R (R Z5186 u14 14) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2198,Z5809,Z2198,Z2198⟩,⟨Z2983,(R (R Z6821 u88 88) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u12 Z516 12),(R (R Z4182 u14 14) u78 78),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R u93 Z1497 93),Z5311,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2308 45),Z6046,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7106 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z928,(R Z4627 u103 103),Z928,Z928⟩,⟨Z1737,Z5476,Z1737,Z1737⟩,⟨(R u113 Z2507 113),(R Z6354 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3352,(R Z7339 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R (R Z7662 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z1172,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1172,Z1172⟩,⟨(R Z1972 u104 104),Z5701,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2785,(R Z6616 u104 104),Z2785,Z2785⟩⟩,⟨⟨(R Z298 u78 78),Z3883,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1391 92),Z5210,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2225,(R Z5840 u106 106),Z2225,Z2225⟩,⟨Z3012,(R Z6868 u64 64),Z3012,Z3012⟩⟩,⟨⟨(R Z562 u76 76),Z4256,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1552 u78 78),(R Z5356 u106 106),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2328 109),Z6092,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3206,(R Z7169 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z969,(R (R Z5061 u14 14) u78 78),Z969,Z969⟩,⟨Z1799,(R Z5534 u103 103),Z1799,Z1799⟩,⟨(R u52 (R u49 Z2524 49) 52),(R Z6420 u104 104),(R u52 (R u49 Z2524 49) 52),(R u52 (R u49 Z2524 49) 52)⟩,⟨Z3465,Z7494,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R (R Z7687 u64 64) u88 88),(R u1 Z100 1)⟩,⟨Z1206,(R (R Z5148 u14 14) u78 78),Z1206,Z1206⟩,⟨Z2031,(R Z5735 u106 106),Z2031,Z2031⟩,⟨(R u56 (R u52 Z2841 52) 56),Z6674,(R u56 (R u52 Z2841 52) 56),(R u56 (R u52 Z2841 52) 56)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4138 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u92 Z1450 92),Z5242,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2248,Z5962,Z2248,Z2248⟩,⟨Z3041,(R Z6963 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R Z746 u16 16),Z4328,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1590 93),Z5387,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2386 45),Z6154,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3260,(R Z7235 u88 88),Z3260,Z3260⟩⟩,⟨⟨Z1001,(R (R Z5078 u14 14) u78 78),Z1001,Z1001⟩,⟨Z1825,(R Z5561 u103 103),Z1825,Z1825⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6466 u88 88),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩,⟨Z3540,Z7532,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3618,(R Z7576 u88 88),(R u1 Z12 1)⟩,⟨Z1091,(R (R Z5100 u14 14) u78 78),Z1091,Z1091⟩,⟨(R (R Z1867 u104 104) u116 116),Z5620,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2647 52) 56),Z6552,(R u56 (R u52 Z2647 52) 56),(R u56 (R u52 Z2647 52) 56)⟩⟩,⟨⟨(R u72 Z174 72),Z3823,(R Z7799 u104 104),(R u72 Z174 72)⟩,⟨Z1327,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1327,Z1327⟩,⟨Z2150,Z5782,Z2150,Z2150⟩,⟨Z2949,(R Z6771 u104 104),Z2949,Z2949⟩⟩,⟨⟨(R u12 Z463 12),(R (R (R Z4163 u14 14) u78 78) u106 106),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u93 Z1484 93),(R Z5286 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2293 u76 76),Z6012,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u92 Z3085 92),(R Z7060 u104 104),(R u92 Z3085 92),(R u92 Z3085 92)⟩⟩,⟨⟨Z883,Z4520,Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5437,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),Z6242,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3319,Z7310,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3672,(R Z7647 u88 88),Z35⟩,⟨(R Z1144 u88 88),(R (R Z5117 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1940,(R Z5664 u103 103),Z1940,Z1940⟩,⟨Z2754,Z6586,Z2754,Z2754⟩⟩,⟨⟨Z257,Z3866,Z257,Z257⟩,⟨Z1358,Z5193,Z1358,Z1358⟩,⟨Z2209,(R (R Z5820 u103 103) u106 106),Z2209,Z2209⟩,⟨(R Z2993 u106 106),(R Z6826 u88 88),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4187 u14 14) u78 78),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1501 29),(R Z5320 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2315 109),(R Z6054 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,(R Z7116 u88 88),Z3158,Z3158⟩⟩,⟨⟨Z932,(R Z4652 u106 106),Z932,Z932⟩,⟨Z1757,(R Z5486 u103 103),Z1757,Z1757⟩,⟨(R u113 Z2511 113),Z6368,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3373,(R Z7354 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3716,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z67 65)⟩,⟨Z1191,(R (R Z5135 u14 14) u78 78),Z1191,Z1191⟩,⟨(R Z1976 u104 104),(R Z5717 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2796 56),(R Z6624 u104 104),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z316,(R (R Z4122 u14 14) u78 78),Z316,Z316⟩,⟨(R u92 Z1395 92),Z5224,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2233,(R Z5851 u106 106),Z2233,Z2233⟩,⟨Z3022,(R Z6883 u64 64),Z3022,Z3022⟩⟩,⟨⟨(R u12 Z574 12),Z4273,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1556 29),(R Z5365 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2332 45),Z6106,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,(R Z7187 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z983,(R (R (R Z5065 u14 14) u78 78) u103 103),Z983,Z983⟩,⟨(R Z1812 u103 103),Z5541,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2529 49),Z6438,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3491,(R Z7503 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7741 u104 104),(R u1 Z104 1)⟩,⟨(R u56 Z1214 56),(R (R Z5152 u14 14) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u56 Z2036 56),Z5740,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 (R u52 Z2847 52) 56),Z6690,(R u56 (R u52 Z2847 52) 56),(R u56 (R u52 Z2847 52) 56)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4142 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5249,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨Z2254,Z5978,Z2254,Z2254⟩,⟨Z3045,(R (R Z6981 u64 64) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z755 80),Z4358,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1594 93),(R Z5396 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),Z6170,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3293,(R Z7249 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R u92 Z1017 92),(R (R Z5082 u14 14) u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1829,Z5574,Z1829,Z1829⟩,⟨(R u49 Z2587 49),(R Z6476 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3563,(R Z7541 u104 104),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7597 u104 104),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5104 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1871,(R Z5630 u103 103),Z1871,Z1871⟩,⟨Z2705,Z6560,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z186 72),Z3830,(R Z7808 u104 104),(R u72 Z186 72)⟩,⟨(R Z1333 u28 28),(R (R (R Z5176 u14 14) u78 78) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2156,(R Z5791 u103 103),Z2156,Z2156⟩,⟨Z2962,Z6799,Z2962,Z2962⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4168 u14 14) u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1488 93),(R Z5295 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2299 45),Z6020,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3094 92),Z7086,(R u92 Z3094 92),(R u92 Z3094 92)⟩⟩,⟨⟨Z907,(R Z4558 u103 103),Z907,Z907⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5446 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u80 Z2477 80),Z6258,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3327,Z7318,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R (R Z7652 u88 88) u104 104),(R u1 Z39 1)⟩,⟨Z1148,(R (R Z5121 u14 14) u78 78),Z1148,Z1148⟩,⟨Z1948,Z5675,Z1948,Z1948⟩,⟨Z2777,(R Z6598 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R Z270 u8 8),Z3875,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1381 u28 28),Z5198,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2214,(R Z5825 u103 103),Z2214,Z2214⟩,⟨(R Z2997 u106 106),Z6841,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z554,Z4196,Z554,Z554⟩,⟨(R u29 Z1507 29),Z5330,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2319 109),(R Z6070 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3182 u64 64),(R Z7137 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z941,(R Z4666 u106 106),Z941,Z941⟩,⟨(R Z1762 u106 106),Z5516,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2515 113),Z6384,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3385,(R Z7373 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3724,(R Z7671 u88 88),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R (R Z5139 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1987,(R (R Z5725 u103 103) u106 106),Z1987,Z1987⟩,⟨Z2828,(R (R Z6628 u64 64) u104 104),Z2828,Z2828⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4127 u14 14) u78 78),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1406,Z5229,Z1406,Z1406⟩,⟨Z2238,Z5861,Z2238,Z2238⟩,⟨Z3028,(R Z6909 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4302,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1566 29),Z5372,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2357 109),(R Z6124 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),(R Z7207 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z988,(R (R Z5070 u14 14) u78 78),Z988,Z988⟩,⟨(R Z1817 u103 103),Z5550,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6454 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3500,(R Z7508 u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3764,(R Z7753 u64 64),(R u65 Z118 65)⟩,⟨Z1254,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1254,Z1254⟩,⟨(R u56 Z2044 56),(R Z5753 u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2856 56),(R Z6698 u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4146 u14 14) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u92 (R Z1465 u76 76) 92),Z5256,(R u92 (R Z1465 u76 76) 92),(R u92 (R Z1465 u76 76) 92)⟩,⟨(R u12 Z2260 12),Z5989,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3049,Z7004,Z3049,Z3049⟩⟩,⟨⟨Z769,Z4378,Z769,Z769⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5401 u106 106),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u109 Z2411 109),Z6194,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3300,(R Z7257 u104 104),Z3300,Z3300⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5087 u14 14) u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1833,Z5588,Z1833,Z1833⟩,⟨(R u49 Z2591 49),(R Z6484 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3572,(R (R Z7545 u64 64) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R (R Z7611 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1117,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1117,Z1117⟩,⟨(R u109 Z1905 109),Z5641,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R Z6567 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R Z7816 u64 64) u104 104),(R u65 Z221 65)⟩,⟨Z1342,(R (R Z5181 u14 14) u78 78),Z1342,Z1342⟩,⟨Z2160,(R Z5796 u106 106),Z2160,Z2160⟩,⟨Z2970,Z6811,Z2970,Z2970⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R Z4172 u14 14) u78 78),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1492 93),Z5302,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),Z6030,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7095 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z922,Z4580,Z922,Z922⟩,⟨Z1723,Z5458,Z1723,Z1723⟩,⟨(R u49 Z2496 49),Z6282,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3335,(R Z7333 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R Z7657 u88 88),(R u1 Z43 1)⟩,⟨Z1158,(R (R Z5126 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1967,(R Z5691 u106 106),Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R Z6604 u104 104),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u72 Z277 72),Z3879,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1385 u28 28),Z5205,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2221,(R Z5830 u103 103),Z2221,Z2221⟩,⟨Z3006,(R Z6855 u64 64),Z3006,Z3006⟩⟩,⟨⟨Z558,Z4242,Z558,Z558⟩,⟨(R u93 Z1530 93),Z5335,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2323 109),Z6082,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3197,(R (R Z7151 u64 64) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z960,(R (R Z5057 u14 14) u78 78),Z960,Z960⟩,⟨Z1786,(R Z5525 u106 106),Z1786,Z1786⟩,⟨(R u113 Z2519 113),(R Z6404 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3460,(R Z7382 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3735,(R (R Z7681 u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1200,(R (R Z5143 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1998,(R Z5730 u103 103),Z1998,Z1998⟩,⟨(R (R Z2836 u103 103) u120 120),Z6638,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4132 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u92 Z1443 92),Z5236,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2242,Z5939,Z2242,Z2242⟩,⟨Z3033,Z6950,Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4316,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),Z5376,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R Z6138 u104 104),Z2382,Z2382⟩,⟨Z3246,(R (R Z7230 u88 88) u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u52 Z993 52),(R (R Z5074 u14 14) u78 78),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R u52 Z1821 52),Z5556,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u113 Z2557 113),(R (R Z6461 u88 88) u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3527,Z7522,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3774,(R Z7772 u104 104),(R u65 Z128 65)⟩,⟨(R u93 Z1287 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2084 45),(R Z5767 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2895 49),(R Z6708 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4152 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1471 29),Z5263,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z5994,Z2273,Z2273⟩,⟨(R u52 Z3054 52),(R (R Z7015 u64 64) u104 104),(R u52 Z3054 52),(R u52 Z3054 52)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4410,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5409,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2435,(R Z6204 u104 104),Z2435,Z2435⟩,⟨Z3309,(R Z7269 u104 104),Z3309,Z3309⟩⟩,⟨⟨(R u29 Z1051 29),(R (R Z5091 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u52 Z1837 52),(R Z5601 u106 106),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u113 Z2615 113),(R (R Z6492 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,(R Z7560 u64 64),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3615,(R Z7573 u88 88),(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1859,Z5615,Z1859,Z1859⟩,⟨(R u56 (R u52 Z2641 52) 56),(R Z6540 u104 104),(R u56 (R u52 Z2641 52) 56),(R u56 (R u52 Z2641 52) 56)⟩⟩,⟨⟨(R u12 Z161 12),Z3801,(R Z7790 u64 64),(R u12 Z161 12)⟩,⟨Z1307,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1307,Z1307⟩,⟨Z2144,Z5774,Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R Z6756 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z455,(R (R (R Z4159 u14 14) u78 78) u103 103),Z455,Z455⟩,⟨(R u29 Z1476 29),Z5283,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6002,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3079,(R Z7045 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4458,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u80 Z1648 80),Z5431,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6230 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3316 u120 120),(R Z7291 u64 64),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,(R Z7643 u88 88),(R u65 Z31 65)⟩,⟨Z1140,(R (R Z5114 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1930,(R Z5656 u106 106),Z1930,Z1930⟩,⟨(R u56 Z2748 56),Z6574,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R Z7831 u64 64),(R u65 Z239 65)⟩,⟨(R u92 Z1348 92),(R (R Z5190 u14 14) u78 78),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2199,Z5810,Z2199,Z2199⟩,⟨Z2985,(R Z6822 u88 88),Z2985,Z2985⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4183 u14 14) u78 78),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1498 93),Z5313,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2312 45),Z6048,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7110 u88 88) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z929,(R Z4628 u103 103),Z929,Z929⟩,⟨Z1750,Z5478,Z1750,Z1750⟩,⟨(R u113 Z2508 113),(R Z6356 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,(R Z7341 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R (R Z7663 u88 88) u104 104),(R u65 Z64 65)⟩,⟨Z1186,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1186,Z1186⟩,⟨(R Z1973 u104 104),(R Z5709 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2786 u120 120),(R Z6618 u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨(R u92 Z1392 92),Z5211,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2229,(R Z5844 u106 106),Z2229,Z2229⟩,⟨Z3015,(R Z6877 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R Z563 u76 76),Z4258,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1553,Z5358,Z1553,Z1553⟩,⟨Z2329,Z6094,Z2329,Z2329⟩,⟨Z3207,(R Z7176 u88 88),Z3207,Z3207⟩⟩,⟨⟨Z979,(R (R Z5062 u14 14) u78 78),Z979,Z979⟩,⟨Z1800,Z5536,Z1800,Z1800⟩,⟨(R u52 (R u49 Z2525 49) 52),Z6422,(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩,⟨Z3467,Z7498,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7733 u104 104),(R u1 Z101 1)⟩,⟨(R u56 Z1208 56),(R (R (R Z5149 u14 14) u78 78) u103 103),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2032,(R Z5736 u106 106),Z2032,Z2032⟩,⟨(R u56 Z2843 56),Z6676,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z340,(R (R Z4139 u14 14) u78 78),Z340,Z340⟩,⟨(R u92 Z1452 92),Z5244,(R u92 Z1452 92),(R u92 Z1452 92)⟩,⟨(R u12 Z2249 12),Z5966,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3042,(R Z6973 u88 88),Z3042,Z3042⟩⟩,⟨⟨(R Z747 u16 16),Z4330,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1591 93),Z5388,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2393 45),Z6156,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3261,(R Z7236 u88 88),Z3261,Z3261⟩⟩,⟨⟨(R u52 Z1002 52),(R (R Z5079 u14 14) u78 78),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u52 Z1826 52),(R Z5563 u103 103),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R u49 Z2577 49) 52),(R Z6467 u88 88),(R u52 (R u49 Z2577 49) 52),(R u52 (R u49 Z2577 49) 52)⟩,⟨Z3542,Z7534,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7577 u64 64) u88 88),(R u1 Z18 1)⟩,⟨Z1095,(R (R Z5101 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1868 u116 116),(R Z5626 u103 103),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u52 Z2648 52),Z6554,(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨(R u72 Z179 72),Z3826,(R Z7800 u104 104),(R u72 Z179 72)⟩,⟨(R Z1328 u28 28),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2151,Z5787,Z2151,Z2151⟩,⟨Z2953,(R Z6778 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u12 Z473 12),(R (R (R Z4164 u14 14) u78 78) u106 106),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨(R u93 Z1485 93),(R Z5289 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6014,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u92 Z3088 92),Z7082,(R u92 Z3088 92),(R u92 Z3088 92)⟩⟩,⟨⟨Z894,(R Z4527 u106 106),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5440,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2471 80),(R Z6246 u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3320,Z7311,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R Z7648 u88 88),(R u1 Z36 1)⟩,⟨(R Z1145 u88 88),(R (R Z5118 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1943,Z5667,Z1943,Z1943⟩,⟨Z2768,Z6588,Z2768,Z2768⟩⟩,⟨⟨Z266,Z3868,Z266,Z266⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨Z2210,(R (R Z5821 u103 103) u106 106),Z2210,Z2210⟩,⟨Z2994,(R (R Z6828 u64 64) u88 88),Z2994,Z2994⟩⟩,⟨⟨Z531,(R (R Z4188 u14 14) u78 78),Z531,Z531⟩,⟨(R u29 Z1502 29),Z5321,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),(R (R Z7117 u64 64) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z933,(R Z4662 u106 106),Z933,Z933⟩,⟨(R Z1759 u106 106),Z5496,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2512 113),(R Z6370 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3375,Z7358,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3718,(R Z7668 u88 88),(R u65 Z68 65)⟩,⟨Z1192,(R (R Z5136 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1978,Z5719,Z1978,Z1978⟩,⟨(R u56 Z2797 56),(R (R Z6625 u64 64) u104 104),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z318,(R (R Z4123 u14 14) u78 78),Z318,Z318⟩,⟨(R u92 Z1396 92),Z5226,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨Z2235,(R Z5852 u106 106),Z2235,Z2235⟩,⟨Z3023,Z6887,Z3023,Z3023⟩⟩,⟨⟨(R u12 Z580 12),(R Z4282 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1557 29),Z5367,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6114,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3232 u64 64),Z7202,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z984,(R (R (R Z5066 u14 14) u78 78) u106 106),Z984,Z984⟩,⟨(R Z1813 u103 103),(R Z5543 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2530 49),Z6442,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3495,(R (R Z7504 u88 88) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3761,(R Z7745 u104 104),(R u65 Z115 65)⟩,⟨(R u56 Z1216 56),(R (R Z5154 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2038 56),Z5745,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2850 56),Z6692,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4143 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u92 (R Z1462 u76 76) 92),(R Z5250 u103 103),(R u92 (R Z1462 u76 76) 92),(R u92 (R Z1462 u76 76) 92)⟩,⟨(R u12 Z2255 12),Z5980,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3046,(R Z6993 u104 104),Z3046,Z3046⟩⟩,⟨⟨(R u80 Z756 80),Z4364,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1595 93),(R Z5397 u106 106),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),Z6182,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3294,Z7250,Z3294,Z3294⟩⟩,⟨⟨Z1018,(R (R Z5083 u14 14) u78 78),Z1018,Z1018⟩,⟨(R u52 Z1830 52),Z5576,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u49 Z2588 49),(R Z6478 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3564,(R Z7542 u104 104),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7605 u104 104),(R u65 Z22 65)⟩,⟨Z1111,(R (R Z5105 u14 14) u78 78),Z1111,Z1111⟩,⟨(R u45 Z1873 45),(R Z5633 u106 106),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2708 113),Z6564,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3843,(R Z7810 u104 104),(R Z191 u76 76)⟩,⟨(R u92 Z1335 92),(R (R (R Z5177 u14 14) u78 78) u106 106),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2157,(R Z5793 u103 103),Z2157,Z2157⟩,⟨Z2964,(R Z6805 u64 64),Z2964,Z2964⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4169 u14 14) u78 78),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1489 93),(R Z5296 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2300 45),Z6022,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u92 Z3097 92),(R Z7087 u104 104),(R u92 Z3097 92),(R u92 Z3097 92)⟩⟩,⟨⟨Z908,(R Z4560 u103 103),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5452,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u80 Z2480 80),(R Z6262 u104 104),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3328,(R Z7320 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R Z7653 u88 88),(R u1 Z40 1)⟩,⟨Z1149,(R (R Z5122 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1956,(R (R Z5680 u103 103) u106 106),Z1956,Z1956⟩,⟨Z2778,(R Z6599 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3876,(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1382 u28 28),(R Z5200 u103 103),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2217,(R Z5826 u103 103),Z2217,Z2217⟩,⟨(R Z2998 u106 106),(R Z6847 u64 64),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z555,Z4198,Z555,Z555⟩,⟨(R u29 Z1509 29),Z5331,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2320 109),(R Z6072 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3183,(R Z7145 u104 104),Z3183,Z3183⟩⟩,⟨⟨Z944,(R Z4668 u106 106),Z944,Z944⟩,⟨(R Z1763 u106 106),Z5521,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2516 113),Z6386,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3432,(R Z7374 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z87,Z3726,(R (R Z7672 u64 64) u88 88),Z87⟩,⟨(R Z1197 u88 88),(R (R (R Z5140 u14 14) u78 78) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1990,(R Z5726 u103 103),Z1990,Z1990⟩,⟨Z2831,Z6634,Z2831,Z2831⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4128 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1412,Z5230,Z1412,Z1412⟩,⟨Z2239,Z5868,Z2239,Z2239⟩,⟨Z3030,Z6918,Z3030,Z3030⟩⟩,⟨⟨Z618,Z4306,Z618,Z618⟩,⟨(R u29 Z1567 29),Z5373,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2358 109),Z6130,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3237,(R Z7215 u88 88),Z3237,Z3237⟩⟩,⟨⟨Z989,(R (R Z5071 u14 14) u78 78),Z989,Z989⟩,⟨Z1818,(R Z5551 u103 103),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z6456 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3501,(R Z7509 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R Z7762 u64 64),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R (R (R Z5158 u14 14) u78 78) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2047 56),Z5756,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u52 Z2859 52) 56),(R Z6700 u64 64),(R u56 (R u52 Z2859 52) 56),(R u56 (R u52 Z2859 52) 56)⟩⟩,⟨⟨Z406,(R (R Z4147 u14 14) u78 78),Z406,Z406⟩,⟨(R u29 Z1468 29),Z5257,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2261 12),Z5990,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3050,(R Z7009 u104 104),Z3050,Z3050⟩⟩,⟨⟨Z776,Z4388,Z776,Z776⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5402 u106 106),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2420 109),Z6196,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3302,Z7258,Z3302,Z3302⟩⟩,⟨⟨Z1042,(R (R Z5088 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u52 Z1834 52),(R Z5590 u103 103),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u113 Z2612 113),(R Z6486 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3574,Z7547,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7614,(R u65 Z26 65)⟩,⟨Z1127,(R (R Z5109 u14 14) u78 78),Z1127,Z1127⟩,⟨(R u109 Z1906 109),Z5644,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R Z6568 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3855,(R (R Z7817 u64 64) u104 104),(R u65 Z226 65)⟩,⟨(R u92 Z1344 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2162,(R Z5799 u106 106),Z2162,Z2162⟩,⟨Z2973,(R Z6817 u64 64),Z2973,Z2973⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z4178 u14 14) u78 78),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1493 93),Z5304,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),Z6034,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7099 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z924,(R Z4590 u103 103),Z924,Z924⟩,⟨Z1734,Z5459,Z1734,Z1734⟩,⟨(R u49 Z2497 49),(R Z6290 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3339,(R Z7334 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7658 u88 88),(R u1 Z44 1)⟩,⟨Z1160,(R (R Z5127 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1968,(R Z5692 u106 106),Z1968,Z1968⟩,⟨(R Z2782 u120 120),(R Z6610 u104 104),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z285 72),Z3880,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u92 Z1388 92),Z5207,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2222,(R Z5831 u103 103),Z2222,Z2222⟩,⟨Z3008,(R Z6856 u104 104),Z3008,Z3008⟩⟩,⟨⟨(R Z559 u76 76),Z4250,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1531 93),Z5337,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2324 109),Z6084,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,Z7153,Z3198,Z3198⟩⟩,⟨⟨Z962,(R (R Z5058 u14 14) u78 78),Z962,Z962⟩,⟨Z1787,Z5526,Z1787,Z1787⟩,⟨(R u113 Z2521 113),Z6410,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3462,(R Z7489 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3737,(R Z7682 u88 88),(R u1 Z91 1)⟩,⟨Z1202,(R (R Z5145 u14 14) u78 78),Z1202,Z1202⟩,⟨Z1999,(R Z5731 u103 103),Z1999,Z1999⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6650 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4134 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u92 Z1444 92),(R Z5239 u103 103),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2243,(R Z5950 u64 64),Z2243,Z2243⟩,⟨Z3035,(R Z6951 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4318,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5379,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R Z6140 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3254,(R Z7231 u88 88),Z3254,Z3254⟩⟩,⟨⟨Z995,(R (R Z5075 u14 14) u78 78),Z995,Z995⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R (R Z6462 u88 88) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3528,(R Z7523 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3793,(R Z7773 u104 104),(R u65 Z129 65)⟩,⟨(R u93 Z1292 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R Z5768 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2921 113),(R Z6710 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4154 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1472 29),Z5272,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2274,Z5996,Z2274,Z2274⟩,⟨Z3055,Z7017,Z3055,Z3055⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4418,(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5410,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R Z2456 u64 64),Z6208,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3312 u120 120),(R (R Z7271 u64 64) u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z5092 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u52 Z1838 52),Z5603,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u113 Z2616 113),Z6533,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,(R Z7568 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,(R Z7574 u88 88),(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5617 u103 103),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2645 52) 56),Z6541,(R u56 (R u52 Z2645 52) 56),(R u56 (R u52 Z2645 52) 56)⟩⟩,⟨⟨(R Z164 u8 8),Z3803,(R Z7793 u64 64),(R Z164 u8 8)⟩,⟨Z1315,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1315,Z1315⟩,⟨Z2145,Z5776,Z2145,Z2145⟩,⟨Z2942,(R Z6763 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z459,(R (R (R Z4160 u14 14) u78 78) u103 103),Z459,Z459⟩,⟨(R u29 Z1477 29),Z5284,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z6004,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u92 Z3082 92),Z7054,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4462,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z5432,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6232 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3317,Z7307,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3651,(R (R Z7644 u88 88) u104 104),(R u65 Z32 65)⟩,⟨(R Z1142 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1936,Z5657,Z1936,Z1936⟩,⟨(R u56 Z2749 56),Z6582,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z244,Z3863,(R Z7832 u64 64),Z244⟩,⟨(R u92 Z1349 92),(R (R Z5191 u14 14) u78 78),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2203,Z5814,Z2203,Z2203⟩,⟨Z2987,(R Z6824 u88 88),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4184 u14 14) u78 78),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1499 93),Z5317,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7111 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z930,(R Z4647 u103 103),Z930,Z930⟩,⟨Z1751,Z5479,Z1751,Z1751⟩,⟨(R u113 Z2509 113),Z6362,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,(R (R Z7342 u64 64) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3713,(R (R Z7664 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z1187,(R (R Z5132 u14 14) u78 78),Z1187,Z1187⟩,⟨(R Z1974 u104 104),(R Z5710 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2787,(R Z6620 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z314,Z3885,Z314,Z314⟩,⟨(R u92 Z1393 92),Z5216,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2230,(R Z5846 u106 106),Z2230,Z2230⟩,⟨Z3018,(R Z6880 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z567 12),Z4262,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1554 29),Z5361,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2330 45),Z6096,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3208,(R Z7180 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z980,(R (R Z5063 u14 14) u78 78),Z980,Z980⟩,⟨Z1801,Z5537,Z1801,Z1801⟩,⟨(R u52 (R u49 Z2526 49) 52),Z6430,(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩,⟨Z3488,(R Z7500 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3758,Z7734,(R u1 Z102 1)⟩,⟨(R u56 Z1210 56),(R (R (R Z5150 u14 14) u78 78) u106 106),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u56 Z2033 56),(R Z5737 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2844 56),Z6680,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z343,(R (R Z4140 u14 14) u78 78),Z343,Z343⟩,⟨(R u92 Z1454 92),Z5245,(R u92 Z1454 92),(R u92 Z1454 92)⟩,⟨(R u12 Z2252 12),Z5968,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3043,(R (R Z6974 u88 88) u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z748 u16 16),Z4334,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1592 93),(R (R Z5390 u103 103) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6162,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3263,(R (R Z7237 u64 64) u88 88),Z3263,Z3263⟩⟩,⟨⟨(R u52 Z1005 52),(R (R (R Z5080 u14 14) u78 78) u103 103),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1827,(R Z5565 u103 103),Z1827,Z1827⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6468 u88 88),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩,⟨Z3543,Z7537,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R Z7589 u104 104),(R u65 Z19 65)⟩,⟨Z1096,(R (R Z5102 u14 14) u78 78),Z1096,Z1096⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5627 u103 103),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u52 Z2652 52),Z6556,(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨(R u72 Z180 72),Z3827,(R Z7801 u104 104),(R u72 Z180 72)⟩,⟨(R Z1329 u28 28),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2152,(R (R Z5789 u103 103) u106 106),Z2152,Z2152⟩,⟨Z2958,(R Z6794 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R u12 Z474 12),(R (R Z4166 u14 14) u78 78),(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u93 Z1486 93),(R Z5291 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6016,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3090,(R Z7083 u88 88),Z3090,Z3090⟩⟩,⟨⟨Z900,Z4546,Z900,Z900⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5441,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2473,(R Z6248 u88 88),Z2473,Z2473⟩,⟨Z3325,(R Z7312 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7649 u88 88),(R u1 Z37 1)⟩,⟨Z1146,(R (R (R Z5119 u14 14) u78 78) u103 103),Z1146,Z1146⟩,⟨Z1945,(R Z5672 u103 103),Z1945,Z1945⟩,⟨Z2769,Z6590,Z2769,Z2769⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3873,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1375,Z5196,Z1375,Z1375⟩,⟨Z2211,(R (R Z5822 u103 103) u106 106),Z2211,Z2211⟩,⟨(R Z2995 u106 106),Z6839,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z550,Z4190,Z550,Z550⟩,⟨(R u29 Z1504 29),Z5325,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2317 109),Z6062,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3180 u64 64),(R Z7129 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z934,(R Z4663 u106 106),Z934,Z934⟩,⟨(R Z1760 u106 106),Z5501,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2513 113),(R Z6372 u104 104),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3382,(R Z7362 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3719,(R Z7669 u88 88),(R u65 Z69 65)⟩,⟨Z1193,(R (R Z5137 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1983,Z5720,Z1983,Z1983⟩,⟨Z2801,(R (R Z6626 u64 64) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z319,(R (R Z4124 u14 14) u78 78),Z319,Z319⟩,⟨Z1400,(R Z5227 u103 103),Z1400,Z1400⟩,⟨Z2236,Z5854,Z2236,Z2236⟩,⟨Z3024,(R Z6893 u104 104),Z3024,Z3024⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4288 u106 106),(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u29 Z1564 29),Z5368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3233 u64 64),(R Z7203 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z985,(R (R Z5067 u14 14) u78 78),Z985,Z985⟩,⟨(R Z1814 u103 103),(R Z5544 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2531 49),(R Z6446 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3496,(R Z7505 u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3762,(R (R Z7747 u64 64) u104 104),(R u65 Z116 65)⟩,⟨(R u56 Z1219 56),(R (R Z5155 u14 14) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2041,Z5746,Z2041,Z2041⟩,⟨(R u56 (R u52 Z2852 52) 56),Z6694,(R u56 (R u52 Z2852 52) 56),(R u56 (R u52 Z2852 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4144 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u92 (R Z1463 u76 76) 92),(R Z5251 u106 106),(R u92 (R Z1463 u76 76) 92),(R u92 (R Z1463 u76 76) 92)⟩,⟨(R u12 Z2257 12),(R Z5982 u88 88),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3047,Z6994,Z3047,Z3047⟩⟩,⟨⟨(R u80 Z757 80),Z4366,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1606,(R Z5398 u106 106),Z1606,Z1606⟩,⟨(R u45 Z2398 45),(R Z6186 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3296,Z7253,Z3296,Z3296⟩⟩,⟨⟨(R u92 Z1023 92),(R (R Z5085 u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1831,Z5580,Z1831,Z1831⟩,⟨(R u49 Z2589 49),(R Z6480 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3566,(R Z7543 u104 104),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R Z7608 u104 104),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5106 u14 14) u78 78),Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R Z5636 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2713 113),(R Z6565 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,Z3848,(R (R Z7811 u64 64) u104 104),Z194⟩,⟨(R u92 Z1336 92),(R (R Z5178 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2158,(R Z5794 u103 103),Z2158,Z2158⟩,⟨Z2965,(R Z6806 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4170 u14 14) u78 78),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u93 Z1490 93),(R Z5297 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3099 u116 116),Z7091,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨Z920,(R Z4563 u106 106),Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5455,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2482 u104 104),Z6274,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3331,Z7330,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R Z7655 u88 88),(R u1 Z41 1)⟩,⟨Z1154,(R (R Z5124 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1957,(R Z5685 u103 103),Z1957,Z1957⟩,⟨Z2779,(R Z6600 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3877,(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1383 u28 28),(R Z5201 u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2219,(R Z5827 u103 103),Z2219,Z2219⟩,⟨Z2999,(R Z6848 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z556,Z4210,Z556,Z556⟩,⟨(R u93 Z1527 93),(R Z5332 u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2321 109),Z6074,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3195,(R Z7148 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z957,(R Z4672 u106 106),Z957,Z957⟩,⟨Z1765,Z5523,Z1765,Z1765⟩,⟨(R u113 Z2517 113),(R Z6400 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3434,(R Z7375 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7678 u88 88),Z88⟩,⟨(R Z1198 u88 88),(R (R (R Z5141 u14 14) u78 78) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1995,(R Z5727 u103 103),Z1995,Z1995⟩,⟨(R (R Z2834 u103 103) u120 120),Z6635,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4130 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u92 Z1440 92),Z5232,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2240,Z5899,Z2240,Z2240⟩,⟨Z3031,(R Z6924 u104 104),Z3031,Z3031⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4310,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1568 29),(R Z5374 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,(R Z7219 u104 104),Z3242,Z3242⟩⟩,⟨⟨Z990,(R (R Z5072 u14 14) u78 78),Z990,Z990⟩,⟨Z1819,(R Z5552 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2555 113),(R Z6458 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3505,(R Z7510 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R Z7769 u104 104),(R u65 Z126 65)⟩,⟨(R u93 Z1281 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2052 u8 8),(R (R Z5761 u103 103) u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R (R u56 Z2864 56) u64 64),Z6702,(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4148 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1469 29),(R Z5261 u106 106),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u12 Z2262 12),Z5992,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3051,(R Z7011 u104 104),Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4390 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5403,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u109 Z2421 109),Z6198,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3303,(R Z7265 u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5089 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u52 Z1835 52),Z5593,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u113 Z2613 113),(R Z6488 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3575,Z7550,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R Z7617 u64 64),(R u65 Z27 65)⟩,⟨Z1128,(R (R Z5110 u14 14) u78 78),Z1128,Z1128⟩,⟨(R u109 Z1917 109),Z5646,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2726 113),(R Z6570 u104 104),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3856,Z7823,(R u65 Z227 65)⟩,⟨(R u92 Z1345 92),(R (R Z5184 u14 14) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2189,(R Z5800 u106 106),Z2189,Z2189⟩,⟨Z2976,(R Z6819 u88 88),Z2976,Z2976⟩⟩,⟨⟨Z512,(R (R Z4179 u14 14) u78 78),Z512,Z512⟩,⟨(R u93 Z1495 93),Z5306,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2306 45),Z6036,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7100,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z926,(R Z4592 u103 103),Z926,Z926⟩,⟨Z1735,Z5464,Z1735,Z1735⟩,⟨(R u49 Z2505 49),Z6350,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3341,(R (R Z7335 u88 88) u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3692,(R (R Z7659 u64 64) u88 88),(R u1 Z45 1)⟩,⟨Z1167,(R (R Z5128 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1969,Z5693,Z1969,Z1969⟩,⟨(R Z2783 u120 120),(R Z6612 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),Z3881,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u92 Z1389 92),Z5208,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2223,(R Z5836 u103 103),Z2223,Z2223⟩,⟨Z3009,(R (R Z6862 u64 64) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R Z560 u76 76),Z4252,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),Z5339,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2325 109),Z6086,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3199,Z7154,Z3199,Z3199⟩⟩,⟨⟨Z967,(R (R Z5059 u14 14) u78 78),Z967,Z967⟩,⟨Z1788,Z5527,Z1788,Z1788⟩,⟨Z2522,Z6414,Z2522,Z2522⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,(R (R Z7684 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z1203,(R (R Z5146 u14 14) u78 78),Z1203,Z1203⟩,⟨Z2001,(R Z5732 u106 106),Z2001,Z2001⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6651 u64 64),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4135 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u92 Z1446 92),(R Z5240 u106 106),(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2245,Z5954,Z2245,Z2245⟩,⟨Z3037,Z6952,Z3037,Z3037⟩⟩,⟨⟨Z724,Z4322,Z724,Z724⟩,⟨(R u93 Z1582 93),Z5380,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2384 45),Z6142,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3258,(R Z7233 u88 88),Z3258,Z3258⟩⟩,⟨⟨(R u52 Z996 52),(R (R Z5076 u14 14) u78 78),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1823,Z5558,Z1823,Z1823⟩,⟨(R Z2574 u116 116),(R (R Z6463 u88 88) u104 104),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3531,Z7524,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R Z7774 u104 104),(R u65 Z130 65)⟩,⟨(R u93 Z1293 93),(R (R Z5164 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R Z5769 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2927 113),(R Z6712 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4155 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),(R Z5277 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2276,(R Z5998 u104 104),Z2276,Z2276⟩,⟨(R u52 Z3060 52),(R Z7021 u64 64),(R u52 Z3060 52),(R u52 Z3060 52)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4425,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u92 Z1639 92),Z5415,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2457 u16 16),Z6214,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3313,Z7275,Z3313,Z3313⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5093 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1846,Z5605,Z1846,Z1846⟩,⟨(R u113 Z2617 113),Z6534,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3594,(R Z7569 u88 88),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,(R Z7575 u88 88),(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),(R (R Z5099 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1866 u104 104),Z5619,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u56 (R u52 Z2646 52) 56),Z6550,(R u56 (R u52 Z2646 52) 56),(R u56 (R u52 Z2646 52) 56)⟩⟩,⟨⟨(R u72 Z173 72),Z3808,(R Z7798 u104 104),(R u72 Z173 72)⟩,⟨Z1316,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1316,Z1316⟩,⟨Z2146,Z5780,Z2146,Z2146⟩,⟨Z2946,(R Z6767 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u12 Z462 12),(R (R (R Z4162 u14 14) u78 78) u106 106),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u29 Z1483 29),(R (R Z5285 u103 103) u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z6010,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3084,(R Z7056 u88 88),Z3084,Z3084⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4470,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2467,Z6238,Z2467,Z2467⟩,⟨Z3318,(R Z7308 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3671,(R Z7645 u88 88),(R u65 Z34 65)⟩,⟨(R Z1143 u88 88),(R (R Z5116 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1937,Z5658,Z1937,Z1937⟩,⟨(R u56 Z2750 56),Z6584,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z247,Z3864,(R Z7845 u64 64),Z247⟩,⟨Z1353,(R (R Z5192 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2204,(R (R Z5817 u103 103) u106 106),Z2204,Z2204⟩,⟨Z2990,(R Z6825 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4186 u14 14) u78 78),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1500,Z5318,Z1500,Z1500⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7114 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z931,(R Z4651 u106 106),Z931,Z931⟩,⟨Z1754,(R Z5482 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2510 113),Z6366,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3372,Z7353,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3715,(R (R Z7665 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z1190,(R (R Z5133 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1975,Z5712,Z1975,Z1975⟩,⟨(R u56 Z2795 56),(R Z6622 u104 104),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z315,Z3886,Z315,Z315⟩,⟨(R u92 Z1394 92),Z5217,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2232,(R Z5850 u106 106),Z2232,Z2232⟩,⟨Z3020,(R Z6882 u64 64),Z3020,Z3020⟩⟩,⟨⟨(R u12 Z569 12),Z4266,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1555 29),Z5363,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2331 45),(R Z6100 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3209,Z7184,Z3209,Z3209⟩⟩,⟨⟨Z981,(R (R Z5064 u14 14) u78 78),Z981,Z981⟩,⟨Z1811,Z5539,Z1811,Z1811⟩,⟨(R u49 Z2528 49),Z6434,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3489,(R Z7502 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,(R Z7740 u64 64),(R u1 Z103 1)⟩,⟨Z1212,(R (R Z5151 u14 14) u78 78),Z1212,Z1212⟩,⟨Z2035,Z5738,Z2035,Z2035⟩,⟨(R u56 (R u52 Z2846 52) 56),(R Z6688 u64 64),(R u56 (R u52 Z2846 52) 56),(R u56 (R u52 Z2846 52) 56)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4141 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u92 Z1457 92),Z5247,(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨Z2253,Z5974,Z2253,Z2253⟩,⟨Z3044,(R Z6975 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z750,Z4336,Z750,Z750⟩,⟨(R u93 Z1593 93),(R Z5394 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R Z6166 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3291,Z7248,Z3291,Z3291⟩⟩,⟨⟨(R u52 Z1008 52),(R (R (R Z5081 u14 14) u78 78) u106 106),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u52 Z1828 52),(R Z5570 u106 106),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 (R u49 Z2579 49) 52),(R Z6474 u88 88),(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩,⟨Z3546,(R Z7539 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7590,(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5103 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5629 u103 103),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2682 49),Z6558,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z183,Z3829,(R (R Z7802 u64 64) u104 104),Z183⟩,⟨(R Z1330 u28 28),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2154,(R Z5790 u103 103),Z2154,Z2154⟩,⟨Z2959,(R Z6798 u104 104),Z2959,Z2959⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4167 u14 14) u78 78),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1487 93),(R Z5293 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),Z6018,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u92 Z3091 92),Z7085,(R u92 Z3091 92),(R u92 Z3091 92)⟩⟩,⟨⟨Z906,Z4556,Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5445,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u80 Z2474 80),Z6256,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3326,Z7313,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R (R Z7651 u64 64) u88 88),(R u1 Z38 1)⟩,⟨(R Z1147 u88 88),(R (R (R Z5120 u14 14) u78 78) u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨Z2770,Z6594,Z2770,Z2770⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3874,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1380,Z5197,Z1380,Z1380⟩,⟨Z2212,(R Z5823 u103 103),Z2212,Z2212⟩,⟨(R Z2996 u106 106),(R Z6840 u104 104),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z551,Z4194,Z551,Z551⟩,⟨(R u29 Z1505 29),Z5329,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2318 109),Z6066,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3181 u64 64),Z7130,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z936,(R Z4664 u106 106),Z936,Z936⟩,⟨Z1761,Z5512,Z1761,Z1761⟩,⟨(R u113 Z2514 113),Z6382,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3384,(R Z7370 u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R Z7670 u88 88),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),(R (R Z5138 u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1984,Z5723,Z1984,Z1984⟩,⟨Z2807,(R (R Z6627 u64 64) u104 104),Z2807,Z2807⟩⟩,⟨⟨Z320,(R (R Z4126 u14 14) u78 78),Z320,Z320⟩,⟨Z1402,(R Z5228 u106 106),Z1402,Z1402⟩,⟨Z2237,Z5856,Z2237,Z2237⟩,⟨Z3026,Z6907,Z3026,Z3026⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4294,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1565 29),Z5370,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2337 45),(R Z6122 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3234 u64 64),Z7206,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z986,(R (R Z5068 u14 14) u78 78),Z986,Z986⟩,⟨Z1815,Z5548,Z1815,Z1815⟩,⟨(R u49 Z2532 49),(R Z6448 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3498,(R Z7507 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3763,Z7750,(R u65 Z117 65)⟩,⟨(R Z1222 u8 8),(R (R Z5156 u14 14) u78 78),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u56 Z2042 56),Z5752,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 (R u52 Z2853 52) 56),Z6696,(R u56 (R u52 Z2853 52) 56),(R u56 (R u52 Z2853 52) 56)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4145 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u92 (R Z1464 u76 76) 92),Z5253,(R u92 (R Z1464 u76 76) 92),(R u92 (R Z1464 u76 76) 92)⟩,⟨(R u12 Z2258 12),(R Z5984 u88 88),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3048,(R Z7001 u104 104),Z3048,Z3048⟩⟩,⟨⟨(R u80 Z758 80),Z4374,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5400 u106 106),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u109 Z2409 109),(R Z6188 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3297,(R Z7256 u64 64),Z3297,Z3297⟩⟩,⟨⟨(R u92 Z1029 92),(R (R Z5086 u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u52 Z1832 52),Z5585,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u49 Z2590 49),(R Z6482 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3570,(R Z7544 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7609 u104 104),(R u65 Z24 65)⟩,⟨Z1116,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1116,Z1116⟩,⟨(R u45 Z1885 45),Z5638,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2714 113),(R Z6566 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R (R Z7814 u64 64) u104 104),(R u1 Z195 1)⟩,⟨(R u92 Z1337 92),(R (R Z5180 u14 14) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2159,(R Z5795 u103 103),Z2159,Z2159⟩,⟨Z2967,(R Z6810 u104 104),Z2967,Z2967⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4171 u14 14) u78 78),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1491 93),Z5298,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2302 45),(R Z6026 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3105,Z7093,Z3105,Z3105⟩⟩,⟨⟨Z921,Z4565,Z921,Z921⟩,⟨Z1712,(R Z5456 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2492 49),Z6278,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3333,(R Z7331 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,(R Z7656 u88 88),(R u1 Z42 1)⟩,⟨Z1155,(R (R Z5125 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1960,(R Z5686 u103 103),Z1960,Z1960⟩,⟨Z2780,(R Z6602 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z276 72),Z3878,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1384 u28 28),Z5203,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2220,(R Z5829 u103 103),Z2220,Z2220⟩,⟨Z3005,Z6849,Z3005,Z3005⟩⟩,⟨⟨Z557,(R Z4224 u103 103),Z557,Z557⟩,⟨(R u93 Z1528 93),Z5334,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2322 109),Z6076,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3196,(R Z7149 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z959,Z4722,Z959,Z959⟩,⟨Z1770,(R Z5524 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2518 113),(R Z6402 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3439,(R (R Z7376 u64 64) u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3733,(R Z7680 u88 88),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),(R (R Z5142 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1996,(R Z5729 u103 103),Z1996,Z1996⟩,⟨(R Z2835 u120 120),Z6636,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4131 u14 14) u78 78),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u92 Z1441 92),Z5234,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨Z2241,(R Z5906 u88 88),Z2241,Z2241⟩,⟨Z3032,(R Z6947 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4314,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5375 u106 106),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2381 u78 78) u106 106),Z6134,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3245,(R Z7229 u88 88),Z3245,Z3245⟩⟩,⟨⟨Z992,(R (R Z5073 u14 14) u78 78),Z992,Z992⟩,⟨Z1820,Z5554,Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6460 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3506,(R (R Z7511 u64 64) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7771 u104 104),(R u65 Z127 65)⟩,⟨(R u93 Z1286 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2083,(R Z5765 u103 103),Z2083,Z2083⟩,⟨Z2893,(R Z6706 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4151 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1470 29),Z5262,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2263,Z5993,Z2263,Z2263⟩,⟨Z3052,(R Z7013 u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4392 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5407,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2424 109),(R Z6202 u104 104),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3306,(R Z7268 u104 104),Z3306,Z3306⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5090 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1836,(R Z5600 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R (R Z6490 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3578,(R Z7551 u64 64),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7626 u64 64),(R u65 Z28 65)⟩,⟨Z1131,(R (R Z5112 u14 14) u78 78),Z1131,Z1131⟩,⟨(R Z1920 u103 103),Z5652,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2731,(R Z6572 u104 104),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z232 65),Z3857,(R Z7826 u64 64),(R u65 Z232 65)⟩,⟨(R u92 Z1346 92),(R (R Z5185 u14 14) u78 78),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2197,Z5804,Z2197,Z2197⟩,⟨Z2979,(R Z6820 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4180 u14 14) u78 78),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1496 93),Z5310,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2307 45),Z6038,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7103,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z927,Z4616,Z927,Z927⟩,⟨Z1736,(R Z5473 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2506 113),Z6352,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3351,(R Z7336 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R (R Z7660 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1170,(R (R Z5129 u14 14) u78 78),Z1170,Z1170⟩,⟨(R Z1971 u104 104),Z5699,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2784 u120 120),(R Z6614 u104 104),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z289 72),Z3882,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u92 Z1390 92),Z5209,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2224,(R Z5838 u106 106),Z2224,Z2224⟩,⟨Z3011,Z6865,Z3011,Z3011⟩⟩,⟨⟨(R Z561 u76 76),Z4254,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1535 93),Z5350,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2326 109),Z6088,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,(R Z7157 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z968,(R (R Z5060 u14 14) u78 78),Z968,Z968⟩,⟨Z1789,Z5531,Z1789,Z1789⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6418 u104 104),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩,⟨Z3464,(R Z7493 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3739,(R (R Z7686 u64 64) u88 88),(R u1 Z99 1)⟩,⟨(R u56 Z1205 56),(R (R Z5147 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2003,(R Z5733 u106 106),Z2003,Z2003⟩,⟨(R Z2839 u103 103),(R Z6652 u64 64),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4136 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u92 Z1448 92),Z5241,(R u92 Z1448 92),(R u92 Z1448 92)⟩,⟨(R u12 Z2246 12),Z5960,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3038,(R Z6958 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R Z745 u16 16),Z4326,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1583 93),(R Z5383 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2385 45),Z6150,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3259,(R Z7234 u88 88),Z3259,Z3259⟩⟩,⟨⟨(R u52 Z999 52),(R (R Z5077 u14 14) u78 78),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u52 Z1824 52),(R Z5560 u103 103),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2575,(R (R Z6464 u88 88) u104 104),Z2575,Z2575⟩,⟨Z3536,(R Z7531 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3799,(R (R Z7775 u64 64) u104 104),Z139⟩,⟨(R u93 Z1299 93),(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R Z5771 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2928 113),Z6750,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4156 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1474 29),Z5279,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2285,(R Z6000 u104 104),Z2285,Z2285⟩,⟨(R u52 Z3066 52),(R Z7030 u64 64),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4442 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u92 (R u80 Z1644 80) 92),(R Z5423 u103 103),(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6216,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3314 u120 120),(R Z7277 u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,Z5606,Z1848,Z1848⟩,⟨(R Z2626 u116 116),Z6536,(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3613,(R (R Z7570 u88 88) u104 104),Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34969 ok34969)
