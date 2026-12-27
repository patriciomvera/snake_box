import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33947 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277113) (lf 1153049057485979662) (lf 57349)) (node (lf 1035927981061849222) (lf 105562780467216) (lf 140753863868486) (lf 1035927981061849222)) (node (lf 57730333745161) (lf 864790088797028392) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 1044920335634071572) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 22541129293831) (lf 3342691) (lf 882787994900561942) (lf 22541129293831)) (node (lf 12953444525) (lf 1117010364996435984) (lf 12953444525) (lf 12953444525)) (node (lf 8929188018558074372242) (lf 954857686519414828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 64328208916533) (lf 16844980280) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 11745353871) (lf 1335336) (lf 1071946878650351652) (lf 11745353871)) (node (lf 35737953558569) (lf 100067638165556) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728667) (lf 9298122882434240004148) (lf 1728667) (lf 1728667)) (node (lf 140754200477940) (lf 1108015261108060268) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 118209782210711) (lf 1144021518340046878) (lf 134148203790392) (lf 118209782210711)) (node (lf 1441187619047702584) (lf 17047683198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925283) (lf 9298167936022699835476) (lf 1925283) (lf 1925283)) (node (lf 3482023) (lf 1071931485487415304) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3227973) (lf 747678905762365460) (lf 1335431)) (node (lf 7181017131) (lf 900799095143464976) (lf 1062977062656868440) (lf 7181017131)) (node (lf 15772246155) (lf 109958679560232) (lf 15772246155) (lf 15772246155)) (node (lf 130307900154029) (lf 1062934734277804054) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 3539313) (lf 1107967979624726550) (lf 2885787659)) (node (lf 8929043885775664726162) (lf 109961766567966) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653250196) (lf 7822284274044454305838) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905641074869) (lf 138001863344196) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 9731940489) (lf 12885426211) (lf 1062940778772758566) (lf 9731940489)) (node (lf 1548459) (lf 123157516910646) (lf 1548459) (lf 1548459)) (node (lf 16980353229) (lf 9371900852629469298742) (lf 16980353229) (lf 16980353229)) (node (lf 141304224719085) (lf 7231790284410349322248) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86441664369572064459407374) (lf 139648916504616) (lf 1062977062656868408) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 7822203200455068467230) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 1130480481410842632) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 1153051256106614792) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 1107966880112902164) (lf 4630683653)) (node (lf 11611234445) (lf 7527055287578597376016) (lf 1153056760375722092) (lf 11611234445)) (node (lf 1062970472097464516) (lf 123152819290152) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13503521126143666995246) (lf 1044925283906158628) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9887797121270329483268) (lf 3416479) (lf 8781397866791225835556) (lf 9887797121270329483268)) (node (lf 134702322458773) (lf 14227767336) (lf 134702322458773) (lf 134702322458773)) (node (lf 135254830145686) (lf 1117015864567922734) (lf 135254830145686) (lf 135254830145686)) (node (lf 69826975031351) (lf 138005084799046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981059645083369476) (lf 14362894422) (lf 1044926379995037734) (lf 10182981059645083369476)) (node (lf 8389140541) (lf 117661166649416) (lf 8389140541) (lf 8389140541)) (node (lf 17114587295) (lf 9298077853035035983936) (lf 17114587295) (lf 17114587295)) (node (lf 9445881521099734106334) (lf 9002749773083725561864) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351843) (lf 963870386754863158) (lf 107758045757508) (lf 1351843)) (node (lf 125907571875973) (lf 8265042151815214858270) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449927751) (lf 1062934733338279944) (lf 7449927751) (lf 7449927751)) (node (lf 3473695) (lf 1153012773467504652) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 9076861015148939018260) (lf 1543577607)) (node (lf 11142328850567594852390) (lf 9371810759746200797200) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388905489) (lf 7822239236948668891180) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657386792662138960) (lf 91269867700262) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 17043571204103) (lf 878288798419763216) (lf 8707745998485074772004) (lf 17043571204103)) (node (lf 93696104730989123407855638) (lf 11543642156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1007711) (lf 7822320306140008218676) (lf 1007711) (lf 1007711)) (node (lf 140204310421687) (lf 138004547862616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10256632915856606773254) (lf 17046683715) (lf 9076870032243798425638) (lf 10256632915856606773254)) (node (lf 4228309039) (lf 16644735060) (lf 4228309039) (lf 4228309039)) (node (lf 843843) (lf 9298122893429356281928) (lf 843843) (lf 843843)) (node (lf 1157564758855778496) (lf 74772696727560) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 125906229436549) (lf 112157702848547) (lf 5906235462) (lf 125906229436549)) (node (lf 40136939708425) (lf 9298167906335885885470) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282128667113555558440) (lf 747682759824424974) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457321) (lf 140746884317196) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 286727) (lf 3473723) (lf 675621311724306452) (lf 286727)) (node (lf 31338833174537) (lf 117657408552976) (lf 134148203937872) (lf 31338833174537)) (node (lf 13490487432) (lf 1008905279020367912) (lf 13490487432) (lf 13490487432)) (node (lf 68726792478765) (lf 140747891441684) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9740205138888510980100) (lf 3211625) (lf 1044917583901818902) (lf 9740205138888510980100)) (node (lf 12886327468) (lf 9298167898639304491024) (lf 12886327468) (lf 12886327468)) (node (lf 48933972254741) (lf 9371909854331165917228) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101521842143284) (lf 138004279394360) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 44531361898509) (lf 11543273516) (lf 1153049058962374692) (lf 44531361898509)) (node (lf 1405158271937331240) (lf 116560312827956) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1810525) (lf 9371954894725486215220) (lf 1810525) (lf 1810525)) (node (lf 1024123) (lf 1130538762775740532) (lf 1024123) (lf 1024123))) (node (node (lf 1237129) (lf 109962102112296) (lf 127550328799288) (lf 1237129)) (node (lf 175926223028280) (lf 900806791724859422) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876069) (lf 1135043459767304276) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 74772696924168) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3162439) (lf 8560036929110215540756) (lf 1597579)) (node (lf 15772000427) (lf 79172353720336) (lf 1099008059235991640) (lf 15772000427)) (node (lf 59928820162629) (lf 963882476215304232) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130494776941264932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 3277173) (lf 1098960780235833366) (lf 13624254603)) (node (lf 31339638464533) (lf 123155906297886) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254343) (lf 7822320302841473335342) (lf 65426915254343) (lf 65426915254343)) (node (lf 134705544077493) (lf 1130533261996294212) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1543675923) (lf 13422362659) (lf 140748628885542) (lf 1543675923)) (node (lf 1564843) (lf 139650191573046) (lf 1564843) (lf 1564843)) (node (lf 6510338079) (lf 9371954895824997842998) (lf 6510338079) (lf 6510338079)) (node (lf 9445872513900345000124) (lf 9076464691784659927048) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1581215) (lf 1135014320024813612) (lf 1099008059235991608) (lf 1581215)) (node (lf 46734412128261) (lf 7084360459103108497438) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443613413) (lf 1130494775062216712) (lf 16443613413) (lf 16443613413)) (node (lf 3178773) (lf 9076437672385918910476) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 81369229738004) (lf 10000343173)) (node (lf 15906218149) (lf 6715425569931664982032) (lf 15906218149) (lf 15906218149)) (node (lf 8707854107422429315212) (lf 139646433361960) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 1130537657895387172) (lf 17114718439) (lf 17114718439))) (node (node (lf 95117487743109) (lf 3539325) (lf 882795691481956388) (lf 95117487743109)) (node (lf 1098977826827436180) (lf 2031656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287348809) (lf 7379517383576880857140) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798700558169410289718) (lf 16845045840) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136283283) (lf 15033983072) (lf 1062940778773020710) (lf 117110136283283)) (node (lf 12953559221) (lf 138551887888456) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 9371900858127027437632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9408965512754617893054) (lf 7231871349203642138632) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1351717) (lf 1135007172595253302) (lf 140750642348100) (lf 1351717)) (node (lf 7822338331541218279556) (lf 918821192918990878) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6912794663) (lf 140747891343368) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 1107962482066391052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 738672807629848598) (lf 2617368583)) (node (lf 11745452199) (lf 1117002668414926864) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 7896071249239915102252) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577896691) (lf 1062940781927301158) (lf 16577896691) (lf 16577896691))) (node (node (lf 9961448974183116652550) (lf 864780748316999696) (lf 1098968476817080356) (lf 9961448974183116652550)) (node (lf 135801968418967) (lf 98967723868206) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 9298059832039456702516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 17180590107) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84023517546408279781031942) (lf 819744752982736926) (lf 1153056755678101542) (lf 84023517546408279781031942)) (node (lf 8523341871) (lf 14362214486) (lf 8523341871) (lf 8523341871)) (node (lf 106994141370981130044981282) (lf 9298113888429124780108) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195139) (lf 1098953083654176776) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 963886881576763476) (lf 135247849717830) (lf 1026919682161262724)) (node (lf 57730333745223) (lf 1144001175227334686) (lf 57730333745223) (lf 57730333745223)) (node (lf 136904835899593) (lf 1062934733740933134) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391789) (lf 738668410120208398) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 138548129792016) (lf 1071984262045827152) (lf 57728185999397)) (node (lf 1663051) (lf 900819985864507432) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 747682760361295894) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9740205152083120300036) (lf 3244397) (lf 140747555143702) (lf 9740205152083120300036)) (node (lf 12886311056) (lf 1144050654458658832) (lf 12886311056) (lf 12886311056)) (node (lf 102762089264516544363790356) (lf 7379508373079091216430) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 138005084799032) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1225023080250851340) (lf 11677491246) (lf 9003083054849314373668) (lf 1225023080250851340)) (node (lf 499739) (lf 16644472884) (lf 499739) (lf 499739)) (node (lf 6241820749) (lf 9298023804341949300790) (lf 6241820749) (lf 6241820749)) (node (lf 2056435) (lf 630578719320277000) (lf 2056435) (lf 2056435))) (node (node (lf 253979) (lf 116561319460904) (lf 135247849717816) (lf 253979)) (node (lf 2105537) (lf 86868935114782) (lf 2105537) (lf 2105537)) (node (lf 7047258149) (lf 136353804058710) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 140746615816200) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293511) (lf 882786895388934164) (lf 872488965)) (node (lf 1417261) (lf 7822194185559232315408) (lf 1108019656671527000) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1135019264605519912) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1130511269615927332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155085) (lf 3252619) (lf 9076861016248450646038) (lf 1155085)) (node (lf 64324987297813) (lf 139648580960286) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 918829989012013102) (lf 65426780905495) (lf 65426780905495)) (node (lf 9150688575524852891828) (lf 10402529350) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12013723795) (lf 13690830915) (lf 9002893904764476096550) (lf 12013723795)) (node (lf 1466523) (lf 117660629778496) (lf 1466523) (lf 1466523)) (node (lf 15101321431) (lf 7896107289032050409536) (lf 15101321431) (lf 15101321431)) (node (lf 69826975227999) (lf 675614715594063880) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1843345) (lf 1008913530592428078) (lf 1108016358136594488) (lf 1843345)) (node (lf 97926681079912863791333380) (lf 8264961087021922041886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 1130511267736879112) (lf 16443547813) (lf 16443547813)) (node (lf 3162391) (lf 675616915825278988) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 81369766690836) (lf 11074117765)) (node (lf 130303739076749) (lf 9371756716550672252944) (lf 130303739076749) (lf 130303739076749)) (node (lf 15973728458) (lf 7084360466799689891884) (lf 15973728458) (lf 15973728458)) (node (lf 1144045712696983726) (lf 91263223513115) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 774698310208405636) (lf 3441023) (lf 1044925280483213348) (lf 774698310208405636)) (node (lf 31339772698647) (lf 98967589650476) (lf 31339772698647) (lf 31339772698647)) (node (lf 1549287205854937160) (lf 9297978767246163886132) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905775538359) (lf 138004547862608) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 117110136283269) (lf 1597552) (lf 140748629147686) (lf 117110136283269)) (node (lf 16980091061) (lf 123158993305676) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401323098192) (lf 1008911877164236864) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358969569) (lf 8560036922513145774088) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 55528894341157) (lf 1144021519950659638) (lf 1107993268392230980) (lf 55528894341157)) (node (lf 12027664485213765386246) (lf 954849989938020382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638257831) (lf 137998105100300) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 76971183226892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3490145) (lf 9002749780780306956310) (lf 4765048839)) (node (lf 11745419407) (lf 918813496337596432) (lf 11745419407) (lf 11745419407)) (node (lf 12396716465226405969936) (lf 900814490990870572) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16577880243) (lf 1130538757541249062) (lf 16577880243) (lf 16577880243))) (node (node (lf 96216999387271) (lf 1008895936393117712) (lf 1044925280483409956) (lf 96216999387271)) (node (lf 855784546461073558) (lf 112161863598126) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056413) (lf 9298077846437966217268) (lf 2056413) (lf 2056413)) (node (lf 9150697582724241866934) (lf 1062977065811017832) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671546503) (lf 918841536971112478) (lf 1098986069003108408) (lf 10671546503)) (node (lf 17114341567) (lf 15033303136) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 9298167931624653324364) (lf 1876163) (lf 1876163)) (node (lf 3285391) (lf 882780299124572168) (lf 3285391) (lf 3285391))) (node (node (lf 88859811084653856798556166) (lf 138551552344176) (lf 130849266401350) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 1008900880973791272) (lf 57729796874309) (lf 57729796874309)) (node (lf 136355080093896) (lf 738675560972320788) (lf 136355080093896) (lf 136355080093896)) (node (lf 3359023) (lf 78071231610894) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 8560027921910960783380) (lf 1335429)) (node (lf 10920940888539839889416) (lf 7526983229984559317008) (lf 1108015258624950352) (lf 10920940888539839889416)) (node (lf 15772262603) (lf 105560632983592) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 137998776188950) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13490069641) (lf 3375473) (lf 1044917583901933590) (lf 13490069641)) (node (lf 12148170899) (lf 95668115193886) (lf 12148170899) (lf 12148170899)) (node (lf 990909030104334484) (lf 8264961095818015064110) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 139104933028053) (lf 17181139000) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 9731956877) (lf 13087703092) (lf 91264163184678) (lf 9731956877)) (node (lf 417835) (lf 109963377180726) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 918834387058524214) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 9076437670186895654920) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1302559) (lf 123158389325864) (lf 130849266401336) (lf 1302559)) (node (lf 680003) (lf 7527046288075924013086) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 1144037459111051360) (lf 7852564549) (lf 7852564549)) (node (lf 3162383) (lf 1107960283043397640) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1044916484390191124) (lf 1409392645)) (node (lf 11068532857727317475340) (lf 6641611572038928285712) (lf 1153052362060709992) (lf 11068532857727317475340)) (node (lf 130305886871749) (lf 1135023662652096552) (lf 130305886871749) (lf 130305886871749)) (node (lf 69826572574823) (lf 90168208523300) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 42334217674757) (lf 3187075) (lf 747687703466000420) (lf 42334217674757)) (node (lf 134702322573477) (lf 12214255656) (lf 134702322573477) (lf 134702322573477)) (node (lf 135254830145746) (lf 954858786031042606) (lf 135254830145746) (lf 135254830145746)) (node (lf 69826975260759) (lf 138004279394374) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 46732801122323) (lf 14228676692) (lf 1044926379994955814) (lf 46732801122323)) (node (lf 9224227824150015983770) (lf 138551351017536) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17114587351) (lf 7822338327135587500096) (lf 17114587351) (lf 17114587351)) (node (lf 14093884496544365527102) (lf 738665111048454152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 954870335466537012) (lf 107757508804676) (lf 303139)) (node (lf 125907840344261) (lf 7896071241543333707806) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 85221278679048) (lf 7986815079) (lf 7986815079)) (node (lf 3326231) (lf 1153011673955860492) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 1098959680724205588) (lf 13221798021)) (node (lf 61026049810471) (lf 9297978747454954586128) (lf 61026049810471) (lf 61026049810471)) (node (lf 15973728398) (lf 8264952087519248678956) (lf 15973728398) (lf 15973728398)) (node (lf 62129722695761) (lf 1130511269750145062) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 918828891447050372) (lf 1335363) (lf 140748494667812) (lf 918828891447050372)) (node (lf 65424633258007) (lf 112161729380396) (lf 65424633258007) (lf 65424633258007)) (node (lf 761931) (lf 8265006135112823734324) (lf 761931) (lf 761931)) (node (lf 136905775440087) (lf 17181925456) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 47830836371475) (lf 16912769148) (lf 9003074048749571244070) (lf 47830836371475)) (node (lf 4362592311) (lf 139651667968076) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 7896161336625625464904) (lf 843877) (lf 843877)) (node (lf 141303956119745) (lf 9076545756577952743432) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 88255274414894044026257412) (lf 963880277192015907) (lf 1153051260133146692) (lf 88255274414894044026257412)) (node (lf 1646665) (lf 1117010365935960094) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 1130533258238197772) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 1107962482066587660) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134610055) (lf 3195235) (lf 747680007421476886) (lf 10134610055)) (node (lf 16040452239) (lf 954842293356625936) (lf 16040452239) (lf 16040452239)) (node (lf 14295916691) (lf 918828889500385324) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 138001863180344) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671480971) (lf 10940039198) (lf 1107975676206120996) (lf 10671480971)) (node (lf 1107989974220062870) (lf 11677859886) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 1117009267900710964) (lf 2056415) (lf 2056415)) (node (lf 141303956300009) (lf 1130538761970434152) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 14429642887) (lf 89620801781790) (lf 5906153528) (lf 14429642887)) (node (lf 12819226783) (lf 2031728) (lf 12819226783) (lf 12819226783)) (node (lf 1892547) (lf 1144026463994773580) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 74772159971336) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 94567664025616) (lf 1099005860212703302) (lf 127005875364007)) (node (lf 57729259970569) (lf 95665028186152) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 85222083723284) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 78070694854670) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 90117) (lf 3309881) (lf 9076861011850404134926) (lf 90117)) (node (lf 31338833174565) (lf 109960827043856) (lf 127550328864848) (lf 31338833174565)) (node (lf 99135754527527676485877768) (lf 900818886352863272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 1130531059751780372) (lf 1941613) (lf 1941613))) (node (node (lf 40133315338247) (lf 3539301) (lf 82468070162454) (lf 40133315338247)) (node (lf 11745468561) (lf 9298122862643030704144) (lf 11745468561) (lf 11745468561)) (node (lf 1744981) (lf 1117009267363840044) (lf 1744981) (lf 1744981)) (node (lf 13724936101522781798484) (lf 10402594872) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 6420178585566483398790) (lf 1597480) (lf 1098968476817227812) (lf 6420178585566483398790)) (node (lf 35737953542185) (lf 105565196386356) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056395) (lf 1008905280094470196) (lf 2056395) (lf 2056395)) (node (lf 136905708437736) (lf 1130538762238869612) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 7896026205551422750854) (lf 95668450738216) (lf 135247849635896) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 139654889193596) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990851) (lf 9371954912317672259668) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 1098953083654291464) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3260741) (lf 7231871355800711905300) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 918813493921382416) (lf 1071984262045827160) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 1135017065582231592) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1130538756467507222) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5033287691) (lf 3178869) (lf 140747555340310) (lf 5033287691)) (node (lf 1482805) (lf 112160789856286) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7896071250339426730030) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 1044942876092203076) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9731940489) (lf 12886237248) (lf 1071947978161717286) (lf 9731940489)) (node (lf 1548443) (lf 12214730806) (lf 1548443) (lf 1548443)) (node (lf 1826911) (lf 1117010367546572854) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 666607516339306504) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10671546511) (lf 139651063988264) (lf 1071984262045827128) (lf 10671546511)) (node (lf 46734412161093) (lf 8264925058224903012382) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443580645) (lf 738675560167014408) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 9076870015751124008968) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 140747420925972) (lf 4630814725)) (node (lf 15906218155) (lf 7822203192758487072784) (lf 1153056760509939822) (lf 15906218155)) (node (lf 990904631520952460) (lf 1135030259721961512) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114718443) (lf 1130531060825522212) (lf 17114718443) (lf 17114718443))) (node (node (lf 95117487743115) (lf 3441021) (lf 9002758795676143108132) (lf 95117487743115)) (node (lf 846776247694688404) (lf 14362001448) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951382) (lf 9298167915131978907694) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13798732086116386390102) (lf 138005219033158) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1243039680132456452) (lf 15033172003) (lf 1107976775717748774) (lf 1243039680132456452)) (node (lf 4094074925) (lf 123158724870216) (lf 4094074925) (lf 4094074925)) (node (lf 1843297) (lf 954868681635692608) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 9076536749378697986056) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1368227) (lf 963877534855512118) (lf 1044942872669454404) (lf 1368227)) (node (lf 125908377247941) (lf 900806794409476126) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 1130533257969762312) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 882782497342423052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 9076897043945958047764) (lf 2617319431)) (node (lf 11142328842320922066958) (lf 7527172381168909221904) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62128917192781) (lf 9297978762848117375020) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527921232) (lf 137999850078246) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 25840603766799) (lf 89619861667856) (lf 1153029267752779812) (lf 25840603766799)) (node (lf 93696104730988573316399126) (lf 16644407340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778267) (lf 7896107282434980642868) (lf 778267) (lf 778267)) (node (lf 135805995245751) (lf 138004682096728) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10256777031044682629126) (lf 17047249022) (lf 1153052357631524902) (lf 10256777031044682629126)) (node (lf 4228309023) (lf 138552693194836) (lf 4228309023) (lf 4228309023)) (node (lf 843811) (lf 136352864534600) (lf 843811) (lf 843811)) (node (lf 1157563659344150720) (lf 1044909887320424456) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 810742502000967812) (lf 112163273179212) (lf 127550328799302) (lf 810742502000967812)) (node (lf 48933703852103) (lf 9371954882630858309662) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282160193960348811304) (lf 1130494775464869902) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3506473) (lf 9076861010750892507148) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 9002686729286012026900) (lf 548871)) (node (lf 57728185999399) (lf 123154966773776) (lf 135247849783376) (lf 57728185999399)) (node (lf 127556839309448) (lf 136351521865768) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930661) (lf 140754333892628) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 79791760605864921497911300) (lf 3260777) (lf 1062931982679736342) (lf 79791760605864921497911300)) (node (lf 11678351504) (lf 136349106438160) (lf 11678351504) (lf 11678351504)) (node (lf 64327403610133) (lf 1008900882047959084) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104933028083) (lf 129752774836280) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 44531361898505) (lf 13087637548) (lf 9003074047650059616292) (lf 44531361898505)) (node (lf 1405158271937314856) (lf 117659824472116) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 6510321749) (lf 1135006070466281524) (lf 6510321749) (lf 6510321749)) (node (lf 1040507) (lf 140754334679156) (lf 1040507) (lf 1040507))) (node (node (lf 1220745) (lf 109964249595944) (lf 129749620490296) (lf 1220745)) (node (lf 175926223011896) (lf 918821190502776862) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315726437) (lf 1144050659022061652) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 1044909887320621064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3211591) (lf 9002758786880050085908) (lf 1597587)) (node (lf 11745452171) (lf 136349105848336) (lf 1108015258624950360) (lf 11745452171)) (node (lf 44535388872717) (lf 1008918473160097832) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 90170355810340) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 11476787339) (lf 3309941) (lf 140747555405846) (lf 11476787339)) (node (lf 64325255864357) (lf 10604118046) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106488855) (lf 7896107279136445759534) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298276040563618513108) (lf 1130534361507938372) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10134659219) (lf 13422362691) (lf 882796791127900198) (lf 10134659219)) (node (lf 1564827) (lf 109964048269376) (lf 1564827) (lf 1564827)) (node (lf 8523604055) (lf 1144014369366868022) (lf 8523604055) (lf 8523604055)) (node (lf 9445872513899808129212) (lf 1153002877594271752) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1843359) (lf 819750800632234030) (lf 1108015258624950328) (lf 1843359)) (node (lf 55531042021381) (lf 7527082316872943042590) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906676933) (lf 85221278416904) (lf 15906676933) (lf 15906676933)) (node (lf 3195157) (lf 666609714423037964) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3391829) (lf 81369766608916) (lf 11074084997)) (node (lf 12684992653) (lf 7527082309176361648144) (lf 12684992653) (lf 12684992653)) (node (lf 1062970472097415308) (lf 6715398563727063498796) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140203773452463) (lf 1130538757407031332) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112709673787525) (lf 3359103) (lf 90164651556900) (lf 112709673787525)) (node (lf 9002857884217955877012) (lf 16912449576) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332425) (lf 7527091336166825705524) (lf 53332287332425) (lf 53332287332425)) (node (lf 13798732086115580952630) (lf 127553751547984) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 12147925125) (lf 917539) (lf 1071947978161979430) (lf 12147925125)) (node (lf 12953559213) (lf 139651399532616) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348696) (lf 963875880890449984) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304359002361) (lf 747672309632122888) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 29140078370853) (lf 1135007169977540662) (lf 1044942872669519940) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 9298077834343338311710) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563847118569510) (lf 140754333794312) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3260709) (lf 140746884055052) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 738672808166719510) (lf 4764852231)) (node (lf 11745452175) (lf 9371846788543219826704) (lf 11745452175) (lf 11745452175)) (node (lf 53331750363153) (lf 8265006130714777223212) (lf 53331750363153) (lf 53331750363153)) (node (lf 16443662547) (lf 1130533259983028262) (lf 16443662547) (lf 16443662547))) (node (node (lf 9961448981879698046982) (lf 918841536031588368) (lf 1107975676206039076) (lf 9961448981879698046982)) (node (lf 105015642742935) (lf 100067235512366) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 9371846808334429126708) (lf 1827037) (lf 1827037)) (node (lf 135805189939383) (lf 17181139032) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546515) (lf 878307491057238046) (lf 107756837699640) (lf 10671546515)) (node (lf 8523341855) (lf 16644751446) (lf 8523341855) (lf 8523341855)) (node (lf 1892581) (lf 9371900864724097204300) (lf 1892581) (lf 1892581)) (node (lf 3219847) (lf 1107960283043135496) (lf 3219847) (lf 3219847))) (node (node (lf 1368103) (lf 116561319690324) (lf 17180524614) (lf 1368103)) (node (lf 48933166964745) (lf 900814488306286632) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080093924) (lf 140747891392526) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457325) (lf 747675607227482126) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 738671707447132180) (lf 1106053)) (node (lf 57727112224777) (lf 139647641436176) (lf 1099005860212703312) (lf 57727112224777)) (node (lf 7181279307) (lf 918834384642424872) (lf 7181279307) (lf 7181279307)) (node (lf 68726792429645) (lf 1130494776001740822) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 9731907719) (lf 3211631) (lf 1153029266813255702) (lf 9731907719)) (node (lf 1466419) (lf 9372080975723843518480) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 7822230230848925761582) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664576181) (lf 135250333057080) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1225023080250851336) (lf 13087653934) (lf 9076897052742051069988) (lf 1225023080250851336)) (node (lf 1007677) (lf 138550545711156) (lf 1007677) (lf 1007677)) (node (lf 8389369941) (lf 7822320307239519846454) (lf 8389369941) (lf 8389369941)) (node (lf 2056427) (lf 630578719991365640) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 117653515862051) (lf 17180524600) (lf 1302683)) (node (lf 565315) (lf 136350045372446) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 1144050659156279382) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 1044909887320686600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 81368558534676) (lf 1409359877)) (node (lf 59926403915789) (lf 7895981161854204739600) (lf 140753863868504) (lf 59926403915789)) (node (lf 100344827885064449117683724) (lf 1144026463994478632) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 90170355925028) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 24740152582155) (lf 3277175) (lf 747687701855387684) (lf 24740152582155)) (node (lf 93089501971846011145191444) (lf 11543085096) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038939215151174) (lf 9371864819434403758126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9298262528114529304756) (lf 16844980294) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14161436819) (lf 13691805772) (lf 1153029267886997542) (lf 14161436819)) (node (lf 2056371) (lf 123158187999296) (lf 2056371) (lf 2056371)) (node (lf 1843423) (lf 900825486107148352) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 6125057697579801018376) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1843393) (lf 1135002774548742190) (lf 140753461166136) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 9371765731446508404766) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 137997836664840) (lf 15369543845) (lf 15369543845)) (node (lf 3211543) (lf 9076473701182937939980) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221601413) (lf 3490135) (lf 1098959680724140052) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 7527091316375616405520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14899822734) (lf 7379508371979579588652) (lf 14899822734) (lf 14899822734)) (node (lf 62129856946281) (lf 91269867438118) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918813498284261508) (lf 3473791) (lf 1062939679261130788) (lf 918813498284261508)) (node (lf 65424767508519) (lf 100067101294636) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054346977352) (lf 7379562419573154644020) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 140204444672231) (lf 138004682096720) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 954862087049461892) (lf 2031779) (lf 8781695105466144456742) (lf 954862087049461892)) (node (lf 16980091053) (lf 13691125836) (lf 16980091053) (lf 16980091053)) (node (lf 17248821471) (lf 9298167925027583557696) (lf 17248821471) (lf 17248821471)) (node (lf 141304358969537) (lf 8707610875103090622472) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 55528357404677) (lf 1135012670153392192) (lf 140750642413636) (lf 55528357404677)) (node (lf 12027736542807803314182) (lf 1117009266424315934) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577847527) (lf 137998105182220) (lf 16577847527) (lf 16577847527)) (node (lf 3211559) (lf 76971720097804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 747680005273993238) (lf 9597689991)) (node (lf 16040452263) (lf 1117004867438215184) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 1117002670293975084) (lf 5839167571) (lf 5839167571)) (node (lf 16309182643) (lf 140748629696550) (lf 16309182643) (lf 16309182643))) (node (node (lf 9731956871) (lf 107212048302096) (lf 1062939679261327396) (lf 9731956871)) (node (lf 1107989974220161190) (lf 116559910174766) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1810587) (lf 7896161325630509187124) (lf 1810587) (lf 1810587)) (node (lf 9372058511608756486326) (lf 1130533264412213352) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282224791) (lf 963877533244899358) (lf 1107993268392067128) (lf 12282224791)) (node (lf 12819292335) (lf 16644833376) (lf 12819292335) (lf 12819292335)) (node (lf 1876131) (lf 9371954907919625748556) (lf 1876131) (lf 1876131)) (node (lf 3293443) (lf 882780299661443080) (lf 3293443) (lf 3293443))) (node (node (lf 88859811120682653817520134) (lf 1144052856904466556) (lf 134148203937862) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 900815587817930792) (lf 44535120437257) (lf 44535120437257)) (node (lf 136355080077512) (lf 1130493676355878932) (lf 136355080077512) (lf 136355080077512)) (node (lf 3457327) (lf 1107963581578018830) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 9002749779680795328532) (lf 1597573)) (node (lf 1400875) (lf 711647913478176784) (lf 140753326932048) (lf 1400875)) (node (lf 13758980235) (lf 918844280247222312) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 137998776270870) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 900799099506311300) (lf 3408241) (lf 1062931982679851030) (lf 900799099506311300)) (node (lf 16308936883) (lf 98966650126366) (lf 16308936883) (lf 16308936883)) (node (lf 1098999269653364884) (lf 819750797209681966) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104933028021) (lf 17181925432) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956873) (lf 12215148598) (lf 91264834273318) (lf 9731956873)) (node (lf 94905178124558540946620442) (lf 112162400469046) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980386013) (lf 954863184077553718) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 1152999579059339272) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551816850382935736334) (lf 10939662376) (lf 134148203937848) (lf 10551816850382935736334)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 1135043460572610656) (lf 7852564517) (lf 7852564517)) (node (lf 3211535) (lf 140746615881736) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 1062930883168108564) (lf 2483134469)) (node (lf 11068532865973856059404) (lf 6715398548333900709904) (lf 9076870070726705397868) (lf 11068532865973856059404)) (node (lf 112713566560397) (lf 1144030862041055272) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826572574767) (lf 137999715794980) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 747687704002871332) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 12885426216) (lf 134702322573461) (lf 134702322573461)) (node (lf 122060220809366) (lf 8265105211006091182126) (lf 122060220809366) (lf 122060220809366)) (node (lf 69826975260727) (lf 129752774836294) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 46732801122309) (lf 14362001443) (lf 1098969576328708134) (lf 46732801122309)) (node (lf 1548349) (lf 139650862661696) (lf 1548349) (lf 1548349)) (node (lf 14967038111) (lf 8265060184905422045248) (lf 14967038111) (lf 14967038111)) (node (lf 115457101795695841518534718) (lf 738665111585325064) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 319523) (lf 1008913530995081268) (lf 107758045675588) (lf 319523)) (node (lf 112713432342661) (lf 8265006123018195828766) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 137997836812296) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 747674507715854348) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3277145) (lf 140747421188116) (lf 7231862348606289805445)) (node (lf 61026049777679) (lf 7527136352371890192400) (lf 61026049777679) (lf 61026049777679)) (node (lf 130856783528078) (lf 810742498443296812) (lf 130856783528078) (lf 130856783528078)) (node (lf 1657386792662171752) (lf 91269867552806) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 918828891648401540) (lf 10939924496) (lf 882795691616272420) (lf 918828891648401540)) (node (lf 65424633159703) (lf 116559775957036) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007709) (lf 864790092018352180) (lf 1007709) (lf 1007709)) (node (lf 136905775440055) (lf 127553751547992) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 30238650327047) (lf 16912449603) (lf 9076861025044543668262) (lf 30238650327047)) (node (lf 4362592303) (lf 117661971955796) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 954873079682203720) (lf 942181) (lf 942181)) (node (lf 1157564759124410592) (lf 1153012773199069192) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 99517413499013) (lf 963880277192015939) (lf 9003083072441500418116) (lf 99517413499013)) (node (lf 44535120453701) (lf 9371909846634584522782) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 1130537656284774412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326247) (lf 140746884251660) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11208351879) (lf 3228003) (lf 8560036930209727168534) (lf 11208351879)) (node (lf 96218744414351) (lf 1117009265484791824) (lf 96218744414351) (lf 96218744414351)) (node (lf 16309215443) (lf 9371864818334892130348) (lf 16309215443) (lf 16309215443)) (node (lf 68727329415221) (lf 10402447416) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 11745222795) (lf 10603749406) (lf 140748494864420) (lf 11745222795)) (node (lf 9076653868811560468630) (lf 16644423726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 9298113875234985246772) (lf 1826971) (lf 1826971)) (node (lf 141303956283625) (lf 140754334580840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429905047) (lf 107212987826206) (lf 127550328717368) (lf 14429905047)) (node (lf 17114325167) (lf 16912449648) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 9372081008709192351820) (lf 1892515) (lf 1892515)) (node (lf 3375365) (lf 74772696842248) (lf 3375365) (lf 3375365))) (node (node (lf 819750800901554310) (lf 95667175669776) (lf 1108013059601662022) (lf 819750800901554310)) (node (lf 57730333810761) (lf 136351119163432) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726091) (lf 137998641856532) (lf 15906726091) (lf 15906726091)) (node (lf 3424567) (lf 78071231807502) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 6051207677487115059220) (lf 155653)) (node (lf 22542605918217) (lf 112159850332176) (lf 129749620555856) (lf 22542605918217)) (node (lf 128106595131529) (lf 918833285130780712) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 1130537656821645332) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 40134926016521) (lf 3424615) (lf 82468741251094) (lf 40134926016521)) (node (lf 12953428113) (lf 1008885488885170192) (lf 12953428113) (lf 12953428113)) (node (lf 64327403610195) (lf 9298113870836938735660) (lf 64327403610195) (lf 64327403610195)) (node (lf 13724936101522781667380) (lf 16845045816) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1187857) (lf 11543085091) (lf 1107975676206186532) (lf 1187857)) (node (lf 1405158271937331252) (lf 109963242962996) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1663131) (lf 1117015864970575924) (lf 1663131) (lf 1663131)) (node (lf 140754200477928) (lf 140754334613612) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1237141) (lf 98959536488483) (lf 17180442680) (lf 1237141)) (node (lf 1441187619047702584) (lf 783713199668396062) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 136353669840980) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1107960283043250184) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3293509) (lf 747678906701889556) (lf 1204363)) (node (lf 11745468587) (lf 954842291477217296) (lf 1108013059601662040) (lf 11745468587)) (node (lf 59928820162635) (lf 1144024264971190312) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104127590573) (lf 140754333909014) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9597722763) (lf 3195253) (lf 1044917583902081046) (lf 9597722763)) (node (lf 64324987412517) (lf 116558836432926) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254355) (lf 864786793483468846) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461493) (lf 1130531062973005892) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187981) (lf 12885450816) (lf 1098969576328593446) (lf 1187981)) (node (lf 2056381) (lf 16644489270) (lf 2056381) (lf 2056381)) (node (lf 6510338135) (lf 1008906379606097974) (lf 6510338135) (lf 6510338135)) (node (lf 9445872513900345131228) (lf 666607517547266056) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140077751713934) (lf 918841537910636588) (lf 140753058463800) (lf 8191210140077751713934)) (node (lf 46734143692805) (lf 783713204097630238) (lf 46734143692805) (lf 46734143692805)) (node (lf 15638241477) (lf 1130493675550572552) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 9076897037348888281096) (lf 3490065) (lf 3490065)))) (node (node (node (lf 78582687194285503361908741) (lf 3490125) (lf 882786896194338836) (lf 78582687194285503361908741)) (node (lf 12684992677) (lf 783705507516235792) (lf 12684992677) (lf 12684992677)) (node (lf 1062962225558880396) (lf 1144037459110920232) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140203773485231) (lf 1062939682415673380) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112709673787531) (lf 3473789) (lf 9076545771971115532324) (lf 112709673787531)) (node (lf 1098981675319574692) (lf 15033172008) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 53332287348821) (lf 9371954891426951331886) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390070) (lf 17181925446) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12147925139) (lf 15033720928) (lf 140748629082150) (lf 12147925139)) (node (lf 8389107765) (lf 13422690376) (lf 8389107765) (lf 8389107765)) (node (lf 53332555800657) (lf 1117009268706017344) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445881521099733975230) (lf 1153011673687425032) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1062957271447371844) (lf 1400995)) (node (lf 117111747289221) (lf 9371846796239801221150) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798663) (lf 1130537656016338952) (lf 7986798663) (lf 7986798663)) (node (lf 3522847) (lf 76971719983116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1153055654958497812) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 7896107262643771342864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 53331750395921) (lf 7527136367765052981292) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 1044926383417786406) (lf 1990771) (lf 1990771))) (node (node (lf 25840603750411) (lf 819744752043212816) (lf 90165322760228) (lf 25840603750411)) (node (lf 100617327796375) (lf 138550008840236) (lf 100617327796375) (lf 100617327796375)) (node (lf 680011) (lf 900818889037381684) (lf 680011) (lf 680011)) (node (lf 140204310323415) (lf 138005084799064) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777044238822162438) (lf 89620801191966) (lf 9076897053841562697766) (lf 10256777044238822162438)) (node (lf 8523341879) (lf 139652204838996) (lf 8523341879) (lf 8523341879)) (node (lf 942187) (lf 1135043458961997896) (lf 942187) (lf 942187)) (node (lf 3162371) (lf 1062924286098341896) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682631049378) (lf 1135019269370642508) (lf 129749620490310) (lf 1026919682631049378)) (node (lf 57729796874311) (lf 136350045962270) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282160193960214593576) (lf 85221681070094) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3309867) (lf 1153055654421626892) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3350935) (lf 6125057704176870785044) (lf 286739)) (node (lf 57727112241161) (lf 9664593936) (lf 17180590160) (lf 57727112241161)) (node (lf 15570903176) (lf 1135006070465789992) (lf 15570903176) (lf 15570903176)) (node (lf 68727060930637) (lf 738675561106538518) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9740205152082650513412) (lf 3309929) (lf 1098960780235571222) (lf 9740205152082650513412)) (node (lf 105564794618000) (lf 1134986279256981520) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327135043605) (lf 9298167914032467279916) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641320661) (lf 138004547862584) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361882121) (lf 11677319203) (lf 9076861023945032040484) (lf 44531361882121)) (node (lf 516157) (lf 123157382692916) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 1144050656874577972) (lf 6510321741) (lf 6510321741)) (node (lf 2072827) (lf 140754334695542) (lf 2072827) (lf 2072827))) (node (node (lf 10067542152) (lf 112155286634531) (lf 130849266335800) (lf 10067542152)) (node (lf 1581247) (lf 954849988058611742) (lf 1581247) (lf 1581247)) (node (lf 7852597349) (lf 1008923971792142422) (lf 7852597349) (lf 7852597349)) (node (lf 3260681) (lf 1062924286098538504) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 9076545763175022510100) (lf 7158066364012550996100)) (node (lf 15772016811) (lf 1143993478645350416) (lf 140753326932056) (lf 15772016811)) (node (lf 59928820162573) (lf 112157702848552) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 137999715598372) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624270987) (lf 3342709) (lf 9003056025554968707094) (lf 13624270987)) (node (lf 64325255864341) (lf 16644292638) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298276040563618513076) (lf 1130538759554515012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013707411) (lf 13423370312) (lf 882796792335859750) (lf 12013707411)) (node (lf 2056383) (lf 112163071557696) (lf 2056383) (lf 2056383)) (node (lf 6376054815) (lf 7527172407557188288576) (lf 6376054815) (lf 6376054815)) (node (lf 9335178535360133824700) (lf 6124994647185017716744) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15101075615) (lf 819750794189783086) (lf 140753326932024) (lf 15101075615)) (node (lf 97926681115943860034904130) (lf 8264952079822667284510) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 137997836550152) (lf 15906676901) (lf 15906676901)) (node (lf 3277077) (lf 1153002877862707212) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 1044916484390305812) (lf 13221568645)) (node (lf 15906349229) (lf 810727105280507920) (lf 15906349229) (lf 15906349229)) (node (lf 16040681615) (lf 7822203208151649861676) (lf 16040681615) (lf 16040681615)) (node (lf 16040911023) (lf 140748495478820) (lf 16040911023) (lf 16040911023))) (node (node (lf 112711552868493) (lf 3383707) (lf 90165322645540) (lf 112711552868493)) (node (lf 1098981675319459988) (lf 17046683688) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12691792317210438565960) (lf 7822239241346715402292) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 140204444672243) (lf 138004279394384) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14295408773) (lf 1335408) (lf 1098969576328855590) (lf 14295408773)) (node (lf 16980123837) (lf 116561923440716) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 9298122889031309770816) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304359002337) (lf 747672310303211528) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 29139809902597) (lf 1144014371850010678) (lf 1062957271447437380) (lf 29139809902597)) (node (lf 8412670170696942895236) (lf 9371864810638310735902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040927463) (lf 85221546852364) (lf 16040927463) (lf 16040927463)) (node (lf 3309861) (lf 882782498684698636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 8560027923010472411158) (lf 2617434119)) (node (lf 16040452267) (lf 7822338300747308433424) (lf 16040452267) (lf 16040452267)) (node (lf 62127843385361) (lf 864785693971841068) (lf 62127843385361) (lf 62127843385361)) (node (lf 16443662515) (lf 1130537658029604902) (lf 16443662515) (lf 16443662515))) (node (node (lf 96216999387275) (lf 954870333050617872) (lf 140748494782500) (lf 96216999387275)) (node (lf 135802505322663) (lf 105564793733166) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 7822338320538517733428) (lf 1810643) (lf 1810643)) (node (lf 9372063017957968363734) (lf 17180876888) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159251) (lf 900827138461597726) (lf 107757508788280) (lf 12282159251)) (node (lf 12953575607) (lf 138552827412566) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 8265105227498765598796) (lf 1925349) (lf 1925349)) (node (lf 3227907) (lf 140746615619592) (lf 3227907) (lf 3227907))) (node (node (lf 30239724216359) (lf 1008923977362178134) (lf 127550328864838) (lf 30239724216359)) (node (lf 57729259986953) (lf 954857684640038952) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108541542600) (lf 140754333843470) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506477) (lf 9076545759876487626766) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 738671708118220820) (lf 1138821)) (node (lf 57728185999369) (lf 711647908646338576) (lf 140753058463824) (lf 57728185999369)) (node (lf 12175328511995280900106) (lf 1008906378532012072) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 68726792429613) (lf 85222217941014) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490004103) (lf 3244399) (lf 82468741365782) (lf 13490004103)) (node (lf 3691421747) (lf 10603528222) (lf 3691421747) (lf 3691421747)) (node (lf 134704470204565) (lf 8264952088618760306734) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 138005219033144) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1225023080250834952) (lf 12080930868) (lf 1153055656032239652) (lf 1225023080250834952)) (node (lf 516139) (lf 139650057355316) (lf 516139) (lf 516139)) (node (lf 8389369933) (lf 7896107283534492270646) (lf 8389369933) (lf 8389369933)) (node (lf 2072701) (lf 630578720528236552) (lf 2072701) (lf 2072701))) (node (node (lf 1269907) (lf 117660831105064) (lf 127550328864824) (lf 1269907)) (node (lf 581699) (lf 1144001175226744862) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 136354475147360) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 1062924286098604040) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 81369229623316) (lf 2483101701)) (node (lf 11068316684945203691532) (lf 8264916043329066860560) (lf 9076861061328427384936) (lf 11068316684945203691532)) (node (lf 100344827939109294114947084) (lf 963886874261880872) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 137999715713060) (lf 1957999) (lf 1957999))) (node (node (lf 42334217674763) (lf 3309943) (lf 7231871364596804927524) (lf 42334217674763)) (node (lf 93091568025198314593337380) (lf 11677319208) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103366625961301253300994070) (lf 7896161322331974303790) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9298276040562678857908) (lf 10402594886) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7748434236364146507923) (lf 14228414548) (lf 91264834388006) (lf 7748434236364146507923)) (node (lf 2056363) (lf 12885819456) (lf 2056363) (lf 2056363)) (node (lf 17114603743) (lf 1117002671636152384) (lf 17114603743) (lf 17114603743)) (node (lf 14093884496544902529086) (lf 738665109437841416) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 123158188507280) (lf 1144009973803499566) (lf 1108019656671526968) (lf 123158188507280)) (node (lf 97926681115943859833552900) (lf 7379562407478526738462) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 85221278613512) (lf 1892455) (lf 1892455)) (node (lf 3277079) (lf 738667308461096972) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3539287) (lf 140747421122580) (lf 11074183301)) (node (lf 1433647) (lf 819734304535265296) (lf 1433647) (lf 1433647)) (node (lf 15973564558) (lf 7527082324569524437036) (lf 15973564558) (lf 15973564558)) (node (lf 62129856946257) (lf 137999849816102) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 1098968476816965668) (lf 7527046280383705464964)) (node (lf 65424767508503) (lf 105564659515436) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054346960968) (lf 7527136372163099492404) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 140204444672215) (lf 138005084799056) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1237015) (lf 2031683) (lf 9003056034351061729318) (lf 1237015)) (node (lf 1135012671898681516) (lf 16644669516) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 17248821469) (lf 918844282663174216) (lf 17248821469) (lf 17248821469)) (node (lf 141304224751841) (lf 8781397851398063046664) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 88255274378863047984037892) (lf 918844288233209928) (lf 9003074065242245660740) (lf 88255274378863047984037892)) (node (lf 98531217821732469624815622) (lf 9371900839435329765406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 1130531059214909452) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 1107962482066505740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10134560903) (lf 3539297) (lf 747680006213517334) (lf 10134560903)) (node (lf 12819226767) (lf 9298077826646756917264) (lf 12819226767) (lf 12819226767)) (node (lf 14430150867) (lf 9371846803936382615596) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 140754334040102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671497359) (lf 1135014318145765392) (lf 1071946878650286116) (lf 10671497359)) (node (lf 1107989974220161174) (lf 117659421818926) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827027) (lf 8265096207105371308084) (lf 1827027) (lf 1827027)) (node (lf 141303956300021) (lf 1130534363923857512) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 14429708439) (lf 1008895937332641822) (lf 140750642249784) (lf 14429708439)) (node (lf 12819292319) (lf 138553498501216) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 136353132970060) (lf 1925351) (lf 1925351)) (node (lf 3318163) (lf 8560172030501967134728) (lf 3318163) (lf 3318163))) (node (node (lf 88859811120685952352403462) (lf 86871082516496) (lf 17180590150) (lf 88859811120685952352403462)) (node (lf 57730333745221) (lf 954858784151683112) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 747682760227078164) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 140747018272782) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 9076536755975767752724) (lf 1138823)) (node (lf 3154485291) (lf 9371657637358869921808) (lf 140753461166160) (lf 3154485291)) (node (lf 1925323) (lf 954873077803057192) (lf 1925323) (lf 1925323)) (node (lf 139104127639757) (lf 137998776336406) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1138699) (lf 3457393) (lf 82469278318614) (lf 1138699)) (node (lf 12282388627) (lf 100066161770526) (lf 12282388627) (lf 12282388627)) (node (lf 1098995421161226388) (lf 9371765740242601426990) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641205973) (lf 138001863196740) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9731956873) (lf 12214362166) (lf 91265371144230) (lf 9731956873)) (node (lf 1564861) (lf 116560447045686) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1117009268034928694) (lf 14832804045) (lf 14832804045)) (node (lf 14020088513050138345532) (lf 6124985639985762959368) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399830) (lf 13087146024) (lf 135247849783352) (lf 10551960982613777399830)) (node (lf 1663171) (lf 774706004842872862) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 9372081019704308629600) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 1153049057083326472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 1071938082557067284) (lf 4630618117)) (node (lf 11068532865973856010252) (lf 7084333429808762830864) (lf 1153052362329145452) (lf 11068532865973856010252)) (node (lf 130306960629957) (lf 117655261069352) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438324271) (lf 90170356072484) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9887797121270329483274) (lf 3375485) (lf 8560036937906308562980) (lf 9887797121270329483274)) (node (lf 103915996881045) (lf 13422362664) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568553951382) (lf 963865985285799982) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 69826975162455) (lf 138004547862598) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1243039678052057092) (lf 14362632278) (lf 1107976775717666854) (lf 1243039678052057092)) (node (lf 4362575925) (lf 112163608428616) (lf 4362575925) (lf 4362575925)) (node (lf 2089183) (lf 918839884616663104) (lf 2089183) (lf 2089183)) (node (lf 141304358953199) (lf 8560027915313891016712) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 352291) (lf 864791188510081078) (lf 1044942872669372484) (lf 352291)) (node (lf 125908377215173) (lf 9298023791147809767454) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047274535) (lf 1044920334828765192) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 747674509863337996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3293529) (lf 9003056024455457079316) (lf 1105927)) (node (lf 61027123585039) (lf 864770300809052176) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395977) (lf 9297969755648862617644) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 137999849930790) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1171471) (lf 9664225296) (lf 882795692287361060) (lf 1171471)) (node (lf 93694038668630720082395158) (lf 117659287601196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761883) (lf 9298023803242437673012) (lf 761883) (lf 761883)) (node (lf 136905775308983) (lf 138004279394392) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836371463) (lf 16913031292) (lf 1153051258119880742) (lf 47830836371463)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 827459) (lf 9371900862525073948744) (lf 827459) (lf 827459)) (node (lf 1157564759124410560) (lf 74771488768008) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 125906229502117) (lf 963880284506996808) (lf 1153052359644790852) (lf 125906229502117)) (node (lf 48933166964805) (lf 1008893185466564638) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 140747891376140) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3375401) (lf 1062926485121859596) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 8707610882799672016918) (lf 11208417415)) (node (lf 131403384938639) (lf 9298113855443775946768) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 7896161321232462676012) (lf 14430134419) (lf 14430134419)) (node (lf 68727329300533) (lf 16844898360) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10671480967) (lf 13087522846) (lf 1044925280483475492) (lf 10671480967)) (node (lf 35737953558581) (lf 138550143057966) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728715) (lf 9371900851529957670964) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284712) (lf 1130534364192292972) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100615985488019) (lf 1135014319085289502) (lf 129749620408376) (lf 100615985488019)) (node (lf 17114325151) (lf 17046683760) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 1008922872280514644) (lf 1990891) (lf 1990891)) (node (lf 3416479) (lf 1044909887320539144) (lf 3416479) (lf 3416479))) (node (node (lf 1035927981531652258) (lf 98965710602256) (lf 1108015258624950342) (lf 1035927981531652258)) (node (lf 48933703852041) (lf 1144009971319816232) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906726059) (lf 137998642053140) (lf 15906726059) (lf 15906726059)) (node (lf 3178809) (lf 1107963581578215438) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 6124994653782087483412) (lf 155655)) (node (lf 57727112241189) (lf 116557896908816) (lf 130849266401360) (lf 57727112241189)) (node (lf 15570903236) (lf 954862082686615592) (lf 15570903236) (lf 15570903236)) (node (lf 68726792478797) (lf 1130538756333289492) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9740061023700435124228) (lf 3178857) (lf 82469278122006) (lf 9740061023700435124228)) (node (lf 105564794618000) (lf 1117015862554656784) (lf 105564794618000) (lf 105564794618000)) (node (lf 64327403610181) (lf 9371900847131911159852) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724904574675183108148) (lf 127553751547960) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9346855575561) (lf 11544059948) (lf 140748494929956) (lf 9346855575561)) (node (lf 1405154423445291048) (lf 112162266251316) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9224371956932425629850) (lf 9298167918430513791028) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 140754200461544) (lf 140754334629998) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10134659209) (lf 98966985670696) (lf 5906235448) (lf 10134659209)) (node (lf 175926223028284) (lf 810734797835272222) (lf 175926223028284) (lf 175926223028284)) (node (lf 8929278100447367282850) (lf 1144030862041284692) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3383707) (lf 140746615734280) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3342661) (lf 747678907909849108) (lf 1335435)) (node (lf 11611234443) (lf 1008885487810969616) (lf 140753058463832) (lf 11611234443)) (node (lf 42336231399437) (lf 954875276826345512) (lf 42336231399437) (lf 42336231399437)) (node (lf 130307497500845) (lf 747687708499165220) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 3228021) (lf 1062931982679998486) (lf 11476770955)) (node (lf 64324987412501) (lf 117658348077086) (lf 64324987412501) (lf 64324987412501)) (node (lf 48934106587159) (lf 9371810776238875213870) (lf 48934106587159) (lf 48934106587159)) (node (lf 139104664330421) (lf 1062957274601717828) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1187977) (lf 13087801408) (lf 1107976775717552166) (lf 1187977)) (node (lf 1564851) (lf 138550679928886) (lf 1564851) (lf 1564851)) (node (lf 8523620447) (lf 9298167919530025418806) (lf 8523620447) (lf 8523620447)) (node (lf 9445872513900345131196) (lf 9002677715489687502856) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302673) (lf 107213927350316) (lf 1071986461069115448) (lf 1302673)) (node (lf 55531042086981) (lf 9371729702649489375262) (lf 55531042086981) (lf 55531042086981)) (node (lf 15638241445) (lf 747682759421771784) (lf 15638241445) (lf 15638241445)) (node (lf 3522833) (lf 1153055654153191432) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 9076680871163843870740) (lf 9463472261)) (node (lf 11611185293) (lf 9371729694952907980816) (lf 11611185293) (lf 11611185293)) (node (lf 1062970472097464460) (lf 16643915816) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040943791) (lf 1130533259848810532) (lf 16040943791) (lf 16040943791))) (node (node (lf 112711552835723) (lf 3506557) (lf 1153012775078117412) (lf 112711552835723)) (node (lf 1098981675319574676) (lf 917544) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 48934106603593) (lf 1144009971320356910) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386258998) (lf 10402594896) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 14295408787) (lf 15033172035) (lf 1044926379995103270) (lf 14295408787)) (node (lf 8389107757) (lf 16644636744) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 9298113881832055013440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9445881521099197104318) (lf 747672308692598792) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1466531) (lf 100066497790006) (lf 1098986069003206724) (lf 1466531)) (node (lf 8412670172896167502018) (lf 7822338308443889827870) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7986798631) (lf 1130538755527983112) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 1098955282677432332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3539291) (lf 738672806019235862) (lf 1543626759)) (node (lf 11142328850567594819598) (lf 900799097828081680) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843418129) (lf 7822284272944942678060) (lf 62127843418129) (lf 62127843418129)) (node (lf 7986913395) (lf 1130531060959739942) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961376916589078724614) (lf 819734301515366416) (lf 90165859631140) (lf 9961376916589078724614)) (node (lf 135801968418983) (lf 139649520484396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007691) (lf 1117002670830846004) (lf 1007691) (lf 1007691)) (node (lf 140204310323383) (lf 138005219033176) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044239291965446) (lf 783715955963707422) (lf 1153055656166457382) (lf 10256777044239291965446)) (node (lf 4228243487) (lf 123159664394326) (lf 4228243487) (lf 4228243487)) (node (lf 942147) (lf 954875278705459276) (lf 942147) (lf 942147)) (node (lf 3187075) (lf 1071931485487300616) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 963886879429279828) (lf 130849266335814) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1134993975838375966) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1130511268139532302) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375405) (lf 738668409583337486) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548883) (lf 3375425) (lf 738671706507608084) (lf 548883)) (node (lf 31338833158153) (lf 16644177936) (lf 1062977062656868432) (lf 31338833158153)) (node (lf 127556839309448) (lf 1144013269854748712) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930605) (lf 1130493676490096662) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9740205152083120300038) (lf 3342697) (lf 1107967979624529942) (lf 9740205152083120300038)) (node (lf 12886327440) (lf 1143993478645940240) (lf 12886327440) (lf 12886327440)) (node (lf 102762974726248130400632900) (lf 9371954890327439704108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641320629) (lf 130852286480440) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 11678277678) (lf 1153051257985663012) (lf 1224988445433233416)) (node (lf 499755) (lf 12080513076) (lf 499755) (lf 499755)) (node (lf 8389402717) (lf 8265006136212335362102) (lf 8389402717) (lf 8389402717)) (node (lf 2089211) (lf 630578718380752904) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 112163272884264) (lf 134148203872312) (lf 1269787)) (node (lf 1581245) (lf 1008893184392364062) (lf 1581245) (lf 1581245)) (node (lf 7047258181) (lf 9298167937122211463254) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1107960283043332104) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3260743) (lf 1153012774004375572) (lf 1089541)) (node (lf 15771984011) (lf 7084324422609508073488) (lf 140753461166168) (lf 15771984011)) (node (lf 59928551661581) (lf 136353132675112) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 882795697320525860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 3211639) (lf 9076843001849941131286) (lf 7453250302387237781643)) (node (lf 64325524299797) (lf 138549069316126) (lf 64325524299797) (lf 64325524299797)) (node (lf 65426781003799) (lf 8265060175009817395246) (lf 65426781003799) (lf 65426781003799)) (node (lf 9298276040563618382004) (lf 140754334285892) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161191059) (lf 13691543628) (lf 8781532975879558823974) (lf 14161191059)) (node (lf 1466539) (lf 116561118134336) (lf 1466539) (lf 1466539)) (node (lf 8523603999) (lf 7822320312737077985344) (lf 8523603999) (lf 8523603999)) (node (lf 2089087) (lf 675614714654539784) (lf 2089087) (lf 2089087))) (node (node (lf 1581201) (lf 864786790262095907) (lf 1099009158747635768) (lf 1581201)) (node (lf 97926090784102505085681668) (lf 1116991674238009374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 882790748243132424) (lf 16443547845) (lf 16443547845)) (node (lf 3326229) (lf 675616914617319436) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 1098959680724058132) (lf 10000375941)) (node (lf 15906218125) (lf 9297969740255699828752) (lf 15906218125) (lf 15906218125)) (node (lf 16040845455) (lf 7895990184446622285868) (lf 16040845455) (lf 16040845455)) (node (lf 17114718383) (lf 140754334023716) (lf 17114718383) (lf 17114718383))) (node (node (lf 112711552835717) (lf 3408255) (lf 90165859516452) (lf 112711552835717)) (node (lf 1499191) (lf 95669054717996) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 8264961099116549947444) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905775538391) (lf 129752774836304) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 14295670933) (lf 917571) (lf 1107976775717814310) (lf 14295670933)) (node (lf 12685058221) (lf 117661435084876) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 9371909865326282195008) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002305) (lf 747672310840082440) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 29140078338053) (lf 1144014369366499382) (lf 1098986069003272260) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 8265096195010743402526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577798375) (lf 1130511268005314572) (lf 16577798375) (lf 16577798375)) (node (lf 3326245) (lf 1153029266142167052) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3473761) (lf 8707601875600417259542) (lf 4764917767)) (node (lf 12819226791) (lf 8265060158517142978576) (lf 12819226791) (lf 12819226791)) (node (lf 62128917192721) (lf 7527172396562072010796) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880275) (lf 1107976778201088038) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956875) (lf 963877532305375248) (lf 90165859713060) (lf 9731956875)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 918833287546896436) (lf 1810635) (lf 1810635)) (node (lf 9372063017957968363702) (lf 17181925464) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642899) (lf 918821190502998046) (lf 107758045659192) (lf 14429642899)) (node (lf 12953575599) (lf 139652339056726) (lf 12953575599) (lf 12953575599)) (node (lf 1990885) (lf 963882477960216652) (lf 1990885) (lf 1990885)) (node (lf 3260675) (lf 882780298453483528) (lf 3260675) (lf 3260675))) (node (node (lf 56628003282983) (lf 117660831318102) (lf 129749620555846) (lf 56628003282983)) (node (lf 48933703852101) (lf 963864884028997672) (lf 48933703852101) (lf 48933703852101)) (node (lf 1117020816129425608) (lf 1130485979774369812) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522861) (lf 1153012773601722382) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 738671708655091732) (lf 1204357)) (node (lf 10920940896786378440740) (lf 6420178585559972954128) (lf 1099008059235991632) (lf 10920940896786378440740)) (node (lf 1679563) (lf 1008911876090232872) (lf 1679563) (lf 1679563)) (node (lf 68726792233005) (lf 137998776074262) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004101) (lf 3285391) (lf 82469278236694) (lf 13490004101)) (node (lf 12282405043) (lf 94568603549726) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 7084369475098456277038) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104933028069) (lf 17180327963) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 79724190736521) (lf 12080144436) (lf 882796790993584166) (lf 79724190736521)) (node (lf 516123) (lf 105565330604086) (lf 516123) (lf 516123)) (node (lf 15101305045) (lf 900819988549009462) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 9076428662987640897544) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269899) (lf 123156241842216) (lf 129749620555832) (lf 1269899)) (node (lf 614467) (lf 6420241643651337650206) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 1135030259722092640) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 1098953083654438920) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3195211) (lf 81369766494228) (lf 4630585349)) (node (lf 11068532865973856059428) (lf 774698308261478416) (lf 1153051262549065832) (lf 11068532865973856059428)) (node (lf 100344827939109294114897932) (lf 116555749425192) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826572574827) (lf 90170356006948) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 42334217707533) (lf 3449251) (lf 747687702794911780) (lf 42334217707533)) (node (lf 99517816152213) (lf 12080021544) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 8265096203806836424750) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 16845045830) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 14227767363) (lf 91265371258918) (lf 1220629)) (node (lf 2056347) (lf 16644571200) (lf 2056347) (lf 2056347)) (node (lf 1827031) (lf 9371846814931498893376) (lf 1827031) (lf 1827031)) (node (lf 14093884496544902398014) (lf 738665110377365512) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1335331) (lf 900818892459933748) (lf 140753863868472) (lf 1335331)) (node (lf 117111747322053) (lf 7527136360068471586846) (lf 117111747322053) (lf 117111747322053)) (node (lf 7449944167) (lf 137997836746760) (lf 7449944167) (lf 7449944167)) (node (lf 3293463) (lf 738667310071709708) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 1044916484390453268) (lf 13221666949)) (node (lf 25841409253391) (lf 1116992772810129424) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528078) (lf 7822230229749414133804) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129856913489) (lf 882796796832153638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 918828891648401546) (lf 3539327) (lf 1107975676205924388) (lf 918828891648401546)) (node (lf 65424633258023) (lf 109962706092076) (lf 65424633258023) (lf 65424633258023)) (node (lf 778333) (lf 7822284277342989189172) (lf 778333) (lf 778333)) (node (lf 140204444672183) (lf 138005219033168) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 30238650327059) (lf 2031811) (lf 1153049059096592422) (lf 30238650327059)) (node (lf 1564735) (lf 138552156323916) (lf 1564735) (lf 1564735)) (node (lf 140752589668572) (lf 9371864833728054919240) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224751809) (lf 9002758780282980319240) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 88255274414891845003001860) (lf 954873085252239432) (lf 9076861041537218084932) (lf 88255274414891845003001860)) (node (lf 12027736550504384708614) (lf 8265105202209998159902) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1062934733606715404) (lf 16577781927) (lf 16577781927)) (node (lf 3260711) (lf 76971720179724) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208302727) (lf 3162467) (lf 747680006884605974) (lf 11208302727)) (node (lf 16040583343) (lf 9371864802941729341456) (lf 16040583343) (lf 16040583343)) (node (lf 16309199059) (lf 8265060173910305767468) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 107762541953080) (lf 2007157) (lf 2007157))) (node (node (lf 11745239183) (lf 1144021517400522768) (lf 1098968476817162276) (lf 11745239183)) (node (lf 1107986125593821334) (lf 123156980039726) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 954862084565925940) (lf 1827019) (lf 1827019)) (node (lf 136905775554793) (lf 1130537662458789992) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159239) (lf 1008913529518686238) (lf 5369282616) (lf 12282159239)) (node (lf 17114325175) (lf 139653010145376) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 1135019264605814860) (lf 1990887) (lf 1990887)) (node (lf 3326211) (lf 1153029265873731592) (lf 3326211) (lf 3326211))) (node (node (lf 100617059360903) (lf 9664004112) (lf 1071984262045827142) (lf 100617059360903)) (node (lf 48933166948361) (lf 1008901980485435432) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742763) (lf 1130494775867523092) (lf 7315742763) (lf 7315742763)) (node (lf 3391797) (lf 1153029266276384782) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1153011674492731412) (lf 1204359)) (node (lf 3020251147) (lf 810727101253877776) (lf 140753863868496) (lf 3020251147)) (node (lf 1663115) (lf 963880277192015912) (lf 1663115) (lf 1663115)) (node (lf 139104127639725) (lf 1130531059885998102) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739467) (lf 3482023) (lf 1044917583902015510) (lf 1006739467)) (node (lf 16308953267) (lf 105563719991326) (lf 16308953267) (lf 16308953267)) (node (lf 9003002017000365523092) (lf 7527136368864564609070) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641205941) (lf 138001863278660) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187983) (lf 13087719478) (lf 1044926379994841126) (lf 1187983)) (node (lf 1548467) (lf 117659958689846) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 9298113876334496874550) (lf 16980353237) (lf 16980353237)) (node (lf 114852565098911132447113276) (lf 666607515399782408) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10551960982613777399822) (lf 138549404860456) (lf 17180590136) (lf 10551960982613777399822)) (node (lf 1728707) (lf 9297933719155262193694) (lf 1728707) (lf 1728707)) (node (lf 107598678076773038304034852) (lf 129752774959212) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3375377) (lf 9076861008551869251592) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 1098959680723943444) (lf 2483200005)) (node (lf 11611234469) (lf 7379481334988652527632) (lf 1153055660864077932) (lf 11611234469)) (node (lf 130305886822541) (lf 136353803845672) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291503) (lf 137999715860516) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 8707610890496253411364) (lf 9887797121270128132100)) (node (lf 134702859460757) (lf 13690830888) (lf 134702859460757) (lf 134702859460757)) (node (lf 135254360342678) (lf 1008901981559586862) (lf 135254360342678) (lf 135254360342678)) (node (lf 69826975162423) (lf 138004682096710) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1243039680132456466) (lf 14362001475) (lf 91265371340838) (lf 1243039680132456466)) (node (lf 4362575917) (lf 116561655005256) (lf 4362575917) (lf 4362575917)) (node (lf 1826975) (lf 1117004870659440704) (lf 1826975) (lf 1826975)) (node (lf 141304358887615) (lf 8707601867903835865096) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 417827) (lf 900819991971561526) (lf 140750642266180) (lf 417827)) (node (lf 117111478853765) (lf 7822320294045380313118) (lf 117111478853765) (lf 117111478853765)) (node (lf 7986864231) (lf 1130531058946473992) (lf 7986864231) (lf 7986864231)) (node (lf 3440927) (lf 9076545758776975998988) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3342681) (lf 9003074038853966594068) (lf 1006706695)) (node (lf 11142112669538808283150) (lf 9298023783451228373008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843418185) (lf 7084369473998944649260) (lf 62127843418185) (lf 62127843418185)) (node (lf 1657386792662171728) (lf 137999850012710) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 17043571204107) (lf 13087408144) (lf 882795692824231972) (lf 17043571204107)) (node (lf 93696104730989123407855654) (lf 123156845821996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778315) (lf 7527172400960118521908) (lf 778315) (lf 778315)) (node (lf 140204310421719) (lf 129752774836312) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 47832447049751) (lf 17046986878) (lf 9003083055948826001446) (lf 47832447049751)) (node (lf 8523358271) (lf 14227996756) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 963880278936961096) (lf 942183) (lf 942183)) (node (lf 1157564759124213952) (lf 74772159856648) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 125905692565637) (lf 1135017070347386952) (lf 1153055658179723332) (lf 125905692565637)) (node (lf 57729259987013) (lf 1117015863494180894) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807456308923179341512744) (lf 140754333827084) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 1107962482066653196) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1122313) (lf 3309923) (lf 1153012774138593302) (lf 1122313)) (node (lf 8781505959233624260750) (lf 9371900831738748370960) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16309182611) (lf 8265096202707324796972) (lf 16309182611) (lf 16309182611)) (node (lf 68727329169461) (lf 10402529336) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11745222791) (lf 327715) (lf 1062939679261392932) (lf 11745222791)) (node (lf 31339772813353) (lf 139649654702126) (lf 31339772813353) (lf 31339772813353)) (node (lf 2056403) (lf 8265105214304626065460) (lf 2056403) (lf 2056403)) (node (lf 1153058410315284712) (lf 1130537662727225452) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 118209782145171) (lf 1144003926154002462) (lf 130849266253880) (lf 118209782145171)) (node (lf 1581121) (lf 16913465468) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1117015867118059604) (lf 1925315) (lf 1925315)) (node (lf 3449251) (lf 1062924286098456584) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 100065222246416) (lf 140753326932038) (lf 1035923583015338118)) (node (lf 57729796874249) (lf 819754091852234792) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 137998642118676) (lf 16040943819) (lf 16040943819)) (node (lf 3211577) (lf 140747018469390) (lf 3211577) (lf 3211577)))))))
set_option maxRecDepth 524288 in
private def p33947 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c9c9cfd305110d4e76019818520294e6e2be86aaa7330e4c2cc848707654e5e3c89395901a20cc9935393872a0f42260c395105e0f4225fc4bf09ea13029c8c47509794e3e33485af0b0d4e360c59014a71712241d95389a6fe4e069c08164a4bb0e6c92e5387806e02329c2c03500623eda9c1c39507aa058c9c0c2cd105d4dfe2e284b107a94df69ae80650f1f223404682f990d21e3a17bc2f7064e0be29bdc047022e4d0a9bcc067013e004297cc1b925f14dde355829b0c654dd60dd936ea6e722c43ce53718b0a15dc138807b03fd4dbe2de806d03e54db60dd812905a207cc0b287d78fae0b3644b87b485930b3418f82c8a6d70644385852706d61cdc925819ca6d314dc25c528d86f64a329b3d36719ba0d1c628536786820cf419f8c5ca6cb13c427583770e89020e36b8082a6c7070402881e28d6b0d7429492ee8d5f105c22946338d6a15bc35746318c6615b431853618e12145405b92e90c2e08ec9afc8c50fd7227c3f540ad88b2114405681028fdf206c3f7535d8b7617829adc21d04c94d6605280d0a6af19a435653558cd216bc356535386e60bc29a8c58500594d3e2b5918d8ada19428c4d189231a194c8c5534da40e480c3299204a69702dc5a8488f901a223a9a4c5bb0b7a44d20eac1b9007608cc0ea53478cd24cf29a2c0a502054d0e05280d4a6830e6c28b8519079d4cfe46887fb916e1fea99ec5d30e7a1bba99dc0a501a54ce60cb80d2a66f11dc33a533590564cce45d88a4a6630714113802ca65f1cf4328531380ca4c4a996c2d303e54cae0108586a6531724993c39507a51cfe13b873f0ca14c9613c811d051d4c8e1ca807107a94c863e588a9912e22a298fc29706714c760e185d50b0d4c6e0f9925b0f114c662998452815701cc05547c98f924c5e45d878aa62b496c4435313872a0f4c0459311905222e43c4530f87fe0f946d9530d9d220aa4702530b80ae0f32984c5cd0bd54c1e0dc928303b122fe1ad83828efb22fc3be886d0a951c661a0871887630e4c1d85305917220a2981c4f30a0a110a980c2d318214bfe0dc81d48e331c2438c47178e121c5a97ec709068a1c62335c7110cd54bee1c9858f07e20ec2335c66b0a0d4be61548591007e075a97bc58f07ea17823e8c3070fa222e43fe40ab844a02ac08152f58d4e1ca2979c1750a76069206dc54106fa1d1a06bc0d7002a036a978c46502214bbe26c854aa5db14741db8442a5d71c3c29c86e90e894b061b8870f0d9a1d4c3a246a386b64b02348c6a30d22161a974c3470c2e1c72973c3410a1e1494972c54d09b30e1c21bc87110e6205a219c43309b210da971c50b0996151a970c70d0a3e1a6439652558a2a183492a52df86e21d1a96ec77f0f7d1cae290872aa5b71074389853d0c861d1c1948600a5b31c34394872b0cd216a42c352d780ae0f2296ac78b0ed700443b58768a5a71c3c366874509ea19d2968c54d0e724b3e924886aa54b002c00092a4a59b0dec3a450498b4a0f1a758c5a70bd90a1e2c881d480130434030806500124252041c3770e850026086808101060414031806500be01747fc9135034609c40e1827b0206009420f800923ce17540ff400980ba4b248f18eb31d6218d422885370306061417582e5209245dc19c8009071e0a1c87252cb8a8606d2964c1c30ba207fa143c245050d09ee055827b02054b1e28e8446a58b1a8438152c3852e0bca960c341070d4afe13881fea57b4aac3ff47718ee2216c26852bb871e0a423a4c70f0e91200644b8800a57309c40fd52b58736070402c802c80130aa400480010b6e164495a52b78b5610f41e752af8a3a141a003c00700024aba3d5c8bb0f5522ae1a481b48eeb1dd445552b58bc2075c9558888a56716cc02c83caa56321a441241fb838607ea957c14124fa1342956c859255722ec3e447cf8a86134a096c12d06711de63bc87ce8f5f1de43d740af832e02ba954c10503694a9e137826906714a96268927f0765222e44592a3912e216a950c2ad19f14a7e28c9297882e110a3ddd2970f751e1e3dd8787253b21ac2a6529b8bae080294cc1ab153d4a5e466886aa52b051c0a6802ca527147424c529190a61532947c1a915614a36387853d0c9e1d1a3d6c8970f5922464588890a51719a4355527da4fa1eaa944c70d0e554a1e45d881e909b233442647e991821fa2429d25310d9214643988528eff1dfc4285285956206a459d5283904a21a43e6528189a249fe40f927d917621623a1c70f0e8549ee40f88bb111149e62fc862ca4ef227432f45f38ad61bba2f8c5f10ad617ca465c5d30ddd227646588cd113105460a883c509411e063c0889ca4eb492445e527385f649c6197827ea4df07140e38338a4db1c341a986290e5949ae3c087a302211e9692f83828f071e0c3d2526990221fde46087f6a4cf0e741cf85069137226c3315265852e4982931c34116914986112834f0671497e9298810a4bb16bc1e6525b91721f4292cc38b071121de46b881987061e163c288188ecf1d9c43b85688fe7227c3f947f1919a1fc292bc4750935495632f871d1137226c929c8c1117d49460c8835d070e067c927c80f249b23343dd524b91aa1f0e43987c2a49323344655247870e0e2e46588cd101d0e261c5830d071115460c8852906ba06722a7c55109ae153a922c41d08a1) (ReplayFast.packedGroup 6 0x59e8348f39219a43941ca805d0bde43bc25581672172130610484c082cf439483490ef0956017403d8fe70be24ec487c84bf27be0b544178d15112e07dc3da8cab01c6059a2f7d06900ba008c3b490b90ba243bc3ce85ef0f1a43dc37b90f905aa4cb23c6c4ab072a4c2c268885910b6215c45d889711722294417878d0f620f5404780890ab2157c002868705fe05923cec5a50b4643749eb90f68ed308242e4931a8983172426083d185a24f22100c393103d02060408f3921e20f440c490cd21ca0804834876921de12ac03784051a4643723b4c2cf05a21da2100c79d020a01bc04d8019009a012486e901514ae43bc85c84ab0ba208041678a64a6f343742d285ec89431b7417b43d181023ce487884a107a11da69e390b8894306243b4449d893a13b4250481f89120104268885910ba22ec434881f116a0ecc2ad86c88ed34394834876921de12ac866840521ba01bc9bc90b905a2348a9bcc76921ca41a487784ab080a43742f3806f038608041678d23a71a2996094848902ca13443dcc7b9101a217a3b4d06921ca1da485c8a57a19a0b442e4806f072a1ece87784ab07aa20bc44b87b502ca04a49c647698ba2070c100906921ca43bc25587b314ca41a42e881c304020b3c3b447b38dba12fa3b4c06f072a062c090811b21de40547db8fe7095604a401c81650f661ed445d88970ed220bc9bc856307a90f46878808107a23ce21e6c39b079913069d783d487a3433487283d10ab2162487793cb217201c42f593090b9e43d487c82d3095213048348d23150205ec52b4d2380e2048c08e8fb71fce027c12d93270f9f03a49b9882c87a30f443ce473389fa13dc25c43d187a23edc86690e5072a055403787332172172416887cf080a43bc86e84ab007a0f5441588bb103e4e6487b85a30bd6173c17b84bf1a451f3e0938a6887a343348728395008e1f3c85c81230136101487790dd07a241a40c39015008212241d993d1903e22ec03893d087a301c41ca82d107a14dfe9a28fe68f9f1e74399d0e521de17440e18201059e1ccc86e839500de0f4625583d127191e760c490688e67174420293d887a3010424481290766059440e88b90f610206878808107a11cc61bf82908d970b54364455d85a207ca21fc39b00a610fa260c55d0ab61564258937f05aa09be41893db0d9103ae20b8456810303ac86682092172041426093f31f6e020487285d10386080416793a321ea4b24134826f27ca20c44148869117222d442b90ef0f3a43e425484d109a61b1c28587310e661b2a3cece3b1c6e0b9c1e993b5257503ae86680eb21c902460dd809086134ed414840eb89824ec487c80eb27aa42e2075c4c1276243e403281050386174410092c927e20b3c12a93e51fce20c4414882d10d222e445888030f12215c3ce8065061202341bf800301d643bc0cc84a90f9e06d29eac06305a64f549e453eb903e122445d885909a918662fa8618a7ab1f6c406883327d9130626093eb27a94fd609481648983130487253f3820e3f9c9f8c27125914fbe2bc857b00594fb603293288983019426090f927d642e49f69069273a01949f593bb21714fb61ca82db26fe4f249d7d3af10614fae03f93e78ba217ac2f885a5081110fe21f83caa787018404644c1a1ca4f9c85c806321de4f0c866806309814fa629b85068983023400284c1273a41a2260c06305a212ac0b287b5112e13029ddd329277620a29f3d0e50386173c0328201059e0bbc83493e7011a001487784ab02ca1ed444b882f27c94f9e0328791101a20cc9f2d3a321ea4f8e2e09326a72b4e543ed53e18d9a161a9efc065276d0f4e17382ed06710f4687883d307a14f5e03093d6a65b171499653dd917621e42b453db90d222d2412c037090e4e6434187758eea20929ecc5a50bdd4f5e01b939921f602229ead0b9041243329e9c00301d10f4e1e990cca65b01941ca84ab265a0f529e8c82b2651029e0278125014e0904068532d905220bc45c88970f121ed4044800502c90f4e8728065072a082485c81c30ba207fc9d1827104aa43d47f385c107a620a441688b911621e243ce80e900060222985c4832615171e0dd80630123171c996408f811e000404853cf872600dc1d9539b859e080298bd39b0c554c2e243848b21ba4c2c80a50fba62e207a71cc4d109a6059c285852906ba1b2e71c90fa8d8f1b2c2af86c69c7338e437d90f70cce1b2436385bf25a14f3601b939887a30f4487853cb8ba217aa9e4c1bb0b9207ca9e3c5d1278b070c100531b83760b4498d808e87a343941e890b900ca023c9e1c791101a20cc99443d1a1ca0194877808f0f22203441993b721f217440e183d120d20bbc10053b7872a171425483d4a7631be487d43d1872a12ac1e853a384e64b229a4c05d276e3ce403a807721ca41a485c934927460fa487753a3a76243bc1ca84ab27460f529dbd3b72783085486653b7a76e4efe20090eea77b0b4415693758fa24dd29dbd3b721ca16ec02e9397a72e02329ddc8b927731e2404653b7a1ca00cc80a90ef0b760e5402e935d110e22e441483d50956061483453b58496090419c53b3a50e20aa9d8c20b21994ebe43487d8a75b13dc22053ab8afa19429d4c013003a162c9d453a7849e4e9a9d4d0f30b1e093c86e93a7887e03529d2c58b0bc14e8e9cf85e0a743)) (q (ReplayFast.packedGroup 6 0x17b243dc063114921ce2d085ea90e30e6c9c743d180e20f42143c1b9050d21a638492e890cf1c3497a486583664a620a8c51d02a1066e0c8819a833f06440cf471f8e121c7a0ecc1b903b1075e0dc81d6875b0e4c1d643af87260eba1dac393076906860c881a0833b06440ce41f5837607d21eac39507a907c60dd81f08e6b1c2c39a473b8e161cea39bc70b0e6d1c6e384871a87af0e541eb471d8e121c7239cc70b0e71206e1fa92448f8b206c3e247a790361e9a41bc873106d21164398870901b21cc4224777901a1dda3cbc80d0f2d1e4640687908fcb21a43f2477390d21dca42ec86910b920c643488308f6f21a43db479590d21e52421c89f108520d644f88348fc3227c3f047a3913e1e8a2e5c8b70b951f7e45b87de90172304405476f91821dba420c8c1108120e646688388ff323343fc4863912e22ca404c8b1101121264588848900f22ec403479391761e4a3b2c8b90ec9172e44285ca8b3f220c2cf4569910215a2430c87f0ad120f643e8568907721ec2b444e990ce13a241cc86109d120de43284e89017218c2744415907a1052404c8390829201e41b84148fcb20ec20a431b90160c6a3bdc80906351dbe403831a84471f9411140458ef60112008c76f00211db63b680108ecb1d9400847738ee600423bbc77700214e7603593e2a73701c49e4533787d64f7a2cbc711266d07562cb81d4a65301c499452f383264bca395c70d0e554be610892f8a5af0e6c96b52df8e1e4b7a95bc39b256d41261cd90489d631744758427b80f609ea09ac195026919d638886748e831c3c3a047458e1e1d123a3c70f0e8d07fe0e181fe83fb070c0fe41e9838207a20f2c1c103c9079e0e081e687930e6c1e443cf87360f3a300c7130c011ca638687288e4f1c3439347258e1a1c92150c1c7054112061cf848083c707040f141a583260692396c70d0e590f2e1cd83ca878f0e6c1e342ef80fa0bba691c53d1a454e3603d93f0a5d70ddc97540db8e1e036a959c39b256549b6290926ca7170cbc19482f2a70700b42bc81fea53711d425c50e582d600b2834c3f5270513063b086990ebd02062608189010107ce2de81bb253607ca15dc2bb06710206834808100de439295fc07703864afa9c4c4ef08ad4dbe9cc927f09a94db608e8102a4cb194c2ee47d780da06ec9fa87d726dd20a61fa8828a48b010441450f98bf218aa21fc5ab087d43be1b992648fb720343ed455d84161572040c4c103160202866c4ed097142e620d8446a02b105c22347b58bf249122f7c5392599020680a808121ca16ec86690ef0bde42e4105938926d917be8728081219a43bc1f490150b760e5426081c300ee4e248348129095617bc1ea90f9105e175c44b87b527364fd29c4c18909814db683484ab26d94e162e985f90b0d4e0e02092f724f620a298ac20b27794a6e98a85e085df070c177929a8bdf0e542f75379a73e177a985c76b10553ce627e84c28983020479c93c109811ee63dc8164a5a314fc879c41708a1130679c8081277e130286ec48f1fcf21b4425c8c1109520a61c9858f27151e3e0cc81b4898343bc79c80810982128c2ec90e5081a0e542dd806507aa1e3c418882921ba21a445c888d0f1217849d2808d0b1243cc21f93849f6f0e547db478f806e1e3c97b4cab883a18aa097c12f0a0d130679c90cd21ca0194260906925a23f9a260cf3921ca019404085d9081a43bc26084ab21724c2c655827126f10ece1c983b2a6ff06ec0f9455d837616f42ae530b84aa02042dd83951e7201941ea882911721e24047808d020a00149c2938326160664071937ea6f309cc22a534986a20ce2996c10701154c2e082808127524d22968c791101a20cc04090f78b764c9a87ac033011943c607d802c9fcf4e740464fb789560f5271dc5bb274138e62fd8506911f1e4444785de9c6f223c3c84d238c9e4b3268ad3d3010d29962fa88798c8215a444988bb10f1295e1ec85ec912b01b49b647b38a4e4b42040d0cd21ca225452b8f3900ee42e42e481bb00e63f9c03a906900ba0e5487882d1010217342e790f521f2096c25887b28103439404083d921e243bc1ee937894af439404083eb21dd22961568090912b439404083d921de0fac1ee8f3921ba013442dc12701351ece3d981f488b3105c283445588aa13dc22c481f8b321234343409184120b4c3e88090900b03a43ccc8b90f311f3e45888948f671f6c406883307ad029e46688050635020604080a721e11ec6094848900820502136c26d06711e7629985568f1b19a437647698f9e4f8a053d0e5014e01dc85c85c9219a01d483482d1072a01743d944c18956130221dc66704dd059e2d085f90c5d058e3c8880d10664e4a053cf3921ca0174053807d217206148668209202a00cc9dd40a79e724334872805d0026007c00e8e3b1c6e41a40b38163020a43bc0c684090956169426090b900f64f9c7f381071f6e029c06880d30496093c1db843b02a60a8c3b490f927be0b544188829105e21a445c8897100622d442b87b51c720c123b4c5d10042008c37b83d3058a07f433882730c02161a260c395098117be25882d52711058e87290691e72433402e8021002600743b490b90ba243bc2559393105220bc45c88970f12215c3da808909a600149c2854302c605940928199059e03440da828103f9) (ReplayFast.packedGroup 6 0x20140348f9f00ca4e5c0829313005e00dc8eb92190cae10342385397a72e014c028804f23ae4434830923b0b8648d40348f9f00ca16dca1485c3246a163c40287cd283246aa9cbc45500d23e7c9cb8035221a091c9ac53798b6e4de29cbc5c3246a01a47cf8065247616dc4029396a73f015c9cf5431855650c2a19c59d076150c62cd81d68b871eb42e18fe3100a48ec0348f9f243247f4a17c5c100620434989542d829e0b1aa11c4190c01508614b82f4a57b10ac08f8a229a2b4af4183417d82fa05023ead3db0f11170e90c8805247601a47cf85c322b64e34801810b075e023c3c49305273a47f22e1c805247601a47cf80630b865084801810b04b607c43ea87d926e60be468a5421a356046405283af23fa48ec2e180691f3e018c4029327275e20cc85887db034601e40f88255020550762d291d6900b01a47cf941d0f5a20147f1805128452016a109235005e004c4029425a2b601a4a128f9ea72b4e540fa542990624c9a402c0691f3e4e34964900304aa017c04f8107011220143c4542180d250a47cf541da47650847f187ad2839509e1f5922aa83b47f40348f9f283a400ca13942ba46a50a610a91aaa84f01a47cf938d22b6509610491aaa83b00c4083941ca84301a47cf94212847443410791aaa83b017ca0e5421a356507e0348f9f042a48d4123937aa83b4e749888088a8374f6c8ad541980820aa40eb54178b6207a2a0ac29706e60bd2a09c4eb09794fa60668444a7b3053c92b53bd82de04d29bdc5a703cd4c9623a93e8a61712241d952f585524be495fd2bd06154ae625583e307a949069e281ff03d243bc0f340d58b6607a2034c06922b603542f284549e0716cc0f34f01895648aa543c24703cd01a60c490b123fa062c830922b0f5a035480180690b923edc255882f059a4fd416891aa90373edc25587718ee220ba3d8c129013e00e41ca930b1f6d1eb690c83afa4560f8c8fe41698a6e03aa06aca8700e604740b480d523ae264c91a804d013647f4915881b07b20624858806f09563edc41782cd27ea0b3c8d5820b2572456a06ad1ab0f620f640b480731e063c043d6910d00960ebc91a80d51036082c7f1915b257e09c42b581fb03ce07a48fe8297048a08fc19c82eb216201bc99393d924310ebe02587b107b24e342d3915b245647f490c81e70b92091c7f1842b075e2a1e0c59060875f0ebc992881c8f6305a408e80730136012c88691ab0f5b08441019235271a456a0bec7ad0f9505a608e80732456062c8308169246a264c8eb804102fa012c886859d23560aa40eb87cb0f5a1ec497a417d823a01cc04d83d902f9264e0268405013505a60c4881b2456062c830906923ae01cc08e804d013647f41ca83d901aa3f8c01c90b1097e04a47db806f09562a1c415882f1326456c3b582cd04e202740b4417d82fa48d49c6915b23fa48ac543c5c90312062c8d590b1277a41820bec17d103716d42de92bf22b505f606a924124310356a099219150e0294023811d00e6026c1ec80d5221a164440d91d7073648ac8fe85bb0bbe221c98293db1f6e456c85881c304e205f40fd481b81aa44340398047023a026c1ec941324322a1c40d937b22b616d495f40d580e6011c08e809b07b2504c90c80a5048e03540f3856b07724afc8eb881b22b5504e0528047023a504c886824701a1504e10891aaa6f7010c2c885df11124a1c95583b125fe108c118937aa64b4c147db92f5831242c2543c0730cae48ec13c8117268a06a4992481b8b7a206c543925490372224443928724b648ac40d9061030e46ac2ae90b0a4833f8c4608a878cae48ec92083912649112e2de820d03e1111622284ef08950ebe02083ae95032a0454384c514f5212694b841709d61142238c5bb07ca4c9c41693051092221c23848a584fa22920bec02d02fa040a0b4c1fb02060b3c0cc816891834bd44605411872206d27dbc06f1f6d503e3458586a81b199c9cc86c910c6208aa05c86b0a9550262a5880b10d9501e14b82c2a80b175c0ff5403853e165aa00c4f509fa115a9ffc4fb0a0a114a24ac495079d4ff62ba862aa7f714fc0d253f98b9a21ca97dc42925f50ebe24483aea7ef168c2e786f70bd54fce20b8440a7e30e4488453eda54620ba9f3d3b709524f9a9f5c58b0cb217729f3c82f2546134a2aec06d0ab94f969f5881a8faf0b6c25687d6a7c7145c24c53df82b21daa9bcd3270cae4de29edd305265149fe93f83aca7b34ecc46053d78b1e07ca9eac1490269230601e88c0a77f16641d9447188e2177c21193bea7a70dd40d253a9a75203a29e4c04d278316941e553bf8b120f2a9dec4ab11294ec641782cd27e94ebe1689244815302a4069478d8b9e1bdc3c653a9a6e61db22f2c0771161178e2f285590bc54e9603b809aa74316ac80a539f892a49729c7c18b09354df62a081a4a6c3106c0574e359c6638d4283527386e649ca833d06705b6435a98dc5a10bd94bd693d9254a5d349542c7804111124a1c1d95299a49a067292ac58f0bbd491699488cda75e4e6a460c42b25f522ee38386690e0922ce4599328917316ac1e548b789ea13f422948b390661f6c0f848b184e622962ea81fe912f13ac44b489f8a661aba44bc4ef08a520961fb8824910b0fb49be488384124c6a440c70924a90246031809090ff0d1c9b0487d8b9a))) (q (q (ReplayFast.packedGroup 6 0x533645894cca9a3535c6f494d1271a39a2a68ce4529a2536c6e0820529a55346a6d94d11b81534ea6d8dc100c600c408694d301155376102808aa9b7535c6f4850509f64db4a6cc27908a1535e28284fb29ab037422954d38f124c149948ebaa9a30ff476f4e8b84123a2aa67c52f033d4db60cb819300e64db2a66c50509f61142a65c7eb102953260c981b4a85f0f9ca1748839cd2388475d8e8b1d9e17241f38882a98f17e419583310b424fe498e86d105e9531636a84b8a00712ac80154c38ae215cc01654c189f613cc280818b031212646fc84bb1c2a39dc73d8e83091252fe25589e8a97b05ec36e82f4a97706540cb839b009a00b2a5cc74b0e5152de3458674a61714bc98548ef82f60632476c8ef098a23b2095c031025552d603283d4a96717e498e53518bf21d1a2c1c195032e160c9a854b180ca083c04653ef832a065c9f748258b3220925ffc2d317fd52be2549002a95b4c1c1d84daf9b5e01640268da29b5f36bc0258e2ea95714a4a4c54a986ba0e12433c51f06a2219aa53c4a90ee24eda534c4cb14d152961cf84baa94716ac2d48496a86f143ca1b481386b20b741c287fb102517fe38985ff0a0d52861dd840ea93f11d424c549d8d261a942c347a78f4e21d2a4dc4fd09ee12f2a4cc19f047b1eec2a54239847a0c3c11c5497a49249341b5946d033e525631a80dd08b53ce629b8f3908b5524e23a94918a6e4da425d86b702aa4daaa47c41708914dde9bb82c2a91b1764381548b8b5218b42be86b2a9130deca43c6d50a721d12a42c6d51a4551be374946e8343055406e81a0a9071d5494454818f0a13a2a3fc5350ea251f61bd8746a8f7234439b547987161cdaa3bc5d703f904d623e8134a8eb0d3494454638a5e0dac3609462a8e701ec0fd54718c7651b2a37c17b05e951b61b5852f0e7151ae20f80aea8d3118c93b54678b5a079a9d5c5772755519628a871ca8c7057c39d924b0341518629e92dea8bf16b40f2545d8dae1d123fac7c30fe9516e21a84df0a8d516610e823a90d3145443454578eaa515634d8728a8a7180c3965451883e03bc057544f83ee4d4aa26c77310c1512e1af8736a8930c0c45f544788ce197aa1fc3450cfe1c6aa0dc51b06a614d43a6837725121d143a3861f28350326064943ea88b0c0c1c154438bc60bdaa20c63b0e7150fe061802ca87b0a5c163543b89ee111aa1cc5ab079950de1c1942ba4be1c72a14c49b09fa111a90cd21908614cfe99f8736a84f053c24d54258ff61efaa0fc5af079550762ea81fca837174c96c53bfa4921ce29ddc47902694ee623a84ba85bf07b416f53af8c7649da9c3c179097d456e2b7915a9103119c4405349918e21142a35277a4ee1ce2988d35f046d1dee14a81ed0ef61fcc130530b86d61cdc925819ea5ef11d424b52f189be10d2940c83711a948d6360873690a3214446a5219901a231a8fec5b103c9475e4628843086946ae2d486ad22b715f4315510d82aa1adc17a50b18b4e0792830c0b701c6067c9788f318f461f02796d0611e6201c40378f2c9e6341847a5806d1e614186030806300ca41d2801c06307d61724046931107a93f8e24484d525460104411930a9f3f12240209281076522962d387ad8096079a238d43105563452225c04328624a0c9cc41f18b9207c2143c6b10d560a5c9a440e78b2200d43c587892556496c14381d708960d0c10e80e6825750a404640e78b7a018c225937f052a0d8413280698fe61dea019c7ad00d23e7c019910d006a11c407385e322b6018c45293b9025647f23e8c5350e8904ae3d69002806701a47cf8033284e47f2019d1fd00d23e7c0959061006611c407385e322b6018c45293ba87a312349df412b88e20f440348f9f01ce178c8ad8063114a1f4409590030f123f8c046500388e2039c2f1941a9fc700dc01891d71fc6029495a43d181ce01e48fe80691f3e0f4491a83ed0fa311c407385e322b642c445293af23550f4623880e70bc6456c8fe80792162004c45285a703d20a8c8d583d105a21f42452c0e708e250942f1c07b11490ebe2de92f681cf0ebc0739424875f400c0348f9f2432042c1d785e30f124c14073915b24320ebc9c353df80a2079a9cbc80f070d4e1e99491fca65b120c989c5b3272d1f263e481d6a477004c0f4522b8cda0a82780c5b300b24902402c0550b620b040f44799909e12ca2f1c069011e3e7a2b1c5b300b20f3a073d0030bc611c413985d503fe01f400980691f3e50ac8fe8395216201a47cf805f245646ac107910d283e3f8c018809f020e02243c58789260a1e64993939301ce158c9ef45e388e2175480185e3246a4e8c03e91fd216248ac4028789260a47f40348f9f2006017c7809392a45701a47cf83d907c250742f645e3a00601a47cf85e3245620160348f9f00be170c7f18805221a00d4046480580d23e7c123805103ce16cc9c391d68bc701a47cf900300be1e2498291fd07da43da2e1c03100be4cb2238c47105f2223498985c3246a201491d85e30cae4862a1ac11f28330e441474471a62611c47f1880500d23e7ca0c94298012023aa0cd31300d23e7c2388fe300622014046539780b20f32447c0310b6e043432b888f01154c4e0348f9f0b8648ac91a44718b8648d40348f9f08e248ae200922a82fb05f40eb4471a3fa48ec2e192350b6e) (ReplayFast.packedGroup 6 0x14454354e1876e4fcaa6fc15f29b714b40ce489b8c1a119c44d9464a9b313f422054658c1a5192a6bc3b729a7053c24e54d18d6e1c0aa66c29702e60bd2a63c63504c1530e1db849ca983161ca5881f905e552fe1978252a977094c112828ea9631b4436d8586a94b14dc22b506186ce4182a37c369275d38ee1ed8e3a8f671c2c3d95437868250daa33c3eb29611da60358768a6f30f949bc48c187e223029f2c3f527c938361fa8e0ca8830da4a204f01882e3c02713c5b71c4d510e1bb946e875f082c1d752b980de4ae29d3c053274d088e0de822290130e5c4044807872e201a20ac39708291f961cb87e4a57b14bc95e523586ca48d2a1fc53301d550ce2998ece9ccb0d447324e618a7a3982a13c51920294f86021943283e301c40f853d78a2650fa9e6c3f727990f4602083d0a793174443950038a7e400a24ac5af09293c0e02c8f02a74310149e4538586e24b7c9c28744a6fb0dac92692490a5e4af40ce932b8d6e055425e53178a1a118c2a6530391924bc63c286a2a57b0dac39b52358a5648d295ac53506ee1d12932c52f249a49240ce82d50e6d400e1bc810103493e7e293854a9e631a8424d4f01a742110a778d4851dbf1d8c9464ecf8a32155a16bd2490e721cd427182d7014d3aee18083889d4f15041be874902e6510c21e4ea3833e3cc40894e8f882e148431484469d17152c743d2cf0e6d39fe2a0837d0e8939ee27584f51cef1a84a134e6982e60dd41784e658d361c9a730c6490da61d0272dc5a704a51e8636a87008f3f04443cf87a1249a2104978819e9caf18a43954e418c86161a71ec787033d38be36993e0887b0df49be4439887210f42834e2b806a1644442449580ae1252713c58b24c938562eb93c49c23147420b93249c1b082c9eb4df980ee175c7804df58b524c5a0f2c6370d85018e03182490b5a0c8c1988d13058e07920f9c2d103e537c634c87289bcb01e40c14dcd88562afa6acc59d1ab136be0c484bc9b5701cc22948b380e222ca6acc0431ab1369e021859d25fd368e011932a9ab30ec494192fe9167172445949c3a5221c724dcc8530e39094602882508a0b018c4dc85051386063c40f49c38a0a220c02a89c30b42092444189e700a235642ba93030c5d35662d0824903ca220c4f380510bd61a6c98186308a0b141427d94d308ae17444588273004601f4a6381fc9a27015444149e780b2220a4e1c18f06460cc440f82c7049242c24dcc9b900c510fe03d843e9373063c4e18829937220a44f349b99b5626e46de49c3831e220c4e08013299927064e08dbd1b4e082c6d5481f9a26368c6d382031b551dd63ba881e938327044e14d139a26083c1048e269a27394c1028e2a93cf3a1c1098e2a9053085441449c39d0e083472949c1842a082473249b9842208546d148299b7a083c72047b18ba24c6a21fc197032609c408142518b5a09440f3418f8312062c41489b9087e344c20287b100ee063a3d8c4fb0a0212ec195833105e2279c3d882d10406270c6ac84ab012a27026acc50509f613cc2808de91c69270e6f48e3c938306540cb89c1138600b23d8c50109e612640ca81971bea398472d87b11cad344e4dc85a10a0a13ec093809b00e621f422d49e79c22080c6f48e0c887f279c21f8127274910fe7298127087d279e7418df91c2a065427d84f30a02065c20284991cee12ec73d87b1891212ac4f489e7012a00b221fce1500da06ec7418df909f6140404d80731bca12ec73d84ab0b92344c21f8e7f1b9a0f8c3d84d139d0637e42798501093239dc24483dd1ab126e60268d13137238546fc8e771ca63a0c0368489012e4c6c73d85cf07ba529c7494d138b42174404b85ec93731404279804d09320c8c198804b058601fc28284fb06560bc44dc8e3d1c1a37c47138daf09120b4404b8d1307ba38d24dcc50109e612641018df51cae0aa47178e60905326e402588291c0238ce7438e4104063992700ce010422082c7134e019c56081c7294829809601347008e331c2a37e474185e51d1e16dc0268e77005e20a41fa881d260a3edc73d4e33809601fc1088e0d1be236bc2c78e3d07ea3e7c2558e329c030c8c19882c31c023a1c72082a91d463804279850109323b6c717c489161126e60ca832309e60cc428081971c5e38047438de90586390410182a91cca070c03b94bb005a3a8c24c8edb091226e2722c407013538be0ca81971bd238bc10882071ca6070c03b94bb298200b2717c505032a13ec2798501032e38346f88e2b0416389c0e18077297600b424c8e2f294a38f424494bf1c69388613884569bd3012c4414dd7824e0a426e0c5a10c5d367e0ca81972985223e0ca81970afe160401648838492519a031c0631d9d05f62cd82b102f9063e28284fb271a4e8c22d408b808e026a031c50509f6114c0318dd70232022c72280e700e6370403d8e69040a3aec0318dd70232039c0398dc10116391401a80791c42400c76f40e78a0a13ec0cb819329b2040a045c0631bae091c028850509e6065c06c8f030881018ea6b8de900c6534c7344063a9b63704745808b29b6370408694d71bd2141427980b1088e06540cb8063256a4af4753406380c607ac03c88828117536c6e08031021a535c6cf818f1c8a534477883ff04261644a6f8e6900c6223c073808aa9bf535c6f494d380f6)) (q (ReplayFast.packedGroup 6 0x17ac98485cf0e851efe29e87be979f173c37747fb80e6026c00a81028f7f0d8c0cd87c10f7e1fcc3fd82672a8618d4ac24bc1872255b24bacbb11931133eadd956d07222b142678af71bc62c84a438fc112ea057c5b34975a90e54644ba897717ae14f472087450ada5544a77814f03162f045e78085098e3d3a817c63528c13f061b08aa901c6066c3e087bf0fe61fec13395430c6a1adc3a14de383da2c82267cde3094656f457b834f1762492c83f8e75225239cc8a882d522d2133c0c595b72b5d133e7398e75069e0a8c81795ad0252091c11f8fc1067200e415c91670916050493e84ceab7b0624ade924b15ed56f67ad95af048e37967e0810d2289378e6f18cc51762492c83f91291ce60b548b48de52b5e1e3415b818c9bcb39cc73a834f031656b411f833905360ae437985cf0e0d378e0c48de49bc3378c6f083389bcb0d3c662924b1eb639d4ad78e73048e08fc7e08339020e0a646f28fee9c8314f47308e410e8d492e0f68bb0998b326465d8cc517463116296836b246a057cabb4bb19a4a2ec46948bf786ce492a5c7cbf7188230545c78c4506c2492a3c6c34f2b7a0ce411f82c52b5e1e3410582091f3956f66e582091ce956ee0d4956cab7315bc2f555b7847e56d615b8338ab6740bc863913322a216747f153858cd24e12ad8c6770e0556be8948f5b041e431aad6d129218e0b2410886f722ad56ae0fd947300fa4feaad4d5672961569e14b86d705e556962e993ab0ddd55b60318b328e771adc39d555981c653fc31d95590f81366e07183631b3655b43e087f304ce18d4aa7556d81c653a40cf8d8f0a4655b2aa9c34f0672554c0a59330ab475074a3b8742ab4301dca02559f80ee4f12abcd5791ed95676a1282e2ab370f642f0406386fe018a925c63b29fe492ca365591890e45d2abec52b288155d645b84baaad751dc0fd807d097d43be7a282071f39310e14b956721de1c44ac842d79886349a0d2c3410e35018e0d2806305ae514c1af8105070e203c92692492ad62c8414b83732ae90b5ea29835f070e0b5c4078297249a1fc45b88af715be53fc31d821d155209840f58e6885af514c1af870b070e203c3f88b7115ee2b7c590863b043a0b5aa29c33f15bd018eaab957d16e61a6c1a8870d034a566c14b90ef058a13cca298062ab3704145908ac51d76203cab5d2492ad5566635b959782aa12faacac52f1551564e0c29002ab230a5c87783730e265302ac7c6b7097d5636350958b829e0b22ac4c6350e7552fe1a794bf058555e6a7c9128a6cb059c38353518e964a323d5c74b0dae4d9439441a596ee55f41a88b730d361eacabc81050e96399439484eb09e61484ac49351028a052c0da80db06fa06942fc926f2a4e15c4317535185920b1c2d6832726a218baac4d57d16e61a6c1a8874b0e5213cc73287ab2af20414312861f036a036c73f837d0ba61b3493789490b0d35b62338d6cab0f08b4a875509aa1212ea3cfc4670a221e7aac2c6b70e91560e20e86430c0156067fa9473225155fe2969250aafb1eac5ba557b8d4e530aabcc70f0e1a3672621cc4303da330aab5d23516ce55cc0da47ab820a55ac1484143874610ca09fc7ab0286001409f5577a4960672abad537155214bc886d2bd221a0672ab8c4ed09fa1122ab7ce69036955b636a8744aa1b071ca86556b820a555ca9c95712aae04140da834106be0e1c40892532ad655041a783792ade0b1c0a289452ad955be1a0837906be0e1c40892532ad655040e3956eaacb0d7cab2557382ea400aab8cb77020a55c40da543b89d650eaab8d5572a23193ca88556f853255b61af8387101e49245908949246a2d9ca9392f2aad7545c5b955698e2608a419c5567869e077434f82c4a9ff14bca7f42d785ae0982ab2c8bd119220669328818aac70d04a9a55618d6e5232872c17121c9557e039809aaabb1b5ca91555b8c1e087411b55598fe6099aa95d52b197d555e082828eaaab062c1645553869e0ce416181db266155460ee869f0591553e29e8746a4d749ac3e0552781fa549aaa6c3812a97493c0ce554995ee038c55455478526029aaa2d4ed1dbd43c61b3819e81ff03fc8785261832a0a64930554384be0c6417154efa9de38baaa0c1db02960b22a74c0e306ce53a2a4fc3b7293d54fe03e81feaa7b1aac163553b8dae1c12a9cc1b52a6f05cc80154f78a3a53daa9ad24f070d54ce16495319e061272a97d4d716b954b61ad835d174554ae0718bdcaa5339fc0da552781f200b2a92c5e90d3e1c0aa91c53d0e89548614d86748eeb1dd41e8551f8536547616282c72a3701540f3551985361a3c96955178cee1a8438d851316b9545638e9513a9ca2322a88c37b29ea0894080900305de09fa2f7c6d50bdd53be34f94eeaa1f1074300550d853200b20d2c541030a0692a85c51d076e5366a6c84968dc31b9c370550989fa1142a83c35d06b22ec2a82c05126f5540e03d93c4aa0314545a854ff81c6067a5efccc101c62f7aa7ec33924de08a42c354fb873a1142337c66f0b0d53e603b81faa9ef0edc22054f58a820df43a4483d8d0e22a441e54f38c96161a370c6e10b0d538628e94e0a9e311dc24b54ef8e0e1c042f48e2ea9db1b5c69154eb86b21e92a74c52d033d539e322942290ff0d04434887f11920c54a72c785070d538e1ba8338950f) (q (ReplayFast.packedGroup 6 0x11c04d858324de0ce4336922b0266009401580d3252618cc59081ed07b239041dc95b28b0714046cf93390b064a4c35954f98d3a161a378c70f003e48ac9da850109f6207c70087450e8e062433485d309761bc437b8e32a9e704145c7897515ee53cc0f69473268a01ccad754f380c625d457b81ed1bc207ec95b80e31fd6533e17f8b0c9bc325d4031801f24563784a7c947703fa2ec6a0e807d0ba22ec27e3c063020a07042d89417002a006c00b8013020648ac7e34de183da4adc0718de0a56f2eb417f9128a4cb20a419c4fc783f6018c7e3870f067213ec3a286691c821ab27e3cfc7171d365e6618d9d06d2365a7e3c97515ee07b4aa48de09b2f330c16b8d9d17c255646cb46898136063200cc0270032034a27bc4f708851a16ae3880e8ab71a242ad86849f870cfc11b4fb58c8a53ca031c0632ad93eae7fd8fd7020e3e22031d5a92a2e018c787c74f251937a6014801b01a13666297836b0339360e1a886a70a3e1cb26b9c2092b5d34a61b59264991f062caef479f808e4e92087c36b299d018e5b980630352545c1a8869b0eae3994394951d10ce13ac2778521052e37a4087879f17c6323c6cc8d291b0635cc1b195f52b9d1e7e03195170eae0d4434d87290a42576408280d72a3a3994433871505461e7c7e38f0f039200d42cd82c902964adc7e28fc307ee4e64243882311521a22787c0631f6a3c0c15b8fc31f5612345ae479f8352545c3ab806306a21a6c39485212bb21e7c031951706a21a6c39485212bb2547414c8297038e13bc2758e650c0656a4ac487eb0472072410782c91332052c07f95f28f3f545c1a8869b0e52148427784eb1cca180c43380631736322c63f8c7706d657d43cf410f80c6545c1a8869b0e521484aec810501ae2ddc0878f0e9bd3062c6f482c8821f018ca8b83510d361ca429095d909de13ac732810f2b13234c3e08b2115520d9429794cf033a037416a958908b5043e3d1810f2beb0374af9d36508ad577eaf0804b0585545e5ba95df2b5254dca8b4f5b84163d6a136c1930e1e09b406d55df820a06d41c8951706922aa45b995a906e60a5c031951d2be656a41b980632bbe2b7aa8ed51d058a169c38355f3ab4e57c61398082abdf150408095ab882e193c22b552f86b20e02a8bd56d2a5e0e440d4951716e5563e2d385a30591545e5ba95a9251a2aa4ad58b2116ee0d942978ac5010a2d0ca8b924d2492067491a92bd02aa563c5b3552faada2dccad48391251a2dd45bb8b2103522aa41b183910a5e54bcad595ef249a4924932819d257a3db435b82db0e0a44a49e3c077278d57be44c8b71158a2d0c30785db08da198aa97cb2115520d8c1ec95ab2a2e49349249265299e4af48cf80e127ce4612a8bc347117a2dc4a8b88690c1e2d44a97871caaeb14dcaba55ed8afa15d43785293876e4a4aaf5c5a90c5957a62eb86f090ef21dc39c55e7845651aaaf2c5390e91578ea1282dcabc30b0cae681e68d1f0a5c34f868f2981577e1a382972a2e22f48868b768c9b191c3268586abbb11d428e83b7092d54be289952eabb74924a3642d986ca14bc95e82d9033952e61a8869b297157669a58adeabaf19a42f986aa90a3214425955d588fa141aae9c38b2ba30cfc1c355cf8c22573aa63c1eb298d573e05b879ea7bf57349ef82c2a21b14bc1b5910cab9321a49af95c8a21b4934924910ca8bb0ddca2e55cd858616c416354e3852e538aae5c63525bd0c6e3e1831aab9302dc30b8238ab53018cad455c7a4924af2ae2c1eb05e5570e1af8386ab83087411a55bf80a64d62adec6d705e956ee9a2801326b156e61b4863b04c956de29f80eaab5b175c37752d5a5aa0232ad5c06315bd56a6082828aab0b0d9c1b48be2aaef02145a1555383da56ba7a8cf471e6608447a8554389fe13c424c552ba65246129f7c64327dd54663338774a89f05dca2755098baa1942a77c53d0e8e1d1432186e0a7df1924a4e5389aad21942964c5cf2b721bba70ac4bf00ee385293ec63528d9018e031956ca4972bdc5fb8aa8a48711ec367868f2a4145a620b8bd6a1df062425f4063871a018a83fc64f04fd133e1b5852f2aee51b2031c06316660a042675001852e0bc27e0c3a323813776a9393fa9b9313ac9c44caf869e3722655c4530d5e32aa5efc89b195d2f5e29b8450938343bc7ad478d8a6e5422267d56d099e070c4e08297158a56ec1c88bd705ea175c0ff802300f601dc14b834f0f1a2f7c2f58dc983ba168c1624bdf8f1a0a5c1a78ddd0dee55a41628247105337246f5478d852e0d3c41495691bba2f7c3c64ddd852e56a2414c829048e1e346e4cdc9020e37725ebd56d0722133c4e08ac5052e01f496481ff03122f5a78dce9b1df608447274bd7869e061416181db047e4fbc19c8e9b1df608546e54bc18bae01ec0ff49c1899e55b40fe941d28ee53e40fd94730ba201f44e08f1b17821d0c5d8cbb11e7233125d8c78d176254ac0718be31e7218ec5eb86c124853c6e5c783910e852706ad584ce8f1b3c6c80082151fe9133eab684cf158a3f041c8829705e20bcc1a7817702da05ec0c48185058e0b0c33481dd03b608fc3c6870f1932270419c478d8dda15e49f795530f1a3a6a7e0c29705e6559c178834f0312061416382c30dee07044e09569129252c26f1c1ed2251133e2678b729933) (ReplayFast.packedGroup 6 0x644d8c9bb05fe27124cbc16b0d9a1adc1b0834b06e22b14050818f1cae521c031810512ee00620c7c6250d2e1c9a00cc34b06e21c3c00c8e41038a49bc0c7825292ef25dc4dd89b1138a27b41b389968033006465f80291c8153fe2fb816a932f0a544cb4131826253ce33882a0a9bf0a541b18996a6970644554524b8a3e125a915c4ed26d135ce2d486b299170d0417e93d724be22fa3bdc6a1285905ae5bb8063161a322c08281b5020a322ca648361249608941bc934b0e1a0d4c19c8d732a6e018c801877b02d648ac8db4d73991635cc562534b80d254dc925cc8b2aad35ce1818b3299170d8414081a924962dc2398c36929fd1b6e62081cb19150d861b081050e610d861b08b7316662b7c5628063039602841a694cf0db6436417f8b208db72b140e58063069a533c726870d020a0db414590d924de35cc9a589490db5533e8fe945f0e4d35ce1a6836d0e1a39347dc926f01ae37a436dc6db118606240fc8d731e8902860508ac48db70d3436d88c303f20bdaa12c34d198102ce10f80b30475503e29b937ca70b12b40ce52fd849e0a3295bc33d070d4a4e1a0871ca4d31b3c23d84b8a05f0e8c8b64fef843a0d0c3b7471f868a1c7a7e3c6d9097d2ec606e8bb09d4f1fa43b782a5046d3a5e3de87c10ede1fcc14995c504bd395e1a98e569ca30d4c34587289be3493ca974de386a60ce2358c5af0d6137862d6862a850f16bc1434d9f818e094a013c0270042040a6cec3770a7a342432187489b371d2c5b94d978c3e18943704d8f8daa4e42687c6d70e91342629e85870dc219243a44d058dd24e42339c67308fa0a8267fc29f05e521de1af887690270a5417e8812999f009400b80d2998b1a6493642b5852a0bf415a4cc382e64fea660c51f1be132fe02380d2997715ac3284cb7853a0bd264ace2f118b14844624be1809e011c0c64bdf882e09cc22b4bb182aa1adc31a92728db71b6c4614bad8cd21bba4ccc60328e9231631186970e49230e290872b0e521874311940e90e31a6439247eba49e10f23efc43d16cd1e563a987448bef0ddcaae459784f20a322c1c75325190d5636b8ea6814306a405042678b4e07a2126c29f0d1a165a050c39101422dd210dc26927150286126806906da0a041c7928d00d2018c5548361068a2dc456f8b770c1e072c297836b16e6099c11c823704360d542c1810f26161ef435b92530141160e28280dd020e042493b863504fe07ac1e980a111861f7c10c85d90e09028605092fc86ab3c14a2f8e4e84cf1f9c3f59249118a4af497e86b70141098e02581e8849b06a41c8806906da2bdc5b88aa917ee2ddcaae8b7283f7099c18a8262817f1b740bd84be814319dc3804069958a01a419d8063020a26640fd81b502660d540508d271aa60d641c0880f249254446ce92352ae6363a050cb210e1201a403181fb06aa08c40998105036a266412a832506460cec18e831f276a09341228583052a2ccc5b88359070a203c408925328ca21c474b8fcb235a4364053803b014202fc2fb87950445160e03195110b052e3e2d186b2933307ecaab49758a7e4e420fec69d0e0d07ee1c7806983f604140da81fd00d20a44438d5110ebd10f61b194de83fb555c0fdc39100d32b145ba81fd020a0a4403181fd026604140da81fb00d209b443891b70ef6333a136c37904da036c73f82790ce210f40b582a090e304140da8063236e160c3bdc10120063fd40c481851eda410c08382b11f96091c86c458399b234241a083590702203c9249573246a33fa16bc5cf0de507f60fd828100d20b5c1b0806316e61c1c858877a83f72c8457b81ed0b06018c0999129026607f40fd85d10ad6004c0f490d92af21efe10991a481ab016406a458396ea2c84034887103521efc4ba8295071a160cad18de319822e8ca4383630e0232ec35b899782be14b417094250339160e1a2867f0b0607b4abc912900fe51dc0fe9473176207ea2c1c063196e330465f8583198a3a6438385d91c222f7a4bac1a900c632540f68bad01c65602438c069236e1efe03182ff035232545d68d0503da038c1c68be1290e33fc0af87be80d32b14590806300d247f443842b5870249a415a487186c20bfc3bdcadf0de3072c86c436180c62c3216bcb2100c6533a034c10500d206d416b8ac500c604cc1bc822503263a6c19c922b0262400a16bcac500c601a416b806302662bdc6f18b2085af51dc0fe85d10aee15ac38286ac826704cc66783031a1d04ce17f830119b101a614081a9071a04cc562821b00d2568c1b082d719850d8657b8b21047e08a411381c5043604140f683610156040c29e87450e8e19a432488711b46168c7a8840b2aed0d860f683610e121bc41a282ff1ca240bc3bd46f183da018c5d680e31fdd01a66cb897515ee56140f68aa90e1206440718be104be0d1414a806882670e347e3813304a616a4378899713322e3c29e93850e891bc62d4860300c61414378870f24de0ce4336922b0d5a00ac72046f180c604144ba86f103f62bdc0f692b701c62f8417f8e551fd60ce4081802524552f860318d0917ee340a378c97500c6007c91583390b0637840f6807328e656ba2c1cc9505fe3a6a099cac51f8e53ccad180630de204cc57b42d79a4e0b5c6cd8be0826753ccad181332aa62c82099c10529e6568c38780630316))))) (q (q (q (ReplayFast.packedGroup 6 0x50c4624d283076930f626584c9186e596c61e4c298366598461485152cce308461b8c4108ba59ac2648c3d03521b5423a964117224a74624566bacce30846148c4108ba4832b33cc290c1a0dfcb07d23f235a443c8ec82ab008630ae95f943098535984b2b8c1b185a30ac613960f08d2599c2648c2903521b5423a964117164a746195667985a306c615846924195986b309667183630b4615966988d2132c9065667acce1834b31d22d090e4762b30d6612cc6599e6108c410746599626591d2acc7183491f5661983630ac2659232a53b125c275929cacbf4c842ad565d8dee168437c965715954eb628c93ad0aad596e28e92f6acb343b41ee90e2acaf0d3439354a38a2e495a71cd4a30c561c4c71c542d852e50b2a15c3410c1e50acae856558d36587ab28c65f2c1b1e0443749ed8e9627b2348c691141d582666c8816aac311d49be83b703121022348c6910a16281cb0696090d3249b4ab088672ca15586b0696090a16281c34c926d13f25094500833f0d22135c3a58a0d14260d7cb2a8603070e203c40a92490f02512cab08662acab1a649368d832ca150963ab9424aca70dec3a1565193fa27e44fb89c5938a593e0e580808d231a442858a072c1228342348a03076e579c50744518c9214f422855e78bce101aa78d30b13e91a462858a072c1a58242848691140611a4506469191b6237c1db93f30c4618742c3869129e1508e30e9422aaf7053cabd4e2b842638aaa33c03528cd063e1a9818e8f3f048c3cf53478dea4d1aa73c22d29cd5406287950081f703ecaf355878c8e561ab26c0350101525e29794969387143c4e1564b877e4f540165649969e13145a653bf8a4e4efc2a556479ee60fc47c95645858a4e7c1615643868e1c6aa98c14f0d4254c4ac656418a4e14a45ca563f863a0bd2ab2d56510d127a64348ad493af27a44ee84c513ad58f60ed82c293d3132426589e8a707070c9c153bd828a4ef2b1dc50d157d58e629385290a4a2f6ab1bc4f908a558d62d783cea933038ca4c56338a4e14a450e5631992e329c6228ca2a1e3038c878562f81c62ad29bec5370975034600e801301a14a769be929cac5b1eec2a6562b8a865042b14c35d2ba1589e02983caac4b0bbc25c422f845e1802b11cc35183a131460f4c358996132461a4c3b984a132c61d562189fa13bc24d561f86a21cb2a7fd4ff11a93a1e743854ca77f4efc435561d8a4e512a661c3751985586e193831d05895866293835f067e4b92b0bc52706be4b92b0ad3630a9d584e1af87b2ac2313e42818450ac1f143c2868c30ac1b143c5084149802e0a640a495e0ac170dac5fe53d588f24f52b04c50d1409581e1fc91c0a9c7064ca715605a626091c2224d398a1a142c69c56038682570a9dec47d277958061ad95d0abff0cfcae155fd8a1a142c53655fb82f64002225c3f708954b5e95983c725ae16bc16455f98b46169c16255f78b4a0f3299fc50f0a16351a171c365267e0b8aafac19f249e5742af9c35f25dd57661ac8bd89b2714342858b4c9b17364c2628d8aab9f0d44a4e872ca9f313aca7c4e8b8a4e3a2aae3c521088157160aa823cab670c9c16540cb819600b2ad4c29706ee0bc29eac29927a91eb62878aca8b5b16b43d653bd85324ef2ad1c35d070d5626287850d16ad5616287850d14e90b0678184990582125aac0c0150026040aabcc34f058d53f61a794fcaaef143c2858b62aadb2dac21e8b24aabb478490183ed1f1155662d583c6aaa70cfc1a08ae4aa93057c11e553d8096026a3ddc7bb033908f6294823d033942f605b8aa29ec7012caaf4f518a4a152a79ec06d03e53cd679e8f631e6a081c1098f509ec73cf410a820b1ea13cd679a820d21653cf679e8f630406083c7a84f63a23e08147b14f3da1a242f41048f3caa53068c0c6552382960514a934321865e0c84165551d82ea12eaa8bcca3087a325aa89c50f0a1a3502a7fc8450a99497e92f838894d329a453d54f989de11425ecc3412a2606925e9cbd9098a2f4aa4cc36729552e7e1ad86a32ba22e7a9b1c8750f0a0e22933c52906ba52628c6c2c70cd2368eae6953c99b321142a74c998a4a12ca64ac4ed0ce9305e00f801302a5066e1b3819103351a3634694f8982b105c06692c69813115c28384770c9921c628f887093db398429e89ed0c3a4b6a5f1c35f06ba2f8a4f6c8c3192a0c743a249c59e06517c9b18444933313cc4cc850493770e3419c49b1a61217348c64997a88249d4a3242dd835e25da0cdd24d0ff2029c0cd825705b925de00c8a0a8dff49d438e41f7839633620bbc17703ee0bda337c2e7254d0d862d085a90dfd0ba61a0925084f70dc4a91406984f60f4a013c02700d2161a150c46d241a47241fb8f9084db041c7ed41338266305460482fd182d04c6174813082d7169c64c4025804a007c08140a1a4ce19bc283401980322dca034cda30052040a00cc16b020a0064a94816b020a006414783610dae06d4031806906a609b200cc361069605ac1b880630e1e0284a7f818f0032092411f81e928ea1c9c00b84f30d160a8419c401982d60dc4a918361069605ac1b88ac50142063c14081a929fe568c031870f0d6e1b3400c881f24de25dc4d88e4092ef05aca43806312ee390200cc16b0d9a0d841a58ac50142063c03181a929fe0a0472b8105132e) (ReplayFast.packedGroup 6 0x29be51086f90dee169c2d083a5009206bcb2b9107041e3e6caaa92330556293a51ccf71146b0f747bc4a2784063d32510c6f90dee17a42d385a50b4201241d281ff010a11b45138c351441289eaaa866f18823e6a510c6f90dee1684b2b8049162507feb2b8b4880bb14a42a692cf2579013e0408f89041e461a024c1af00921be402e804f144207fc5f64a21809e012437c85a500ba289c1d18a20944f07fc8e94a218df21bdc2d385a5074a0174027825d2aaa012467781ff233e441c10181cb144245420ffc4cb03fd048691991df07ba4802024c6f90dee17a42d385a10b4a0e9402e8049009e09740908a272aaa19fc6724121850a31c430b81211aa9289e37c86f70bd2169c2d283a500ba013c12e955519ca06cc51a8a2717da28c49044a27898a357c8db86dd05fe345a12eca250cde121c7d39115041e46da027c05d074a16942d385e90df2013c0d7825c8cdf29bc7bb425d944a2d1482f8085141907fe0d98a34809f01745138b5e809301742f486f9035e013c14081ff00fe06a451381b3146a19bc0ff86f70bd2169c2d085a5074a06bc12e9229221601248ea466f9ab632e453c8bd108d60d9c07185291d45097637b85a703fe555433f866e83ff1be437b85e90b4e16842d283a500ba06bc0278281069614142e7825d05de51dc0ff82e706da0b140d9818d146a305c51c851d092e523c27f93b4809f06cc0274a858a2e125c068c4f50aad013e02783490dee169c16282970df217a42d085a500ba06bc1458a352b1a034251cca31146f02048c5820f1f19034635b928d104e0342519d205242e121c8e24a319462299c22e8a70946311ac2328d5481a3356c53c846b01a1209eb31923e81a3143c6c3921f1a35013e37c86f70bd2169c2d083a500ba06bc413804f036628d451980d0809f06cc2d286f7093a0a2c1d285a10b4e17a42b985710df2289c51a8a310a3a523c24b804f09ea11e407f8bdf04b928d600c8a84946328c4519c1cb221d28c663c8c71146e11940428f8c944f169437b897783161272413c6f90dee17a42d085a5074a01740d78a4d19ca0214413849d03163e82413c05d19ee06cc337c5e90b4201740d78a4d19ca340c23584cb240903466388c81099619fc914408b81a2022a12ec25d1e7e3d941018f5284bb09741078209217d0976869820522410486090844480bb1be42d385a1074a01745f88fa112ee289c614405d84ba1be42d385a10b9e1bdc2c485e90b4a0e9433789770c1e06bc518828108460dfc5198a3922b228d486c8f6d00864f84102882700ba44a251acc3b146a4f84107947710463e9c167880105560c1261dcf45222a4f3401b8209104e431c02ec79103fe01740444a3992ee1be437b85890bd2169c2d085a5074a19bc30781af146228cc12e8281084655545138c3b146a431c88a8487147259641d64a3986fe208c4008a39055a062c80f4a39947207b41824a358086080c51a91670f9a121c95883b4987743648db8043090e0ed4413877903b20ac40c5904284bb1be44bb86f70b12169c2d2866f0c1e06cc211801904ba11a461e4a3583b2080c155916684bb1be42f486f70b12169c2d085a5074a19bc4bb85d9035e28c414084230d6e09745198a35090e122488a91b720ca083c5dfc18b1f4d28d693f84d094670e942d285a70df2438c8ba8203041e44cc5138f7684bb006426280190a4a11bc287854d10d621bc92687810cc218d412e8ca90c7653a46ae80db177d097631a80190a1e153443787a310d6492428e8497291e13d405892df02222d2c577825d0e6d28c630781b315ae183c51a850f08461adc23484c9099628c461d8a3318fa1b7436a8c61190e487e1b28e878a4e3a1a519c51d093a0534a4780d1013528c6518965b146528d600c8a34a3531474a6c515d8a3a125a61dc60f010a3ddc7a28f6d1f4e010c24382ab1875456682f83f714df438c107917492ef19bc2d285a70bd2162437b86f914de25da82fcf7718830f747c34a6f8c1e18340d981af14de298c61ec0812392487c61a8043090e30ee98383b494c711a42378a62986b020490f82ab232529be00c8a6e8093121c2448c3520be01249d24c35a352080c8ac49778df217a42d081af036625dc90d846f08d2280a615c07703fd30a68d6910f040645725f8d10f041e46b25f7c48726dd28968cf8a25220d19be3378bed874a169c37c919f220e083c1018f9b22a2289e2d285a10bd24e342f2879f1b92523a337c3a50df2169c337860d0c1e467c883820322a22884512c20f1f35288603b940505022b62337c3a50b42169c2e786f90a0a3b8487f91971442080c7cd914900ee4f14a02838f0cdd288687f820f232d0e962d285a10b4e17a437b86f92cba30a4a1986f90dee17a42d385a10b4a5974614837f0b120e94615960f0c1e289c51284830996588c5f581a90daa0a145c48c3b14422fdc1408bf2944b0dfcb07860f144e2fb41428281144a147424b84751586132455e4a25983a30d45128bf50daa06a461d8bf717192fb65f58bed0992147497b8bee944f00645f88285144d30ae21191d324664a0c8e9867f233e441c1bf8043257e075a1d2c6f90dee17a42d385a10b4a5974614837f0b1230846208c3d23a64a7461b83a5220e48cc8cf867f18554a766108c41187a474c21184832507441c919919f0086)) (q (ReplayFast.packedGroup 6 0x1814307915103b217943e387cd245e4ac41da91f50cf209762e08766807707fc0fb81210b4a169c2f485890dee1be412e860f074a477c8718a59040644cc9c6879f0bca0bbc7fb8fcf23ba424c033803b03b246fc3e384ab0b824c141eb43a583ee048412e860f0c1a07342d285a70b121bdc37c83ef187909760e685a50b421be48ec83dd23fd07fe53781cc83ef07dc0e68121009216942d085a70df207fc12e83a5098e22a22b2d28d051d156e1d18490874b09740ff81f7039a048402485a50b42169c37c84c7074a013a263c46908be354c9d68d40874b02041078a3884bb07fc0fb81cd024201242d285a10b4e1be412e84c7275a354c23483a52419131e0fb81ff04ba073402485a50b4e1bdc6a089770de2351c66e83a305fe344436e8d4d098e437c15591ce874b132c2648d471a9a563436e8cdd05fe344212ec1cd024201242d285a104ba0a44091855b088a350212ec1cd024201242d285a1074a35049f48a5f08da09721d2c1cd009216942d386f7074a25dc3788d4719ba276c1d182b1031640c22adc45f04bb45b48c383dd22ed07fe0ff81f7039a048402485a50b42169c2c486f70df21594341855b104e22a4236845f04ba2a249f48d7084bb4eb4542825d1ad122a6027916d07ee3d7a413c3030602209c542825d19f6310468f455bacd2156a341c1270d05209e6838c411a4d1a0e0fb81cd024216942d386f70d06062cac7849d19f60c0c24e8a7d08da208e040918f0e6b0ac481a46838df216842d28121039a07dcb348683275a062c39a8b5708be40ba39ac1f706060c040e685a50dee1be4ac78cd10dba340426391d32466123482d46f18b4e1bdcaaa468380322a2230dc04303b1156e3378a2507ee3d147b68fa700860c0c2ad932103b115961488565190a59a40d88c8c8acb2a146468469186a563462e41ff824207dc0e680490b4a16842d386f70df208c42b281ff05221bc430882330d06186c2349193041e3e440918fda8de3049c51b846908be186c341d3ad150a35a230dcd81235235c22b2c5a50b4e1bdc37c856521c6445424391068acb01242d285a70dee1be4636820f0aca08c46eb45658cde3e9c2438f9a83ef073409080490b4a16842d386f70df23994438818f118a1c9428d81f70aca186cb348b0d0606304230dcb0906061bc22b2c56518fe315c2348c348acb159463b8c5509960c0c8cf456587461594181966518b115961d1917483ef07dc6288c6718d6319426583a3239e45bc15590de83ef2cbc0fb861119aa34ec0e584cb220d07de0fb83a319aa34ec0e584cb21fd07de8e690e1099607da0e6c0490bd22cac39a81210b4a16842f486f70df207346118871031e231460e8beb104e306a0e6c6f90dee17a42d385a10b4a048439a89d90606436437c86f70b1217a42d385a10b4a048439a89d90aca0c0c8cf81cd0b4a1bdc37c91b717de45d22b2c303233e46dc8ba91ad21b22a0c02181cb07662084411889111521a0c2b2861b08c630d2608c1cb13b743548648487219d27664ec8ce910e2063c4628ce118a6337c413c611104d27667328b488e6b048402485a50b42169c2f485890dee1be461d8b2b0e6a27646018c71060233224ecc7350df217a42d385a10b4a01240908b2b13b2304417e9175235a4364306860f1ab1276639a81210df2173c37b85e90b4e16842d28049165616241819175236e46b486c83930cf6183430281b927c22074982876713b6276489449dbaa0651dc7fa918504e64e748d949d98b92461239ac1210df21bdc2f485a70b4216940248c3b16561adc36e86d718f21cd46128303233e46b4541860d1aba46a46ab47358d6e1be437b85890bd2169c2d085a50242012461d8b2b0dba1b5c63c834106be31f460f89d913b60c0ca229175236e46b486c880f0cf61834302924927c21cd440e86390ecd31f62f4804916561adc5df4c7999d62efc6714c3b98762caa638d175235a4364306860f008652b261dd58d18762af459f830118db2a0c8cf4c3b9876183c56b8b1918830a5cab34c3b904e2cfa5dfc35f0a5651e4b0141218bd22d1437c86f70b4e16940908bbf2aaa474c60ccf7707d646fa5f6c3db24192f7eacf9150977f2f7c37b85a702420b2437c8bbf17da3e6c60bc3e123e92fc685582d122a12fb637b85a72aaa04825dfc3f7090e2efa5efc5a7024256345af4a83ab2246da537c6f90b4a1b6e8cf86db22e9048658785e902422d12510c52729fe512a090c6f90dee169c2d2812114422b1a52cd1750556438a510c49d14b228840c5866e94b312740c58a24944312741fb818b20bd07feb2c910682431be437b85e90b4e16842d2804903fe2dec0908d43186e0c0c8cf91750df21b6e1f79192874b466c8b883ef231d048633f812083ff3994438818f118a1c9428d81ff1aa234f466d8c6d1a6630646a183a30396132c86f41ff968a2b1c0ff83031a0633dc36d966483ff288452c81ff074a132c67b4a59a1aa43242438b5e944345bc86786db039632041d18c788db733dc1d18cee874b1b6c68141ff83961b6c2658c808093012437b85a10df207fcb2b8b7a83ff0e9451086f90dee17a42d0804903fe06bcb2b81b3151211a48c943a594421be437b85e90b4e16841d2804903fe06bcb2b8a6f14b206cc5444a598996132453e8a832b1a1b7452782ff14b1) (q (ReplayFast.packedGroup 6 0x3bdc214848d184d1a0e128859505de010452b839514721c4c388870d0e1e07043418ecd085230c44c7898d18660ec461686050b0e207432a85b524b63bd43b3931d0ba6399c77c86bb27351a0e1288a570d0610a432c8c2c8d0709442ca8a39150e374c01e928711121a0a1d7d2fb1d91094652b87130e1a09446f08ed084a30bbc09b8a5714721c4c38881c12a8609442d88a7d1106122460e8991075d220e389870d0c563b82128c2ef026e550c52b8a391b9a09442468c1d080e22145f742ef89e213fc1778805092e220a60bc11d08a530462dd865924a9094677f82511bb51bbe4c786ee932b30742438ec89107220c1778a57110a3b444028ed50e1a3b242438c39184e21663068c36807b00f442c48858e261c346f0488385de2654214842b110622125f7c5a7150e3762441c0550b4e2a1c4418dd8910b10ac2148a39080e30741d383a9031622146ea8da100ca38ec341488584a23bcc4428dc2932b295c4c78a3918361c4c38881c1080e169c377c5870bce30ba177cdff1bf628e4192870d06660704aa182ef0b62169cae68e05080e2f7a177c7130e2213e427f82ef0972381c2548995183e30fc1d7d5e70b0d0bbe1d784ab17de37bc2e482ef1bed0ebeaa187130e2213e427f8c1109760bbc6fb86ef03aa380c418888d075d1bbe38987110b9e161c37789910dee121c7024c11932a307c2c385cf080d2fbe388870f094612ac6f782ef1bee01c4993924510620b3c44686f3075e173c7014a7d8b6229f2003c4a9000e529a5f6c4a9254a529a1e8d3d107a12f7e6118c1d0cfe300a544c7130e1e09cca844a859d1a08546e14a8387221d7a2e3c2090b8d29f6388870d100a550c3554a6f8bce161a52bc50309e2110c128844092ef25dc6d98eb307fa3ada4bbc9771b6e0f8c6dd482d9b7e3ae41f5882c87db4c3c6db83ed1d6528e61ec84f109fe28e406a93131cee17c452b8a591d660fa47664a5987f60f8c75c4a579d6e3b741f28ec8947328e452b8eb707b63b2252bc3ef07ba3aca51cce9d1d3e0f8c7504a37a566276e28184f113ce0e9422348cd93ce3b821c0c66707011bb6388870f0bae1bb2377c7110e1e1bb437784a3059e23324ecc1b30eb925de1f583e71d91233646681d491670144123811982324d0a454c7130e1e194412a88b290b310bc1d8482d9dba0fb46dd48279d5e0f846e547d58faa0f7c1f48ea08fab3adc1fa8e9c8f9b397c0388eb28f8f1c4c38881c1073616cc2c347958b7616f472e477580ee54f2378c5af29451b6e231860d13851a0e2c783df26b919e624385990d0d171625485c50d9119be37b935687030ab43ba419b86ba0cf414a83810336203a132c35b070e0c3c13246658c761eca0e6c46f01c607322e1c35d0a524b92268c3470c1e270a0e6c5290a1e38f2030c5f1039a0182263c3510a36515a1dac3710f2907fe20b92ae83ef1a1c999885883e3015c026818c834707c40fb81a323e907de1f583fd23d507c67cd8f9107c63e1a0b1d5af0412080c7a240498092058a0d1c3e7241901260248bed23a501261f1804882c746fc8fa83ef0091048e01d85cf14ad001637c919f000a46141f19192800b1be409180051eda00ec20280618b9e17b2002c6f90346424403080051f9600c40b181f10111058e37c919f034642448c284ab00c2058a002c6f9233e068c84891850956018409181f7076a3fd49c9882d105e20cc9b982cd0f220224001800501d205940ff8255059e51dc89443b583ee1be4091919f034642448c284ab00c207fc9c6912883ff07544198791076a0e9486c41f78df2048c8c98053233e068c848918509561bdc8db810502163fd49c680a522524e9c0ea91ad1056164c95583a526b243641188035040a4bfa0f8c10d2325068e37c91850dee1be48db919f0346122c0ff41a38df20bbc89481a327b6228a0d1c1230dee1be48db803b0b9e1f540d188332651068e032879703463fd48c9810b03ee3f2c0f883b5806a53721d2c2471e0507de08580310b86027c10290d91e06279c11891ad085a02ea0d1c0790f2e0e6c0d181f7040a436408f81c11e0601644f391930462091c0f491ad1f960a8c2c9842d021a00c434380bb0cca02742c39587020507de03281f683ff061482141f7830a43d482141f1a1b2076612395048247048c37c86f7233e2a0c8ba91b7232616640f891850956424417791292a56076441541f189a2166442c81d9a50e0eb49cc84290856010c8d68fcb04a243620eac5c92645048e37c86da807700ec0e685a50df201241f783e3237d01268e483dd23d500ee01d86f923e900ee37c919f0df21bdc090812724661be42d38049007604840e685cf0b4a474c1ed81230f8e496c8838043051e095423881f1059e2f7a091c121007616842d381d90246020490281d51fad076637c85a70b4a012401d91d3052208c46d391068243169437c812123a61be40908f9b0df2073460b81218076073409085a50b42169c2c486f70df207640fb81ff1f4e3d147b68043090e0aacb2f943083ff1be42d28c19039907660ec8fa107ee47620ecc1d903ef0fac1fb91be83b3183c3068f451f4e3ddc2438da70086312201dc1cd0b4a169c37c803b0cde28941fb905e80771be437b85a10b4a07dc01d91d3072607fc09085a70b12441c919922d0372080c02182ab0c1a) (ReplayFast.packedGroup 6 0x143c292854d103a25420d2c11b02060e6c4a489410a1e14944c68811102e494c42281a50a9619dc26294d3127126364818341131a0c04a9748058f9a275a291c5230a4e14a42928804931f27744eb8f50931b247cb01834112c60d54ad188fc910b0ddcad3411b910a206c4c5811b12c5262e08189488237149c287881b06820dfc38a81030236069433b898b2a5e203c924944b0d6e1d7c380498b8602240a13ec4650a99046e05f881b117a23243c2827d110a0c044d192490a4e046a442c0bf123d1d9e0aa855084fb54bc1c2835f13a1046ea2586b71109040e08d853300460e74014845304fa1d9c94681ab02051d9e299827d0aae146c1ce845301ba1d9c2bf85790ca204040d9895d12c623f4493852f05d109f64b987670a660e7422985790afe2634328827d020218d406e839b0812262c2b885eb0df2062444282f712c623f44a09463123d046e29981bf073a0e6c229811b081224b23a6c51b0a6a1d342ab498d931615e42b887510bd5262e1cd840712e706fc49648ed91da278c30b89a691db183430789a4919b14c425d48b38a62155a42dc4b11f6106fe00d802307b2216c0df48a999b2231a441c699115106fe0df888291530e6c1cf924a910b0e7c9b4481b8a7a206a441c39b11063dcc7bd83db1f11220e1cd888307ce0fcc8dd4883873647041f091e090b314a41b1962c903b0e6c23784090132237a3b3c53329f506fe0df839b0ece3dbc1f18f708ecf0fbc51a41bf87ee1d9a0dec1bd037e1dba0e6c3670399206e1cf94c4900b0e7c4b994c513011f3640287cd13dd201626289eb0f9b11bc04c88ec8f8f05ec465476987360264204476787360ff41f591b88d0715ac2ba862e8b8f027c08387688b2b1a9ca16440b868e183c287871c87630ec45c943b38932507c24d43b18bb62f92128c4050b4a21f209fc5f9197618aa020c043076500f601e804109060ec2020c0411d9200f43e38a39027e3b342e785d104a104fe0208ec9007a1f1c51c813f1da617542e982519d661f34a538ed6827f010412888051bfa00f406a82a31472279c7688e27027e2222128c041147200f43e380d51d920c9419982c70bb216d4759881b1c36061c2068a3680a31b6425c4041807a1f1c02085d32c21010620580510bb200f406a84f909fe4b142ca8041097230fa020d61100a2010401e87c70baa279c1284595808200f42e389e70b29171e01e80411199165675e84a90065102e01e83b193b6158a177c667276e4cd4343405185de010401e8051080a279c77942ef85de010401e89e71d790bbe020803d0f8e28dc1d289e71b86376474682ef1dfa50bc54282091de6174473542ef8b9a1032020c03d0f8e0bbc01e8a370a0613e40208c170819010601e89db0ac6035419284f909e21c3438783330082155c1c8877b0eb9010601e80d513b6158c386870f00821a845418706808300f44ed870d0e1e1d6c0208d95151601ae2328d7480a328dc01e40418cb23bea01eca57008200f44428ebc807b010474e806b1d72014401e807f0816295c51c84291836085473e406b807a010474e803700fe014452b8a390e261c440e085a70d063af42ca842907622084448806b0462046475f85cd0b0e10244ea41198caa1862035c0411d3a01443418ebd085200f401b8a390b2a0ec440e925b0b4e1c4c38881c126f6006c2c385cf0ba23b0c72e85c71cf900f603580411b6622941188e9d0b4e014452b8a390e26140c27c870f038222145438ebd1ba21654214803d1042224408c86550ece3afa08cc7130e22186475f85cd13c6161a035c0411b66012c03581271c8901ae28184f91b550146759804194ae04640208dd30a0613e4028404194ae0104035811910b23b344428ed10b1e28e428184f9007a4a1c4448e810416397c713848d1da52166b0887130b9a127e28184f90e1e1bba08cc7130a0613e438796110ece584403581190852010452b850309f222142468ef304a339ac1058e8c823358440358a5702322214779859514722a24733849f116621646ea411994ae28e408c84071aa90466b088a8914ae2214020850309f21964735820d1b860944229405180a2091c08c845290b34f4401e468394ae2212035ca570e261c340358ea50b4e1a0c3158ea88d0701ac7528e9f0e26140c27c870f0d06195475587678b9a1bbe328827908a51a0eb08806b1d4a169c74f8a570e261c440e085cd0b0e1a0c6e7842d13c51a0e03581d91d49127e281963680d73a7c52b8a390b76127c6f3806b1062223444293eb1d51127e2ec804104a236c41068e590bc65842128c04b00e60474722406b80d643da020c04114ae1c4c38682511bc23aa2128c0411d3e295c51c870d04a2308c60d8617085a2fac1238dce84a30944203448d8bc6114a128ca390382169c12887130e22262c2c382ef8b9a5842128c5a700823a7c51c87130e22070412886551d56173454488a91cb109464ce8a6f188d010652b8a390e261c440e082510082169c17784290dde306a177c0410b4e0944177813714ae28e40e0848d2a861c4438686ab0d661bdc1518ec91dae1224003448d826e1c4c38884f10e1a13fc24f8ed5132a123437788591871010612882ef008204dc52b8a3909e21c3427f86830b62127c3b385bb11063b542468c39184e18349744883a5f649ec60847679d9a)))) (q (q (ReplayFast.packedGroup 6 0x62c0c482c31c060aa476e8e1f09f213fc52c8eb9097612ac671480580ca0fac9f347d98c6e4f723bccfef102119e601e85910b1a3922334c3ed1059186e021940c8b73199c2cd8679115a1de467b860f0c3502460488efb0b72372c01e8e4f1c563b12048ce9b007a393c2dc8dcb064a0ccc777866901223c2c16287010556339c1f58ec48123006c3348f0d0b72372c74d8eef007a393c10780350e261c442d180910b0e174476294af1ce902463348f0d0b72372c74d8eef0fb200f472781c31cea0b4c04889bf05520fdc705939f1d5d19a600d87d91d3600f472787130e220c9419985cf0cd200ec37b81230b0e3c2c16282ab136d1f66762801b0fb2070c3898711100a3bec2e888270b0d201601e8e4f0b7238ac6e547d9859e3a6c01e8e4f0b72372c1078e751d8a4e6c40287d8904f3a6c01e8e4f0b72372c10783250666168c2d295f91e16209c441c2ab1805201617c94671ddd19a6388870f179d16e674d803d100a220c78d8efb0cd23c342dc89128cd3006c76c87130e22222473a81c30f3e17942eb85871bbe19a478385ab0b6e195c4608eae911300f472785910b7a178444488872556496c97c855d1c16061c7124913807a393c2c885e111124aac97c818b1c15220e00d88051d3600f472787130e220c94278870d066613fc4418e750406262447e8f0d0b9e161c2d195f90b4a3c2c24b8bde91fb0cb419986b705e64c02441c79f0f6219a2402ced91dde0f8c76246699e0a3b6401e8e4f066a140c19284f1088e377c129842d046631ba29dc6a3249e1cc2217c46f25c910ae1b895e4824317c42e781210bd910a60e582388197006c06280ca873f19a467f41bf837e0e7c7eb84291f990e7e216842f238106fe9028fdd085647320d2cadf0c222dc2081c4ad25dd006e0df801b1259008e19e92ee8037040c011801b1009046e0dc859d00865132011c02312ae046c441895c804706ac4a4839f004624e42628940804723f40d58023073e258c1af894913d63e7c745886b10ea1adc9248785034a0dd40b99421256e24621cfc39f0a75008e011854129f523f600d892691ef11bcb0a456586be149c287856491eb11bc2a748dfa49a49242a895992895036629a8740803706bc00d88de80571d5c72b401b8352006c1408913020625244ab802b01b123b61b6942091d7149ca20484988de206e1b486648f9b149c13e47698e9e4b7a2bfc7571cc915c64e082050426455a1cdc21504223d1206cc95111fa2fdc4b14029a692102a00dc1af00460e6c00d8de91091006e4b9839b080e15fc2b8862f0ed20f641cd8409114a0204475801b0f9a206c8f291c5240a1bec37c859d14662fb4019401b8ed223ac1cd8409114a02042bf85710c5e1d5c00d839b0052486c06c898f11da3f6a40dc57f0ae218bc3e6921a8ed3040c4a48769103523ce01e8e3f1c62121c724477d8efa1c72476c233134923861b287b28dff1bfca3647cd91da27c44d4861113c915e61ad83868a470374087439d86d64efa0f3c35128a9008e01181bf11d624b2011c103129218d42bf8579005619440f3802312c60e7408189490a4606fc1cf946d06d623543e18845033a05549be88e10f9a046c4ef48e1820620161cd8409013206d23e6c1031292220c4f58804873b040c4a48523005606fc1ce839b12f626044b6896b080e0d7c2ec873911a6235446b8781108a1e1432d93172c06180c4b895c712f9008e0d781bf125a0e6c011840883cf0e7429f810108a5008e08189490056008c00d839f013606249be9003023625440f388f711c21a4447a836b11061f320f3c103129211bc0f388f3050224ca0f3c103129200ac4f9875703cd24ce2bf8571073a0e6c6f48443088a148431648f392661ecc1b588fc9037206c479846513c51f363d987cd277d23ae2bc8571073617ac203481b88c623aa3ffc34128c915961a092ee884f0bf419e8df108790c1628783410b8500ae4a8802b0aca06bc46f402b884e159451a81a90a46220c4f5846f005621bc2a484c5127100ae2b281a911fa006c51a8883005628dc2b2846f0f020c1434d81530f4606a440d802b004617dc9468183031a01fc08980e31225109e40d8940860b0d3438396570e52176430184eb2b9619720f3c523110625041bf89eb0ae200ac00d8939098a11cc7768ee9233e50240f38427060a0a8c0a981e920b60aa488344278af200ac01182cf278a060c5f841e7a3ea06fc0158023003600a43ff87fd250e4c140f3828127064ca48a841e78736474c0df8571003637a40f38fe1220e109c9f04565837e24b451b87690ac928de08d874b12b928d608d895c94631d2c2fb49ef8a1e0d0435a49eb8a1624e24eeca3108c6298a421c84310dd276e21b838493af493421e49338a1a24ca4eac03d248127461ba94cc934f1a84a6949a38bb6198a4cec521297126561a882c693230a5c1bb95bc8f4b0d143d293d68a7714eca8e498fa39210bc7ed498d852e262e1b682f091d711bc475491f86d24efa485c35f1d15240e237854c8237046c493898b12a206bc0d488df0a4623f423781cd09a2244c140890a834b247c4b192351281046e0d289190682046c48183032a5e0e14a54891f06be23f41aa8962903b21b492993d6900b06fc4c7839b0a96153440284088237205c422811b020606fc49689491282) (ReplayFast.packedGroup 6 0x112c3a249418a4a2252372c6e50dbe112249cc533097a13b42ab49338a5243c2496c3412a29152636a868b04a2127a249c4c508e615247f3849291070e8c21847f5876e345a24fc5390e8109de28d879c84a31924321844883f71fd40fd40218b9a160413b81c50042071c4938251093e0ce2128c5cd0ae60084493858104ee4c242c281c70bca094419292bb0696220c147864f04f222dc44b818b03121264aba93530de61c041a986b291e30064478492781ce4ffa48cc53d258109de13b828f06e21942489c097012a00b227bc4eb09ed23f645b936891e70d4c728818f2512187c224444b8ba64a242fc844a91871b5c95a459d8b9a4c6a020c59d09120102090c59d024243ec02048c18682568a44ac50b0a952226297888786d64934924810f0e72037431a943e8f7714a43dd854888af14f420e864308ad006e00d964a9107006ca7e487d8036573a416c01b2a19209e00d95229003006c4f647d780363022346c01b0d191f5600d8d968fa7006c87247cb803634223d8c01b1b391e7e00d88c28d1f006c347464d803619323cac01b1f691e2600d93ee8efb006c72046e180363772356c01b29dd03fe00d80fe8cf3006ca9346698036310a2f0c01b0dc116e600d8e2e8b23006ca59458780365302281c01b296113e600d929489e3006ca4e40c98036032224bc01b2835123600d93308897006c96c44498036161a016c01b005909761ca825c87db14e436a8740875f143c293877c865b01341e440438086140c27c848d2c21048601a93c28087048402183ed0242075c55e4307808e4d620ebc03d03ae112471641d7807a08441058e28812316f444a4043824202440eb8189008507ce37a863326aa1262021c32d08921c4c38681f31d0a398c70e855d0fa64a1c95592f91bfe4e7c75080431b4e08c4af583af1dc107ce196844903e639547098307031637da183c70d0e1e4be415492f50f960dfc400875d060e1bd433441f386660cb4224803d0e220c9438685bd03e6385c0c582c31bf6112c2d786ad0dea1f5c74a444b9bf641a473c41f383e6112c0c58dee88971c3438792f905524bd43e5837f10021d7418386f505a6388a0f9c59100da15740f987d307f64aac97c87d5273e37f2196c03d064a0ccc7168e3f1c52082c19682c3273e061c7188e0f0b1e0fd479e432d807a38a47168e3f065a0624707432d8b7a082c01e87110e1a0b440368e0d1c624e7c2d78df30d5a225437a84ad1c95075e090803d0cf2075c7168e3f1c52082c1968789030e383c03681f307f60202196c03d1c5a38a4105832d1c1e0b449ba432d807a392471f8333064a0b1428184f909e213fc0c3849b1be6122c67083e91c69075e0c4832d06660bc409084490cf21764048871109f213c4386870f09fe12ec1c8875d0e061bcc2b585d303ae112c3ea41d78f2a1784443925b260a125c2dc81d700e23b249bc8ee28b7339f42ae8e18892f398c0eb8e5c889308441038e5483af3edc9948e12824302440eb81210be21bec224818b0f1111260eb8091024217c437d84f109fe11242d2844b809a4e3c1e644498666075c04881210be21be419686fb08920bcc01e8325058a1c4c27c84f10e1a1c3c27f84970f3e338467b8c0719fa33341b2844b0c06168431684b90b7233cc66b86c106023a522dcc75919ea11a429393af0502324a225c4ff09e2125c01e8333064a0b14281870d0b72112a3cfc333065a0bcc01e8325058a23cc3cf87b1090e3a4473688271e111ec6199832d05e63a1473188271dcd1e7e199832d05e639e472c88271d5916e667b8cfb0c1a1104676444b89fe13c424b803d06660c941628ee11d1a3aa477f8e471cd6121c1018c06889300f41998325058a0cd4281832d09e21c3427f85d10f3e567c3d885ed04a60bd42d28187092e11243c4844b1d522c2477084871dfd112e22585b918aa183462d45b98c2e183c677444b99e231743088d0a8243075c048803d064a13c4386833309fe112c6d68da51b7617c409086fb1b8e0b146e282ab105a17443d885ed1b86169424b8db1090e16e467d482d9b8e00f46d28dad065a0ccc6d482f3104f080c5ff444b83ae02442f881210df6112c4138977105a00f41998325058a3a14772820f110520b627f84f9097200f41998325058a20b41078c03183e0aac78484a91d8120b627f84f9097220b474a8e7d00ca529a416c03d06660c941628483105a3a4424584871bf639e402b95f6905b1c341078bdf2c463c244028ec0904f00f41998325058a140c27c84f10e1a13fc71f8e491c960ff425c8e3500ca12a4a538ce30cfe3582225c03d0102112c2d2887d2c21112e225820f1d01112e2f886fb007a0ccc19282c5104e3b2476a844b1d3d209e27f84f1092e1c347488bdf1d0a39e41fb8dac8f1300f43c48e2d1c920ab46f94789a61a0aac1588dfa8ddf1684316466985aa39c20ebc8271b7e19a47448091104e075c733803d1c8636fc10788fd1df21c4c28184f90e1e58442e986ee8cd33b341fe8edc83af00f47218dbf006a3a24107870d1d720194334808d0f161e2494392ab260a50c477b882d1d4a16749e781d709060a8c3198edd0dea4edc77c482d8036070c01e8e431d121c4c38883250e1a0ccc9cf85af0586380c2c386b30552175c2418ef9000e3b72413c03d1c863a2419283331d9a)) (q (ReplayFast.packedGroup 6 0x27ac614438583523152161c52709a1040e29484d0804f31442c288f080430a3c1c88021036623c2010c027051e0e441bf85810af6008432882c3070a0e3c28784fb020626d44d081ed1399040e08182d305a24dac0d4891b12f113ee1c88e9912d1040e47289ab1092271a010c4c7020600821c7c2c3004e131c4e989b313920e140f6899e8043315426381c303820e441c6838f127a23c451c84fb0e8e236c40f8e01004238ca46dc8e3133e23e44c142c38586236a47cc99b039a259246dc5850386071cab742c3804e0e441c6838f1316070c0c481c1030a0b0c46d926f103e24bc4c348db8386070474d8163120116162638103820627920d6c46525cd009e46d890f035a16142b985810af6009c62a8391071a0e3c48380e311f1241e6f58ded24dd23a60818922835b277c4748923035a2512474c8e9098e2562474c9df11d2064c62a838f127a257c483852709a2253262ac9df124531464ef8391124523a60d488e893bf131c081496987220e341c789de89a311bc26849678a1e4d249eb489386f6224a48dc1c312d2259448d89669893143c4964c4786f224d2263c4c711b5310e78180550939310623a853700a130fe3ab834d0f3d30f6290872c8e835074a3b874093ab01dc02585b113a90bae17582e506711d9609480670ec930ee033809f275130d63908df498670a7409a47c98b3600d4a3382ab041e1f22453c891114d05f6094817c986301cc08e8992985f1b4414f82f4984f11dc0ff41fd807607f2091c70102461c1a612c34724be1c724d4c35d2ba226a4a154c2381ba0554aba4c218a721b543a5837b0e89307e4079602983714e460d4975ac76142c4ba8ac0983b18d40b4497586fe25d215ac33d0569306e0bd8d04983300f478d4c17807a37e2459c5171165304628b879c98130db4961459586a21652337c5a30cdd230e3a888c2980f169c1314ab986863a9a2c3c3730b0d0ad61ac82b48d1f0dcc3474a33849258123e5c3770f9525ee1a3955a8d5b0ddc356497586ba1eb426b890112ea28cc407924d249206740cf8c0702aa0374561843d15722b243a58699159a2b1cabe946d257a2ad431a86b706e649cc17a870303f20c7c14f897a946728cc5644c0786ba135c0cf87ad0e1a03746014a338d3249b45194c03a7fe38425ffc539259a08b43724bf18a721b943a249758f5a395c1ae84d71466203c926819f01ba2b249248975159a2fbea368beb8c6a11525f2c34d06e225225efc29f0ce92f3e235846f18412a2623a937c92931d3c4a48768950f1d2c6604a838a162b04564810503321eb42a19425036928ce55996291575276e1b88753290d25d6480880092a7276c2a5493d838a071c3878371067124d63868de2923718ec0f691628b2f4964a3844c7898e0414386859706a6246c93794c9072224d248dc38d12360de4aab4915867a10ba2cbc91512a614fc082893d0d5e165c9684953923624f6386834d071a0e44937893593322402497ce091c9a0aa474c49158e1a16042b9891507220d341c6926f09e618bca3a491b898e4aa248ac105052123662949060912714d43a344c7898e254a443c91b127a23e4622895e898f131c44348139266038c93547f98b0215ec39f811f08a90e160e1834b07220e3473a8e7324dd0b0e0e381c1069e0b0a178c30107090b863a89486836f0d74a15410392b20bc448d8953020606dc49a851306b2071c0e08bd9125a19dc33f8915058a0d3c51941b78d6e0d641a081c12b1a221c48a894505fa0a542878383101e49243fc961d05c2257c36a893d0a4a057c47c81a725ca236c237894c82070bc448d8953150625641bf81c12b1a221c4a28a8706820d6448a82fd0706203c287881124a64a4c924867d0cf623640db8901125e236c081890f1a46257c293961d0e721afc2178a6485bf224c320410386b20bf41c1880f0ff2493414a82df03da24cc40988f902aa25d449e8525020524be301925312b22a244a6828928ca30544974a89850628ca543c887128a143c48a82fd150b0d04a75871a9507256449a851305e2246c1ac81c703822a0c33b867f122a0b141a7890728562532541c959126a144c178891b2bb22562178c95312b2070c250893d038e39a447c852d06820bc40aa835d2a6a0672178c1c3038e0bc417b83770d6e2efc4af4a7d8a6a1d447674a39832628e2537c889101d298e287854a94b3149c39c4a578a1e2f6251cc70f06fa49ba51bc3470db528d61a3860f08d2270a519c9eb129927ce39c86550a9927c617f90d893d72564307890692ff409c81584872045221e4f1895913c606cc0d58915110e248c4bf89ea93db0bf41c4497f867a0d7495b881124a62534a199465125d221e4918751067a25fc1c3880f1022494c4ac89eb12be25342979465110e24ba4f5c1ab11f1262e0e181c7131525fe1ae835f12fd27960d9892293c71d5413b44a182f612824efce9b24dd26fe29c8d8e936f0aa468a92f89353203c26b9298934b1d84944498f8df217aa4c4c31d05e1260617e94de8c0313bc300497d8d4e4f624bdc521045a1cb42d0844892ef044c3d3854c85df164c1774973803a004c06949718a6e1aba4b6c9a7256656324b5c7090a26202a4b1c35d2a6a43c2116c22d28452576264846b0a9d255e286835d0c2e24b24a8d57508aa055431a84ce9293) (q (ReplayFast.packedGroup 6 0x32a22cdc0330df6179c2e6856b1202173c4838f428877061c15b80710916173c21d94a70ad617342e785e70df600cc48088db120e1f6224bc22b015d10ee038848b294e0f448b942b78916061c2e785d1056e449c21d8055222d10ee2e885cf224e12a424587710b9a174489185b5296a4e747a38c311fd50ade0c3848b0066236c2e6826f055a0adc12a88e8856f1bec2f385cf0ba2173415b837f0602207c9c582db05921f246708c91093a0dcc618827e85b7179c16d8245287a035424e8ce085b715d42b585772162244c14442b7856e12741c88d2e856f0b6c781931304620ada16dc2c90722334a15bd621056e0b240ec92b313ce4b1a15bcc9119a60a046294275852e55e2137c48b055a001a133c26f276d01562cc8bec8067061c1ca86fb11b6179c2e785d10b9a15ac2da8391031600cc13380550f9209d488e91251e8e42cc254891a84eb0b6c13a8f331e9e3d5c15584a90cce166c30d86c91e9222bc02b9333121e1a1a13ac20f11e242ea02ac5cd0ba2173c2f388db0df6061c0c5803304ce0e44021856b03b20154a8d8497056e0af411f88f9103e0a3c12a843b05b63d647378fbf0672171c13a8fec887709547298fbb067209d47f585c71e8d0b6e18082d5030a12fc83c84a91a61099e8b0914b22be099c7aa8065294e120c2439313225d00ce0c581870df6236c2da82db0406082401982d3103e125c038892308763d0224bc3910aea15ac2bb80552a360adc47c8497051d00ce46d82db0412080c0c585cf0b9a3d0c7d18d13006619547c742db8bce062c1c8818700861bec46d85cf0b9a15ac2da85c503b20154a8d82b7057a08fc49782db1d2646c47b58fc9067223e4147825504ea171c7f9492f8722061c2f380430b9a3a0c7b091991f8a0ce447c828f04aa09d42e38ff085b7061c03886fb0b9a16d49db84a9105e20cc43187db05b61b2436381f50cce18ec8d742db830e16d42e685cf0bce236c37d818b0b8a015403882db030a053ca53908d2626121c84045c580e20e5449187d9276e12a4415882f10c61b0c86a86670b8a061449747d99ed6081486b46c3837608147b38f690cce166c3ec86c2925f419c1028f6b05b63cba491c9231ec2081486749238406082479d491b8cce4cdc0dc859b03cb20ac41793dd10c60792487c483090e0f347a448f180ca083ca5390c30906121c85a805707991f268a78f59218a449c3e49164904b4664101910084cf448c7aa820f2181015602a8266830f061c412818511e1061e48d88db030e20942e6890f041208148658d1322fa19548bb491b8ba2236c0c388250b9a3e047ae8f4b04063cdc6898f7f0caa3de2412c1870df6236c2f385cf0ba2209488c8f4b227644f4812820f070242dc895890783b24acc98989e70a3a50a2412c8db030e17342e785e7120e0e4437d88e91a46246c7ae91812306081433390cb03b220949598f0313ce49b4a13875e904b45e48c09033091612748b58d5d1a5e16644128fe311ca0e2248dc6fb0b9e17442e6820304123e0c7c28f231e6e0b4c1c0881f1ede4e2c0b6837300b203fc13f4913852e125a487d17f04123e02483c187031923e62e6828311d11fe61939270830f1bec46d85e70b9e17442e6856b030e062c47c8c070ff224069d08c31009a0f3428e94010935047608e955e91f30b24479c8a5047e0d3c163832711e604747b148f384fe049ca0c47f98ff2080c87590e920260e0486d47f9a302460c81990cb0ff245aa0c3c5cd0ba2173c37d9119227644f44788187204a0e048958c3108a923c62e785d1227a446483a82f705aa207a474d43508a9239640b8845101e49241af85270a1e27cc62448e38682585a06cc75101b1236e2f38abc898f183426348878a6643ca43ec4d310ba22d221dc4a908764eda413c0712729207e2f38b189003420c84784a9210d1fe615895188bf716a42fd81c48043008461f47d7804225223eac02117c91f4e0108bf08f9700845ff47b18042244a128c02104a11b9601086e488970084225479f804223ca2a4c0210a91032e01080ca8037008400d4795804221f2050c02101411e2601088268efb0084400473f80421f5a346c0210d191b8601087d48d5b00843e9468f80421f2a33cc0210f6119a6010879e8c9b008434745e1804219322dcc0210f29161e01087888b0b00843be458180421b822bdc0210d5903fe01080fe8ae7008433c4503804219a227cc0210bc113c601085b8892f00842c3444f8042140a224c02109f10bce01084f08193008406441c78042125a0e2c021089100b6010802c838700842fc85d3089e02820bec48b007e05f20e0c33d2c2d009e10e95b88043240401081270042047c2c280210b0215ec2b98391038a0a2401381c7063a0de439f83731b9206c43af876103821cb43178169110d07060e181c10df63cd20e3c1c30b0a00841c881c50512009c0e081a703621d840e38f350df223f20e3c7610386071c0e08f350df20bcc44341c58b0a00841c8881f038a071c3fc893511d1207e0e181c1103d16160e181c10b0a058e0b1912921b208147b64585824e00822b8c20322ad13ee8d29129040e4362263c51512590e3e1a388690c2e4c421c2c5711382431c1069108804f070c0e2837b20fd00861c280270a8606d44a684c7004216042b981c303820e44140862d1202) (ReplayFast.packedGroup 6 0x1ebc4268c990a4a12d44a788f510ea1e143d5850b126e1434498850f12b616d42b3800f0016158447b82d5070e05841af87b7116a1b123d7c201128e21ac47a894e8f5708044a3850b126e1434498850f12b60d744aa869924da574448443178a4a0c5a3ccc52b07320e54360885124691dfe3848770862f0d04287870907320e5ca04831725dd1dc61cc839703225022122c52507320e5464c82450efe0c5ca3d45b5867a0cfc48b85b5121115ce0ff84790ae51b2e28f87d4806714f401946c98a7a1f52363c40523d91b0e47d88dd123a14fc07a93d287270e641cb870b0a5620e2122c399072a0e4a100c201048919be20c81c48b8f171c708461b882e4c9423a8197032a12640bc93b88933112401683c50931171e1ca8eb48b8b22249cb45b58d4e49b2259c0430877047c60144318876099e25692bc840306ac4a7895504021464a19825b0eaa099c4b0960312b5099e28c825b101e258444488fa8403099c100896e84cf099c4a7439382821e62133c26708460802133c1ab11f5080613389310726256c25982011256255434c812287270e4c297895b0e9a25821c9c3930e9a256a1c9c95b032208041c98399072e146c495893712c2117c288870b107220fc21886030c2224241a9948312a9099e133834104020e4c1cb892b12625194306845f243108060d5820111f5166e14b94428b3319dc38e85558c06542a100c2010a361e74259c75512a910ee0c88399072e13a43e2819c87a314bc1b5838192a203740cf930b0f861adc46a927d05d31ccc5eb42b78c1a24b2100c95b03620adc10083810a6a1c240c88399072e0ba440587bd11ba43c4488864f11250ba62848556840308044ad82b7048a0f642a183d112c20ba4284879c85d30d74384819107320e5c17443d18402256c15b82450a8615542a983d108762582174c80b05d2233c3de9385289510ee100895b048a24fc5df84ad1b32493460f43d187b2128c4b082e90a2a144c49889372bba11d41db949f030a062c0a784bd0cde103a174c3410e1206441cc8397101621f417442b78a5e2584296838118220ada1dec6d526d10e063a8895485df12b45df42e986ba159c2b088cf0f7a204495e819d0d9652a216dcbd70e7a4da2169c6e9097d08064ad820105a60ade122835d0a66255449b893f056e14bc4b087510daa48ac2ab42d38a2e14cc122834104de24fc297895101ba494215bc19107320e5c4b587bd033e308c0ce426f87260e544b0893f0e1e11d475a91bb0972141c1de841d0dc9099e28a893084bb03744a8425b8a6a1d442ab420192aa14b40c8825b04ba256c28a824512620804537960284bb0e641cb880b0e12256a12dc1b3036214b41cc83950f7a2044427843d09661adc12d89cb11ce26f487889ad1a46580c4e7425b9022256c46182452c062582122c1b3124908064b08931068206c446e896305d2244406e864f287d07d61a4931e83cb0d4434d87aa83b30a5cae6844f284107568d28f9d0412455a0c3c297132905061cb839910150476330889d28d9019628d872c80ab149c2948bd4808314343e6403386e20d3429087d6801b12b42549082800f236c2f385cf0ba217342b585b50df6061c1ca8033000e0104006911d233a40dc8cc81bb0cce0f448b780551202248a02ac0d513ce4c4c15191970906164c2fa883c801b1bec02085e70b9e17442e6856b00aa452c8a790270cce0e04156912d00ca07644f393131f7a452424180390b2617d434388a3115a09743d7800d0281019685d820f12023d3a02ac6fb0082173c2e685b5040601544919105202e20941c082d321be30c47f4825b104d015610486fb0082173c02a8f991e4a0e041698f7300ca207a02ac6fb0bce17442e681d48083173c2e8914d233648c4101820905a6440c08e8f96800f00cc0c383950df6236c2f385cf0ba217342b585b500aa07940039125236a01c425493b7105620bc943886303ea435402086c3120245c20fac071294e120c244931322e1001e02a80330df6236c2f385cf0ba217340039165040608248898fa503ab23cc603400791b61bec019805503ca061c2f385cf0ba217342da84a903aa001c16490c3041e0aa47ab90ef19c5001e25481e50bce17440fa82ff000e120c2449313226107d62e885b5103e0804898806581aa019478141d5895201c410182d303aa529c100882f1066120c43187db0d8e07d431d91112626476a0f2c5cf0ba240fc815906304060824169901b1e4e047640f8c07114a0196122943c80ab00cc0c386fb11b6179c2e785d10b9a15ac2da826f00aa2404032902120823c7c0388205201e03544f39313054640ec24182ee80cb019481682091e51019608e8f1d00ca083c806932d294d047603884a90cce0b4c133405584de00cc0c383950df6236c2e785d10b9a16d424e82b700aa06ec038811d208240f481884a90cce4edc2cc81e4823b173c101811d090e40448238c07114a0b4c122943d103d047610180710b9e047460394a720390ade15b805592fe40b402a9022856f01c415b848705b6410478f93b727664f3216dc0710412529c79442b79e420824818426f8066061c37d88db0bce122c15b843b0406082413782ad0b36127467082c9072234bc16d8301103d047616485e70ba21734452804b047e091408e943d058e207c19381ed04fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8547ad461396d2184c5b7483d84a253d23c3c5290f0e24ca41dcb6914122cc40d48b6715ea073455347cf88de35b2309cb6710922bd2303c52f06ba131c28a8341125a2f641c386130c0e203c924944b28da16fc33386418c821f3c40f482b86be0d745ed47c9969e1f245b447659122207a005c00b0ec9209e0058c3a8237002c08d482580164b523b6c00b0ed9004600580108eef002c3bb481f801620ea3ecc00b10c11f5e00593dc8ad3002c2b4477380161dca3b5c00b0ed51f565a7887f15b91f36553853b16dd1f261a085150c1a2204496863506ae1d1a3dbd42728724a7a3d5d4270f564a7a3d7d26b021d1eaeac094388f334814aac91c08eff1d4494644dda4a61c24949871909ba2ae23b8c50d2c311cc623784651add1a1e1a286da8c33186445386868b33166438d460980160d1c1b5850f0a9a1ecc435886d2492494c95e96430e3a199c2df85930c1221e2365c36b03221c2c39880e3043a4c2c35b8e968d8b072c4f845858a7a1612361c74b031e16163a286cd0b0919961af92472881130672b84c124d9186e47286a28b8f0d6c97245b59cc21e7a2b0c1dd0589155633b85548a8b0dac3858191249a492416c80a683c7078c8fe8c42896f002c297836b067a0e1c40792490e721cdc2df8a571892239433d867d14c912d647296028863169412843998d36061a1cbc53d0d950e5635095dc8727190c3e943238a923254128431786e214f448c858503fa1d1214fc29f296d0c4e36c86cf03890c46058860320290ba623a940e84f70d7cae994408403105c976417588f654820b0c6250e5903d61e183c504a215cc07540518a3a186a005c2010016251a007c53700a212fc0d094008017002c007850d0a16143c498893712b61c344aa8699082e03d461e83231c2224fc26494f7125503d6005800f0a8a142c49b850f12b625542868931129e509449286990b6a03d44b0835f070e20543c0880f2492587435b8603291a198a07ac00f0a1e256c4aa850d0efa24c2007c161127e149407a88fb12aa253c007846f0a9a21ac4378875249221343d187810f0a05d44b088eb246a2444a9b891c82eb149413d8911251a348c08086f50df205d213dc00b099224ac26289370a4a11bc13d80db0ea61d2c49286a312b509ee31a86490c86198434685d902ea0374089807f081905d61be8399072a4fec0aa94d1096d058607a88fb12aa253c007846f2ae606a40ba8911124a0d6c332896102831b5425f40f592aa253c007846f07320e5c0c885290a9a21ac926883912661c2c384891112c2256c327827a801f255446e81af124a003c4b081a711f614a40c8894f02c224fc07a81410e120c4c4ad85c30efa118c498416191ba06bc492800f12c2069c47d852903220e641cb81611a462444174891d0bee1d2c4ad870929021a8a174c8dd035e24944a781a711f6002c264892b098a24dc0af8859084e118c48b89310d42535a0b0c399072a1adc36b891d02be10f496e84b681eb0d74294894f0f7a21b40cf931701ba25c4498400f91ba058400580f5127e149c385800e81eb149c385894f07320e5c0d388fb03220dac40588cf10da1ce4a20891101ea4c5c498427b801617bc49f84c5126e147ca12874b2972249406d96530106245c47d86b713022472137c7390e6e18d435b82e8848b183c612400f87320e5c0c8928106d610c2005c00b127e08044a3800f0a1a142c2878931126e256c38685c682d303dc60140f58c6a03dc0b4400f81ea24941008947001e149c3858399072e50240c8824481eb08044a3800f0a4e1c2c1cc839706be502418892ee801f002c49f8201128e0e641cb89610a72003c47d81910a5203d4492826f04f6256c3a78eed281109ee4b0800b127e14e407a892504de08044a3800f11f614a43bf426f8402251c284850f0faa256a07ac94f12c2003c47d835d0402251c29480f50a9e21ac43a924d0f0a067c06e800f11f608044a3835d0a521c3c005893f070e0c4c3b8850d0a1624c4601893681eb258400788fb001624fc29c8201128e118c2348931125625c406e92670a12142c1378936801f002c49f85390402251c007894f08de118c46e893101ea1aba007c1a9124a0df4005893f0a7208044a3854f10d621d43f88785001e0374080891104ca18d43a486d512a9003e1be92f28017003c492800b048b06a447d400b801608044a38525032209144b08393281509160c8800f124a002c10089470a4a0e641ca83970a9650244358709109a256c64c874f0d6e003c13d8924801f08044a38525001e002c12289610efe256c3b889550e963bb2122c70b0ee1003e0058201128e23ec1228961001e205c4228f9e848b002c1008947062e256c2928399072a152c435884d19321adc73f874b12a9003e47d800b0402251c4b0870b06be09143cc86b7123a05cc1ba9421256e245a005c201128e14941cc83950016237400789250ac2055425a88550f8a15440b0456180162374100894707320e542b08c9910aa1e140b0800f0f5624922b0c00f124a002c10089470a1e256c28589370a1a24c429286b712aa1a6493689090ac225841af87990d8658a4407924d2492067c39c856781ba2faa2b0c6990e961c020b0c1a711f5003e00581af11b9002e00589250402251c28589370a1e256ca128954801708044a383950732) (ReplayFast.packedGroup 6 0x1b74ab5870712fa276c1a586731832075427d804b047e505c15c87ad12e24db44dd47ad91f2256c38286dd2ad6276c4be82150ce613ec2b184068ce725944b8840d01ba01fc4bc421591f2256c38286dd2ad61b64383853712fa276c10a868d0e260144339421591f2256c38286dd2ad61b6445d897d13b655dc4c588a7042a1fec2b884fb0f5915c611f82472626012cab8936110c113ee27d8571041608448634215aaee08363d681d583aa08547b6820d22511eb65e787ad2c5e24024c5c8f912b61c1436e956b12fa276c339c9dd232645144b2820b242904c693481310bce1e7c3ea84ed0e4e1bdc9b44131831e1c1438386dd0db20c4c34d95690ce604c49be4987a2a2467c1059226827f2f5c204813f079e158c02982528ae315c48844601831e1c1445d86d906261f543cf82290c01260e38e897f868a2c3a4bec1a911f107ee5f48d2b198e24cc0f681fa92f355dcb20897708de2b1a4b7c5270a522ac24b2c94f12c925ae2b593fc8f5b2f3c3d6896992021e1cb0588e492cb56244808787156904b60ca812c92c316c418945ff8bfe1942480cb95170a206c5c8405580aa24042678ba080f34d1403c84be92bf0c4c382495b872223e22bbcbf90f0e2e421cfc6dd0e021c142d186b30aee0e7ca9f8c2e8cd719ac5c7467388f619ccab481c492b311bc2328cb092ab0c4ca799568891b05fc24682ea80ab01542a6886b249a24cc5ea881b17a1253e2378465185925361a28b388b6b10041fa8f708647521c19383ed0daa063c19185b49293118c40d49478f6254a24a2cb2b09962cba49fc51f12f924f648480fe915b22b43ea965492271f54732490f8d3e243a488c9dd11ce2444265891292770d7c1ac8bb291eb23d438149379d762b32338cb4b0ce22d623cac5210f2923ee47d8b46926b05544df49318b721f2a497c50d163524ae37482f6924b143c59c49238a162cba0d1c225188d01260d1804d009124761b388e49173013445c491ba42a194c90d4919a8061f5248bc16f02f21f3c2468d9e922729fc53c881b1485244651f8a6b1036299a487c03b0e0d24260ca95d4920f11942378b529203348442c8bd482c30d4c34b816091f7132c5b048f98a8606d4ab9828e91eb0d4c2f386fb0faa1cb2448c891018e00b2479c33d0b8d23c689f82d1230d23a620684090b4a0f3a218cbd7081210c420648e793ba4832472c5291c7923765fa8b8d1872073461b48db9fb23e3c0838ffc904b02040dc805f2c9a2092035c46f00d522d623185c2915f0cf435a481986be21ac40c887484bb097498548ad89da504a453c6270c420712448c8910059085610a81d4914b1a6c93648a3807a56d243fc651027e21fa136c9dd04d922762f385e90389224e23d84bc8f4f153c3d3811484db3e441368ffe912312349b0487f8452094a43ed40126f921e60bd941490c723243c288c090c34df43e7c1790f9d21469eb846f2521213e14e8934909b142c2868bc688575074a3b842a908711d428e8e769057117497147cf82de00b2398ca7308c62a2a338c4cb1f81184e34087cd1cae20ec0ff8a090c261a0494686ad0a861a0450487cd1cae19c441d8aa70f0e2bd2309c5430502184a356c1a903fd1a061c881fe8ce31f3c3988d8c8b031874227456986a633020ffcb6b0f9a278c0ff42d9831e13c2163c84308650ad6278965283ff0b1c5b340cf8a7a0df40c9870d1d1e07fc06780c708f21ab42c041d1867a0d7c1c3880f24924af49268d9910221fdc16c868103a20ad2163cb69109a1f345048b31052211bc1a98569058e148472b86290ec24b84b2a8b6f0ce2585c2858b5a8ce30cf458542c788de20ec5b7852706be585cb09854d067a18d44358875161649243c2961d07121adc3388aa72b260b1c5b54671a49a06746948155282a2c7a2b4c82b1cae49b43b0869b16160cf433842c786a61a6caa082c9058e0a6407f82491b92595216cd24928da16fc35d815705b215a409d877685b30d0c924946d0b7e493435d8d2905b2055c15981cf839e07443ec484d96d221445048b31109a2b74427833f2bde2a9c294925101ba14f4ad548558e96036c73f88c50fdd2146426828c909f2b7421a8b4e909b2dac3e6853d0d860df40da46d38e96063c3cf8e510b721b4cb294011859a0042423c74b0b6919c65b7867115e91fbe36685b8886b0cfc237850d016e1844427931709be10d442387850fde2132427c33f10da21d43f48785109b08ec18a95d0847702dc308823a907714345a7482b969e143430947d58c4a187c0e246718a4e19921e9c3d30ce257a23e6c53516d909f6499924d10d614a4286827c8a6b1f540d98534824716bc9bb40618e02048c03087068b8b0f1424e45358faa14d43e68b3110760d040d5882b16de1714553483b84aa06ac49d8aa716de181c5a747cd8efe2daa3e4c35d098d14d650485350f921f540d587cd15e91f2629a87d51412353c6a58ca317ee06ac5dc45358faa2cc45b58751286628243a885350f911f563ea837f10751f565b381b50faa2cc45b484b516dd1f56598828f14122134af787d4909b544414740f5893a1c3c2a08c2701e920fe0c28580907720ec5988b67050228240d4883f0a522a9a3ecc7730fb120fe5b484d115b91e26287854d10a621a20ecc34f03260a5c0b98375198655a43c481d8842b)) (q (ReplayFast.packedGroup 6 0x4fe29b9269000a23e40d489f7069607540b185e9113a092411f8247083a04fc80a84ed142652444fa42e3948a295454781ed05c502b6b1980ad0a9a21ac43794970f0219845474253800a23e44ad82e513ee1a44488825313160752172c8f913b60014507426d8a6e26c4339937d097205ec9644253890e25c2121c53925d61d02098c5370261090602683ce8257415c105902682271c1c27d812b0b62044cab4420d8a1a25220fdc63b123d077e234881a82d757f4a129584815b286c50b881b143901fe9ff853708aa225c45b85fe80f72a3c2318a76800b001414088f880b74bac21581d502d6058a002c07b00b645a44b885e301ba23e44ad8e57000a06a4336807f012a4d1410080ad080e0ee412093ab12f213ec124901509da4df43e39368815b4fe40fd40918416024203dc8f900f6121c4b8805a80f7016c47c895b1cae14dc0218051015a06a4002834b041a56040ef947300f610fc5e08252841b395c29b804300a206a40ef956b02f60d2c1c684ba83bf55dc2f8820c815b016c47c895b1cae14dc38780512aee0dc43a3863525d610ac0d480050be202b40ef848714660e120efc00512b6016c72b88f9035214dc387805106e21d1c31a9577015a1d1436f8649114e4bac21585f103aa15c427d40ad979e112c46e8577073e132c330960d0a9d01a60bc937c80b7077c034853700b601cc47c81a9015901a647c800500d2077c9c681a901ba016c4ad94610a6e090c0b185a70bd6173c9c380ac80d323e40d481df01ba016c4ad94610696090cac081d5183251cc03d843f00d2094e24684be8487253c344896883bf016c22a413587363e72055c5f90b9a194202dc05b12b6001447c834b035256040ef848700e602ac9a2813526124fe472d41358a6e101c09a934f27560f3c23a8a890f8e12e209ac2410b6604d20efc8f9000a016c33685f113ba06a42f1895b03bd09061b8839283e7038406f877283bf451490a9193041612241d8405b91f206a431a800503be4d3c984805b048e25cc458895b09f6090a02dc1f3000a23e40ef81a900b618d44ad834b048600f49a7930927560e3412985e504824992129c1d50312012c0f495fb119612fa121c94f09125904480854d0f0e21acaed8bfc83e7001447c81df269e4c249d581a900b618d41a582530c0616444ad84fb129e1224b2085772ca215320efc53711f2016c4ad800506e24bac3a2842b0c861b940ef8247159207cc0b141df91f20dc44ad80050696077c0b585a104a5077ea35824303be1f3caba4243800a23e44ad8135a5d610ac09a4241aad60b9c172879e80b723e44ad8005069608a4121823f0a6e1f740d4805b269e194498485d304824334944424189f6259202dc95b065208a43ee823f0482089c197805a826b13ec564405b92b61f4c4ad800500b62b240b184fb031617c409a87b080b706140c487cf00b60f0413647ddaad64baca84473585561cd2226c537089a24f23cfd56b1e725084458934f247512ee29b84bf097621f417385d70a024e223c1c17b05a51a262868a83171519b620684090b4a4c22300d3090f1917ce2b785f289132a0c54a448783521fea225cbf30f0e2e221d8cbfb0f0e2e4a1cfc3b10f0e2fea19cc50f15f901d603a93b8861714dc02842198dc6071210ac47b042905fe0bf8c32825b14dc22a84530e66107409642158dc62f7a0f9c53712e2114c20f8cbe825b174c997401f83e6126a002c8f90502256c00288f90a6e0d2c1c680bf003e262c09885e709e61e7a00fc537031e1c3430087050e0e112c189869b09e608a44aa8131002e007c0b7812d0d110816189868d0e0104ae38289610e0d00d601a8080822719b415c86b2806b00d47af8205223500d61078a26800b00d423a88f9042a25f49b4805527ee577401d8313083a1b74ab58c410bb2276c002896511f2276c4b795890a6e256c1a58bd708a60374ac0933b10fe04ac0e48977022611bc2328959043207b468c42f985f2121c244818b20a50be68e3818b09164112089c7dd0fc649343c1811308de11944ac89331791015636c803b0bd900d6abb897d042a14dc47c895b132a179c934839f133625c4453803503f6058c204805501aa1b7460441fb880a01cc9a2844480ab25c406e91690c6a14dc93485e7114e17a40e282290e2625f447c895b13b60d2c0b18409048e035480a838d09da13cc19c88a313424df415c800502aa01540958f2b1f4e122c7cd412b8412379202ac05508de07eca488bd0806b26544cd897101ba23e44ad897d042a179c1cf89db11ba25e403f840912e20094ac0853724d2179c45385e9038a08a41ec834b06fe26849fb8005006a091c06a901505460e34279830b1146200c17c812b1fc23eb42458fe4806b01fc25189171e5a06340a982a306161ff4401930505f24e4c046803521d926864b8936900f2267e2769014933723e410a89950bce17a429b9269038a276c1a5899f13350e7eab5953f0dba0db4476839e933f23e44ed897d12de08544ca85e90a6e49a42f381c5083a55dc03f845301ba241c4bb499b883a08a409f4995842a256c4c5c0610b461bdc2f693690b9a19ce27e8bd684c70134b1a4215842a23e44ad87050dba55ac36c88bb0e0e25f44ed867303fa1a84346841d0f5a25940ea826309f51eb645394f68ce7085447c895b0e0a) (q (ReplayFast.packedGroup 6 0x85e10b927284a70bd4129431d8e962314543869910e20c7c18e92d30c3a13c40e287430b9a1bf217ac54905ea14bc5bb42f585ea0d741bf811d0c8a5744407924d2492067c39c864b81ba3072322c54916ed0bd60cc837f05ea037440142f58c8a15241ae819906fe04742908b770a5e1facae88373101e4934924819d0e721cdc0aa8b730c6a1adc116927305ea05dc61781f9053a032c78081c48c8b1524a29859796ee14bc2cb45818a42405478085808b2f2ddc3328af682eb165c30e862312621b9434981748b2f1484b0f94e70f2a1a9432587ca893f0d4429c85210e1a105c2cb890901de03cc065802d202a110c78080570c3a01641f686e5093e1d2439095b28b2f14e4357421783d6085a2c3c53d01ee56aa15ac37b0e96231415a8669063e161c2dc822d0389161e3a5868b25a515261bf8549023915863ef8b20856b15d432582b48a931df45b945119e0219e226fc6230f29109610e960129963f0a0a1c45f110502e605c814284a7069c554411d96a22ccc129811d16e20d7c2638b74823b047459942e59d62586a0d2c32309210476129811d05062b140d38aa90a5e250c12a835f020a514c0d28adf070e203c408924d24921fa43fb8d99033e4af40aa86b70a925054586830305660b94214411d834e137c5b88353034e4d2c5548b730a5e0d7c3858ac515ee18ec33294710b2e0c3c19e88cf11a60c0458687f30f022c8434d942d04c202fc5ae820b16ce144432d811d08e61094405454986be2aa456f87eb2ba212ec40744df95ee2dc4a2995950cc90d863a58360831f1d2c0c742f3852e0d4c37384f905e61582114c2292b05020e3a5808289270ddc687448786ee4b0ca1085490e91050e22f8142828b05140a5802c85b31d2c732869b0c3e0b64380436186f61b4c275947d0e8a191416c4083a8ba1b5c04184f509d6192c322829f038a1a5c1b0872484a72ccc0d3825315522dc45ba835d2a020ada1f6c6430b0e0944372817485e3089ca28425385e22ddc1f6825316e50fb66cd8b73064f521c36a83ed065e0c7437e81670e4d0bc640688271666069c178418f831e0d4c7308487108e0c9c24992db09be1c9a249c4ed0c3e1f5439182d90ce90bc65548b7716ce2c849468af7084e2c345b98e6103ce399427682f115be244c30f86cd09250bc621e924d101e0cfc1788ac4904f20345b985f716ed20365b9874b16ed1fae5548b6715be2c843f5962890072ccc5548b6715be0d7429695f483b7076c01647fd8c761bfa178c35b05e11de619f9564840b0d6c17e82950ef208123fdc64f08a91fb61a986250b461cb23f1d1c324060fdc7c547dd844a0dcc42747d98ea21b5449c47d38ea2522206cc6d501b11f1e529846f1a311eb64ac8a408f3f183c205935f08510bee1bb8749298e0bea3c4d27508151dce04188850a9226423a0c33f11690c66115861685670cf40e58fc306320aca39dc60313711cc6234854e8def0d7c1ae8bcc8dbf35eca158c7a8da311a469646c3867e2b62172c03905c91a7e3ab81e68d13193c08084548ce703dc4a8466188ca1e2230bc373263d184e231854e817302e441345ffac522b422fcc33f152d175630884630baa1fb4a2c45d58a1a2114406945a8b8b132c4b345b188c6119452245a788de22a420542438a1a090a2bbc0b7152d15c65f38869173915262ea953e89f71a6c38044df8d160712261c4ed28e912ee924924d0a6e525c6cc92bd09fa4caa249c2f32a4112364fd80b7159d12265a984691679108620b87ac80d701ac39842d38a4a108202ac0550be106060c082d2857b0af445142d98e960b620a6c14d0b89121e29e86c288e313144a041f586da07d2225c711184d110619e894c887f0d7449d442b800a184a14fc6d1053d066e17e819a8843142c24943c186ba55321d8c52711bd0ea610889b6874f0844238432f8e960cba03fc45500fe174c47e439f867e1ad21c9c34116ad014646787bd257a51b46cc8051021d0e361b58537249a49240cf819d01ba055422a88b70c6a1cec261434b8a1a142c6b3432f8d2e1522194c50d15e10c8e1d483a70fb10b960948826847f0d6c11f42e38c1a3122136c1551321094e3a58322848f58241c342438f1221a430b84df23ad08fe30b8c48845f27a459c4205867e22fa0fec50f11c507a62868e86827f490c34f81c4826310841174113aaa625349b3400591f20a0400240ad830a2a2202dc6b71d0d01460aa86350d6e037479c4005822614dc002956b02f64ee2002c95b00b6044c0028131151209b40c481d4800b256c29b800511f206a402d9633022611d4348834b017e31049b486b703fa04c41028713045210740288a8902aa06240c2816303aa09241c685d90dee543c92b863509e602b4ab4807b0526524c1718463143104c602d8113000a23e40d48a2d2926285202dc95b11f2276c002811306e227dc544818900b5044e4ad8113048623e41a5956b06da05ecab584bb178212fa089c95b05ca044c00288f9145604c413681d509f6062404b937d097e19cc9a795a5131a07a2098c5f114d2261a089c8f9000a0b944ad8691069627dc0898e57133224441c681308227094c00288f912b60b940d489f70a6e1a441a5838d027e062425f8fc726fa1adc27684fd0a0219cc08986350156176420280ad00fe110406e94f100f5) (ReplayFast.packedGroup 6 0x118c36846278c4e0cdc185474595460b8c5574743982a2a92398c6d3155909be24f82f4848b2ba40d2cafb0da6069412281af15321d14137850f0e8610ac1a487ad0fd61cc23fbc2970ef51eb6622836b098a1eb23a2c26f0e862e9c66381af0a52143c2158a4708de15344358745249a10f464e47df835e10aa3d6c23d0fbe3a2a3a1c26f0e8606bc40145b18b621eb23a1c26f172e2e9c5d2852709a206bc50b426f95322bf457f8af904de1d5c37e850b15e2118c02e86b709f509160d28afb0da61d4c0d7824508561dcc3fb850f153227ec57c8aeb08de1d0a3fbcafb048a0b6457e4245834a2bec36981af13b6091429a85250fed0916122826f95fa50945794245835e2a644ed824515fa079457542458a162bf44fd8af50dfa241c3a141a5834a09141378aec8fd70a5c3bd8af284df21f457f42458da62bec0d28a9915da21a45758afb034a1b4c1378a9915da211c12288770fd6214c65e47eb86ba0d0429486db2ac615440cf843d02aa037465a8cad27aa053c35081510fd6063243bcafb034a1b4c54c8aed108e0d74ab1855102aa26fc579484790d2211c575486986ba26440aa95630aa1211e1ae850f108e2bd42629548848b10ac1ae83410a52143c35a84c5048a39ec2438853193610bc51d485386ba1c96ab1843c848b0914521426f95f654c443b8afb034a1b4c392826e909f0d04287885284df2bb41ae83410a1e213c137885310d121f625a8af890ef1b4c54c4725aa621c9454c4853898a1ad2392caed06ba143c427885310d21c9426295c5132121a665e942b189d214e57688478daa211a427cc4d285632e2423c35d2ac6565c2a84245885e32e20d2cafb0da609140d28afc907b0eec0164431813210c226cc35d09b1069633a82d9114a0ca454c883d108e0d742948191065224345798af915ea2bfc5788731098a11cc238870b0732499c11e890b277e5024436813700ce056435c86bd0c6e028c42581a4908f02fc1ae852905b222941948af915fe2bc45758463262e2164470805d10d6055431a86b7249a211a41ec529032222944d78ca1194a327c231931710d621b4926884b107a329c385836b1b3201743d9810f02aa019c35b86350c7218dc4238ca32c62131423986b902b20e64a04813701460692423d243001e22b241ec69b0e9607943d09516848b2beca9886d315f62a641228afc8e632bfc6228aea848b2bb441e824515ea09be1ae85290e622bfc407924904dd20f634d874b0f42091457a4725898a11c411e887502be1c92413c0070e052036287840b08d24d22401c5290fef2b3c57c84d113f51fae04988908fbf1adc0aa88ed15d51f2e1c6880e8f53142c57942458e62091457947958da64b2a3c9c4630e851c963c28724886f10dcb14478b82f61e2637584be8e8b21ac1b68297221a2bfa392c725192d1d0e0af88588c970e7432594aa8e6f0cfc28586b48e6358a45674725ac52312a391caff15f22b3c1618afc8dfb148434f46f583522c0a373cb1315a2134458746d3834e06a414746cd966a2ce456a8b2f1662102c42984708d7f27e42058a0c8d4b2b4c2d38b228843112c21044878dae121a349c369166a2b542b08b2c8cf323c484e46758d4e360c124958a8cdf13145b04669941a28444fc878911d5199e5068a11081627e2320c8eb16f1189e7089561008518662318a208b2f2c2c2648b048b272c2c2628b088ac3149c31d861128d11446265873085eb148431482f4848b091440b44dd867e570226bc50f1625126675d8ac884bf364c5a68b6504be2b6a222c50d16a90f1664184cb18e50e0e2858b6085af2d545b094e1168d0ace37a883c853721d43c2893684bf1194b0c4245908a11c20fec90725c907b6573923515a5079e57e84b515fd05b61af850f0aca07f4262846502d9066e350877b285a1c1c380829b05ad05b61a08525070e2f64624880f2492164c5df87390d72186209ec25f01ba56da099c52103cd047629383590682143ca1b952f150a21dc2c9880f0bea4924b0e86670d7e190205dd5472219027e28e849880170f140058b32811305b465b4087852a07b421e815f2bc5002e586825316ea069c043800b05060cf45b885971551002e044808716e22f8c554800b15bd021e33782832a5a19bc08e8087067a094c1c3881124a64f5c04f8763019a15ec2b7856b0c4e11146bf409f823a0cf41c3881124a64f5c06686d716ba1474126851081130c0c562400b867a1c241c38811032206f492993d70fee1fa4407924d048a26a430784d7158a13741598429033e087c01c800b02521ea409e4087823a19bc06682312a0e04cc3d2870f0846094c082866903361d8c7e58127023e3db47fa8031013e017c05d87930f16021c04483d90bb617c48d2419b8506541c19e8383101e1e94926870915ee2aa42b08b2116ba24d40cd46699afa0c2c334466f823a161c144466997ba36342138d24888b111496383c30cdd19162da8644802f005c00981828b6b19a42da87e28cd30fbc1fd83fd1ee9196e7c5955d07d23de2322d6471f11015e02b83ca84a7094c2a4811d835e04722a4c0cd1d1d0a7618f8988828f0a740a393ba89e30a5cafc85eb2796173c604444382be567421e4253835e094c59943c587220b72129cb7104a62b7a188c3c508850bd61a89655134908d67e183110469)))) (q (q (ReplayFast.packedGroup 6 0x7540f085eb0b9e15d43ef93691b82130a091c70d278a1744953813505721ca439385210d0503ce386829709e20e444cc886880fb0afcb15403d8a860afc4558843007a21fc1b7875b159201f40a7814b030a0c44134826b0f9a03cc6c58bd3098a311468e40f3944a3bac15e407d9592150c421875b007a0afc455818d002e01f423a95330d5203cc0b181d505824fdc275929a81e711d4b1293cb09d60b0409a407d807a150c421875b1592063415f88ab002e048c07981d5081217c200bc0172bc20c4414c807d0305048e7818123059103ce13980f284d712fcaeb95ad0ade547a09ac26b026a3db2135c26b0f7e4362135c20f07364422079c53704e25004b12403d8a860afc455829710fe00f40c2887d282a4d4c27f937d0dd900f61b9854310861d6c14b943d280e06349ef803d02f603cc8c68da325864dc49538eeb10522a02079c03d01e6220c0fa826b10ed220e28084f3058121fe2a182bf036921f614b944f06320512421c543057e50449464319832e0c6215fc1a710850aee15f82ba90ef50046e482c090d34a9c0ea4861a33e441c1088203244e4f1c8a848538a1e2dfa426d23513fd211e285847108e64372421c1a9052120f69df8e8b29562ec411e411dac060474694880e907706442a5886b249a21b41b593bf1d16043c6cc81bd0bea16fc35c84af103e5024051880880a3014420540ed96ca311458e40c592ea2aea057c22b01da106c06280ae90572db421e8b268ad703dc4b844df8ad615b426f47df92e209e48b44617852e185c01e82c48f5b0d4454347958e9639923a2d20d214612ac8f546a587ce47b234ac6a5164d158684e84b123c10c460ea937b02c503ce35486950bc103be2a18ede8197147420b80f301de032c188802c88b31c3c29e845885df0d6cb0082ef2a95012602487df048a1b4c02486d1154e158456e88d90e891586369824500921b4455385611ade20ec3ca45618ac206bc3e6479588621d160d78a088ac31bf45b54051a4a601421b4ca9715622aac1b485608dbf28145a9884916b11b4602481af000a0a2a334c669142519c6508843116f517e61b38529033e52ac3e1850b11aa2d94a388b5e8a232aac2d389f4892b0504555443b8e1e10ea1cac391233d0d2e557823f152d0b562878aae819317e497740598a162a92024c05916d2016402482450da60324553836705aa2cc45b682e3169d0b5641d8b31169e0b5423182d910362dba16ac83b169e1d0456e40c980b2012412286d3154e0d9c59880c90a522db425a956316de067c29e81de827f2b74a158b6c819314a4452899d00ff2dbc13d8adc80b3012412286d301922cd402c8aab00fe14a41ad813f101e49340cf8c230aa109965af84cb168901fe59a8aab0d3602fc49f87ad04ca10ac03f834b0a522d7c5a98b2316fa2d1422e882b1442216416a936284cb1a6c3d6893f06964b2c1ca8b5316fa2b845a2845d2c31016636982450092032459a8aab00b2105c29b852906b604fc407924d29aa067a09fc6a316f5032602482450da6032409f82652596125424f896c892b125436886df00fe4b5c338851108c60e4a36fd5890a520d6caa984b30cca118c36f46d1ab12490c36a859b077a25b496b86710682498c1c98b63164e11a41d184cb10b245bc16a91d08ce3562433885c2892b14a434d893f0f5a364c2188495072a4b5c288867188c61222288cd93103619c45b244b38b86206c19f8ae6892b001450986651036118c361426584ca0d6c3a242658d361eb449f884d15462524558413f84ca04fa1f6c387101e49340cf81df81ba1aba09fd3bd1086016409f92cb07da2a940ef86a3155d077e4078817249221144758511178904fe02c813f173e2044929814080b3150c02c81b482832a5c2058aae8193012412286d3153e05040ef84b32a261e541448b3b10361b4424f807f8a6e4ef4921807f01320e5420680f30812125444e80c90ac61ed4a5f4795aa26077c1b3852924861b541de86d10a9a21ac9269597033912ce0ef869b127e1eb469c83950da2206c59d439580fe026420480f301de158c0a282c883bf14a400281df2a2610c45178a5b146e297a0efc00506ce1a6c49f87ad1a7210c45178a5b0ac229820a0c6d3048a012454f85430f2a20f41ca93bd124601643af83ed096605046a481df1a5d12ce0fd920d08d234da02cd3bd0d3614844b880f301de0514065802d0592016494b4395872a12ca41ec3672486267441e933f077a2514423414189962caa09fd243069e45a4324864304a204fc45381dd2a82245c0a04847a95603744b8483d8daa200e29b929a8ffb183c1a387fc886311bc3c343bd877a13f421847ad8e961e82024cb6b048a1cc40248b370f5a2de23f5c04306151eb61b3826516aa0b8c5bf42658a520d9c4b8916901ba18d40cf87c1249a1fcc4078264893f11d429b809908120efc430841f01de114a1f6c09912e2102407980ef107901263988795166e01245bc426f8a162d7a024c245009209bc49f8d9306ce23ec04c840d081216945aa846311ca206c06e83ed170109be49f8d930a52152c0fd88750f0a0e245c0859b164a0c0456440498e1a09141b385290a86148429b8971093e105c13780dd01e603bc3b08909033e032c016924d0f864a5c40788d507765804475804918e90fb61f684548da3) (ReplayFast.packedGroup 6 0x2b6c5708ae7098a132c56e813303a62b6456a9317076221aa160cc87098a322215ecc67098a31a20e9c69b0afe1a7c3ab86fd09de1c1c0b38bd682eb14a402d807d15b62254435924902ae04741618ae715a648d425d8adc82af016c57140c981922ac202dc2bf02ae016403e8aa51556016c54f833f03a62ab426284cb023a2a9c0ba8ab11546118cb0b41d3857e0324558811d1559016e0ab82bf1556016403e81af13ea11bc556811d05861d5c5588a9d09f60d9402d4175858204cc5e1415780fa05d415e835d06660b0c0ab8b65163a5744622880f09762d6a0abc33305860cfc29482550a1603a45be8b231032311444a854d16d2099416089070ce62832074c50b06ba0cfc29481912ba210bc35a85c3101e20443c284c508c649349248551033e055406e836f0e1651b495e81bd0c6e18e432a86570d6e03a425f8b1e81d3492495e870b00ce06442a281570d76087c074879b100e1dac3eb84e90756074c242859e86df55d45b7433396c20c4e1ae85290a160e7c1398b810f965742161c3510e1a21f41cc42bd82ea01f41898b5f165e06bc15e82c30a121a7a189c17500fa142c0918313166a2df40d7869f0dfa0dac50684eb09de241c3d9949511c90c4e28582c3035e2cec07b8313098a25445984313835e142c1b585290a963a2c11e886b0d6e0554a0a8b17188a12ec59842c38a520afc2a182c308de15344378781036a1a6c2bf87570c06198c2ec8706858714a45098a010d3e1bf427584ef140a4c5ca4b886a8583490c34d835109be30f430e8313036f22743814133a4861a6c1a8813309be30f430e81c50626209a0bac07d023a06dc5b0833f0a160e7c1398b7902ea22d45aa42bd835e005a0dbc07d023a048e00b81af166d02e630880b8823b0dec3a5869b29720ad43ca84eb26ca1d1a03ec2bf023a2a5c0db8123023a01f44fc8ae115ce06bc25a8ad4836f048c294811d00fa27e457081af15aa554c36d858715b1048e572811d80fa55dc15f811d02462abc4fa81af153e06dc2b28ab0836f06bc0a4ca9f155e150c555942b06b2551454e40c98a4e0d7c0644123823a55dc294854b10ea1e14436925300fa048c33381af2c522ce2091c11d2aee14a42a5886d24a601f41a3840b0cce06bc35a8b34823b01f4abb82bf023a2abc5568aa513ea131426581af154e2a8454f82c1024610fca158aaa823b047403e8149170628445b184c50ce62db20a4c149023a01f4abb81b7035e0af41ae942b16fa2d7c2628b6905822c8c3bc856b16a506de50384c5036d0af63668b3500a22cea0dbc5291412284c35f838d11790526294807d141e2dfc1a3827316f21b6c2b58b54823b0474abb8583057a052459c8b6306ba1314265813f02462d220a4c2bd2aee06dc0a442bd84ca2d7c09184c516d10526a4286cc823b01f450781af01dd01f608e81490a5255dc03e854b10d649340828017057a2b9c1b58e8b277e043c6cc86b70c6a03740aa941515a6057c79c87cc857b14a42a5886b249a041415f82c30f9a10f4a768694823b0ccc0a485292aee01f42a588750f0a58a4435924d020a04743e686cd087a0dbc34a8297221a2e0c2d38b7c823b0ccc03e8149020a005cabb825505820e5408e82bc872b14a4abb854b10d61a541cd8b831a520e521cdc5290a9621ac2d384bb16f90cce0a485292aee01f42a588750f0a58a4435924d020a005c15f82c30f9a1b3421e87530d2a57c444242c38a8609ae4ed81b480fb041413581490a5255dc03e8adb098a132c56e8ad702462b9c25d886b12062b8203ec1490a520414161833313b601f2161c1490a52041416183338f9a1314188cb5f09a22d8a161c1492aee490c9de82c105862dec5c18b2708de0174acc8858858714a408284d10cc209945a982b922d2102420685a50bc10af65bd8b83167211bcb0c411d8a52134459a8b7d129604745914149857e2a5c082826902920afc55782bd15560b0c55842c18dba21e215ecaa5098a132c3e68aa10247490c36a81230bdd052615f8aaf0a222a5a091d5250b71005e00b81490246053c6c186a70b5a0b22091ca0f002e048c16082738cde2daa091c149057a09a42948123057621ac78784bb1701048e1348529002e0524386835104e60e0c5928ac9166e0d8c1808122857b005c0a4870d06a209cc1348529057621ac926956c8577153c2a5846f04dd090e2388ada8293283c135814f002e2b8c134852910fe0d2412181492a66577c33b833305761f345bf850f0cc2590c46388450a9a11ac18582b916790aee4298b7f2c8622f44eb8b248533143c572426b84d6005c14c8d89098a132c3e682bb1ac90a6600b826b04d20a6429484d1057a0b069de82b911f50af63e684c51b090a6614c87cd078a0aee9de82b98a6e025c3d880ff01f61abc06b4299898a320a121c3490486005a135c26b141d07560ea964284d709ac5bf4273852e21f4aef426b95c6169c5bc41f383e6088a134c2bf1559090e14b8c8e83c31324337885316fe2d1c2cc8b5483ab19dca99414b8aee42f45cc41238a96254c43a833f0f0a2acc75d8ad281e71194121407d8a863bc201ec15f0781005e15f8543115600f43868ac9002e052c0da836f00fa26641888269057a0aec09a93c90e4d005e0c68ac9007a150c15f88ab036a03cc03e8999002e05e4091831102c6)) (q (ReplayFast.packedGroup 6 0x3aa13dd4c300c109a6ac98101082e14fc28e81930e1a1a6424e83c30e7d097e1678b1515a2059c58183652ba508be2648d62827b02641db840880fb1b4c03e822f2ae601f40d386ad0a4a2d8403e813d034e281c56d8b5f09a210d45b18855169901f636995730da601f409e81a70352005c37a81ff08e221b492993d71672090e9a88b3683db0d64217407d8da6069c1bf81ff08e221d43c2886d24a607b49eb89ed027a0e24a9b928d164e1d2c03e41ed834e0dfc0ff847110ea1e1400b8ad12ba20d64a9b8b00827b07b400b8b0915b62d941a18527027a06a4597957315e619945af413d83da04f4117c1a9165d04f60f68b5b16ca069c5038adb002e2c2412f835f0296574458e880f02e649243f8961d14b21adc31a82f703d654dc579821d027907b636981a7035207b4ab981fe83db06a400b847110d621d492487852a6e05460f6816702a207d659d9235162d059e58a9235160105464f695ff1651052e91a838b13d901f617e8b24805311bc014405b96f611bc508403b832a11e422c4017802e1b4c02d803b00fa14240a594b905a9052e03e85090076016c15180170092149436981a505aa1a7c54b8123953e2ac413d8aaa80fb00ec151801700921b4c0a884c5154a0a8c00b804902a213240fa8167034a052c10e803b00b61494369814f0d425634b1081c9045e0d6c19f960125ca109409188110c0602c42169253258e01f4a158bca845f2ef45da838f29862eda0fac2a3002e01240a884c502ce052c01d805b0da60694552958d1b0607243018425153d05461518167029600ec00b80490a4a1b4c0a841e5898a2a920e9c511155d052e0a5803b8076016c0e995312aed074e01d82a3002e06941b3805b0092074c0fa81e5098a54c4117423f9672102c59a422f965e2d8ca158b5e83eb0a8c02d8017009206940d781e5098a54c4503843116bd079615181e500b6074c01d8017034a0d9c0248525047a152c0aa815f10da264409941e583a600ec1518017034a0d9c024852503ca07d426484c5045e090c177823f125a2f645b28b4b0aaa2d62121c05b2a622cba117c05b2a622d8a0fac5250a9621b443a92530f0a580459c8b3b045e1c241a383af0c2a20ea0f2c1d300760a8c02d8017009206941a481e5052e0db43bd81f5098a06bc5b18b65140e0d1c36541f586da0a5c15181a500921494a4c854b10d644340d78a1283cb0a8c00b804903ca13141a481d30076016c0d280ed2b1a1dec0e48293035e08741b381910ce21c241a3876f014e1ef43f3843d29d225ec52a41e58546005c0d283670092526411e815f035e27fa0e9c03b0546005c0d2836700b6012429284a303a607944c88155047a0674926880f03ea090caa9838683eb1d4c3b941e583a600ec1518017034a016c0248525094607940fa84c50486554ca9882c10cca3202121d531057907d60e981e500760a8c00b81a506ce01242928ad52aa64bba0f2c2970546016c00b804906921dec121836d052e21ac8868ae683a700ec1518017034a0d9c02d804902ce074ca9884c509460af4642872518c1074e1b38525047a152c0af887518c64bc462f4167802e06bc145403b80b60a8c00b80490a4a069401d81670a12142ca5c81d303ea16544918b6504f609ba0e9cadb15ce16546228ad282cf059c01d805b0546005c0248525034a074c26282690b2a07945b28b5f04f62cba134c2a3002e01240d2805b0076059c0e984c503ea1eb44ce8b1d16be1e4c5a641f58546005c02d80492a6203b20f0cd67288235aa0e9c3670a4a08f42a5815f10ea1e14b008b35162e07ec0f28b3a82cf0a8c00b804902ce1314264803b00b6069456d8ae115aa2b5c3d684b308c655ec56c41678546005c02481a506ce08f40af805b15c22b4c0fd8a3115cd00ee151805b002e0124251869f09e613ac37e87570afe1a6c38687010e0e00ec0b387690d0618bc2be85fd03ea1bca02dc05b002e1cc20a5c0170da62a5a02dc2a3002e01240a581d300b606945718b7f068e2cdcb00823f1022075692981e08297052c02d885282970a8c00b80490a4a152c43a8785034a074c02d814b15ca1a8c56a41d3835e016c00b81a516fe283c0abc1cd16f1016e02d86a7029e54ca08ec46f16f9016e00b86d3155a016c1518017023a01245b08b7f109e2cda02dc1af05460474abb805a82a306942a588750f0a580454f411d802e1b4c55683830546005c02484a304e604740d285250a9621d43c28ae30297580459b4123ac02532c26e411d835e0a8c00b8049094609cc0d2811d1b261a4401980e30bf10476151805b802e069402484a304e65264507401780b654c400b826881e72abc55584d113e903c655789f51546052c079401780b654c402d80170b2a214c02d8017029e048c1ae859515c65744408925303aa2dfa00bc12306ba055c00b8ae32ba2203c408924d24a620ac08e850f285610f45b4401782ae016c00b81af029e150c386851f06a21a9c4338d830ec20dec24e849b1e0616ac27a850108ee0c8416585b90e9257b41e9862f0ff202bc0a880f1105905d658b843d1661055e02d893f02460d740ab8b7f0a1e50ac5bc415786ba055c2a881551511055eab18ae4802f016ca9880168267494c08ecb2708162c8a03ec5711791016e15f805b152e01f40ab811d02ae05d4294805b00fa) (q (ReplayFast.packedGroup 6 0x31603e8a971532580440788112492494c475849515620c7455640b980fa2aac05c807d0192005c54d8a971546118c0e08ab102924a343a58aac817301f405c835f018902e603e801715360cf41c3880f249202e4062c587156102e62938beb0e7102be05780c5017203a4076850d16a503a62948191002e03a426d850d2b120ca43618b0715b219941028b59024b2c6c5188b54818b02bc0178017017204942868b53160e2b640a996290a9e203c40a8489249a49243f08551093e05545a7815f1636031418181cb025a1fec5ac412da8da587431a86570d6e085a076c8af01d9049607480b980fa02e4064c50d154502e600b807d15360b0c06440af805e005c28e80af01720d74092812d15f22b84587821d067e574440887e9046a072c062412d805e02bc05c81250a5204b42a5412586ba049419e8153070e153c4078469249204e412f8140827351c409e8aee824b14a400b8ad1048a0cfc332825f162902be01780b901d204e42878b7b0e1a005c58780af0b0e05a45be8b6902962de45918699029a02240928580827304e40a181530a9e11a40bbc13d15ad054e19e84d8828710dc2a784690286161c0a0414386ba5744407924917dd050609e8b4a8273005c2ff8817108a153c234813d160904b64578017086e316a074c5290a9621d43c288af04f502e6017807d017204f455040b980fa02e42348aaa817301f400b854f10ea1e1454d8a9715560504aff8ab0816b180ca70409980fa2a7a017c0e9165e0264262807d01d200bc05c8a9f0a52005c5818b35166e2cb45768b310d0e1a4c59c8b3b025a0c9a04cc0b9005e03a4491807d002e2a7c0c885290a9621b43f48b0315aa2cd45968aed0686184423185d5043a0d9c11b87bb11ca02d415981c903960554595957501322cc47c48159104902e601780e900fa2cbc05c84c5020b25c459840b992462a7c294854b10da494c56a8b3515da08fc0fd8b3b009f1df459b402f81d201f4017804f165e131400b8b03153e2cd459b8b2d166214a43438b391842254459d404f81d22cbc074892300fa00bc54f85290a9621b4929825515aa2cb411f824301d22cd42318ad50c22248c294854b10da248400b8b0310962104435924d020a2cec0878d9901722cac04c92051576517c02740b98c220e8c0a180b909ca04e4248402f81d200bc59740a3a49a4924033c2671b3100be01780e9098a15ac598402f815e108c074892300fa24845978a9f166a0644294889510d64934924858716761c2c1b5839d021e366495e864b0c6e019c35b8b3108e607d40ac94090112028c404802f0ed904fe56a8269160500f617e803c81d305dc0748d9301da0cf409f8ad9116a2b8209fcd9301da22bc21b813f16be13145b48b7912a223f436a8b7c827f14a4b149317101e592492687672ae903b600b8b0f160e1d0456840e982ee03b40748adb098a25c456e40e982ee03b4074813f16be58a4408925308162d8c3be897104e504fe0768153067a0d7428584c5070e204492993d7045a04fc5bd422d8efa25c45b5413f92e204fa074c17701da0d7429480e916ca58a4407924d24921544b0e873902aa12b435b86351e722d6a074c17701da054c19e835d0a5213140748387101e4934924855102aa0dbcb0e87390d6e18d479c8b6900fe2bd2074c4cb098a0d742948255015e0c4cb14880f1022493492492530aa24f5c0aa836f2c3a1ce435b86351e7250045b48b6d168203a41168099053d054e00b8b09098a25c458540ed86ba14a403e8153067a22bc12f850b2aee09bc5b28adb2c52199440788170f5249349248845015e1544b0e87390a9e055435b863508d23ce4a00822d167e2d6c04c80ed07060a7e14f8089113a52820bbc2c102ee01f402c8a97154a2aac5568aa3098a118c553961915621b5447e4177858201f40a98177058701f45558aa30282184a160c07d05862a9426282c0858701f40a9807d00b22a9455580c9028211c4160c971154d0ace308884b1082050c1d184e509ce2ae4247427b86ba005cae88ad084d3271455d425f8a7a1aba0a0c07d152e21b443a92530f0a05044f69601153a2a640418aac82ef01640644153802e2c245688737153504be0a98195025d02260bb8373011200b203ec1a9034e01f4344828c81eb064c2a0844b06fa03d434e82b30b0903d60c9851d08b211e41be80f5029a20fa0a3c51d0a0e106c04f407d835201f40d381ff01fb55cc36940f982e6330c0a380f901fa11244a34151942611945ac411382962c9203ec1a904be01f40cc8113120e05445a98ae10ee22cd20a8c07d04be241c0cc8113035214940d3801704d24c5c106886b10de21d492487a30f0a0544661953701ba1234088426995b22c1c59683430296199458d953715e1097e03e81a7002e06a43488a1313fa28345028a0108c60702089d28515ce2df421a8b5880fb06a412f807d022609ec5c08b79166e2b8c292833f0cca2beca9b8b24822714940d38017022609a41608b232a6e0a32160c2c115aa134459c42c1857a199425a8723057f54dc59342bd95ce2df42688b8284d327fc334953713f5097e13480170352097c5c0814b166d0a4e850920b095647a2134c1a700fa150c0d48269051909ee386853f03261a640a685730d5d09a60c9853f089606a4080959304d21d7c13d869d0bc2) (ReplayFast.packedGroup 6 0x1c1434585d9113a198c30195868167051c00b806100fa2a6c555846f004e1d5c1a6807d002e2a54042d4cf2c9d01865068027002e01f44fa89fd00c2131450489db0a52142c042854d262e0a2c0138757069a005ca6780bf01661b143ef8a2281671f7c3e3408590d612ec50940618eae0d3400b89f70067533c059400f801e23ec0078b4700c2003c019846b028e01f400b81d30a521b9c4b38b7e8067003c5a38147004e0184019800f00fa2ab40428b8108d6142c2948547097621aa042c46b0a1614a42a3886f106a21ac924924d170236645b592bd08d612c45bc8085159101860078051828e283a019c74f0066239a007c07d00c2009c0a384cb098a003c3e68aa113b62d2c0288b44801f132c262850b0eae280c5a089db15422d2c5a2846f00ba1adc380869706d614a4237805d0a9a1ecc35b886b0c6a1c14926800f0bd902ce0e5910680c3009c285814700fa0184059813313b625bc2a580f310d621b492993d709762e0a099c0b300c2051c013807d0f9a04f43a9802f155e11c4435886d249a10f42fb8132827b051c3e685250a1601f40178aaf08e221ac436886f249a494c41a8b8306d63a2c6cc866716922dec02d84b1027a021604285db080502ce0308027028e005c3ab919f11ce008405986d90e0a42c488384bf0552061482d40b3804e1d5c1a688e70e56180c03e8017299e0a2c88382b503960d0c28596390a962b0c435886d10de493492487e90f0227dc5638a9511fe2b345e780b30cbe366495e86bd0d7218dc0ae84b102b2073c8764061829a0182045d233291648b2030c01700fa051c2a18ab728220184a4591fd245a441c512823301163f820a9c6e713f9053601381470eae239c010834d233e005ca67828b220e2adc0a4820303f245420a4c8611449051e0d7802680a301445a4414396c613145b6414183ca2a9a09ecac71596203455e41218a1a14a42a5886f0f0221b43f4834308ca02dc308823b085204f411c86630f4e0c541fc8121047904fe6a283a31a6904f623182c7262d04b61b594ab095a4c2a092c52909a21e1c304412381464e5a07bc53924d20ef2062c093081102e6463884514c5013e19e94e4805f2074238402790fe02e40138b2d166a118c03e8a9f0a1a00bc06e80f7123a2bb2013c07d01722a7c2948ad5005e037459a8027167603dc5768367033e1ef4929804f047d009e06e810f0f821fcc07b802715d902e603e8543036a031403e8a97067e02e455180c9002e2a6c0178aab08c6585c07b8ab115320d2c2e38aad146213842718205153902e603e92cb01720316294802f01ba0d740cf924d101e005c95b85fe817301f400b8a9b152e00bc05c84e109c6149c2928ab1154e03dc54c82050f062a7205cc07d152e00bc05c80f7153258044089253092a1df455640b9952e048c07b8a98805f01f42a1802f036902be14a831b0879026645e80a3075d01fe58a81cb159900be03f8b35005e01fc04c80b9015e0314294801716062b54596861108c64c5c343886f16721e0433185d9166e1a643a58706818b2bb43498b3a81730264294807f005e005c5818ad5166a0d0c06280b90b0e2cb436d9317167221ac926812481730d0c59a8b3b025a2cb405c8b39124a183c5f586fe825b14a42868463262e0174435924d05d236642568b3081731c340b48b31099202e2062c01700fe2c0c56a8343166a026429480af165a1b6c98b8b3910d649340628125966e30840418174818b01fc04c80af165a143459d836b17d64efa057c02f00fe2cd40578469017304f459540af80fe005c09f4099813201fe01780af0172031403f801715f22b84587821d2c020cfc40788110fd203b45be812516a614344ab85c316f611745a2849f16d2109c5bc8a311645049619f851d046a072c56340eda49a154492482e92c3a12b45b4407f818a02e4057807f005d03a60cb814680ff0d74294801700fe2b44567833d02a619941c3931715ce203c56c843b0a7a4934075845715ba1924264843d15c62b5c569831d0dae1a34a7086ef0e0501fe294833f2c52203c4088817249a494c422855108164c5c0aa807f16ae2bc43328b5901d22d3c4df8b5481d310f4092407fac52203c926855102aa2044929840b0a5203a403f80ed08762daa076c9bf063a2db203fc0ed12e201fa076caff05d22bd2074d629101e49342a8924904be03a2062c12d01da02e429480af005e005c2a18ae1161e2d4c21b850d0a9a11745a2849f16d22de40628b7d1a464a343a595450d6e260459140c5867e0d7429495d1158e203c1819249018a0f0209cc22f1b2104b607680af005e04b45b4813d0fd504b6264813d168903b605c80af005e03b42948017025a2b645688153262d04b62949629101e204440b924d2492494c422855108164c5c5ab8b07025a2d3c1748b59290a2d52096c4ad025a58745ac412d884e2d540418b1a81db095405c80af005e005c076812d15a224145728587096e2b9a096d629101e2044926924924a61544205858717060ba4b0e84ad16d903b6057802f0e1a03b40b48add099205da076c70d017202bc0179629101e493492485510b0e05a40748bef16dd03a626484ad2c3a0502062c4ad2c3902e6017807d01722aac062801700fa2a6c19e80c9152e2a8c54c846306d2171c27084e30a4a08145538c1b1539))))) (q (q (q (ReplayFast.packedGroup 6 0x1d8caa781eb0c6a020a01dc0c301820d74294802700762c4c5839563033a067c0aa80dd189227bc3018c152aea164a01dc0c30182150c05e8245009201fc078803b0ec6214c0138033069e0d7406582970af6077465795cd058a051433b809317b204d456540cb96fe040c234830480770124013853d090e043cabb95890076053c60a80cb2aa232aa087c0f308d2040e1ae81032ac631244f7843d0c06131458d8c151639040e5ab8b49164e0334100815f028608f2079c35d0a520c142a6886b249a0674136882a81e302f40248027069e0d742a1875f01e2066c5aa8c150c0631245bf40f1aaee03c430d814303f503c65c1884f16c903a640d83051705030e0608027018602f4122820d01d22c540c78b1081d3030429480c3262e02f4122850d08c6171c187820d06ba21ac926819d02aa21b442587f1004e1524024843d01e22e0429e8b25052e03a417d40f18a1a0b6434d8b292a82061c01982970b2a04dc0a29567079e2d9406284c508e6156c5a540c3804e152458380bd048a01240618b5905b22d52074c6e104520bca061c8eb188a235458d88450b2a11c45a640c1834e2aac54d80bd0092069403f852506b6030416a8aaf06821b6c5ec85c725de2a8c33b84690282535c55040c1817a069401385491546083455882d9155902f61418026813f11a42e240998e1e14e423a89bf02de05e4074809e81171314423408386b6098201dc51d007501fe25186d080fb06543ee40518326068a010c2310041012615180488067030c17840038182000c05e402780fa00840198017152e14a4028802715c90146010800f15b1009e568868715c1003e0108ae3004e003c010803300fa2a5c0a380b315ce0144a4987cc80a30084013800f00660a6457280b315ce005c568834500fa2a5c211805115ae0264a7040518042009c00780b315ce005c56883450e1201f454b852909920ebc41d860b15c100ce0108027001e5094571402181062de40a38033010600840818a0e80670144019808316fd01460418b79002e003c2418021010601fc5c08051292611bc2948b11088a2d545b5854d0242028c43540518106014203fc1470106003c03f802104025384058860317022de41b58529141e11bc3d7856724ed020e010808b004e003ca12852901060af4059c753062d020e00b8147004e003ca128021011614a40a9834300fe020c287866109a22d4cab094e10f9a02662cc86030131022e0078027284a051c5088a0d002e27f403f80210a52022c3438a048117284410080b10f3e27da042c9dd061604e203fc147004214a403f8085168a13445014085804e01fc38a850f028e00842948a35141a252c2358125029a0af42c18b7880ff009c007807f169250945a3407f804e003c00b807f010617c40f18b791592176c0e593f0810701fc0a38027001e005ca128acb00b6078cb27407f828e00842948027001e005c0a98061a84a2c42010c061028e003c03e8aaf004203cc078870f0a4a0c2c29a406180fa009c0079425155900ce0138397001d00a6926819106d6043c0f980a6801f00a40078ada805300a40078ae2805300a400780610066051c294850b13f22b844288ae480c300a40078027035e01844fc80270a162b842188583159d018601381af001e00a43ab834d002e27e457394cf0a160dac2948ae108de153402e88e50f6621ac35b80df01c218e431b924d033a12ec3808add0cee131435c8159108e046c8834033802e2b42014c07d152e003e0078b61001e051c03e8029140e2a9429483108053009c0078029002e2c243ab834d16be11bc0428ac08053003c0a38a06801f003c0148529006601845bf84d116f1018602880338052003c0a38027002e018401989db0ea61f34262802f08e2016c435924d105604cc858953a8067051c00780290066018429482bd00fe4f5c01788bd09761f3203fc0330a1600a40078529057a0dac0a3806100fa005c2a1805b16f63a1c2a686b710d612eca08870123fa04f2030c529002e054a019c029001e051c0138017006601844ed87530f9a13145068a110cfe183c0454061802e009c0a3800f005200cc5098667142222f401784bb141100ce5278a4d081622f4463884508e228244ed84bb14a100a603e8aad001e142c0a3802700fa27d401089db0f9a14942628aaf00522aaa010c96f01e5003e0078b79004211bc03085290a161534435924d0862009c0078afb1e1e2e04019805d1b3256641394033801e005c03e8027028e2c441a68543282200cc564406180fa003c5564021828e283c007c00f0a16051c01380610166020c03f8149029a11940b489db00421b7c4ac41698a162da457c84c5293105363c38af8829301fc0138f0f069a005c3ab94cf029205340108906829b2b1c5b481cb098a441a0a4c5290a1615345638b7d10d6072c1b5924d220e3a1c0ce84c50d6e055425f8b6880ff009c03f828b1e1e009a03fc5290a1611bc2a6886b0eae0d3400b94cf027a01fc01080d71f7202dc25d8b5880431d5c1a68021118a1cac30e85e712bd01fe294846f0a9a21ac25d807e827b11bc09984c52c9e2b0a099d19f220e0aac0e582a905a62b0a041c017161e02cc0a3800f002e009c0308757069a142c218846f048a533c55b813313b6020c2c98148826714a42a6886f0f022c5402e86b70e02) (ReplayFast.packedGroup 6 0x834060407f801e29dc5288687151d00ee4fd80c31412032c067803b016605aca12807b018208340fd84c514d901ee0078a12807714a4007803b14ee292c03f8a708077030c50485290a1a01ec1068a4d067a1ad4051880f007628a203dc00f14a201ec47940cf801e2a44545820d14e5032e0078a93151a083453a40b3801e298452e8a5b041a28f2007c00f0166005ca8880e880d70d3c18c887d052e501ca2781da801f01ac5878033004e02cc007806b01b5003e215852500d6033c26b80cb0166003c2a1835d16260d04ab1842f087a551452440cf8166009c1b080ce81b7544454d40cf80d62c42065c06b001e032c5d480b32a22009a065c033001e066496540b380661b4c06d406b81d2033c0198027085603bc01780ed2a220cf4292806b0166283457c8b5f06b603d40fe40b38066009c21580ef005e03b4a88806b031e0cf42928687016603d40658a05120e171a059ca0701662bca077c0ed004e5444035818f067a00cc215852500b6171c57e40ed804e01ac0c7957701ea5622067c0e9001e00cc013842b019e00bc292806b166a2cbc34380f51659033e007802700d6063c59c40b386b610ba035c033004e036c07780b3019e003c59b80c303fe1114076806a81df003c59b802716f210ac5078525070611bc2a680ed90ea1e141c48303159103a601980db801e4b2a061c005004d02ce059800f01dd02ce0598b7f001e00cc013800503fe283c57d835b035a14941a2850f06b61a8c40881d525dd02ce59b800f801e021e140802680d71494035854c801f06a4019800f0166021a007c00f010e1b242848a0f120e2bec3c38aac81832d4c5068af904fa2aaa059c18f004d02c62158026801f021c3a78e57001d021e0d480270162021c1228033000a1f340178afb01662bca043c0b10a1e00cc01380050f9a030c06d87530bee02cc060808708622a940178a9a81b7055c55640c3816200cc01380050f9a036c4fe80c30066283a06dc033005e283c0598a0681632bf40198027000a1f345bd80db08de2abc338893310265624abb924d01620804435895d1691036e0198a1081871d4c060c3710a7a161448783b4813f096404f40bd9ffa3fec2548ff8815f064405740b988de11945e4409f852a0d8c22140998daa1c12043caf9161e2b1c59180871555024e18f963e810f0bfc1b38086810753845a5407f867a199201ec54101b6124c3b1403b867a5122019c1af004e00cc59a81a7153e14a401d807f0106249459c84410d0e2cb401e8b31166e026407b8b2f013e2caa01ec0cd005e00f4597854b0e763052041c07f0066009c0c78b3680ff00ec01981a7153e14a459a8027167601fc4928b390d0e2cb406680bd15da23ac0fd88d5007a1f0c291810480ff2cec01380bd15da08342a48b2c807700cc0d38a9f0a522cd40138b03007601fc596931710d649340418b390db60c340ce81550506012421e8b1713222cda041cb03004e0b6459b407f9606009c0668283048a01241b38549124a14f401e81df295500f626484c516560804597403b804e00cc581834f166a150c01d89250ebe0a0c59d8b03048a012403f81fb098a2cdc0cd8b2e807700cc59d8b35004e150c17a8b2d041a0a0c576403380660cf401d81a7155614a40418b7b16f2024c05c8b530a7a030c060845d168a03dc5b4803d16461b5c24986430c921a34062d403036d030628780c081732de428785290546009c06680c3087630541008b690c062d144c184c90171030e5af802f27ae2da446380f7108a099453140938076069c555803301062dec287833d16fa02f457c86b526064f5c5af80ed101e1a8a041c03b034e2aac0198027010614342a48b528107009c041818f16f1020e1ae852916fa020c1c08b6881070cf435a835d024500ee019833d004e150c01d852906ba024c284850f010655dcac480cd017a2bf433283871706203c21d8c15249a3c04310882b0af613e4347824d0ec5020e019803b01260cf40138353017a020c0618d93150e1112061c549004d020e28685290a92020a049c35d0a520cf40138093018602f406280cb0b8e0e1c23184690912203c5ab924d18922f640ce8b550c0619dc0aa80f704522d3c08183770dae30bc0db40cb95fa1a1c57840c58126030c1ae8529067a14f41f640c386ba14a419e80bd03ce19942e383871706030c4088bd924a619fc5b282e30b322d62061c469169612d45a440c1867a170a049c529067a009c0498283031e152457d85c708c62d52049c0270a520cf405e8549116a020e578866516b100ee01d8083034e0b52041c03b004e069c2a480c8807700cc05e80270076069c54c8aaf06b60b8c6248bd91546180c33f87428077009c01d81a7031e2ab201dc033017a0cf401d84630106149c0d38ab08107171c0d38a988077009c2a481a7154500ce060803b161e00cc5bd8341017a012403f80830a7a2de40248529090e2c8c0af83c106022b1a041cb7b0682143c013834f0a861d7c35a8b79098a066c5af4033961e009c2a48b79004e00cc5a980bd0092143416c869b16fa55046228b23052e16541cc956716be04dc0a283cf098a11cc23880c510da2d14425855a807703041ae85290a86030c01d850d08c64c5c435886d249a1fc4929819d0ffe055458980bd048a01fc2e380e9105603cc18783772b52)) (q (ReplayFast.packedGroup 6 0x54dc557407f808a00bc2628027000655dc503808b00922d7a022c02f09921314292800f16ca2e0c1a280c11386180c041402b807600bc292805d2b1200ac04780b1008a06a4483854d10d6028c551868715550116017802b0162562429289070a9a21ac92480a300fe48d4292800f03ea0114591407f800654dc03f8a9e8163281401785250d0e2832047c02f0056000c5ab8a11008221ac92480a3246a0afc557402b801e00ac5c1405d810a00cc02e80b30162009c017811302960d7c293808f13fe2c8c662892f122902c601d80b300ba02c205cc3650d8211bc74340b194022cdc0078027005e13140fa8b2f11aa331442280411659017601980b10076132426280b30006009c05c805d067a0d7c0038a0716be11bc1c380592a6e2a92003c3530a3e15a434c92e102c2187c22794030e061f540db8007168901761a98b2f00ba2caa05cc03b01662cdc3378a0f00520322059c033007602cc0078b2914262cec1ac800f004e00bc29284c517022d946628b7d00422452059c03b001e009c0178353098a13245c08b651696017634c92e10c4a187c22780c4807700cc01d80b30006009c140805d005e1494007807b0a1e02e42a5407b9672052c593405d805e14940078b291706143c2a5886b10ea49343c2843d13da4a12027c46f048d00ee042807b0076013c02e802f004e003c01489070a9e02e6435887524921e1405c81f480bb00bc29386910a9621ac924884c809f000c0138281004e01ec01480c3007601ec02e835f120e153c0278874819311140248b7880bb009c1a98003165a14342329537153e0dac02e883d166e1adc0fc869912324b82061c03b0a4e1a44500833d2be500ee03d800f142600bc061886b10ea00ec92692490f0a2ca44f6843d251e07d2061c02f0a4a009c007854b12ba008431480828077009c1a9800f0a3e1c544378781170200ec34c92e102c205445be86030c3e198c227948c81170a04597407b80f602cc017808b011f052c4ff8b1d0a160124591408b8a4e023c045886a811f11c415d8a068117000c013800f24920a040fa4087810e023a03dc07b0176003c5be88f70606022a060c00f023a284a05dc003001e021c59d40b9867a570a059c085011f000c2a195388117003c5664085804e0a04001407f8172070202cc80f102e028c66c40498a4e01161af8914805f00cc058402b801e00cc38a80c30f9a14945ac868716f900a600785430981000e36980028043003c2868b58800700cc010800315550086017802900560084001804505aa212454c4045804e3314556402f801e000c5584029800600840148a9900b22122015c021000600a454c80c9109100a60078ab080470cf42bc402193ea000e2948003002e0d3c0d280490042008c499827d249a1f0c43588d508e225740458c45005200ac5bc877b134e0a5c3fa402b92664934435808e8053005c1a7800f1a3207843fb8d7480472834010c003034a00845fb8431039a142c014807e8043012400b834f004201ec62289ff0fee283a010c049034a14a403d944111aa21142388a068007011457c80b10006021402280230056108c19c802108de31141b5870b048a14a40c8854d1d0e239448a87b310d6037c31b924d1b3212bc41c87e504462bf45758aed068a0db405d402b805601140118027198a2bea015c08500060114011802b048a2bf40178af280571ea4013836b048a14a448a8aed00562bea042c0cb008b008c00189330f8623540228bf7010a143c13780270c8233145bd4085800624cc3e188d5008a51b4071930b17ee1ef401194990f0e11ac059863d0c7e1c2c29481910042009c21586b9094a202c20880c10e1a18a466294f70109030692980c11a1633944bf85988183494c1b38423032219c41a2871b130606f406040b392662fdc926886b004e10ac047c47116bd0116022808b801e2df2022c003004610c40e6850b005300a401dc00f004e2e0c6628b808053003c5b2400393f627f4058807b0046108c0148a11141a143c01783450e160d9c2948191288218ec3fe881b03f6233c46888d52492133c37f8469095a12ac2539253037a05740ac812d0c16181432c88370e36039420a88090cf61e443cb87771042207c00183ad0b96095c0f7876f011e0a9c1528044805328343488529288223544228471103611a401384230c52281c66282d6804714a40c880c3007602cc12285b100461c2438a850f068a1f342a6886b10da494c38d871d0cfa19ec014836b1d0e1ecc05181bd0b7e17d441d87d70d0e0b7a014c245001e32cc3438cc68047032c57880c315ea0104435924d1b3216c41b5850d11ca1ecc74385bf0d7212bc020886b0146037c070824500462bb40148afc804714341b58529004500a6014942515f500a601081910a1a14a4020886b01461c2ca048413249a36640ac886d10960914579890d06461244045813b054e0abc01440cb801e2bfa059c0c3001e24cc13e80e30f7a1f0c92988d501661c5428781cd0f9a1e1c6bc8cef13c24c2ca36834500421ae435e863d0e361c74060c67d0eca0462059c9330f862354926886b01c609f4294800f00fe2fdc9858d771ade1adc360847112ba009c68c8d7503c235541a98cc10d32147ca0188f480ff09f40078b58807714a401d807f048a29143438a4080ff281401d852900fe) (q (ReplayFast.packedGroup 6 0xf7c019413587ba00ca08ec3db006504662008032822f0ffc01940f787f600ca057c363015d03be07b813481cb045c18340e18b4a0382050c0510141015e2d2805681b30fbc019409993b6039409e80d9023a0cbc04c8b350ea250cc31a81b1160628045968b390882220204cc11d065e04f4170832b0e1e1b5439981190fa6230c072809901de2c3a08ec13d0ea21e8204cc13d036219dc09e82e106561c3c36a873302321d44a1987d906ae039429c81890132047402785a30a1200cc1e38bd905422842017c02f017504f607e813d04d505063a58018827b002c072c13d13b603940318ef0827b276c09dc28900060a3a072c75101c904e6367889281ef03dc85284b1244904de2e7898e826b42648f684ad23f504ce23f85e0825b267ca1d8447097a106410c40218042103c0194127806617c4010412588be00ca031c0df00c503e620680f90065048e1d180328243193c443411fa49e366208ec7010cd61c1208dc611288d01ae930806a81a313b406840eb8a76181a019c033168e03ac4f18b4881d703ac59581b300650416989964481d703ac0828b4b02360d641ae8b1903022a8208dc105169600cc5a284c7167a29f45a341058066041408d8a030a7624a401996030c0e203c4448b3c81d72d04019811b168a03ac082411b836200ca082c1ab154103ae296835d0682280c00284c724a20e1c5778b3d01ba203c299888901d6193c5a5410387961bc41e4410180560cf404240f981f2040c08081051ef5005e28c8417002d046628b932481db03b448d86550cae48da089d55f08a500be3ff802e821f462408791a70cb2468a087d189021e195c8d0410f8caa4622082c10307ca3e4a081c0f902020fec1f18f7c82030ffc1fe86a481f3196caae840107d6478a006c00d230503de25484ab215d03ce28d87ec81e314bc4cb40ef96f62be45918c8b16bd03b691e92390cb24872001c1b1000503a6a1c83c924ba30f2072d24301b21b5438287010b460942043c0e5152e06ac04340e595c6021c072875915aa0d7457087552aa62b943a88ae7098e0e1c5378ad881cb2b840728ad5010e0d740768ae5098e03a2076c277010d03a6a198ad881cb06cc04340e384fe068417b40cf8722033a066c51927e5018e007807a8007069c0d780630506021406f800301c602ea031c11f024e0a1414180cd01be1abc44b84550a7a50ec780875f275602ac1248591070a018a071d50100c20adc01740e1880a01341e64003800654b206fc00304a5036e0018804819f000c16e401980060062065c00317c50326001934a818b000ca8340c380064f92060c003174502ee0018b748173000c26640b58006134a059c00309a902c60018b208147000c5b3408f80062aa2046c0031775022e0018b9a810f000c56f408580062cca041c003128501fe0018b5c80fb000c5b9407b8006282a031c003158901860018b7080bb387c76e84ab1d71016e381875c80b3146c3aa855680a31c4438981c4809f17a43a8858506e201140d8828e808b1d44022804986f61f42022c7ef28fd01060018b768077000c57b403380062d0a017c00316a1002e001800a8057000c58640298e7a04c437240218c8a16d401087e307e6472a010c3ff2c0d005e2998506801f000c031400787b20232002c52d12c5000e0038017005e149411882a3004200ec1af80410a1e0d04001842f02d9000e2a1800f000e005c001828100821c543af803b0042143c1128033000a00a41bc802b005e0d3c4ff8a0f0d82066c48584c5140d01060108007002e00cc002802f00060a041a7800f0a860114024923511aa21142388041009e1d7c5b1819b16fd013e003801700060a04007854305ea19d45a64049808a008401d8007002e000c1128033000a00a41bc802b0502003c2a18b23164e11bc02882f516361434b098b250c6a0404801853f0d36116c0b89541083e20b2022c03b0042001c00b8003044a00cc002802906f200ac0178281001e150c3488a11141a27fc17a86c10c32281201dc03b0a1e0084003801700060894019800500520de4015802f05022c5c59a80b9140100ee0108007002e000c1128033000a00a41bc802b005e0a04007854316722c5c59a8a0105ea0d94360846f03d22cb2010c02101760d042878007002e000c1128033000a00a41bc802b005e14940078a13165207b45be4021800e005c0018225006600140148379005600bc2928281001e150c5c18b3b1652030417a802105361532015c34f03b2538c0b989d10dda4002014c0070066005c00182812595009e386807d00d5001e01980850076001c0158b0f096a2c0a003c04500562c4c030800700562c0c4fe8b0f08de003c58a8045004e00bc00280290b2e2c1c2868041144221ac36080a3160203e454d4007801e00ac58a8b0306be27f4587846f008a153c027886b10de0cec19f92490f022b44215816716222adc97080070c06268a022c03b00562c24001802b001e149c28589fd161e11bc2a6886b249200bc0438166807700ac0078b14805700cc01d802f0992009c02e80030056011403f828100b2016c287807b165601245a2407b868a143c017807b02960124591850f000654dc2cc8863155501ee0178525166a11bc05a89c280b7280425a8a0c80b3009c001805b050200bc0018441167201ec1af838700b2) (ReplayFast.packedGroup 6 0x4df416d87b5124e174c0bd85f3014101ee27e81ab035a069c5eb866d031201ec0bb8406835b02b409c41ab834e045c2d481ab035a041423a814b00d21c8431891ab0c5638e41a7814f111e0cc4b1e41ad986a37d406480de835716a40d3812f0e42189c94586ab08f64da20d4c1a701fa2ab20d3c0fd022e01640d38aaf0132045c02c81a707a22e0a0d3c1a707a2069c04c81010c062cec1ae892d0a2a144c5ac862716c9069e04c80fd1562046407e860306be24b428a8513154a189c551419f943e2e1c6068c0f180203ac60241778b4218020acc177157d04f609e8159240e05448f3415981ee05248f8413da44647dc0a392108027004c8e091bb0292472a009c01323c204f49014013823a05648f640038026000a031c063000501060208002819b033400140f381e6000a011c0230005040e0818002818b0314001417182e2000a0cdd3e3000502a605480028117022c00141338266000a024c04900050486090800281a30344001418fa632000a00bc0170005013e027800280b301640014045808a000a0c3c77f00050196032800282e7096c0014161910e000a0adc89f0005052e4598002828b304400141439186000a0a0c74d000504e6a518002825f50cc0014127838e000a08fd341000504664328002822f14c400141138a66000a082c517000504060d9800281fb06ac00140f58eaa000a074c7510005037e2ab8002819f154c00140c98a36000a061c519000502ee00185330d5e09e444340b183121032053c88b2b35028e01e80a31409024e3ce8002811f4a7c0014085831230ac14e407b8b560902025c713066a0cdc192864d0c2d004e23e88cc801f05ec0478be100f6000c29b817b00961b7425e85010126526c04781f113c604e425080130f1202140d9800b014e02c49d1800e81631c0c01089d5016101ee0bd804b0dba024c001808f002600540a2807a81631c0c6b994ba814f000c0d980a580160a42051c125007a2832025c08f02f6000c3c480850366002c052804d0096011c94f80a30f061d7414883532976061c61a82148147023c052804d0006011c94f818b001617c405140a58be2023c0bd81f10041023e0bd808f270e1b74aba85f1033d023e001808f01a202140bd80a5052e029c25086dd297a024c03d81050316008437d82e4814f166c00180d1036617c43ae80f906a2062c03d40a58006023c06880850366002c05287550136049c07483530521029604784ed010a13fc27e8537025e002c0bd80a509424e940c640a58be20214047847d005a000c05387b7014a227a053c085011e13b427f84fd0a6e04bc00583c9141e00840428633001605ec058892b007a1dd404080a70e6a2c42058c00313b20342053d213238e059c90440a3941e00f482a920d2392030c90a408f800605ec466408582f62a22041c157028e03647b7407f89164a8203ed17b01c245aa017c02f00fa3b2c08c8db480fb055c07b8dbc805f00bc6dc407b852e1e2c298817b11de501cae681b10eea0bdc37181c5009610740894063933e2332030c88b02dd010628c90b8807b057c0b08b52806700cc8e08f7102a646e2019c03d0066050c8f0403d9ef204d47c4403b89721be407c402f9d8e045c76d402b9f2a05348f740238eaa21c2005c1b100150066902920f02a24792007d38d2949000e00580030082033c03d800f0202021400c808f01fa028c295819b00c21994a9b803a8033033c3c740038032000c058835500f9000e067808500f6003c0158003011e109c051809900f9000e067808500f6003c01589ed1022494c03e8061019e021417e83590006021c0c780bb005e1e9407a807e8007069c030800300f9006606781b48007033c042800b00f600640118155007a01043a580bb000626a40474003800605cc058403d82aa000c0588173019e0214047811f2c51008e00180b100c60dd4067808501fa4fec80180a301ba00ec011835b101e49243f8957d26b6010431a8a310079018e06792a88007033c042833f01060d6400180bb00c6037c015807b052a27b4407924d249201f40a080410e16052c05180fd0a6e032404780a7257a3664110821f0d6e05540ad81d1272201fa001c0610462033c04280030521069e015800f001601ea0d2ce37000d068e1498561095a12a484a41a18552414a0cfc07301f104ce07f80170266221a0cec4ab22ed02a629986af01524c62024c7510091066e015814b0161065e3ed885e81971ee405a40c581a22332060c5bb011b02d49f6816a801b2004006917909624672006c4ab0019022eadd87aa80d70dcc035400b81be02ec030808b035e095409d40038116002c289800306b6066a045c1a70016144c00180cf032e03040d3808b01be183c046892d018a551406541978006002c289819706ba066ea158086832f033c042400b801601f20c9c347010d002e00580032a6201fa0c8c197032a1ec20c3c3530faa52ea081c04d0205060650087c9142105de2638aca82eb12b47d74171809a0f2428b83b282df0f642ee416d87b2177a05cc3d9017102d61ec80b481670f64059416b87b20f52019c3f7006505a61fc803282cf0fd4019416188c200ca0afc46d006505761f9803282b30fc4019415787fa00ca0a9c3eb006505461f48032829b0f9c019414987ca00ca0a3c3e30065050e1f08032827b)))) (q (q (ReplayFast.packedGroup 6 0x56c9f98073268a16840738132801f00cc0418033001e3dcc08e8f7a801f00cc0a6815d2375000e39a81a08003062c0c48015151212fc9be800309fe140423d8039007a000403a87b1005e003c00890e7226e1b1c8258e152b420bb401f82cf017e08ac1d3828723e5004600a8189151201d400187b1005e003c000803d00724df423d850109fe038425f818b0946004470a95a105da0b3c05f822b050e0b24016901300fe43a2016c02d209a47e41548070805b0ea41088069209d004689c9025216e4be495680b4801f3c0c2b180c70081000600a800b009a062c03684a30316062400a8a8901c200e401e80010022003c25f802f018a00b48a49079228e44fc2c5806f0b7619640b58831111a05ba016c02d228241ec02a85590abe17048a9934722aa02d4156848b03ed015604292b8805b16ec05a885710ba4c14446816b00de41dc83e86590b1605ba008d027200e40a403780c102a1003e0008189002a4df423d84ed1512000c25f818b0202003c250829d12561bac3d8802f018a0044a0386b10e5a1d72008c5b31e06158c063812c800300f40c4800b002a4df423d850109fe12fc35b8a8901c2000c026818b01fa128c60b80771c2a5684176809b005a0b3c37480bf045600bc04e82870592019400885bb016a215c982816b000201bc03183a9010241c483786590b1a0152031d005074e402a008c4a30022417480c82ab175e09746864011802241b4037806280230aa400890ad00e3122c67c406580ca429482b90fd002301bc094801080cb019480b9059042201a61558c0a80cb16ec032906b215200fc1d3406580de01a201ec039002a062454480e10316128c01e8071223a40dc8439179232a3854094806f0b760b3c032407183120054001803d0f62027401c937d0a022a2407084bf0742062c251807100fa447c81c9089182e3854094806f21a20b3c008d3f5037200fc008407183120054001803d0f6200e49be847b0a0213fc25f8a89031601c488c9033182e3854ad082ed219602fc11582870592460424582b119f101c60c48015007a00bc00187b100724df428084fd09da12fc544818b094616ec0388e15059e022c13182410b1202348c7908d207e4ae403793b0811b16ec060806f210a422c804865900a9022e2eb8117077202842f2813080e3128c839806f018100f601c801503122a24070800f1c2a447488c8151223d00e601e85c900e200e4251808d00e9021641792a3016901d600a800b009a062c036403d802a002c026818b007a01b60818061aabe056a01ec03d007200540c48a8901c2062c251802f00c2426484d85bd0416162c05380b480c32a2407084a300da0b44030904d00c704a406540618aba065c05a403d80720624005801500062a2402683a1031604042519033210601f42de803d0f6200bc8bb917d0b16196402a918104c6018c063829080ab122c03080b8807b4c4c92e90cb2302081c0be4039801600540c4818b007245e40268117094600f404d807501c2497484b904b23da4c548f9403d8d8e425c048904a807300540c484a300e2172454480e10072421c852820b007a05ac017909d1062429c446858b0cb205b201ed0a50292427201cc01503122a2407085c900e2062c251803907ae0b440f5882f10660b343ed816526fe04a40954039802a062454480030b9201c40dd818b094640dc094803d02d61ec4419809d0eee00e401f8fc5074a433a01ec0e1232a05248c34015802a06243c64015805e015401e8189001603340458407001e00540518cbf230e06fc042408b8312022c06286f9097d022e2e681890be2180404b937d097e55d42b680c509da13fc39e844d0ca1021689f92030cf2082c609407ba69a195c32a922080ab062470a818b02fe003c3d881910202002c25f937d2b420bb417384fd09fe09c402a4069825201969c0816a80ab0c2424b403d807a101c0c48003007a4df427684bf0202002c08b85cf005e037c37c860127ee01543c1875d00ca03cc15c808480ab062425f937d09da045c06f86f909fa11ec99e8bd6807b062425f8055003b007407b803c803b00740a380d92379007603491c2802b005400e809a8053002c507401f822e041423a814b031636bc0148f31003d01a609a91e2807b004c0a88167237100a6056814b08ea00bc09c819b0b5e00f41df806910062a242e7817b0f9e00a45d6406988ea05da01ec4750be205da017c117034e00f40d5806908ea57748ae8139008617c421c818b005d01a601e807b0c4618a40a0870d018603f4005841700d2140423d88b702c2070c2f080ab097e02c4045407b822e00f406180df034e0404005875d00f63c0409092fc80f7040408b803d0186037c0d3875d00f6105c034847b08a2229a03dc62d24f200f420c8bd6807b00f40d381010016180c0d5807b035a55642f880a3004234fc09f81b31a8900f60d3800b0c0606ac0d6803d141a281403d9559024a17c4010812314f501ee0d3811700f606bc25c85cf10e500f608b81b10192037c0d4803d00f606bc25c85a1026d06a60da85d9036205040d481a70c062de45c08663097622620dac1ab035a069c30181af2ab200845aa8b610247048c0d9c2f90f3106c60d4835d034e2d545bf84c716f106be03d8177a6fa062407c406980d2105c09780c3034e002c08b916926d2) (ReplayFast.packedGroup 6 0x1c03f808b00d6014c02a8183044e09d4007805300ea00540408003001600d412582ea800f004400986f90042001437d801b000200bc007800d030a1764026801d01ba001c2b180810592000c589834100ee0062003c01f001200c424180070052461c8289209271a21ec89f40078166217c3c880070046036c8c8938d0412450a011d177271a082489a401f9fa23f5c06d8fd8803b00bc05e8085004a01642548fd0801b1be41bf800d034612fc01f400d81d21be4000804d00da1bdc0ac837f097e00fc0c6800f001a04ec0f88303060223a401c814f01f602246654001809a0dfc0008189007e068c0368393008e010c03880228037004400986f900420dfc002808d003600040c481a3007d006e008801d000a004c37d86f9004200ac007808d009a0dfc95985a52092015c0409627027225b4001803f162600bc01e83410c1a016400cd57f1755004e00d80f90032004a00dc0b10035002e4c2800a80371034010837f002203a402680050002025401f813b008a02ec02380fb0066007c01680610422020406a801b0ac500ce1bf806d072600cc35b8068806701b437b83871022494c02480ef008619dc32c80710e3255fc5e5402da10a06748c34023aafe2a8a008c023005a0114010837f000a008c016801101260344026804f00661d1401f8001081100ce061837f00da1bdc1c9937d070e00fc4079249154614b4abf80dd1b9218d439c8b58805b0044049802d0bd207c408f402d8126030c0a281f12c6a1c1a011c093018603440a2804d004200140c481850096158c02d80230106058c03040238126030c0a2856302aa01341bf803f00461c1c45d80ed0b5e58d435985e100a652fc01940238126030c0a28563005a01341bf804f0bd2008c08f91931f2241540408053014a06e410782a9297e002a02dc093018601342d590f929f1012e0c484090059008e28480c300da1bdc1c98387101e493492494db00b62f34496852b004500a602580288017002c0cf4039801600e201dc1130075023e08d8028811b057c0144025804a00a2045c00b199d02167d580288107044cb12407f801625ca03ec00b2b0101ee089926880f32fdc0144077913600a203ac00b26710026004802880e702dc0144071821200a2036c467005101ae00580d680c70454014405d822200a202cc1070051015600580d28067002c146400580422de4089800b15560dfc02c80330132061c0ff802916f6001457c4033822601640198b53002e2b1a019c06d005100860808b3502022cdc0898059166e2a7c0108b2d002e2aea010c00b00522ce40198b3b00420f440ff402180522ce40198b3b06d6183428a84670042235c46488a1257a1c5c02a866280b72f2c6cc8d7a80ab1adc2ec95b0808f002c0238038805304040058a010226015402c802880ab03f40058a0d00aa28141bf806280ab002c00b89f68093040402d40038392000a022c407002500ce08c800b02862c5c38a80990f9a03a40198b03068a2cd4233860d0a2a1c2421e80af0f7a1f0492987810e3e19dc9468aed0e0e1764380865d0d6e027a019c13b166e03a4024890f00890086397819900da1e143e288c10a5e1cbc233860d28de2bb4010834503262c0c02a803300d61d7476c4055988a2c5a010c4670c1a14bc93b86350e5e519445e924903ea2cdc44d8abb0c1a1414a3288bd2492176423384230e2a050c02a8b3b0a5e0dac95e86b70042043c381896b0436044c1b9810f01c6456c2fd8e2080430dcc2ec82110e0657240408087044a140c07180d503f22754010404d82260162025c00b1f32482c007810d077e00e47ef4033809601aa00acc0701aa003a002c34100090046026801300160134016801500661d1405180c3002213dc06f404d805a062c068812f02e100ce08081fe805f3e3c7c484a91ef1009646d80331f52042c78b401780ea05840ad812f0186005c80a8f01011e009407c93f90b3a17340b983bb00a204cc0554025825e002c0618075002e40540178681011e3c04080815b00e201cc4c98189009a0094099813a804b075c02e401782b6005c066800f049e039200bc0fd0016056c00b80f900e602ec9a240178016056cadf8053018603f40b081130b4a173409b93090bda01442108173002e04cc9d5802500f2120203ac15b018606542828603202a033402980ff020204ea038c15b0bc60582007c409001d01be0d2959a80db040459a8b7b16fa2aac4a580ea80d32cb45518b5907261a14032c6f7070d018e0c089f480c32a541ae815880ab2cb459a8b3b01e22bb2021c04300aa216c7e94055895205d2021cfb31fbe12ac7ea404182822dfa01fc00b03fd00f601e803f1fa2054c789403f82ae051c788403d9fae3f4c0a68f1480734cec054403391b604240868f188047195439c401f8066480a00cc0190016013403040198016013419688b927824acc1e5810112da0414011869d02e6007c0ff818b0312126cb108479014602040018b0f00324d3c07f818e8033006409e865300f600ce8f184ab213d000e0018822805700ac019814d02a64812015c03323ca055c01540339efe3e340a3802a805b00b40198f87028e3e42019c15702a647aa016d20d1f3605348fa401d803a17c400e85a1019e03d43da862a803b004c45c80f88027007400940118086003c07e80470186)) (q (ReplayFast.packedGroup 3 0x19c8c3400980022ab2003c001155a00045aa802106ba021c001c00500da0084ae8861100e6204440a87e910821e8c3c082390866018c02e808f0cc600dc2c781690426017c2db806e80030084000837f017604ea000c01100261be4074804d00420dfc002801b000200340aa800300da0e4c37b8065101e4934003803f007601ec23a873311fa2f5c44e88e90c8e01f2003c06d29b62a8a001c02106fe00140088013003600340c280e90df21bec00085e7009a003c00380bf02f200ec23a93c50ac600d404082c90006002a003c021000a004407480130df21bec00d8001001e0dfc00681850bd2179c028804d007e) (q (ReplayFast.packedGroup 2 0x2e04622803f0976203c24c4005804200241ae8005098e0004020400380022ab40038001000a00841ae800b098e000c5bf8087024e009c5c0807915f5002e0008b54800f00045aa802100120d740008005098e2dfc0108009000a01b4003800106fe049c5888b81067a568c40784bb249a4924564803f0606) (ReplayFast.packedGroup 0 0x7e8003002e0004564400380022d540108009000600041bf8b25000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33947 : (runProg 6 (evenMask 217) (s33947,get4 s33947 0) p33947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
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
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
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
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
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
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h60 h64 h76 h78 h80 h84 h88 h92 h99 h103 h104 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33947 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3585,(R Z7162 u64 64),(R u1 Z3 1)⟩,⟨(R Z986 u84 84),(R (R Z4757 u14 14) u78 78),(R (R Z7795 u64 64) u99 99),(R Z986 u84 84)⟩,⟨Z1838,(R Z5341 u84 84),Z1838,Z1838⟩,⟨Z2731,Z6210,Z2731,Z2731⟩⟩,⟨⟨Z147,Z3774,(R Z7343 u92 92),Z147⟩,⟨(R u88 Z1229 88),(R Z4891 u60 60),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2133,(R Z5490 u120 120),Z2133,Z2133⟩,⟨Z2966,(R (R Z6504 u92 92) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u103 Z346 103),(R (R (R Z4126 u14 14) u78 78) u84 84),(R Z7548 u108 108),(R u103 Z346 103)⟩,⟨Z1418,(R (R Z5115 u14 14) u78 78),Z1418,Z1418⟩,⟨(R u109 Z2324 109),Z5641,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6682,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨Z557,Z4252,(R (R Z7702 u92 92) u99 99),Z557⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5191 u14 14) u60 60) u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2517 113),Z5845,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3335,(R Z6852 u99 99),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3635,(R Z7216 u92 92),(R u65 Z26 65)⟩,⟨(R u29 Z1051 29),(R Z4789 u84 84),(R Z7818 u108 108),(R u29 Z1051 29)⟩,⟨(R u109 Z1917 109),(R (R Z5378 u84 84) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2770,Z6274,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R Z7375 u104 104),(R u1 Z200 1)⟩,⟨Z1304,(R (R Z5063 u14 14) u78 78),Z1304,Z1304⟩,⟨(R Z2188 u108 108),Z5535,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2988,(R Z6544 u108 108),Z2988,Z2988⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4145 u14 14) u78 78),(R Z7583 u92 92),(R u80 Z390 80)⟩,⟨(R u93 Z1486 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2363 109),Z5692,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3195,Z6754,Z3195,Z3195⟩⟩,⟨⟨Z750,(R Z4310 u84 84),(R Z7718 u92 92),Z750⟩,⟨Z1712,Z5228,Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z5956,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3393,(R Z6877 u64 64),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R Z7246 u92 92),(R u1 Z44 1)⟩,⟨(R u88 Z1124 88),Z4817,(R Z7848 u64 64),(R u88 Z1124 88)⟩,⟨(R Z1971 u104 104),(R (R Z5408 u84 84) u120 120),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2810 u39 39),Z6378,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z273 u14 14),Z3875,Z7497,(R Z273 u14 14)⟩,⟨Z1353,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1353,Z1353⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5578 u60 60),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3018,(R Z6592 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4168 u14 14) u78 78),(R Z7606 u104 104),(R Z483 u12 12)⟩,⟨(R u29 Z1504 29),(R (R Z5151 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2424 109),Z5723,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3258,Z6803,Z3258,Z3258⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4490,(R (R Z7741 u104 104) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1754,Z5272,Z1754,Z1754⟩,⟨(R u49 Z2587 49),Z6010,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3464,(R Z6970 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,Z7285,(R u1 Z90 1)⟩,⟨(R Z1170 u24 24),Z4858,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2043,Z5447,Z2043,Z2043⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6422 u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z305,Z3984,Z7526,Z305⟩,⟨Z1383,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1383,Z1383⟩,⟨(R u45 Z2304 45),Z5610,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3038,(R Z6636 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4187 u14 14) u78 78),Z7628,(R Z533 u12 12)⟩,⟨(R u29 Z1564 29),(R (R (R Z5175 u14 14) u60 60) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2497 49),Z5777,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3315 u120 120),(R (R Z6832 u92 92) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z929,(R Z4605 u120 120),(R (R (R Z7769 u99 99) u104 104) u108 108),Z929⟩,⟨Z1822,Z5305,Z1822,Z1822⟩,⟨(R Z2652 u60 60),Z6118,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3512,(R (R Z7021 u64 64) u108 108),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3594,(R Z7177 u92 92),(R u1 Z10 1)⟩,⟨Z997,(R (R Z4762 u14 14) u78 78),(R (R Z7800 u104 104) u108 108),Z997⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5347 u84 84),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2743,(R Z6230 u64 64),Z2743,Z2743⟩⟩,⟨⟨(R Z163 u12 12),Z3794,(R Z7347 u92 92),(R Z163 u12 12)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),Z4896,(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z2151,Z5498,Z2151,Z2151⟩,⟨(R Z2972 u60 60),(R Z6512 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z357,(R (R Z4131 u14 14) u78 78),(R Z7556 u64 64),Z357⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5120 u14 14) u78 78),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2329,Z5646,Z2329,Z2329⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6704,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4274 u84 84),(R (R Z7706 u92 92) u104 104),(R u80 (R u76 Z596 76) 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5198 u84 84),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2522,(R Z5850 u60 60),Z2522,Z2522⟩,⟨Z3351,(R (R Z6856 u104 104) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3642,Z7221,(R u65 Z30 65)⟩,⟨(R u93 Z1077 93),(R (R Z4795 u84 84) u120 120),(R Z7824 u108 108),(R u93 Z1077 93)⟩,⟨Z1936,(R Z5384 u84 84),Z1936,Z1936⟩,⟨Z2780,Z6352,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z3847,(R Z7380 u108 108),(R u65 Z227 65)⟩,⟨Z1321,(R (R Z5068 u14 14) u78 78),Z1321,Z1321⟩,⟨Z2197,Z5544,Z2197,Z2197⟩,⟨Z2992,Z6552,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4149 u14 14) u78 78),(R (R Z7587 u64 64) u92 92),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R (R Z5137 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2386 45),Z5701,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3207,Z6762,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4364,(R Z7724 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1730,Z5236,Z1730,Z1730⟩,⟨(R u113 Z2553 113),Z5980,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R (R Z7257 u99 99) u104 104),(R u65 Z63 65)⟩,⟨(R u88 Z1134 88),Z4826,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1975,(R (R Z5414 u84 84) u120 120),Z1975,Z1975⟩,⟨(R u103 Z2830 103),Z6392,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z285,Z3879,(R Z7512 u92 92),Z285⟩,⟨(R Z1357 u92 92),(R (R (R (R Z5085 u14 14) u60 60) u78 78) u84 84),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2247,Z5588,Z2247,Z2247⟩,⟨(R Z3023 u60 60),(R (R Z6604 u104 104) u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z495,(R (R Z4172 u14 14) u78 78),(R Z7613 u108 108),Z495⟩,⟨(R u93 Z1527 93),(R (R Z5155 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2457 u16 16),Z5737,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3263,Z6808,Z3263,Z3263⟩⟩,⟨⟨Z883,Z4506,(R (R Z7747 u64 64) u104 104),Z883⟩,⟨Z1760,(R Z5281 u120 120),Z1760,Z1760⟩,⟨(R u49 Z2591 49),(R Z6026 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z6990 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R Z7312 u104 104),(R u1 Z100 1)⟩,⟨(R u88 Z1175 88),(R Z4865 u60 60),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2047,Z5458,Z2047,Z2047⟩,⟨(R u113 Z2921 113),Z6430,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4006,(R Z7536 u99 99),(R Z323 u39 39)⟩,⟨Z1402,(R (R Z5102 u14 14) u78 78),Z1402,Z1402⟩,⟨(R u45 Z2312 45),Z5615,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,(R (R Z6649 u64 64) u108 108),Z3044,Z3044⟩⟩,⟨⟨Z538,Z4206,(R Z7632 u64 64),Z538⟩,⟨(R u29 Z1568 29),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2505 49),Z5800,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3319,(R Z6836 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R Z933 u84 84),Z4652,(R (R Z7774 u99 99) u104 104),(R Z933 u84 84)⟩,⟨Z1826,(R Z5309 u120 120),Z1826,Z1826⟩,⟨Z2668,Z6150,Z2668,Z2668⟩,⟨Z3528,(R Z7088 u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7205,(R u1 Z18 1)⟩,⟨Z1004,(R (R Z4766 u14 14) u78 78),(R Z7804 u104 104),Z1004⟩,⟨Z1871,(R Z5353 u84 84),Z1871,Z1871⟩,⟨Z2750,Z6242,Z2750,Z2750⟩⟩,⟨⟨(R Z167 u12 12),Z3813,(R (R Z7352 u64 64) u92 92),(R Z167 u12 12)⟩,⟨(R (R u88 (R Z1253 u84 84) 88) u120 120),(R Z4902 u60 60),(R (R u88 (R Z1253 u84 84) 88) u120 120),(R (R u88 (R Z1253 u84 84) 88) u120 120)⟩,⟨Z2158,Z5511,Z2158,Z2158⟩,⟨Z2978,(R Z6524 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4135 u14 14) u78 78),Z7561,(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R (R (R Z5124 u14 14) u60 60) u78 78),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2334 45),Z5661,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6722 u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4288 u84 84),(R (R Z7710 u92 92) u104 104),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z5204 u84 84) u120 120),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,⟨(R u49 Z2526 49),(R (R Z5857 u60 60) u120 120),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3359,(R (R Z6862 u64 64) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z7238 u92 92),(R u1 Z36 1)⟩,⟨Z1095,Z4806,(R Z7830 u108 108),Z1095⟩,⟨Z1945,(R Z5388 u84 84),Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z6364,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z247,Z3854,Z7390,Z247⟩,⟨Z1327,(R (R Z5072 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2209,(R Z5555 u120 120),Z2209,Z2209⟩,⟨Z2996,(R (R Z6570 u99 99) u104 104),Z2996,Z2996⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4155 u14 14) u78 78),Z7594,(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2409 109),Z5711,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3228,(R Z6770 u99 99),Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4404,(R Z7728 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1735,Z5253,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z5992,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3422,(R Z6925 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,(R (R Z7265 u104 104) u108 108),(R u65 Z67 65)⟩,⟨Z1140,Z4837,Z1140,Z1140⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),Z5432,(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,⟨(R Z2835 u120 120),(R Z6405 u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z7516 u92 92),(R Z294 u78 78)⟩,⟨Z1368,(R (R Z5089 u14 14) u78 78),Z1368,Z1368⟩,⟨(R (R Z2266 u12 12) u60 60),Z5596,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3029,(R Z6612 u104 104),Z3029,Z3029⟩⟩,⟨⟨Z505,(R (R (R Z4176 u14 14) u78 78) u120 120),(R (R Z7617 u64 64) u108 108),Z505⟩,⟨(R u93 Z1533 93),(R (R Z5160 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5743 u120 120),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3296,Z6812,Z3296,Z3296⟩⟩,⟨⟨Z901,Z4512,(R Z7752 u108 108),Z901⟩,⟨(R Z1787 u39 39),(R Z5294 u120 120),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6068 u99 99),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3498,(R (R Z7001 u99 99) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3762,Z7317,(R u1 Z104 1)⟩,⟨(R u88 Z1180 88),(R Z4872 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z2053 u39 39),(R Z5469 u120 120),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2934 113),Z6444,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z332,Z4030,(R Z7540 u104 104),Z332⟩,⟨(R Z1407 u92 92),(R (R Z5106 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2316 109),Z5623,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3049,Z6654,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z543 76),Z4220,(R Z7694 u92 92),(R u76 Z543 76)⟩,⟨(R u93 Z1583 93),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2509 113),Z5809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3324,(R Z6840 u104 104),Z3324,Z3324⟩⟩,⟨⟨Z959,(R Z4716 u120 120),(R (R Z7778 u99 99) u108 108),Z959⟩,⟨Z1830,(R Z5322 u84 84),Z1830,Z1830⟩,⟨(R (R Z2679 u84 84) u120 120),Z6178,(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3536,(R (R Z7121 u92 92) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7209,(R u65 Z22 65)⟩,⟨(R Z1012 u24 24),Z4775,(R Z7810 u104 104),(R Z1012 u24 24)⟩,⟨(R u109 Z1905 109),(R (R Z5369 u84 84) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z6260 u99 99),Z2757,Z2757⟩⟩,⟨⟨(R u76 Z185 76),Z3826,(R Z7364 u99 99),(R u76 Z185 76)⟩,⟨(R u93 Z1286 93),(R (R Z5059 u14 14) u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2184 u108 108),Z5527,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2984,(R (R Z6530 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4140 u14 14) u78 78),(R (R Z7579 u92 92) u99 99),(R u88 Z382 88)⟩,⟨(R u29 Z1477 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R Z5676 u120 120),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z6746,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z724,(R Z4296 u84 84),(R (R Z7714 u92 92) u108 108),Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5213,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5865 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3382,(R Z6867 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z7242 u92 92),(R u1 Z40 1)⟩,⟨(R Z1118 u24 24),Z4813,(R Z7839 u64 64),(R Z1118 u24 24)⟩,⟨Z1956,(R Z5401 u84 84),Z1956,Z1956⟩,⟨Z2792,(R Z6371 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z266,Z3866,(R Z7493 u104 104),Z266⟩,⟨Z1342,(R (R (R Z5076 u14 14) u78 78) u84 84),Z1342,Z1342⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5568 u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3011,(R Z6580 u99 99),Z3011,Z3011⟩⟩,⟨⟨Z469,(R (R Z4164 u14 14) u78 78),(R Z7599 u99 99),Z469⟩,⟨(R u93 Z1499 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2420 109),Z5718,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3235 u64 64),(R Z6798 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4444,(R (R Z7733 u99 99) u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z5262,Z1750,Z1750⟩,⟨(R u49 Z2577 49),(R Z6002 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3430,(R Z6958 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,(R Z7275 u108 108),(R u65 Z71 65)⟩,⟨Z1161,Z4847,Z1161,Z1161⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),Z5438,(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,⟨Z2852,Z6412,Z2852,Z2852⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z3903 u14 14) u78 78),(R (R Z7521 u64 64) u92 92),(R Z298 u78 78)⟩,⟨Z1376,(R (R Z5093 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u45 Z2299 45),Z5603,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3033,(R (R Z6628 u64 64) u104 104),Z3033,Z3033⟩⟩,⟨⟨Z525,(R (R Z4182 u14 14) u78 78),Z7624,Z525⟩,⟨(R u29 Z1554 29),(R (R Z5164 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),Z5768,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3309,Z6816,Z3309,Z3309⟩⟩,⟨⟨Z908,Z4565,(R Z7762 u64 64),Z908⟩,⟨Z1818,(R Z5300 u60 60),Z1818,Z1818⟩,⟨Z2628,Z6084,Z2628,Z2628⟩,⟨Z3505,(R Z7014 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3767,(R Z7325 u108 108),(R u65 Z125 65)⟩,⟨(R u88 Z1184 88),(R Z4885 u120 120),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z2116 109),(R Z5477 u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,(R Z6496 u92 92),Z2952,Z2952⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4122 u14 14) u78 78),(R Z7544 u104 104),(R u103 Z341 103)⟩,⟨(R Z1411 u92 92),(R (R (R Z5111 u14 14) u78 78) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R Z5635 u60 60),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3083,Z6668,Z3083,Z3083⟩⟩,⟨⟨(R u76 Z547 76),(R Z4238 u120 120),(R (R (R Z7698 u92 92) u99 99) u108 108),(R u76 Z547 76)⟩,⟨(R u93 Z1593 93),(R (R (R (R Z5187 u14 14) u60 60) u78 78) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2513 113),(R Z5813 u120 120),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3328,(R (R Z6848 u99 99) u104 104),Z3328,Z3328⟩⟩,⟨⟨Z980,(R (R Z4753 u14 14) u78 78),(R Z7784 u99 99),Z980⟩,⟨Z1834,(R (R Z5336 u84 84) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2708 113),(R Z6190 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3572,(R (R Z7137 u99 99) u104 104),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3586,Z7165,(R u1 Z4 1)⟩,⟨Z991,(R (R Z4758 u14 14) u78 78),(R (R Z7797 u104 104) u108 108),Z991⟩,⟨Z1843,(R Z5342 u84 84),Z1843,Z1843⟩,⟨Z2734,Z6212,Z2734,Z2734⟩⟩,⟨⟨Z148,Z3783,(R (R Z7344 u92 92) u99 99),Z148⟩,⟨(R u88 Z1230 88),Z4892,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z2136,(R Z5491 u60 60),Z2136,Z2136⟩,⟨(R Z2967 u60 60),(R (R Z6506 u92 92) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z347,(R (R (R Z4128 u14 14) u78 78) u84 84),(R Z7549 u108 108),Z347⟩,⟨Z1424,(R (R Z5116 u14 14) u78 78),Z1424,Z1424⟩,⟨(R u109 Z2325 109),(R Z5643 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6684,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨Z564,(R Z4258 u84 84),(R (R Z7703 u92 92) u99 99),Z564⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5192 u14 14) u78 78),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5846,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3337,(R Z6853 u99 99),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3637,Z7217,(R u65 Z27 65)⟩,⟨Z1065,(R Z4790 u84 84),(R Z7819 u108 108),Z1065⟩,⟨Z1924,(R Z5380 u84 84),Z1924,Z1924⟩,⟨Z2777,Z6288,Z2777,Z2777⟩⟩,⟨⟨(R u1 Z207 1),Z3842,(R (R Z7376 u64 64) u104 104),(R u1 Z207 1)⟩,⟨Z1307,(R (R Z5064 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2189,Z5536,Z2189,Z2189⟩,⟨Z2989,Z6546,Z2989,Z2989⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4146 u14 14) u78 78),(R Z7584 u92 92),(R u88 Z391 88)⟩,⟨(R u93 Z1487 93),(R (R (R Z5134 u14 14) u78 78) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2382,(R Z5695 u60 60),Z2382,Z2382⟩,⟨Z3201,(R Z6755 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z755 80),(R Z4312 u84 84),(R Z7719 u92 92),(R u80 Z755 80)⟩,⟨Z1723,Z5230,Z1723,Z1723⟩,⟨(R u113 Z2550 113),Z5974,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3395,Z6879,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7247 u64 64) u92 92),(R u1 Z45 1)⟩,⟨(R u88 Z1125 88),Z4819,(R Z7851 u64 64),(R u88 Z1125 88)⟩,⟨(R Z1972 u104 104),(R Z5410 u84 84),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2827 103),Z6380,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z276,Z3876,Z7498,Z276⟩,⟨(R Z1354 u92 92),(R (R (R Z5082 u14 14) u78 78) u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2241 u99 99),Z5579,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3020 u60 60),(R Z6596 u99 99),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4169 u14 14) u78 78),(R Z7610 u104 104),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1505 29),(R (R Z5152 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2435,(R Z5734 u120 120),Z2435,Z2435⟩,⟨Z3259,Z6804,Z3259,Z3259⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R Z7742 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1755,(R Z5273 u120 120),Z1755,Z1755⟩,⟨(R u49 Z2588 49),Z6012,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,(R Z6982 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7290,(R u1 Z91 1)⟩,⟨(R Z1171 u24 24),Z4859,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2044,Z5452,Z2044,Z2044⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6424 u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z308,(R Z3986 u84 84),(R Z7530 u64 64),Z308⟩,⟨Z1386,(R (R (R Z5099 u14 14) u60 60) u78 78),Z1386,Z1386⟩,⟨(R u45 Z2305 45),Z5611,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3041,(R Z6640 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4188 u14 14) u78 78),(R Z7629 u64 64),(R Z534 u12 12)⟩,⟨(R u29 Z1565 29),(R (R Z5176 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2498 49),(R (R Z5783 u60 60) u120 120),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3316 u120 120),(R Z6833 u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4608 u120 120),(R (R Z7770 u99 99) u104 104),(R Z930 u84 84)⟩,⟨Z1823,Z5306,Z1823,Z1823⟩,⟨(R Z2653 u60 60),Z6120,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3514,Z7029,Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,Z7185,(R u1 Z11 1)⟩,⟨Z998,(R (R Z4763 u14 14) u78 78),(R (R Z7801 u104 104) u108 108),Z998⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5349 u60 60) u84 84),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2745,(R Z6232 u64 64),Z2745,Z2745⟩⟩,⟨⟨Z164,Z3797,(R Z7348 u92 92),Z164⟩,⟨(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R Z4898 u60 60) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120),(R (R u88 (R Z1250 u84 84) 88) u120 120)⟩,⟨Z2152,(R Z5499 u120 120),Z2152,Z2152⟩,⟨Z2973,(R Z6514 u92 92),Z2973,Z2973⟩⟩,⟨⟨Z360,(R (R Z4132 u14 14) u78 78),Z7558,Z360⟩,⟨(R (R Z1439 u12 12) u60 60),(R (R Z5121 u14 14) u78 78),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u45 Z2330 45),(R Z5648 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6708 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4276 u84 84),(R (R Z7707 u92 92) u104 104),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5199 u84 84),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2523 49),(R Z5851 u60 60),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3352,(R Z6857 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7224,(R u65 Z32 65)⟩,⟨(R u93 Z1082 93),(R (R Z4796 u60 60) u84 84),(R Z7825 u108 108),(R u93 Z1082 93)⟩,⟨Z1937,(R Z5385 u84 84),Z1937,Z1937⟩,⟨(R Z2781 u120 120),(R Z6358 u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R (R Z7382 u64 64) u108 108),(R u65 Z232 65)⟩,⟨Z1322,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1322,Z1322⟩,⟨Z2198,Z5545,Z2198,Z2198⟩,⟨Z2993,Z6556,Z2993,Z2993⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4151 u14 14) u78 78),(R Z7588 u99 99),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2394 45),(R Z5704 u120 120),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3208,(R Z6763 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4374,(R Z7725 u92 92),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1732,Z5238,Z1732,Z1732⟩,⟨(R u113 Z2554 113),(R Z5986 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3413,(R Z6906 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3708,(R (R Z7258 u99 99) u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1135 88),Z4829,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1976 u104 104),Z5419,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2831,Z6396,Z2831,Z2831⟩⟩,⟨⟨Z286,Z3880,(R (R Z7513 u92 92) u99 99),Z286⟩,⟨Z1358,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1358,Z1358⟩,⟨Z2253,Z5589,Z2253,Z2253⟩,⟨(R Z3024 u60 60),(R Z6606 u104 104),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u76 Z499 76),(R (R (R Z4173 u14 14) u78 78) u120 120),(R Z7614 u108 108),(R u76 Z499 76)⟩,⟨(R u93 Z1528 93),(R (R Z5156 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5739 u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3291,(R Z6809 u99 99),Z3291,Z3291⟩⟩,⟨⟨Z894,Z4507,(R Z7748 u108 108),Z894⟩,⟨Z1761,Z5283,Z1761,Z1761⟩,⟨Z2600,(R Z6028 u64 64),Z2600,Z2600⟩,⟨Z3493,(R (R Z6991 u64 64) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R Z7313 u108 108),(R u1 Z101 1)⟩,⟨(R u88 Z1177 88),Z4867,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2048,Z5459,Z2048,Z2048⟩,⟨(R u113 Z2927 113),Z6432,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z326 u39 39),Z4016,(R Z7537 u99 99),(R Z326 u39 39)⟩,⟨Z1403,(R (R Z5103 u14 14) u78 78),Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z5616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3045,(R (R Z6650 u64 64) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u76 Z539 76),Z4212,(R (R Z7688 u92 92) u99 99),(R u76 Z539 76)⟩,⟨(R u29 Z1569 29),(R (R (R Z5180 u14 14) u60 60) u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2506 113),Z5801,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3320,(R Z6837 u92 92),Z3320,Z3320⟩⟩,⟨⟨Z936,(R Z4660 u120 120),(R (R (R Z7775 u64 64) u99 99) u104 104),Z936⟩,⟨Z1827,(R Z5317 u84 84),Z1827,Z1827⟩,⟨(R (R Z2676 u84 84) u120 120),(R Z6166 u64 64),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3531,(R Z7096 u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R Z7206 u99 99),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z4767 u14 14) u78 78),(R Z7805 u104 104),Z1005⟩,⟨(R u45 Z1879 45),(R Z5354 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2751,Z6244,Z2751,Z2751⟩⟩,⟨⟨(R u76 Z172 76),Z3820,(R Z7361 u64 64),(R u76 Z172 76)⟩,⟨Z1254,Z4903,Z1254,Z1254⟩,⟨Z2159,Z5514,Z2159,Z2159⟩,⟨Z2979,(R Z6526 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4136 u14 14) u78 78),Z7564,(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2335 45),Z5665,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6723 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4289 u84 84),(R (R (R Z7711 u64 64) u92 92) u104 104),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5205 u60 60) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2527 49),(R Z5861 u60 60),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,(R Z6863 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R (R Z7239 u92 92) u99 99),(R u1 Z37 1)⟩,⟨Z1114,Z4807,(R (R Z7831 u64 64) u108 108),Z1114⟩,⟨Z1947,(R Z5389 u84 84),Z1947,Z1947⟩,⟨(R Z2786 u120 120),(R Z6366 u99 99),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z250,Z3855,(R Z7490 u92 92),Z250⟩,⟨Z1328,(R (R (R Z5073 u14 14) u78 78) u84 84),Z1328,Z1328⟩,⟨Z2210,Z5558,Z2210,Z2210⟩,⟨Z2997,(R (R Z6572 u99 99) u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4156 u14 14) u78 78),(R Z7596 u64 64),(R u65 Z452 65)⟩,⟨(R u93 Z1495 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5713 u120 120),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3229,Z6793,Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4414,(R (R Z7729 u64 64) u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1736,Z5257,Z1736,Z1736⟩,⟨(R u113 Z2558 113),(R Z5996 u99 99),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3424,Z6930,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3722,(R Z7269 u104 104),(R u65 Z68 65)⟩,⟨Z1146,Z4840,Z1146,Z1146⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),Z5433,(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,⟨Z2841,(R Z6406 u92 92),Z2841,Z2841⟩⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z7517 u92 92),(R Z295 u78 78)⟩,⟨Z1369,(R (R Z5090 u14 14) u78 78),Z1369,Z1369⟩,⟨(R (R Z2267 u12 12) u60 60),Z5598,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z3030,(R Z6616 u104 104),Z3030,Z3030⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4178 u14 14) u60 60) u78 78),Z7619,(R Z510 u78 78)⟩,⟨(R u93 Z1535 93),(R (R (R Z5161 u14 14) u78 78) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u80 Z2471 80),Z5745,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3297,Z6813,Z3297,Z3297⟩⟩,⟨⟨Z902,Z4546,(R (R Z7753 u64 64) u108 108),Z902⟩,⟨(R Z1788 u39 39),(R Z5295 u60 60),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2612 113),(R Z6072 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3500,(R (R Z7002 u99 99) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3763,(R Z7321 u92 92),(R u65 Z115 65)⟩,⟨(R u88 Z1181 88),(R Z4873 u60 60),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 Z2084 45),(R Z5470 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2939 113),(R Z6446 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4036 u120 120),(R Z7541 u104 104),(R u103 Z333 103)⟩,⟨(R Z1408 u92 92),(R (R Z5108 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2317 109),Z5632,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3051,Z6656,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z544 76),Z4232,(R Z7695 u92 92),(R u76 Z544 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z5184 u14 14) u60 60) u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2510 113),Z5810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3325,(R Z6841 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z960,Z4732,(R (R Z7779 u99 99) u108 108),Z960⟩,⟨Z1831,(R Z5330 u84 84),Z1831,Z1831⟩,⟨(R (R Z2680 u84 84) u120 120),Z6180,(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3540,(R Z7126 u92 92),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,Z7212,(R u65 Z23 65)⟩,⟨Z1042,(R Z4780 u120 120),(R (R Z7811 u64 64) u104 104),Z1042⟩,⟨(R u109 Z1906 109),(R Z5373 u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,(R Z6264 u104 104),Z2759,Z2759⟩⟩,⟨⟨(R Z190 u84 84),Z3827,(R Z7365 u99 99),(R Z190 u84 84)⟩,⟨(R u93 Z1287 93),(R (R Z5060 u14 14) u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2185 u108 108),(R Z5528 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2985,(R (R Z6532 u64 64) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4142 u14 14) u78 78),(R (R Z7580 u92 92) u104 104),(R u80 Z384 80)⟩,⟨(R u29 Z1483 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2358 109),(R Z5689 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),(R Z6747 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z745 u16 16),(R (R Z4298 u84 84) u120 120),(R (R Z7715 u92 92) u108 108),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2531 49),(R Z5866 u60 60),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3384,(R (R Z6868 u64 64) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7243 u92 92),(R u1 Z41 1)⟩,⟨(R Z1119 u24 24),Z4814,Z7844,(R Z1119 u24 24)⟩,⟨Z1957,(R Z5402 u84 84),Z1957,Z1957⟩,⟨Z2796,(R Z6372 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z270,Z3868,(R Z7494 u108 108),Z270⟩,⟨Z1343,(R (R (R Z5077 u14 14) u78 78) u84 84),Z1343,Z1343⟩,⟨(R (R Z2237 u99 99) u108 108),Z5572,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3012,(R Z6582 u99 99),Z3012,Z3012⟩⟩,⟨⟨Z479,(R (R Z4165 u14 14) u78 78),(R Z7602 u99 99),Z479⟩,⟨Z1500,(R (R Z5147 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u109 Z2421 109),Z5720,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3237,(R Z6799 u108 108),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4452,(R (R Z7734 u99 99) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z5263,Z1751,Z1751⟩,⟨(R u49 Z2578 49),(R Z6004 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,(R Z6960 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3729,(R (R Z7277 u64 64) u108 108),Z87⟩,⟨Z1167,Z4850,Z1167,Z1167⟩,⟨(R u103 (R Z2029 u99 99) 103),(R Z5439 u120 120),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6414 u99 99),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z3978 u14 14) u78 78),(R Z7522 u99 99),(R Z299 u78 78)⟩,⟨Z1380,(R (R Z5095 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u45 Z2300 45),(R Z5604 u120 120),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3034,(R Z6630 u108 108),Z3034,Z3034⟩⟩,⟨⟨Z529,(R (R Z4183 u14 14) u78 78),Z7625,Z529⟩,⟨(R u29 Z1555 29),(R (R Z5172 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z5770 u120 120),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3311 u120 120),(R Z6817 u64 64),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z926,Z4567,Z7763,Z926⟩,⟨Z1819,Z5302,Z1819,Z1819⟩,⟨Z2647,Z6092,Z2647,Z2647⟩,⟨Z3506,(R (R Z7015 u64 64) u104 104),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3769,Z7326,(R u65 Z126 65)⟩,⟨Z1186,(R Z4886 u60 60),Z1186,Z1186⟩,⟨(R u109 Z2121 109),Z5480,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2953,(R (R Z6498 u92 92) u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4123 u14 14) u78 78),(R (R Z7545 u64 64) u104 104),(R u103 Z342 103)⟩,⟨Z1412,(R (R (R Z5112 u14 14) u60 60) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z5636,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3089,(R Z6672 u64 64),Z3089,Z3089⟩⟩,⟨⟨(R u76 Z548 76),(R Z4240 u120 120),(R (R Z7699 u92 92) u99 99),(R u76 Z548 76)⟩,⟨(R u93 Z1594 93),(R (R (R Z5188 u14 14) u78 78) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),Z5816,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3329,(R (R Z6849 u99 99) u108 108),Z3329,Z3329⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4754 u14 14) u78 78),(R Z7785 u99 99),(R Z983 u84 84)⟩,⟨Z1835,(R (R Z5337 u60 60) u84 84),Z1835,Z1835⟩,⟨(R u113 Z2713 113),(R Z6192 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3575,(R (R Z7145 u104 104) u108 108),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7174,(R u1 Z5 1)⟩,⟨Z992,(R (R Z4759 u14 14) u78 78),(R (R Z7798 u104 104) u108 108),Z992⟩,⟨Z1860,(R Z5343 u84 84),Z1860,Z1860⟩,⟨Z2736,Z6224,Z2736,Z2736⟩⟩,⟨⟨Z160,Z3787,(R (R Z7345 u92 92) u104 104),Z160⟩,⟨(R u88 Z1241 88),(R Z4894 u120 120),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2139,Z5492,Z2139,Z2139⟩,⟨(R Z2969 u60 60),(R (R Z6508 u92 92) u108 108),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z353,(R (R Z4129 u14 14) u78 78),(R Z7550 u108 108),Z353⟩,⟨(R (R Z1436 u12 12) u60 60),(R (R Z5117 u14 14) u78 78),(R (R Z1436 u12 12) u60 60),(R (R Z1436 u12 12) u60 60)⟩,⟨(R u109 Z2326 109),(R Z5644 u60 60),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R Z6688 u64 64),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4261 u84 84),(R (R (R Z7704 u64 64) u92 92) u99 99),(R u80 (R u76 Z592 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5194 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z5847 u60 60) u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3339,(R Z6854 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3639,(R Z7218 u99 99),(R u65 Z28 65)⟩,⟨(R u93 Z1070 93),(R Z4792 u84 84),(R Z7821 u108 108),(R u93 Z1070 93)⟩,⟨Z1927,(R Z5381 u84 84),Z1927,Z1927⟩,⟨Z2778,(R Z6292 u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z221 65),Z3843,(R Z7377 u108 108),(R u65 Z221 65)⟩,⟨Z1316,(R (R Z5066 u14 14) u78 78),Z1316,Z1316⟩,⟨Z2192,(R Z5538 u120 120),Z2192,Z2192⟩,⟨Z2990,Z6548,Z2990,Z2990⟩⟩,⟨⟨(R u88 (R u80 Z393 80) 88),(R (R Z4147 u14 14) u78 78),(R Z7585 u92 92),(R u88 (R u80 Z393 80) 88)⟩,⟨(R u93 Z1488 93),(R (R (R Z5135 u14 14) u60 60) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2383 45),(R Z5698 u120 120),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3205,(R Z6757 u108 108),Z3205,Z3205⟩⟩,⟨⟨Z776,Z4336,(R (R Z7722 u64 64) u92 92),Z776⟩,⟨Z1727,(R Z5231 u120 120),Z1727,Z1727⟩,⟨(R u113 Z2551 113),Z5976,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3397,Z6881,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z61,Z3677,(R Z7249 u104 104),Z61⟩,⟨(R u88 Z1132 88),(R Z4822 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1973 u104 104),(R Z5411 u84 84),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2828,Z6382,Z2828,Z2828⟩⟩,⟨⟨Z277,Z3877,Z7499,Z277⟩,⟨(R Z1355 u92 92),(R (R (R Z5083 u14 14) u78 78) u84 84),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2243,Z5580,Z2243,Z2243⟩,⟨(R Z3021 u60 60),(R (R Z6600 u64 64) u99 99),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4170 u14 14) u78 78),(R (R Z7611 u64 64) u104 104),(R u76 Z488 76)⟩,⟨(R u29 Z1507 29),(R (R (R Z5153 u14 14) u78 78) u120 120),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2446,(R Z5735 u60 60),Z2446,Z2446⟩,⟨Z3260,(R Z6805 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,(R Z7743 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1756,Z5276,Z1756,Z1756⟩,⟨(R u49 Z2589 49),Z6020,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3467,(R (R Z6985 u92 92) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7291 u64 64),(R u1 Z92 1)⟩,⟨(R Z1172 u24 24),Z4862,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2045,Z5455,Z2045,Z2045⟩,⟨Z2893,Z6426,Z2893,Z2893⟩⟩,⟨⟨Z314,Z4002,(R (R Z7531 u99 99) u104 104),Z314⟩,⟨Z1400,(R (R Z5100 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u45 Z2306 45),(R Z5613 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3042,(R Z6644 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R Z536 u12 12),(R Z4190 u84 84),Z7630,(R Z536 u12 12)⟩,⟨(R u29 Z1566 29),(R (R Z5177 u14 14) u78 78),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2499 49),(R Z5786 u60 60),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3317,(R Z6834 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R Z931 u84 84),Z4616,(R (R Z7771 u99 99) u104 104),(R Z931 u84 84)⟩,⟨Z1824,(R (R Z5307 u60 60) u120 120),Z1824,Z1824⟩,⟨(R Z2654 u60 60),(R Z6126 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3524,(R Z7035 u64 64),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3613,Z7202,(R u1 Z15 1)⟩,⟨Z999,(R (R (R Z4764 u14 14) u78 78) u120 120),(R (R (R Z7802 u64 64) u104 104) u108 108),Z999⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5350 u84 84),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2748,Z6238,Z2748,Z2748⟩⟩,⟨⟨(R Z165 u12 12),Z3799,(R Z7350 u92 92),(R Z165 u12 12)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z4899 u120 120),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨Z2156,Z5501,Z2156,Z2156⟩,⟨Z2975,(R Z6516 u92 92),Z2975,Z2975⟩⟩,⟨⟨Z366,(R (R Z4133 u14 14) u78 78),Z7559,Z366⟩,⟨(R u29 Z1468 29),(R (R Z5122 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),(R Z5651 u60 60),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6712 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z4277 u84 84),(R (R Z7708 u92 92) u104 104),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R Z5201 u84 84),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2524 49),(R Z5853 u120 120),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3355,(R Z6858 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,Z7225,(R u65 Z34 65)⟩,⟨(R u93 Z1083 93),(R Z4798 u84 84),(R (R Z7826 u64 64) u108 108),(R u93 Z1083 93)⟩,⟨Z1940,(R (R Z5386 u84 84) u120 120),Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R Z6360 u92 92),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,Z7385,(R u65 Z233 65)⟩,⟨Z1323,(R (R (R Z5070 u14 14) u60 60) u78 78),Z1323,Z1323⟩,⟨Z2199,Z5553,Z2199,Z2199⟩,⟨Z2994,Z6564,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4152 u14 14) u78 78),(R Z7590 u108 108),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2395 45),Z5708,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3209,Z6766,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z813 80),Z4375,(R (R Z7726 u64 64) u92 92),(R u80 Z813 80)⟩,⟨Z1733,Z5242,Z1733,Z1733⟩,⟨(R u113 Z2555 113),(R Z5988 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3417,(R Z6916 u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R Z7259 u99 99),(R u65 Z65 65)⟩,⟨(R u88 Z1136 88),(R Z4834 u120 120),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u103 Z2019 103),Z5424,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2832 103),(R Z6398 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z289,Z3881,(R (R Z7514 u92 92) u104 104),Z289⟩,⟨(R Z1359 u92 92),(R (R (R Z5087 u14 14) u78 78) u84 84),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2264 u12 12),Z5591,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3026,(R Z6608 u104 104),Z3026,Z3026⟩⟩,⟨⟨(R u76 Z500 76),(R (R (R Z4174 u14 14) u78 78) u120 120),(R Z7615 u108 108),(R u76 Z500 76)⟩,⟨(R u93 Z1530 93),(R (R Z5158 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5741,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3293,(R Z6810 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z897,Z4510,(R Z7749 u108 108),Z897⟩,⟨Z1762,Z5284,Z1762,Z1762⟩,⟨(R u113 Z2602 113),(R Z6058 u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3495,(R Z6994 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,Z7314,(R u1 Z102 1)⟩,⟨(R u88 Z1178 88),Z4869,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2049,(R Z5460 u120 120),Z2049,Z2049⟩,⟨(R u113 Z2928 113),Z6440,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z329,Z4024,(R (R Z7538 u64 64) u99 99),Z329⟩,⟨Z1404,(R (R Z5104 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5618,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3046,(R (R Z6651 u64 64) u108 108),Z3046,Z3046⟩⟩,⟨⟨(R u76 Z541 76),Z4216,(R (R Z7689 u92 92) u104 104),(R u76 Z541 76)⟩,⟨(R u93 Z1580 93),(R (R Z5181 u14 14) u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z5802,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3321,(R (R Z6838 u64 64) u92 92),Z3321,Z3321⟩⟩,⟨⟨Z941,Z4676,(R (R Z7776 u99 99) u108 108),Z941⟩,⟨Z1828,(R Z5320 u84 84),Z1828,Z1828⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6168 u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3533,Z7105,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R Z7207 u104 104),(R u65 Z20 65)⟩,⟨Z1009,(R Z4768 u84 84),(R (R Z7807 u64 64) u104 104),Z1009⟩,⟨(R Z1894 u39 39),(R Z5358 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2752,(R Z6250 u92 92),Z2752,Z2752⟩⟩,⟨⟨(R u76 Z176 76),Z3821,(R (R Z7362 u99 99) u104 104),(R u76 Z176 76)⟩,⟨(R u29 Z1255 29),(R (R (R Z5057 u14 14) u78 78) u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2182,Z5516,Z2182,Z2182⟩,⟨Z2982,(R Z6528 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4138 u14 14) u78 78),(R Z7565 u64 64),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1474 29),(R (R Z5126 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2337 45),Z5666,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3158,(R Z6724 u108 108),Z3158,Z3158⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4292 u84 84),(R (R Z7712 u92 92) u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5207 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2528 49),(R (R Z5863 u60 60) u120 120),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,(R Z6864 u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R (R Z7240 u92 92) u104 104),(R u1 Z38 1)⟩,⟨(R Z1116 u24 24),Z4808,Z7835,(R Z1116 u24 24)⟩,⟨Z1948,(R Z5397 u84 84),Z1948,Z1948⟩,⟨Z2787,(R Z6368 u99 99),Z2787,Z2787⟩⟩,⟨⟨Z257,Z3856,Z7491,Z257⟩,⟨Z1329,(R (R (R Z5074 u14 14) u78 78) u84 84),Z1329,Z1329⟩,⟨Z2211,Z5566,Z2211,Z2211⟩,⟨Z2998,(R (R Z6574 u99 99) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z455,(R (R Z4162 u14 14) u78 78),(R (R Z7597 u99 99) u104 104),Z455⟩,⟨(R u93 Z1497 93),(R (R (R Z5144 u14 14) u78 78) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2411 109),(R Z5714 u60 60),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3233 u64 64),(R Z6795 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4418,(R Z7730 u92 92),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1737,Z5258,Z1737,Z1737⟩,⟨Z2575,(R Z5998 u104 104),Z2575,Z2575⟩,⟨Z3427,(R Z6948 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3724,(R (R Z7271 u64 64) u104 104),(R u65 Z69 65)⟩,⟨Z1148,(R Z4845 u120 120),Z1148,Z1148⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),Z5434,(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,⟨Z2843,(R Z6408 u92 92),Z2843,Z2843⟩⟩,⟨⟨Z296,Z3885,(R Z7519 u92 92),Z296⟩,⟨Z1370,(R (R Z5091 u14 14) u78 78),Z1370,Z1370⟩,⟨(R (R Z2268 u12 12) u60 60),Z5599,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3031,(R Z6620 u104 104),Z3031,Z3031⟩⟩,⟨⟨Z512,(R (R (R Z4179 u14 14) u60 60) u78 78),Z7620,Z512⟩,⟨(R Z1552 u78 78),(R (R (R Z5162 u14 14) u60 60) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u80 Z2477 80),(R Z5757 u120 120),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3302,Z6814,Z3302,Z3302⟩⟩,⟨⟨Z906,Z4556,Z7760,Z906⟩,⟨Z1789,Z5297,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6080,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3501,(R Z7007 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3764,(R Z7323 u99 99),(R u65 Z116 65)⟩,⟨(R u88 Z1182 88),Z4874,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u109 Z2110 109),Z5472,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R Z6448 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u103 Z335 103),Z4044,(R Z7542 u104 104),(R u103 Z335 103)⟩,⟨(R Z1409 u92 92),(R (R Z5109 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2318 109),Z5633,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3079,Z6660,Z3079,Z3079⟩⟩,⟨⟨(R u76 Z545 76),Z4234,(R (R Z7696 u64 64) u92 92),(R u76 Z545 76)⟩,⟨(R u93 Z1591 93),(R (R Z5185 u14 14) u78 78),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2511 113),(R (R Z5811 u60 60) u120 120),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3326,Z6842,Z3326,Z3326⟩⟩,⟨⟨Z962,(R (R Z4751 u14 14) u78 78),(R (R (R Z7781 u64 64) u99 99) u108 108),Z962⟩,⟨Z1832,(R Z5333 u84 84),Z1832,Z1832⟩,⟨(R u49 Z2682 49),Z6182,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3542,(R (R Z7127 u64 64) u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,Z7213,(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z4783,(R (R Z7814 u64 64) u104 104),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5375 u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2768,(R Z6268 u108 108),Z2768,Z2768⟩⟩,⟨⟨Z194,Z3829,(R (R Z7370 u104 104) u108 108),Z194⟩,⟨(R u93 Z1292 93),(R (R Z5061 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2186 u108 108),Z5531,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z2986,(R Z6536 u99 99),Z2986,Z2986⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4143 u14 14) u78 78),(R (R Z7581 u92 92) u108 108),(R u88 Z385 88)⟩,⟨(R u93 Z1484 93),(R (R Z5131 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),(R Z5690 u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3182 u64 64),Z6751,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4300 u84 84) u120 120),(R (R Z7716 u92 92) u108 108),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5218 u120 120),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2532 49),Z5868,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,(R Z6873 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,(R Z7244 u92 92),(R u1 Z42 1)⟩,⟨(R Z1121 u24 24),Z4815,(R Z7845 u64 64),(R Z1121 u24 24)⟩,⟨Z1967,(R (R Z5404 u84 84) u120 120),Z1967,Z1967⟩,⟨Z2802,(R Z6374 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R Z271 u14 14),Z3873,Z7495,(R Z271 u14 14)⟩,⟨Z1350,(R (R (R Z5078 u14 14) u78 78) u84 84),Z1350,Z1350⟩,⟨(R Z2238 u108 108),(R Z5573 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3016,(R Z6584 u99 99),Z3016,Z3016⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4166 u14 14) u78 78),(R Z7603 u99 99),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1501 29),(R (R Z5148 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5721 u120 120),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3242,Z6800,Z3242,Z3242⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4471,(R Z7735 u99 99),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1752,Z5266,Z1752,Z1752⟩,⟨(R u49 Z2579 49),Z6006,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R Z6964 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z7280,Z88⟩,⟨Z1168,(R Z4855 u120 120),Z1168,Z1168⟩,⟨Z2041,Z5441,Z2041,Z2041⟩,⟨(R Z2863 u24 24),(R Z6416 u99 99),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z300,(R (R Z3979 u14 14) u78 78),(R Z7523 u104 104),Z300⟩,⟨Z1381,(R (R Z5096 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u45 Z2301 45),Z5606,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3035,(R Z6632 u108 108),Z3035,Z3035⟩⟩,⟨⟨Z530,(R (R Z4184 u14 14) u78 78),(R Z7626 u64 64),Z530⟩,⟨(R u29 Z1556 29),(R (R Z5173 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2493 49),Z5773,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3312 u120 120),(R (R Z6830 u92 92) u99 99),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z927,Z4568,(R Z7765 u64 64),Z927⟩,⟨Z1820,(R Z5303 u120 120),Z1820,Z1820⟩,⟨(R Z2649 u60 60),(R Z6098 u64 64),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3508,(R Z7017 u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,Z7327,(R u65 Z128 65)⟩,⟨Z1193,Z4887,Z1193,Z1193⟩,⟨(R u109 Z2122 109),Z5488,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2964,(R (R Z6500 u92 92) u99 99),Z2964,Z2964⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4124 u14 14) u78 78),(R Z7546 u108 108),(R u103 Z344 103)⟩,⟨Z1414,(R (R Z5113 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2322 109),Z5637,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3099 u108 108),Z6676,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z550,Z4248,(R (R Z7700 u92 92) u99 99),Z550⟩,⟨(R u93 Z1595 93),(R (R (R Z5189 u14 14) u78 78) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2515 113),(R Z5843 u120 120),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3331,(R Z6850 u99 99),Z3331,Z3331⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4755 u14 14) u78 78),(R Z7789 u99 99),(R Z984 u84 84)⟩,⟨Z1836,(R Z5339 u84 84),Z1836,Z1836⟩,⟨(R u113 Z2714 113),(R Z6204 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3581,(R Z7150 u104 104),Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,Z7175,(R u1 Z9 1)⟩,⟨Z993,(R (R Z4761 u14 14) u78 78),(R (R Z7799 u104 104) u108 108),Z993⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R Z5345 u84 84),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2742,Z6228,Z2742,Z2742⟩⟩,⟨⟨(R Z162 u12 12),Z3793,(R (R Z7346 u92 92) u108 108),(R Z162 u12 12)⟩,⟨(R u88 (R Z1248 u84 84) 88),(R Z4895 u60 60),(R u88 (R Z1248 u84 84) 88),(R u88 (R Z1248 u84 84) 88)⟩,⟨Z2150,Z5493,Z2150,Z2150⟩,⟨(R Z2970 u60 60),(R Z6510 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z354,(R (R Z4130 u14 14) u78 78),(R (R Z7551 u64 64) u108 108),Z354⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5118 u14 14) u78 78),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u109 Z2328 109),Z5645,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3104 u92 92) u108 108),(R Z6700 u64 64),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4262 u84 84),(R (R (R Z7705 u92 92) u104 104) u108 108),(R u76 Z593 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5195 u84 84),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2521 113),(R Z5849 u120 120),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3341,(R (R Z6855 u64 64) u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3641,(R Z7220 u108 108),(R u65 Z29 65)⟩,⟨(R u93 Z1076 93),(R Z4794 u84 84),(R (R Z7822 u64 64) u108 108),(R u93 Z1076 93)⟩,⟨Z1931,(R Z5383 u84 84),Z1931,Z1931⟩,⟨Z2779,Z6350,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z3845,(R Z7378 u108 108),(R u65 Z226 65)⟩,⟨Z1317,(R (R Z5067 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2193,Z5541,Z2193,Z2193⟩,⟨Z2991,Z6550,Z2991,Z2991⟩⟩,⟨⟨(R u88 (R u80 Z396 80) 88),(R (R Z4148 u14 14) u78 78),(R Z7586 u92 92),(R u88 (R u80 Z396 80) 88)⟩,⟨(R u93 Z1489 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2385 45),Z5700,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3206,Z6761,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4356 u120 120),(R Z7723 u92 92),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1729,Z5234,Z1729,Z1729⟩,⟨(R u113 Z2552 113),Z5978,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3399,(R Z6882 u64 64),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,Z7255,(R u65 Z62 65)⟩,⟨(R u88 Z1133 88),Z4825,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1974 u104 104),(R (R (R Z5412 u60 60) u84 84) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2829 103),Z6384,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z283,Z3878,(R Z7500 u64 64),Z283⟩,⟨(R Z1356 u92 92),(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2244,(R Z5583 u120 120),Z2244,Z2244⟩,⟨(R Z3022 u60 60),(R (R Z6602 u104 104) u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4171 u14 14) u78 78),(R Z7612 u108 108),(R u76 Z489 76)⟩,⟨(R u29 Z1509 29),(R (R (R Z5154 u14 14) u60 60) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),Z5736,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3261,(R Z6807 u92 92),Z3261,Z3261⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4498 u120 120),(R Z7745 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1759,Z5278,Z1759,Z1759⟩,⟨(R u49 Z2590 49),Z6024,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R Z6989 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3741,(R Z7309 u92 92),(R u1 Z99 1)⟩,⟨(R Z1173 u24 24),(R Z4864 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2046,Z5457,Z2046,Z2046⟩,⟨(R u49 Z2895 49),Z6428,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4003,(R (R Z7532 u99 99) u108 108),(R Z322 u39 39)⟩,⟨Z1401,(R (R Z5101 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u45 Z2309 45),(R Z5614 u60 60),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3043,(R Z6648 u108 108),Z3043,Z3043⟩⟩,⟨⟨(R Z537 u12 12),Z4198,(R Z7631 u64 64),(R Z537 u12 12)⟩,⟨(R u29 Z1567 29),(R (R Z5178 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2502 49),(R Z5798 u120 120),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3318,(R Z6835 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u84 84),Z4650,(R (R Z7772 u99 99) u104 104),(R Z932 u84 84)⟩,⟨Z1825,(R Z5308 u120 120),Z1825,Z1825⟩,⟨Z2662,Z6132,Z2662,Z2662⟩,⟨Z3527,(R Z7087 u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3614,(R Z7204 u92 92),(R u1 Z16 1)⟩,⟨Z1003,(R (R (R Z4765 u14 14) u60 60) u78 78),(R Z7803 u104 104),Z1003⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5351 u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2749,Z6240,Z2749,Z2749⟩⟩,⟨⟨(R Z166 u12 12),Z3800,(R Z7351 u92 92),(R Z166 u12 12)⟩,⟨(R (R u88 (R Z1252 u84 84) 88) u120 120),(R Z4900 u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120),(R (R u88 (R Z1252 u84 84) 88) u120 120)⟩,⟨Z2157,Z5502,Z2157,Z2157⟩,⟨Z2976,(R Z6518 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4134 u14 14) u78 78),(R Z7560 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1470 29),(R (R (R Z5123 u14 14) u78 78) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2332 45),Z5658,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6720 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z618,(R Z4280 u84 84),(R (R Z7709 u92 92) u104 104),Z618⟩,⟨(R u88 (R u80 Z1646 80) 88),(R Z5203 u84 84),(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2525 49),Z5855,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3357,(R Z6861 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R Z7226 u64 64),Z35⟩,⟨(R u93 Z1088 93),Z4802,(R (R Z7829 u64 64) u108 108),(R u93 Z1088 93)⟩,⟨Z1943,(R (R Z5387 u60 60) u84 84),Z1943,Z1943⟩,⟨(R Z2783 u120 120),Z6362,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z244,Z3852,Z7386,Z244⟩,⟨Z1326,(R (R Z5071 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2205,Z5554,Z2205,Z2205⟩,⟨Z2995,(R Z6568 u64 64),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4154 u14 14) u78 78),Z7593,(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2398 45),Z5710,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3211,(R Z6768 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4377,(R Z7727 u92 92),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1734,(R Z5244 u60 60),Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z5990,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3420,(R Z6923 u99 99),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R Z7262 u99 99),(R u65 Z66 65)⟩,⟨(R u88 Z1137 88),Z4836,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u103 Z2023 103),Z5425,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2833 103),(R Z6400 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z292,Z3882,(R (R Z7515 u92 92) u108 108),Z292⟩,⟨Z1360,(R (R Z5088 u14 14) u78 78),Z1360,Z1360⟩,⟨(R (R Z2265 u12 12) u60 60),Z5593,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z3028,(R Z6610 u104 104),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z501 76),(R (R (R Z4175 u14 14) u78 78) u120 120),(R Z7616 u108 108),(R u76 Z501 76)⟩,⟨(R u93 Z1531 93),(R (R Z5159 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5742,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3294,(R Z6811 u108 108),Z3294,Z3294⟩⟩,⟨⟨Z900,Z4511,(R Z7751 u108 108),Z900⟩,⟨Z1763,Z5293,Z1763,Z1763⟩,⟨(R u113 Z2603 113),Z6064,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3496,(R Z7000 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3761,Z7315,(R u1 Z103 1)⟩,⟨(R u88 Z1179 88),Z4871,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2050,Z5464,Z2050,Z2050⟩,⟨(R u113 Z2933 113),Z6442,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u103 Z330 103),Z4028,(R (R Z7539 u104 104) u108 108),(R u103 Z330 103)⟩,⟨Z1406,(R (R Z5105 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z5621 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3047,(R (R Z6652 u64 64) u108 108),Z3047,Z3047⟩⟩,⟨⟨(R u76 Z542 76),Z4219,(R (R Z7690 u92 92) u108 108),(R u76 Z542 76)⟩,⟨(R u93 Z1581 93),(R (R Z5182 u14 14) u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2508 113),(R Z5803 u120 120),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3323,(R Z6839 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z943,(R Z4680 u120 120),(R (R Z7777 u99 99) u108 108),Z943⟩,⟨Z1829,(R Z5321 u84 84),Z1829,Z1829⟩,⟨(R Z2678 u84 84),Z6172,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3534,(R Z7106 u64 64),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7208 u108 108),(R u65 Z21 65)⟩,⟨(R Z1011 u24 24),Z4770,(R Z7809 u104 104),(R Z1011 u24 24)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5368 u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2754,(R Z6252 u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u76 Z182 76),Z3823,(R (R Z7363 u99 99) u108 108),(R u76 Z182 76)⟩,⟨(R u93 Z1281 93),(R (R Z5058 u14 14) u78 78),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2183 u108 108),Z5521,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2983,(R (R Z6529 u64 64) u92 92),Z2983,Z2983⟩⟩,⟨⟨Z380,(R (R Z4139 u14 14) u78 78),(R Z7578 u92 92),Z380⟩,⟨(R u29 Z1475 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2356 109),(R Z5668 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),Z6729,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4294 u84 84),(R (R Z7713 u92 92) u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5208,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5864 u120 120),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3380,(R Z6866 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R (R Z7241 u92 92) u108 108),(R u1 Z39 1)⟩,⟨(R Z1117 u24 24),(R Z4809 u120 120),(R Z7836 u64 64),(R Z1117 u24 24)⟩,⟨Z1950,(R (R Z5399 u84 84) u120 120),Z1950,Z1950⟩,⟨Z2789,(R Z6370 u104 104),Z2789,Z2789⟩⟩,⟨⟨Z263,Z3861,(R Z7492 u99 99),Z263⟩,⟨Z1341,(R (R (R Z5075 u14 14) u78 78) u84 84),Z1341,Z1341⟩,⟨Z2215,Z5567,Z2215,Z2215⟩,⟨Z2999,(R (R Z6576 u99 99) u108 108),Z2999,Z2999⟩⟩,⟨⟨Z459,(R (R Z4163 u14 14) u78 78),(R (R Z7598 u99 99) u108 108),Z459⟩,⟨(R u93 Z1498 93),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5716,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3234 u64 64),(R Z6797 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z830,Z4430,(R (R Z7731 u64 64) u92 92),Z830⟩,⟨Z1749,Z5259,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z6000 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3428,(R Z6951 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,(R Z7272 u108 108),(R u65 Z70 65)⟩,⟨Z1160,(R Z4846 u60 60),Z1160,Z1160⟩,⟨(R (R u103 Z2027 103) u104 104),Z5436,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2846,Z6410,Z2846,Z2846⟩⟩,⟨⟨(R Z297 u78 78),Z3886,(R Z7520 u92 92),(R Z297 u78 78)⟩,⟨Z1375,(R (R Z5092 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u45 Z2297 45),Z5601,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3032,(R Z6624 u104 104),Z3032,Z3032⟩⟩,⟨⟨Z524,(R (R (R Z4180 u14 14) u60 60) u78 78),(R Z7622 u64 64),Z524⟩,⟨Z1553,(R (R Z5163 u14 14) u78 78),Z1553,Z1553⟩,⟨(R (R Z2482 u104 104) u108 108),Z5760,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3303,Z6815,Z3303,Z3303⟩⟩,⟨⟨Z907,Z4564,Z7761,Z907⟩,⟨(R Z1791 u39 39),Z5298,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2616 113),Z6082,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3503,(R (R Z7009 u104 104) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3765,(R Z7324 u104 104),(R u65 Z117 65)⟩,⟨(R u88 Z1183 88),Z4875,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u109 Z2115 109),Z5476,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z6494 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u103 Z336 103),Z4048,(R Z7543 u104 104),(R u103 Z336 103)⟩,⟨(R Z1410 u92 92),(R (R Z5110 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z5634 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3080,Z6664,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z546 76),Z4236,(R (R (R Z7697 u92 92) u99 99) u104 104),(R u76 Z546 76)⟩,⟨(R u93 Z1592 93),(R (R Z5186 u14 14) u78 78),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2512 113),(R Z5812 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3327,(R Z6847 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z979,(R (R (R Z4752 u14 14) u78 78) u84 84),(R Z7783 u99 99),Z979⟩,⟨Z1833,(R Z5335 u84 84),Z1833,Z1833⟩,⟨(R u49 Z2688 49),Z6184,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3564,(R Z7136 u64 64),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R Z7214 u64 64),(R u65 Z25 65)⟩,⟨(R u29 Z1050 29),(R Z4786 u84 84),(R (R Z7816 u64 64) u104 104),(R u29 Z1050 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5376 u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2769,Z6272,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R Z7371 u104 104),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R (R Z5062 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2187,Z5533,Z2187,Z2187⟩,⟨Z2987,(R Z6540 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u88 (R u80 Z387 80) 88),(R (R Z4144 u14 14) u78 78),(R Z7582 u92 92),(R u88 (R u80 Z387 80) 88)⟩,⟨(R u93 Z1485 93),(R (R Z5132 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z5691,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3183,(R Z6753 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R Z748 u16 16),(R Z4306 u84 84),(R (R (R Z7717 u64 64) u92 92) u108 108),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2548,Z5935,Z2548,Z2548⟩,⟨Z3392,Z6876,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R Z7245 u92 92),(R u1 Z43 1)⟩,⟨(R u88 Z1122 88),Z4816,(R Z7847 u64 64),(R u88 Z1122 88)⟩,⟨Z1969,(R (R Z5405 u60 60) u84 84),Z1969,Z1969⟩,⟨Z2805,(R Z6376 u108 108),Z2805,Z2805⟩⟩,⟨⟨(R Z272 u14 14),Z3874,Z7496,(R Z272 u14 14)⟩,⟨Z1352,(R (R (R Z5079 u14 14) u78 78) u84 84),Z1352,Z1352⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5577 u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3017,(R Z6588 u99 99),Z3017,Z3017⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4167 u14 14) u78 78),(R (R Z7605 u104 104) u108 108),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1502 29),(R (R Z5150 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5722 u60 60),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3246,Z6801,Z3246,Z3246⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4474,(R (R Z7740 u64 64) u99 99),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1753,Z5270,Z1753,Z1753⟩,⟨(R u49 Z2586 49),Z6008,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3463,Z6969,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3732,Z7284,(R u1 Z89 1)⟩,⟨(R Z1169 u24 24),Z4857,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2042,Z5443,Z2042,Z2042⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6420 u104 104),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z302,(R (R Z3980 u14 14) u78 78),(R Z7524 u108 108),Z302⟩,⟨Z1382,(R (R Z5097 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u45 Z2303 45),Z5608,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3037,(R Z6634 u108 108),Z3037,Z3037⟩⟩,⟨⟨Z531,(R (R Z4186 u14 14) u78 78),Z7627,Z531⟩,⟨(R u29 Z1557 29),(R (R (R Z5174 u14 14) u78 78) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2496 49),(R Z5775 u120 120),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3314 u120 120),(R (R Z6831 u92 92) u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z928,Z4584,(R Z7767 u64 64),Z928⟩,⟨Z1821,(R Z5304 u60 60),Z1821,Z1821⟩,⟨Z2651,(R Z6100 u64 64),Z2651,Z2651⟩,⟨Z3510,(R Z7020 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z141,Z3773,(R Z7331 u64 64),Z141⟩,⟨Z1200,Z4888,Z1200,Z1200⟩,⟨(R u109 Z2128 109),Z5489,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2965,(R (R Z6502 u92 92) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z4125 u14 14) u78 78) u84 84),(R Z7547 u108 108),(R u103 Z345 103)⟩,⟨Z1415,(R (R Z5114 u14 14) u78 78),Z1415,Z1415⟩,⟨(R u109 Z2323 109),Z5638,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3100 u92 92),Z6680,(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z554,Z4250,(R (R Z7701 u92 92) u99 99),Z554⟩,⟨Z1606,(R (R (R Z5190 u14 14) u60 60) u78 78),Z1606,Z1606⟩,⟨(R u113 Z2516 113),(R Z5844 u60 60),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3333,(R Z6851 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4756 u14 14) u78 78),(R (R Z7790 u64 64) u99 99),(R Z985 u84 84)⟩,⟨Z1837,(R Z5340 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2719 113),(R Z6208 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3582,(R (R Z7151 u64 64) u104 104),Z3582,Z3582⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33947 ok33947)
