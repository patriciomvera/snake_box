import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s23938 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 98966986031156) (lf 548869) (lf 548869)) (node (lf 92919941079177) (lf 12214599734) (lf 92919941079177) (lf 92919941079177)) (node (lf 7181279307) (lf 1130537662727225452) (lf 7181279307) (lf 7181279307)) (lf 2056435)) (node (node (lf 92918464454789) (lf 864770297587679248) (lf 92918464454789) (lf 92918464454789)) (node (lf 1450033) (lf 828747552983023628) (lf 1450033) (lf 1450033)) (node (lf 778323) (lf 101166076067876) (lf 778323) (lf 778323)) (lf 3260709)) (node (node (lf 44533509398543) (lf 92369580523550) (lf 44533509398543) (lf 44533509398543)) (node (lf 9076653869361651925142) (lf 16845684774) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990819) (lf 9076626843361478115376) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 1302683) (lf 98967589650476) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 1130531061630828592) (lf 4228309039) (lf 4228309039)) (lf 59930162339885) (lf 13087408144))) (node (node (node (lf 7158066364012550996100) (lf 12886237248) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104984289417) (lf 17046683720) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132676) (lf 140746616209416) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8658083937)) (node (node (lf 42333143965709) (lf 105562780467216) (lf 42333143965709) (lf 42333143965709)) (node (lf 3691405331) (lf 738675560569667598) (lf 3691405331) (lf 3691405331)) (node (lf 1810525) (lf 107763951239216) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 114908697043081) (lf 105563719991326) (lf 114908697043081) (lf 114908697043081)) (node (lf 12953526453) (lf 16846258284) (lf 12953526453) (lf 12953526453)) (lf 15638241445) (lf 3285391)) (node (node (lf 105014031999119) (lf 1144008871808598060) (lf 105014031999119) (lf 105014031999119)) (node (lf 11806492703664705601592) (lf 1130534360702631992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 16040935654) (lf 810734798842003486))) (node (node (node (lf 10000375941) (lf 17046683715) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416805) (lf 10402988040) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510223437) (lf 129751768203276) (lf 6510223437) (lf 6510223437)) (lf 3547567)) (node (node (lf 95118293049477) (lf 92369446404124) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716973740181) (lf 9932333076) (lf 101716973740181) (lf 101716973740181)) (node (lf 778271) (lf 127556503011396) (lf 778271) (lf 778271)) (lf 3408193)) (node (node (lf 5704491029) (lf 11274879022) (lf 5704491029) (lf 5704491029)) (node (lf 1564843) (lf 1062939682415673380) (lf 1564843) (lf 1564843)) (lf 7986798631) (lf 3219847)) (node (node (lf 10773348927599370608674) (lf 6443040814) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 1107993270875504708) (lf 581699) (lf 581699)) (lf 7852433461) (lf 1376419))) (node (node (node (lf 4765048839) (lf 711647911599128592) (lf 4765048839) (lf 4765048839)) (node (lf 8707709974640019669132) (lf 1071941932593037320) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1990867) (lf 107762072190996) (lf 1990867) (lf 1990867)) (lf 3424537)) (node (node (lf 3154370575) (lf 810733701276532764) (lf 3154370575) (lf 3154370575)) (node (lf 34638441930791) (lf 792718756635082774) (lf 34638441930791) (lf 34638441930791)) (node (lf 876611) (lf 130857453863016) (lf 876611) (lf 876611)) (lf 3391821)) (node (node (lf 10671546503) (lf 112161461108812) (lf 10671546503) (lf 10671546503)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (lf 1621353597059760200) (lf 711647910458277904)) (node (node (lf 30239724199943) (lf 918833285130944564) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630279) (lf 1153059506604736582) (lf 1630279) (lf 1630279)) (lf 17114783927) (lf 100066497314862)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (node (lf 128104984289447) (lf 12885491776) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162629) (lf 1130538762373087342) (lf 59928820162629) (lf 59928820162629)) (lf 1711438234930348092)) (node (node (lf 92368171745412) (lf 1143993478645399568) (lf 92368171745412) (lf 92368171745412)) (node (lf 35737416605713) (lf 1044920335097200652) (lf 35737416605713) (lf 35737416605713)) (node (lf 1827037) (lf 127554355527716) (lf 1827037) (lf 1827037)) (lf 3211559)) (node (node (lf 44533509398537) (lf 810734797835321374) (lf 44533509398537) (lf 44533509398537)) (node (lf 1515577) (lf 12349300792) (lf 1515577) (lf 1515577)) (node (lf 7852597349) (lf 9076734929752535203888) (lf 7852597349) (lf 7852597349)) (lf 3260771)) (node (node (lf 10478164998020038606868) (lf 9371765739143089799212) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 1130537658700693552) (lf 8523341871) (lf 8523341871)) (lf 130307833233612) (lf 810737553593761820))) (node (node (node (lf 2483101701) (lf 5637734467) (lf 2483101701) (lf 2483101701)) (node (lf 8560081976655523119240) (lf 786516) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854107422429315212) (lf 7674728314962298044424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17249067201)) (node (node (lf 81000834017446539126980612) (lf 9371864802941729341456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170899) (lf 882790748645785614) (lf 12148170899) (lf 12148170899)) (node (lf 6510321693) (lf 129754184122416) (lf 6510321693) (lf 6510321693)) (lf 3424565)) (node (node (lf 7674638247921714299016) (lf 10603888670) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 499755) (lf 16509747227) (lf 499755) (lf 499755)) (lf 16443547845) (lf 3195253)) (node (node (lf 999903581552459918) (lf 98962489376814) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691389105) (lf 1153022670079524920) (lf 106115691389105) (lf 106115691389105)) (lf 1990771) (lf 10603749406))) (node (node (node (lf 13221666949) (lf 702640709794234384) (lf 13221666949) (lf 13221666949)) (node (lf 90671650296583557193433100) (lf 1130494775062216712) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6510223377) (lf 96766553096206) (lf 6510223377) (lf 6510223377)) (lf 3326217)) (node (node (lf 6346382602072256233604) (lf 6641602571436743295004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716973625493) (lf 882790749048438804) (lf 101716973625493) (lf 101716973625493)) (node (lf 17114587295) (lf 114362497499206) (lf 17114587295) (lf 17114587295)) (lf 3522881)) (node (node (lf 99516339626117) (lf 1376302) (lf 99516339626117) (lf 99516339626117)) (node (lf 1466523) (lf 1153011673150554139) (lf 1466523) (lf 1466523)) (lf 15638257863) (lf 3441021)) (node (node (lf 99517413531813) (lf 1144026463994478638) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 1130517868967493702) (lf 1630403) (lf 1630403)) (lf 134706416615604) (lf 107213926809644))) (node (node (node (lf 13355786375) (lf 864783497096069136) (lf 13355786375) (lf 13355786375)) (node (lf 26941189316623) (lf 1107970729612066824) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879364) (lf 129752305074196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3473693)) (node (node (lf 711647915559436422) (lf 864776895194464284) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633258023) (lf 1130511268676403222) (lf 65424633258023) (lf 65424633258023)) (node (lf 1892581) (lf 135255768875116) (lf 1892581) (lf 1892581)) (lf 3457359)) (node (node (lf 3825393685) (lf 139649252048992) (lf 3825393685) (lf 3825393685)) (node (lf 499741) (lf 1107976778201088038) (lf 499741) (lf 499741)) (lf 128108541542568) (lf 89619861717008)) (node (node (lf 10847144907794593103878) (lf 9371864822732938641460) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 1130534362313244752) (lf 44535120453701) (lf 44535120453701)) (lf 2023657) (lf 13086818350)))) (node (node (node (node (lf 1204359) (lf 100066497658934) (lf 1204359) (lf 1204359)) (node (lf 101716705222821) (lf 105559559405632) (lf 101716705222821) (lf 101716705222821)) (node (lf 100344237589254090412032012) (lf 6124994647185017716744) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 14093889002893308837950)) (node (node (lf 80396297311661228071944203) (lf 98965710602256) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 97318390276241) (lf 1098963530625744908) (lf 97318390276241) (lf 97318390276241)) (node (lf 1810587) (lf 107763280150566) (lf 1810587) (lf 1810587)) (lf 3375405)) (node (node (lf 10035389090457605734408) (lf 86867861422110) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362543157) (lf 16845930564) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 9445669822222513602628) (lf 7315693637) (lf 7315693637)) (lf 3211625)) (node (node (lf 990895282651873428) (lf 918828887084433452) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114341567) (lf 882806692436803640) (lf 17114341567) (lf 17114341567)) (lf 1067481769849749676) (lf 10469531676))) (node (node (node (lf 4630618117) (lf 13691543628) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 2056219) (lf 1400875) (lf 1400875)) (node (lf 5436399631) (lf 78074720927756) (lf 5436399631) (lf 5436399631)) (lf 3195139)) (node (node (lf 95118293049483) (lf 139647641436176) (lf 95118293049483) (lf 95118293049483)) (node (lf 1482805) (lf 1130517865209397262) (lf 1482805) (lf 1482805)) (node (lf 6241755165) (lf 108863999754296) (lf 6241755165) (lf 6241755165)) (lf 3473719)) (node (node (lf 1543675923) (lf 94569274654764) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 17181925504) (lf 516123) (lf 516123)) (lf 7449944167) (lf 3211639)) (node (node (lf 319523) (lf 100061195714606) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 1044942876092203076) (lf 869299194305118384) (lf 869299194305118384)) (lf 16577896691) (lf 107213927809068))) (node (node (node (lf 1543577607) (lf 702640711539064848) (lf 1543577607) (lf 1543577607)) (node (lf 97318390243469) (lf 882790748243132424) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712332) (lf 114358739402766) (lf 1712332) (lf 1712332)) (lf 3293453)) (node (node (lf 7527046286980775231620) (lf 9371720694350722990108) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6936804533563976614036) (lf 1062934734143586324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12987084341976450695248) (lf 140750776959046) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3227973)) (node (node (lf 98966046916740) (lf 864791195288076342) (lf 98966046916740) (lf 98966046916740)) (node (lf 2056347) (lf 882796796832153638) (lf 2056347) (lf 2056347)) (lf 16040911015) (lf 3359103)) (node (node (lf 125906229469349) (lf 17046683694) (lf 125906229469349) (lf 125906229469349)) (node (lf 46734412161093) (lf 1130533262130511942) (lf 46734412161093) (lf 46734412161093)) (lf 1684411689229664310) (lf 107213927022636))) (node (node (node (lf 11208417415) (lf 774698303832293392) (lf 11208417415) (lf 11208417415)) (node (lf 61026049810471) (lf 698136016963354636) (lf 61026049810471) (lf 61026049810471)) (node (lf 1827015) (lf 108861718052886) (lf 1827015) (lf 1827015)) (lf 3408159)) (node (node (lf 86871083442310) (lf 85767544700956) (lf 86871083442310) (lf 86871083442310)) (node (lf 101717107957927) (lf 1044920335768289302) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 140753863966836) (lf 1925351) (lf 1925351)) (lf 3424597)) (node (node (lf 153933104447496) (lf 864785690750468140) (lf 153933104447496) (lf 153933104447496)) (node (lf 12685058221) (lf 1130504673351368752) (lf 12685058221) (lf 12685058221)) (lf 16040943819) (lf 819734301515366416)) (node (node (lf 127004935774343) (lf 139650057355316) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 1130534363923857512) (lf 44535120453641) (lf 44535120453641)) (lf 2007273) (lf 376867)))) (node (node (node (node (lf 1335435) (lf 105557948653632) (lf 1335435) (lf 1335435)) (node (lf 128105521160357) (lf 1144019866924875840) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724033677) (lf 108860778528776) (lf 114912724033677) (lf 114912724033677)) (lf 9445881521099733975230)) (node (node (lf 7453250302387237781643) (lf 100065222246416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 105564995911824) (lf 698140415144149006) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728667) (lf 129753513033766) (lf 1728667) (lf 1728667)) (lf 3408175)) (node (node (lf 97316511015049) (lf 810734800788160542) (lf 97316511015049) (lf 97316511015049)) (node (lf 106115288719529) (lf 16846028880) (lf 106115288719529) (lf 106115288719529)) (lf 6778560549) (lf 3506539)) (node (node (lf 10551816850382935736334) (lf 112161729380396) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 936849887965347896) (lf 1581121) (lf 1581121)) (lf 7449960495) (lf 774708756708950046))) (node (node (node (lf 9463472261) (lf 1335392) (lf 9463472261) (lf 9463472261)) (node (lf 15772000427) (lf 698139315229851656) (lf 15772000427) (lf 15772000427)) (node (lf 12322848423588385046542) (lf 101164465455116) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 3350935)) (node (node (lf 112709673787525) (lf 86871887822876) (lf 112709673787525) (lf 112709673787525)) (node (lf 64324987297813) (lf 1071941932995690510) (lf 64324987297813) (lf 64324987297813)) (node (lf 794719) (lf 135252279214136) (lf 794719) (lf 794719)) (lf 3506491)) (node (node (lf 1220629) (lf 11544100908) (lf 1220629) (lf 1220629)) (node (lf 1548459) (lf 882795697320525860) (lf 1548459) (lf 1548459)) (lf 7986864231) (lf 3309943)) (node (node (lf 1368227) (lf 918839882200645678) (lf 1368227) (lf 1368227)) (node (lf 1153027620231119024) (lf 1071964473856475204) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7852679253) (lf 11275624520))) (node (node (node (lf 2617368583) (lf 6346391609265000529936) (lf 2617368583) (lf 2617368583)) (node (lf 6936768500368374268044) (lf 936833943771676680) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1712272) (lf 8781388847497343172622) (lf 1712272) (lf 1712272)) (lf 3457297)) (node (node (lf 25839664226311) (lf 85768349794332) (lf 25839664226311) (lf 25839664226311)) (node (lf 9002857884217955877012) (lf 16845553686) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 827459) (lf 134154378182736) (lf 827459) (lf 827459)) (lf 3211591)) (node (node (lf 2080563219) (lf 105564391342144) (lf 2080563219) (lf 2080563219)) (node (lf 4362575917) (lf 936839992360697894) (lf 4362575917) (lf 4362575917)) (lf 9076870068535266164902) (lf 3506559)) (node (node (lf 8412490009117514285188) (lf 7527136372163099492404) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125358017388738) (lf 1130537660177088582) (lf 125358017388738) (lf 125358017388738)) (lf 2089207) (lf 11544059948))) (node (node (node (lf 1122313) (lf 7527046280379342618640) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 16845471756) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16577519767) (lf 7305658333195195957270) (lf 16577519767) (lf 16577519767)) (lf 3522847)) (node (node (lf 26939175854093) (lf 10469769244) (lf 26939175854093) (lf 26939175854093)) (node (lf 105015642742935) (lf 11006148635) (lf 105015642742935) (lf 105015642742935)) (node (lf 1990891) (lf 7674638259462424887334) (lf 1990891) (lf 1990891)) (lf 3375457)) (node (node (lf 237595) (lf 1144008871808188460) (lf 237595) (lf 237595)) (node (lf 4362592311) (lf 1130512369932877872) (lf 4362592311) (lf 4362592311)) (lf 7315742797) (lf 918841536031588368)) (node (node (lf 8486322021408760414342) (lf 9371810780636921724982) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 1153059508886437992) (lf 57729259970569) (lf 57729259970569)) (lf 2105529) (lf 819754099167117364))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 98962489499700) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104447402149) (lf 1144014369366736950) (lf 128104447402149) (lf 128104447402149)) (node (lf 13758980235) (lf 1099009161364930670) (lf 13758980235) (lf 13758980235)) (lf 2056427)) (node (node (lf 756683911430455428) (lf 79169669414928) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622125) (lf 882790748511567884) (lf 35737416622125) (lf 35737416622125)) (node (lf 778315) (lf 107763145932836) (lf 778315) (lf 778315)) (lf 3309861)) (node (node (lf 26939175837705) (lf 11275583518) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076626847213796245654) (lf 11811553307) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8929278100447367282850) (lf 9445561724836340236336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3539297)) (node (node (lf 1269907) (lf 9371756731943835041836) (lf 1269907) (lf 1269907)) (node (lf 4228309023) (lf 1062946279485440048) (lf 4228309023) (lf 4228309023)) (lf 7315497005) (lf 92369916755996))) (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 112156629172300) (lf 128105521160329) (lf 128105521160329)) (node (lf 8117504253868195217548) (lf 7305658325498614562824) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 8658083905)) (node (node (lf 42334217707533) (lf 918813493921644560) (lf 42334217707533) (lf 42334217707533)) (node (lf 7717969971) (lf 747682759824424974) (lf 7717969971) (lf 7717969971)) (node (lf 6510321749) (lf 108863462883376) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 114910844559501) (lf 86867056328734) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416622761) (lf 15973179502) (lf 12416622761) (lf 12416622761)) (lf 16443613413) (lf 3482023)) (node (node (lf 855771350710796430) (lf 139649520484396) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 11806492703664705601584) (lf 1098979474550980664) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 17047609578) (lf 819744752982736926))) (node (node (node (lf 11074117765) (lf 17047249022) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416781) (lf 16845438984) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436448785) (lf 135249326424076) (lf 5436448785) (lf 5436448785)) (lf 3178761)) (node (node (lf 112710479093893) (lf 92369446502428) (lf 112710479093893) (lf 112710479093893)) (node (lf 99517816152213) (lf 738675560972320788) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523603999) (lf 129755526299716) (lf 8523603999) (lf 8523603999)) (lf 3440961)) (node (node (lf 5704687637) (lf 112161460944942) (lf 5704687637) (lf 5704687637)) (node (lf 1564827) (lf 1071946881670430756) (lf 1564827) (lf 1564827)) (lf 6912794663) (lf 3375485)) (node (node (lf 10773348923200854310916) (lf 589870) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 614467) (lf 1130538759554515012) (lf 614467) (lf 614467)) (lf 13724904574675183108148) (lf 1597608))) (node (node (node (lf 9597689991) (lf 86871082516496) (lf 9597689991) (lf 9597689991)) (node (lf 8707709976289488437388) (lf 1130534357481406472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728659) (lf 108861583835156) (lf 1728659) (lf 1728659)) (lf 3375389)) (node (node (lf 81604190059559036492267526) (lf 98966515908636) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 1130500273559961622) (lf 31339772698647) (lf 31339772698647)) (node (lf 942147) (lf 135255500439656) (lf 942147) (lf 942147)) (lf 3457357)) (node (node (lf 12282224791) (lf 1144026466813460556) (lf 12282224791) (lf 12282224791)) (node (lf 499765) (lf 1130533259983028262) (lf 499765) (lf 499765)) (lf 197919140266056) (lf 774708755769425936)) (node (node (lf 56628540203047) (lf 98961684234292) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736542807803314182) (lf 1044949473161969744) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 2023669) (lf 105564055535662)))) (node (node (node (node (lf 1335429) (lf 1144013272338382900) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 918839882737614912) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535388872717) (lf 76974940848136) (lf 44535388872717) (lf 44535388872717)) (lf 1711438234393477180)) (node (node (lf 92368641532038) (lf 6715425569931664982032) (lf 92368641532038) (lf 92368641532038)) (node (lf 1369121227842879504) (lf 1062934733606715404) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1810643) (lf 129753378816036) (lf 1810643) (lf 1810643)) (lf 3227943)) (node (node (lf 10035244958226898321416) (lf 864777994169073694) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 35737953558581) (lf 16845832248) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047258181) (lf 9445777902016500924472) (lf 7047258181) (lf 7047258181)) (lf 3309923)) (node (node (lf 10478164998020038606860) (lf 864785692898099244) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 1107982275759226928) (lf 8523341855) (lf 8523341855)) (lf 130307833233580) (lf 819744752848519196))) (node (node (node (lf 4630585349) (lf 1597512) (lf 4630585349) (lf 4630585349)) (node (lf 8560118005452542083208) (lf 139646433230932) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8707854109071898083468) (lf 7674737322161552801800) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17249059008)) (node (node (lf 86321394720907) (lf 9664364560) (lf 86321394720907) (lf 86321394720907)) (node (lf 16308936883) (lf 891797947900542990) (lf 16308936883) (lf 16308936883)) (node (lf 761941) (lf 134152230699056) (lf 761941) (lf 761941)) (lf 3359031)) (node (node (lf 936845489248256140) (lf 10603986974) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 499739) (lf 16510050422) (lf 499739) (lf 499739)) (lf 16443547813) (lf 3277173)) (node (node (lf 8191210140077751713934) (lf 12080021550) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744817) (lf 891820488761327684) (lf 141300197744817) (lf 141300197744817)) (lf 7986913395) (lf 13087522846))) (node (node (node (lf 13221798021) (lf 6641530507245635469328) (lf 13221798021) (lf 13221798021)) (node (lf 90673421238059478307651596) (lf 792718755695558664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 53331750395977) (lf 101164599672846) (lf 53331750395977) (lf 53331750395977)) (lf 3358987)) (node (node (lf 7526974222789667537028) (lf 7527046286976412385308) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 134702591025317) (lf 891797948303196180) (lf 134702591025317) (lf 134702591025317)) (node (lf 12987084341976450695248) (lf 127556637229126) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3547567)) (node (node (lf 810733704834072708) (lf 139649252048942) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056371) (lf 792724804284579878) (lf 2056371) (lf 2056371)) (lf 15638257831) (lf 3473789)) (node (node (lf 95119098552453) (lf 688174) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 1044943975603830854) (lf 1663171) (lf 1663171)) (lf 2023543) (lf 810742501865848876))) (node (node (node (lf 10134610055) (lf 92368640999440) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060967) (lf 1130538755527983112) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544200348022960848916) (lf 135249863294996) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3490077)) (node (node (lf 711647915559436422) (lf 864776895999770652) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 65424633159703) (lf 891797948437413910) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925349) (lf 135255903092846) (lf 1925349) (lf 1925349)) (lf 3539279)) (node (node (lf 3825393673) (lf 17047027838) (lf 3825393673) (lf 3825393673)) (node (lf 12953559221) (lf 1130538757541249062) (lf 12953559221) (lf 12953559221)) (lf 7449976939) (lf 107212047761424)) (node (node (lf 10847144912192639614982) (lf 12080283700) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 1130537660848177232) (lf 57729259987013) (lf 57729259987013)) (lf 17248985321) (lf 112155286683683)))) (node (node (node (node (lf 1335431) (lf 12215148598) (lf 1335431) (lf 1335431)) (node (lf 97318121808009) (lf 12885590080) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344827939109294114947084) (lf 7305586267904576503816) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 14093889002892771967038)) (node (node (lf 9597722763) (lf 9371756716550672252944) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766673) (lf 1130537656284774412) (lf 106114751766673) (lf 106114751766673)) (node (lf 2056415) (lf 108862791794726) (lf 2056415) (lf 2056415)) (lf 3457325)) (node (node (lf 79724190736521) (lf 10603577374) (lf 79724190736521) (lf 79724190736521)) (node (lf 106115288719541) (lf 13288824902) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693605) (lf 8560226107782356140102) (lf 7315693605) (lf 7315693605)) (lf 3260777)) (node (node (lf 990895282651873420) (lf 11543314476) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819292319) (lf 1130511270958104632) (lf 12819292319) (lf 12819292319)) (lf 130307430383788) (lf 13087506460))) (node (node (node (lf 2483200005) (lf 13691805772) (lf 2483200005) (lf 2483200005)) (node (lf 3154485291) (lf 698134917183275016) (lf 3154485291) (lf 3154485291)) (node (lf 7449747471) (lf 90169349013516) (lf 7449747471) (lf 7449747471)) (lf 3219847)) (node (node (lf 112710479093899) (lf 711654506118758428) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1044920335231418382) (lf 31339638464533) (lf 31339638464533)) (node (lf 761885) (lf 114361557975096) (lf 761885) (lf 761885)) (lf 3359035)) (node (node (lf 10134659219) (lf 94569274867756) (lf 10134659219) (lf 10134659219)) (node (lf 11584834534455200006170) (lf 747687708499165220) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 7986815079) (lf 3228023)) (node (node (lf 352291) (lf 100062001020974) (lf 352291) (lf 352291)) (node (lf 9445602264933595545776) (lf 1130531062973005892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16577880275) (lf 11275624494))) (node (node (node (lf 2617319431) (lf 702640712344371216) (lf 2617319431) (lf 2617319431)) (node (lf 130304007577765) (lf 1130511267736879112) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027423888) (lf 127552879132686) (lf 14027423888) (lf 14027423888)) (lf 3162383)) (node (node (lf 7527046286980976582788) (lf 810733698323693596) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9002857885867424759972) (lf 1071941933398343700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1585337444088922192) (lf 127557308317776) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3293509)) (node (node (lf 810733704834072708) (lf 100066833006646) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227824150015983770) (lf 1130511269750145062) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 16577781959) (lf 3383707)) (node (node (lf 99517413499013) (lf 819754094670823476) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1071965573368102982) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1684415537855905846) (lf 918828892922937388))) (node (node (node (lf 13355901063) (lf 6641602564839673528336) (lf 13355901063) (lf 13355901063)) (node (lf 34637770711055) (lf 698139315498287116) (lf 34637770711055) (lf 34637770711055)) (node (lf 2023623) (lf 114359276273686) (lf 2023623) (lf 2023623)) (lf 3440927)) (node (node (lf 86871016292486) (lf 9371864809538799108124) (lf 86871016292486) (lf 86871016292486)) (node (lf 105015777091751) (lf 1130531059885998102) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990887) (lf 140753998184566) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 153935386165268) (lf 918828887084220460) (lf 153935386165268) (lf 153935386165268)) (node (lf 12685058205) (lf 882802294390292528) (lf 12685058205) (lf 12685058205)) (lf 16040943787) (lf 864770297789153296)) (node (node (lf 819747502366670982) (lf 7527136373262611120182) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729259986953) (lf 1099005862830047336) (lf 57729259986953) (lf 57729259986953)) (lf 2007225) (lf 1335342)))) (node (node (node (node (lf 1597579) (lf 107215269199936) (lf 1597579) (lf 1597579)) (node (lf 128104447385737) (lf 139650862661696) (lf 128104447385737) (lf 128104447385737)) (node (lf 121510062301325) (lf 114358336749576) (lf 121510062301325) (lf 121510062301325)) (lf 9445881521099197104318)) (node (node (lf 1155085) (lf 864770298124697616) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1130485979371716622) (lf 1466419) (lf 1466419)) (node (lf 2056395) (lf 135251071254566) (lf 2056395) (lf 2056395)) (lf 3457327)) (node (node (lf 114908697059465) (lf 98966650126366) (lf 114908697059465) (lf 114908697059465)) (node (lf 12953526455) (lf 15570526312) (lf 12953526455) (lf 12953526455)) (lf 15906709733) (lf 3195245)) (node (node (lf 10551960982613777399830) (lf 9371864818334892130348) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 70922862534705) (lf 1130531062167699512) (lf 70922862534705) (lf 70922862534705)) (lf 69826438291503) (lf 878296495940796446))) (node (node (node (lf 10000343173) (lf 786499) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 1130484879457419272) (lf 1417261) (lf 1417261)) (node (lf 12322920488879407054862) (lf 107761535320076) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 3416479)) (node (node (lf 95118293082253) (lf 92369446092828) (lf 95118293082253) (lf 95118293082253)) (node (lf 93089501971846011145191444) (lf 1130534357884059662) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 8523620447) (lf 140749837434936) (lf 8523620447) (lf 8523620447)) (lf 3522875)) (node (node (lf 1946329107) (lf 98967321215022) (lf 1946329107) (lf 1946329107)) (node (lf 1548443) (lf 891802896575283236) (lf 1548443) (lf 1548443)) (lf 7449927751) (lf 3342711)) (node (node (lf 1400995) (lf 105559559241774) (lf 1400995) (lf 1400995)) (node (lf 1153027620096901296) (lf 1130534361507938372) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 64329148440629) (lf 11274879043))) (node (node (node (lf 4764852231) (lf 6641539514444890226704) (lf 4764852231) (lf 4764852231)) (node (lf 8707709976289488486564) (lf 1130531058946473992) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027423888) (lf 90169885884436) (lf 14027423888) (lf 14027423888)) (lf 3490065)) (node (node (lf 25840603766799) (lf 10469359644) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424645268) (lf 738675561106538518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 876647) (lf 135253889826896) (lf 876647) (lf 876647)) (lf 3293511)) (node (node (lf 3691241495) (lf 12886278208) (lf 3691241495) (lf 3691241495)) (node (lf 4362575901) (lf 1130517866820010022) (lf 4362575901) (lf 4362575901)) (lf 1908841) (lf 3539327)) (node (node (lf 8412526037914533249156) (lf 864790090944610356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112163408068740) (lf 1107994370387132486) (lf 112163408068740) (lf 112163408068740)) (lf 17114783927) (lf 13087637548))) (node (node (node (lf 4899086345) (lf 94567664025616) (lf 4899086345) (lf 4899086345)) (node (lf 91277957880799342247591950) (lf 738675560435449868) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1108007568218308758) (lf 9445480645749396258838) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3178789)) (node (node (lf 44531361898509) (lf 1144000075715575836) (lf 44531361898509) (lf 44531361898509)) (node (lf 135801968320663) (lf 11007123492) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925315) (lf 9445525690541763067942) (lf 1925315) (lf 1925315)) (lf 3408225)) (node (node (lf 253979) (lf 7527082324569524437036) (lf 253979) (lf 253979)) (node (lf 4362592303) (lf 936845489918836784) (lf 4362592303) (lf 4362592303)) (lf 59930564993069) (lf 79170474893328)) (node (node (lf 1035927981061849222) (lf 12214403126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 1071986464089030764) (lf 57729796874249) (lf 57729796874249)) (lf 1908921) (lf 864790088998453300))))) (node (node (node (node (node (lf 1106053) (lf 107214464090164) (lf 1106053) (lf 1106053)) (node (lf 101716705222823) (lf 139650191573046) (lf 101716705222823) (lf 101716705222823)) (node (lf 1053954476615417994) (lf 1130537662861443182) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 8658002029)) (node (node (lf 79174032212100) (lf 918813493921431568) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941189365777) (lf 891797947766325260) (lf 26941189365777) (lf 26941189365777)) (node (lf 778267) (lf 108862657576996) (lf 778267) (lf 778267)) (lf 3326245)) (node (node (lf 44531361882121) (lf 774706000413687838) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651826838) (lf 11812429872) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876069) (lf 8707800048277673082928) (lf 1876069) (lf 1876069)) (lf 3162467)) (node (node (lf 1269899) (lf 819749696624312364) (lf 1269899) (lf 1269899)) (node (lf 8523341879) (lf 1071953478740197424) (lf 8523341879) (lf 8523341879)) (lf 13429720636300764741676) (lf 774708756574732316))) (node (node (node (lf 872488965) (lf 13087801408) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 13690994764) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8707800064226900869260) (lf 7674638242969750470664) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 70927023611969)) (node (node (lf 42334217805837) (lf 9664266256) (lf 42334217805837) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 792718756098211854) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510321741) (lf 114361021104176) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 114910844559497) (lf 1144001175227007006) (lf 114910844559497) (lf 114910844559497)) (node (lf 12953526441) (lf 16846274670) (lf 12953526441) (lf 12953526441)) (lf 15906676933) (lf 3539315)) (node (node (lf 999886538786652302) (lf 819754091852234798) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 11806492703664705568816) (lf 1130537659237564472) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 17047609574) (lf 86866250981406))) (node (node (node (lf 13221601413) (lf 5829873768000938803216) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 738675560167014408) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223433) (lf 140746884644876) (lf 6510223433) (lf 6510223433)) (lf 3211529)) (node (node (lf 112711552835717) (lf 11275567132) (lf 112711552835717) (lf 112711552835717)) (node (lf 103916265447589) (lf 747682760227078164) (lf 103916265447589) (lf 103916265447589)) (node (lf 2089183) (lf 135253084520516) (lf 2089183) (lf 2089183)) (lf 3473729)) (node (node (lf 46732801187861) (lf 11274977326) (lf 46732801187861) (lf 46732801187861)) (node (lf 2056383) (lf 1098968479434702884) (lf 2056383) (lf 2056383)) (lf 16040927463) (lf 3391869)) (node (node (lf 10773348927598900822020) (lf 112155823800366) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 680003) (lf 1153059506470518852) (lf 680003) (lf 680003)) (lf 16443662517) (lf 139649252352126))) (node (node (node (lf 10134560903) (lf 92368640786448) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 1098963530357309448) (lf 26941189349415) (lf 26941189349415)) (node (lf 64327672045637) (lf 114359142055956) (lf 64327672045637) (lf 64327672045637)) (lf 3391773)) (node (node (lf 87420906365067) (lf 819740900531290140) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508519) (lf 1130504671606538262) (lf 65424767508519) (lf 65424767508519)) (node (lf 942115) (lf 140753058660456) (lf 942115) (lf 942115)) (lf 3490125)) (node (node (lf 819742003734659206) (lf 1376340) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094009373) (lf 1071947981182058534) (lf 4094009373) (lf 4094009373)) (lf 197919140249672) (lf 774698305241579536)) (node (node (lf 10846928735012479320070) (lf 12080185396) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503777927) (lf 1062963871671484496) (lf 15503777927) (lf 15503777927)) (lf 16577896633) (lf 107215269134382)))) (node (node (node (node (lf 1597573) (lf 918834390481076278) (lf 1597573) (lf 1597573)) (node (lf 128105521160359) (lf 112163071557696) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928820162573) (lf 78074452492296) (lf 59928820162573) (lf 59928820162573)) (lf 2089087)) (node (node (lf 92368641532036) (lf 7084360451406527102992) (lf 92368641532036) (lf 92368641532036)) (node (lf 1369129474381414416) (lf 1071941932861472780) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1810635) (lf 135250937036836) (lf 1810635) (lf 1810635)) (lf 3309863)) (node (node (lf 10035389090457605750796) (lf 918821190502826014) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3825655861) (lf 13153894427) (lf 3825655861) (lf 3825655861)) (node (lf 7047258149) (lf 7674737355146901635140) (lf 7047258149) (lf 7047258149)) (lf 3342691)) (node (node (lf 846763051944411276) (lf 105564659515436) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575607) (lf 1130538758212337712) (lf 12953575607) (lf 12953575607)) (lf 1067481769849749676) (lf 89620667334684))) (node (node (node (lf 1409392645) (lf 139651063988296) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123400) (lf 17046683732) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449747531) (lf 8560226073697495678984) (lf 7449747531) (lf 7449747531)) (lf 3162371)) (node (node (lf 95117487743115) (lf 1143993478645710864) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282388627) (lf 1130512367651176462) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 135251742343216) (lf 6241820701) (lf 6241820701)) (lf 3408183)) (node (node (lf 936845489248256136) (lf 1144001175227203614) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 516147) (lf 16846340214) (lf 516147) (lf 516147)) (lf 15369543845) (lf 3309941)) (node (node (lf 1335331) (lf 1144013269854748718) (lf 1335331) (lf 1335331)) (node (lf 106115557171377) (lf 1130512371275055172) (lf 106115557171377) (lf 106115557171377)) (lf 7852679251) (lf 1144003926154002462))) (node (node (node (lf 1105927) (lf 6715317483540607893520) (lf 1105927) (lf 1105927)) (node (lf 97318390292645) (lf 828747552714588168) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 107761669537806) (lf 53331750395921) (lf 53331750395921)) (lf 3195149)) (node (node (lf 7527046280383705464964) (lf 774704904257503260) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 103915996881045) (lf 936833944576983060) (lf 103915996881045) (lf 103915996881045)) (node (lf 1585320401457348688) (lf 134153707094086) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178821)) (node (node (lf 85771907383428) (lf 98967321477172) (lf 85771907383428) (lf 85771907383428)) (node (lf 1400987) (lf 1130500274633703462) (lf 1400987) (lf 1400987)) (lf 16577847527) (lf 3506557)) (node (node (lf 125905692598437) (lf 786478) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 1130531063107223622) (lf 1728707) (lf 1728707)) (lf 1684415537856004198) (lf 810742495423397932))) (node (node (node (lf 11208351879) (lf 11275468816) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 1153006725885853704) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509879316) (lf 140747421515796) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3522845)) (node (node (lf 79174434898054) (lf 105563585773596) (lf 79174434898054) (lf 79174434898054)) (node (lf 93694038668630720082395158) (lf 1130512368188047382) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 140753461313646) (lf 1876163) (lf 1876163)) (lf 3162451)) (node (node (lf 3825377289) (lf 810742494416715820) (lf 3825377289) (lf 3825377289)) (node (lf 12953559213) (lf 1153012772662198299) (lf 12953559213) (lf 12953559213)) (lf 13355938164705535279146) (lf 810727102260609040)) (node (node (lf 88859811120685952352403462) (lf 12080382004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1062977065811017832) (lf 40136939708425) (lf 40136939708425)) (lf 2105589) (lf 112163272884270)))) (node (node (node (node (lf 1597575) (lf 13087719478) (lf 1597575) (lf 1597575)) (node (lf 128104984289445) (lf 1144019866924777536) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912724082829) (lf 96766150443016) (lf 114912724082829) (lf 114912724082829)) (lf 9445881521099734106334)) (node (node (lf 13624254603) (lf 7084369458605781860368) (lf 13624254603) (lf 13624254603)) (node (lf 106114751733905) (lf 1107970729880502284) (lf 106114751733905) (lf 106114751733905)) (node (lf 1826971) (lf 114360350015526) (lf 1826971) (lf 1826971)) (lf 3506477)) (node (node (lf 97316511015053) (lf 1144001175226794014) (lf 97316511015053) (lf 97316511015053)) (node (lf 101717107974313) (lf 16845946950) (lf 101717107974313) (lf 101717107974313)) (node (lf 7852564549) (lf 9445804936808404729936) (lf 7852564549) (lf 7852564549)) (lf 3309929)) (node (node (lf 8117414155484147122316) (lf 918828887621337132) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325175) (lf 891813891691561016) (lf 17114325175) (lf 17114325175)) (lf 1957999) (lf 1144021518205829148))) (node (node (node (lf 4630683653) (lf 688195) (lf 4630683653) (lf 4630683653)) (node (lf 7181033515) (lf 698136016694919176) (lf 7181033515) (lf 7181033515)) (node (lf 7449665551) (lf 91268860657676) (lf 7449665551) (lf 7449665551)) (lf 3293443)) (node (node (lf 86321394720901) (lf 711654508668895260) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864357) (lf 1130531059349127182) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832738461) (lf 127555697705016) (lf 14832738461) (lf 14832738461)) (lf 3391803)) (node (node (lf 12013723795) (lf 918828893258481708) (lf 12013723795) (lf 12013723795)) (node (lf 1564861) (lf 792723704772952100) (lf 1564861) (lf 1564861)) (lf 7047274567) (lf 3252619)) (node (node (lf 417827) (lf 12214255662) (lf 417827) (lf 417827)) (node (lf 1153027620231151800) (lf 1062957274601717828) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9224480056519836713138) (lf 13087604782))) (node (node (node (lf 4764803079) (lf 85771570872336) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 891797947497889800) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027423888) (lf 129751902421006) (lf 14027423888) (lf 14027423888)) (lf 3211535)) (node (node (lf 1171471) (lf 819740897712652316) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 1130534358286712852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1585337444088905808) (lf 129756331606096) (lf 1585337444088905808) (lf 1585337444088905808)) (lf 3342661)) (node (node (lf 98966516703364) (lf 12215189558) (lf 98966516703364) (lf 98966516703364)) (node (lf 1548349) (lf 891803996086911014) (lf 1548349) (lf 1548349)) (lf 16577781927) (lf 3408255)) (node (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1130534361642156102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 17114783987) (lf 918841537910636588))) (node (node (node (lf 13356032135) (lf 7084324422609508073488) (lf 13356032135) (lf 13356032135)) (node (lf 61026049777679) (lf 698140415009931276) (lf 61026049777679) (lf 61026049777679)) (node (lf 1630359) (lf 135249997512726) (lf 1630359) (lf 1630359)) (lf 3473695)) (node (node (lf 1187857) (lf 85768350105628) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1130534358420930582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892547) (lf 9445561718239270469668) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 153935386148872) (lf 94564442816556) (lf 153935386148872) (lf 153935386148872)) (node (lf 12684992669) (lf 1130511270421233712) (lf 12684992669) (lf 12684992669)) (lf 9224444023324234301610) (lf 89619861930000)) (node (node (lf 1035927981128999074) (lf 864791190456238134) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874309) (lf 1108013062084804712) (lf 57729796874309) (lf 57729796874309)) (lf 2105577) (lf 1597486)))) (node (node (node (node (lf 1335443) (lf 105558753960000) (lf 1335443) (lf 1335443)) (node (lf 101716705222793) (lf 13690830920) (lf 101716705222793) (lf 101716705222793)) (node (lf 130306155323533) (lf 127552476479496) (lf 130306155323533) (lf 130306155323533)) (lf 9408965512754617893054)) (node (node (lf 42333143932939) (lf 7527136352371890192400) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 10403037198) (lf 3691421747) (lf 3691421747)) (node (lf 1663131) (lf 140748629475366) (lf 1663131) (lf 1663131)) (lf 3506479)) (node (node (lf 114910844559503) (lf 100066161770526) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416639145) (lf 16846225512) (lf 12416639145) (lf 12416639145)) (lf 16443580645) (lf 3244397)) (node (node (lf 10551960982613777399822) (lf 11543412780) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 1130533261190987832) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 8523735087) (lf 89620801241118))) (node (node (node (lf 11074084997) (lf 1597536) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 698140414741495816) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 114358605185036) (lf 1712209) (lf 1712209)) (lf 3482023)) (node (node (lf 112710479126669) (lf 810740302372831260) (lf 112710479126669) (lf 112710479126669)) (node (lf 93091568025198314593337364) (lf 1098963530759962638) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510338079) (lf 108864805060676) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 1946329093) (lf 100066832859182) (lf 1946329093) (lf 1946329093)) (node (lf 2056381) (lf 1130512369127571492) (lf 2056381) (lf 2056381)) (lf 7449927719) (lf 3449251)) (node (node (lf 1466531) (lf 12885426222) (lf 1466531) (lf 1466531)) (node (lf 1597507) (lf 1098986071620747332) (lf 1597507) (lf 1597507)) (lf 7852564565) (lf 13087604808))) (node (node (node (lf 2617434119) (lf 6715326490739862650896) (lf 2617434119) (lf 2617434119)) (node (lf 8707655931444491223180) (lf 1062934733338279944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7718215763) (lf 96766955749396) (lf 7718215763) (lf 7718215763)) (lf 3522833)) (node (node (lf 2080514063) (lf 1144000075715166236) (lf 2080514063) (lf 2080514063)) (node (lf 1499191) (lf 747682760361295894) (lf 1499191) (lf 1499191)) (node (lf 942183) (lf 140751448047696) (lf 942183) (lf 942183)) (lf 3342663)) (node (node (lf 30238650327059) (lf 112161460944968) (lf 30238650327059) (lf 30238650327059)) (node (lf 532541) (lf 1044926383417786406) (lf 532541) (lf 532541)) (lf 197919140266084) (lf 100066497421366)) (node (node (lf 8412526040113556504708) (lf 105565196386356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1130538759688732742) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 2023607) (lf 1144008874291871788))) (node (node (node (lf 9740205138888510980100) (lf 9371720687753653223440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91277957943850287122169870) (lf 747682759690207244) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 778333) (lf 9445525681745670045718) (lf 778333) (lf 778333)) (lf 3195173)) (node (node (lf 26939175854089) (lf 139648446742556) (lf 26939175854089) (lf 26939175854089)) (node (lf 7010591510958326464662) (lf 16845668388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925283) (lf 9445561719338782097446) (lf 1925283) (lf 1925283)) (lf 3473761)) (node (node (lf 221195) (lf 810742496564248620) (lf 221195) (lf 221195)) (node (lf 4362592287) (lf 1130517867491098672) (lf 4362592287) (lf 4362592287)) (lf 7315693645) (lf 107212048171024)) (node (node (lf 97318121824421) (lf 112162400469046) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101424440460528091144) (lf 1130534364192292972) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 1153056760913526968) (lf 98966985932852))))) (node (node (node (node (node (lf 1138821) (lf 12080930868) (lf 1138821) (lf 1138821)) (node (lf 97318121824393) (lf 105558754000960) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 1108016360619688046) (lf 1679437) (lf 1679437)) (lf 1711438234930479164)) (node (node (lf 756683911430455428) (lf 9664053264) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 35737416622097) (lf 936833944040112140) (lf 35737416622097) (lf 35737416622097)) (node (lf 12765570287955020955674) (lf 114360215797796) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3162407)) (node (node (lf 44533509398541) (lf 94568603549726) (lf 44533509398541) (lf 44533509398541)) (node (lf 9076653868811560468630) (lf 16845766704) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315726437) (lf 9002947953457562779696) (lf 7315726437) (lf 7315726437)) (lf 3195235)) (node (node (lf 1286173) (lf 100067101294636) (lf 1286173) (lf 1286173)) (node (lf 4228243487) (lf 1098975076504469552) (lf 4228243487) (lf 4228243487)) (lf 130307900154029) (lf 107212853067804))) (node (node (node (lf 1409359877) (lf 112163272884296) (lf 1409359877) (lf 1409359877)) (node (lf 8560118009301034123428) (lf 139651667968076) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8707854109071898132620) (lf 9445561702846107680776) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8657838145)) (node (node (lf 80999653353768227677749252) (lf 112159850332176) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282405043) (lf 828747553117241358) (lf 12282405043) (lf 12282405043)) (node (lf 794717) (lf 127555160834096) (lf 794717) (lf 794717)) (lf 3195187)) (node (node (lf 792713258540826760) (lf 112160789856286) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 516157) (lf 16846323828) (lf 516157) (lf 516157)) (lf 15906676901) (lf 3178869)) (node (node (lf 999903581552459926) (lf 918833285130780718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664571351088) (lf 1130538758749208632) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 139654017663206) (lf 10940039198))) (node (node (node (lf 11074183301) (lf 6346382602065745772560) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 747682759421771784) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436416017) (lf 7674584201973245181964) (lf 5436416017) (lf 5436416017)) (lf 3293449)) (node (node (lf 112711552966797) (lf 774704900902060060) (lf 112711552966797) (lf 112711552966797)) (node (lf 103916265447573) (lf 1130504671472320532) (lf 103916265447573) (lf 103916265447573)) (node (lf 1826975) (lf 140750642741316) (lf 1826975) (lf 1826975)) (lf 3506497)) (node (node (lf 99516339626131) (lf 11275075630) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466539) (lf 1107975678689460260) (lf 1466539) (lf 1466539)) (lf 16577798375) (lf 3416479)) (node (node (lf 88255274414894044026257412) (lf 13690830894) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 936857584546742342) (lf 1614019) (lf 1614019)) (lf 16443547829) (lf 94568939110444))) (node (node (node (lf 11208302727) (lf 819747500822282256) (lf 11208302727) (lf 11208302727)) (node (lf 26941189349391) (lf 1130537656016338952) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327135043605) (lf 127553281785876) (lf 64327135043605) (lf 64327135043605)) (lf 3440925)) (node (node (lf 87420906365063) (lf 100066027552796) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424767508503) (lf 882790749182656534) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 134156257230956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 1543675913) (lf 1376352) (lf 1543675913) (lf 1543675913)) (node (lf 499757) (lf 1098969578946330662) (lf 499757) (lf 499757)) (lf 15638257833) (lf 79167924494352)) (node (node (lf 10847144912193109418018) (lf 112162266251316) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 126457193447558) (lf 1071971070926241872) (lf 126457193447558) (lf 126457193447558)) (lf 2105591) (lf 10939334702)))) (node (node (node (node (lf 1138823) (lf 918834384642531382) (lf 1138823) (lf 1138823)) (node (lf 128104447402121) (lf 9371864829330008408128) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 81372987424776) (lf 59928551661581) (lf 59928551661581)) (lf 14093889002893308969022)) (node (node (lf 1006739467) (lf 810727103401459728) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766697) (lf 1130534357749841932) (lf 106114751766697) (lf 106114751766697)) (node (lf 2056413) (lf 140748495257636) (lf 2056413) (lf 2056413)) (lf 3326247)) (node (node (lf 10035389090457605750792) (lf 86867056115742) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362543159) (lf 13154607172) (lf 4362543159) (lf 4362543159)) (node (lf 7852630117) (lf 8560226106682844512324) (lf 7852630117) (lf 7852630117)) (lf 3178857)) (node (node (lf 990878240020267148) (lf 9371810775139363586092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575583) (lf 1153018270220419099) (lf 12953575583) (lf 12953575583)) (lf 130307833036972) (lf 10940022812))) (node (node (node (lf 2483134469) (lf 112163273048140) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 17046683744) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 7449747527) (lf 9445669789237164769288) (lf 7449747527) (lf 7449747527)) (lf 3187075)) (node (node (lf 112709673787531) (lf 9664462864) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 936833944174329870) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 761933) (lf 140749300564016) (lf 761933) (lf 761933)) (lf 3424567)) (node (node (lf 936845489248239752) (lf 139648580960286) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 516139) (lf 17181139072) (lf 516139) (lf 516139)) (lf 1892455) (lf 3162487)) (node (node (lf 303139) (lf 918834384642424878) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 936856485035114564) (lf 141300197695665) (lf 141300197695665)) (lf 13651122103080490516530) (lf 94569275613228))) (node (node (node (lf 1006706695) (lf 7084252365015470014480) (lf 1006706695) (lf 1006706695)) (node (lf 103915728511141) (lf 1130504670667014152) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750363153) (lf 108861181181966) (lf 53331750363153) (lf 53331750363153)) (lf 3244301)) (node (node (lf 7527046286980976582794) (lf 94568469331996) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 134702322458773) (lf 1044920335634071572) (lf 134702322458773) (lf 134702322458773)) (node (lf 1585337444088922204) (lf 135253218738246) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3195205)) (node (node (lf 98966516703378) (lf 12080971828) (lf 98966516703378) (lf 98966516703378)) (node (lf 2056363) (lf 1130504672680280102) (lf 2056363) (lf 2056363)) (lf 16040911047) (lf 3539325)) (node (node (lf 99517145063557) (lf 139646433230894) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 1062958374113345606) (lf 1613893) (lf 1613893)) (lf 1684415537856004150) (lf 819749701120606252))) (node (node (node (lf 13355835527) (lf 1144006673993547792) (lf 13355835527) (lf 13355835527)) (node (lf 25841409253391) (lf 1153059502443986952) (lf 25841409253391) (lf 25841409253391)) (node (lf 1728711) (lf 101165136543766) (lf 1728711) (lf 1728711)) (lf 3359007)) (node (node (lf 86871083442314) (lf 918820090991411228) (lf 86871083442314) (lf 86871083442314)) (node (lf 93696104730989123407855638) (lf 936833944711200790) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1876131) (lf 135256305746036) (lf 1876131) (lf 1876131)) (lf 3391829)) (node (node (lf 1261038683465875464) (lf 819749693805674540) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953559197) (lf 828759092217905179) (lf 12953559197) (lf 12953559197)) (lf 16040960235) (lf 819744752043212816)) (node (node (lf 100616656707719) (lf 1144013269855109172) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729796874311) (lf 1071984265065775208) (lf 57729796874311) (lf 57729796874311)) (lf 17248985273) (lf 10939531310)))) (node (node (node (node (lf 1204363) (lf 1144014371850010678) (lf 1204363) (lf 1204363)) (node (lf 101716168319113) (lf 12885688384) (lf 101716168319113) (lf 101716168319113)) (node (lf 130306155323589) (lf 107761266884616) (lf 130306155323589) (lf 130306155323589)) (lf 9445881521099734106302)) (node (node (lf 11476787339) (lf 819734302656217104) (lf 11476787339) (lf 11476787339)) (node (lf 105564995944592) (lf 698139315632504846) (lf 105564995944592) (lf 105564995944592)) (node (lf 2056403) (lf 127554489745446) (lf 2056403) (lf 2056403)) (lf 3359023)) (node (node (lf 114908697059469) (lf 810734799177547806) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416639157) (lf 13959913552) (lf 12416639157) (lf 12416639157)) (lf 7852564517) (lf 3342697)) (node (node (lf 1302559) (lf 918828888426643500) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1130512370469748792) (lf 17114325151) (lf 17114325151)) (lf 69826438324271) (lf 92369916772382))) (node (node (node (lf 4630814725) (lf 786467) (lf 4630814725) (lf 4630814725)) (node (lf 11611234443) (lf 1130481580922486792) (lf 11611234443) (lf 11611234443)) (node (lf 12322920488879407054918) (lf 96766418878476) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 3318163)) (node (node (lf 95117487743109) (lf 711654509474201628) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864341) (lf 1062934733740933134) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826911) (lf 129754720993336) (lf 1826911) (lf 1826911)) (lf 3473723)) (node (node (lf 7748434236364146507923) (lf 94569274966060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548467) (lf 828752501791981604) (lf 1548467) (lf 1548467)) (lf 7047274535) (lf 3277175)) (node (node (lf 1351843) (lf 1144014369366392878) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151792) (lf 1130533261996294212) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 2007157) (lf 98967322124340))) (node (node (node (lf 1543626759) (lf 756691608480759824) (lf 1543626759) (lf 1543626759)) (node (lf 130303739076749) (lf 1130512367248523272) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027423888) (lf 135249460641806) (lf 14027423888) (lf 14027423888)) (lf 3408145)) (node (node (lf 25839664226315) (lf 918820090991198236) (lf 25839664226315) (lf 25839664226315)) (node (lf 9002839869819446395028) (lf 1098963531162615828) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 843877) (lf 130855843250256) (lf 843877) (lf 843877)) (lf 3162439)) (node (node (lf 1237015) (lf 105564391145536) (lf 1237015) (lf 1237015)) (node (lf 4362575925) (lf 1130512369261789222) (lf 4362575925) (lf 4362575925)) (lf 15503777959) (lf 3473791)) (node (node (lf 6641602578041397330052) (lf 9371765743541136310324) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 1098987171132375110) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2023667) (lf 94568939520044))) (node (node (node (lf 7305658333200028598407) (lf 774698305577123856) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91276186993368266130636814) (lf 10403020812) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 2023575) (lf 140747555733526) (lf 2023575) (lf 2023575)) (lf 3490079)) (node (node (lf 9346855575561) (lf 10469670940) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1130538756467507222) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892515) (lf 6789194543922755797030) (lf 1892515) (lf 1892515)) (lf 3318163)) (node (node (lf 1269787) (lf 11543101484) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 891809493645049904) (lf 1564735) (lf 1564735)) (lf 1941613) (lf 107212047974416)) (node (node (lf 1035920284480454790) (lf 105565330604086) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 1130538761970434152) (lf 44535120437257) (lf 44535120437257)) (lf 17248886969) (lf 139648916504622)))) (node (node (node (node (lf 1597587) (lf 105559559266368) (lf 1597587) (lf 1597587)) (node (lf 128105521225897) (lf 786504) (lf 128105521225897) (lf 128105521225897)) (node (lf 130305886822541) (lf 135249057988616) (lf 130305886822541) (lf 130305886822541)) (lf 2105473)) (node (node (lf 24740957921293) (lf 864770298930003984) (lf 24740957921293) (lf 24740957921293)) (node (lf 7717953587) (lf 16845488142) (lf 7717953587) (lf 7717953587)) (node (lf 9224371956932425629850) (lf 101166881374256) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3522863)) (node (node (lf 97316510998665) (lf 864777996316704798) (lf 97316510998665) (lf 97316510998665)) (node (lf 106115288703145) (lf 15838961772) (lf 106115288703145) (lf 106115288703145)) (lf 15638241477) (lf 3309933)) (node (node (lf 86441664369572064459407374) (lf 11543511084) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 96718788228421268288241712) (lf 1071957876786708536) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 139654017663206) (lf 810737553727979550))) (node (node (node (lf 13221568645) (lf 17046986878) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 1130485978969063432) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436448841) (lf 127552744914956) (lf 5436448841) (lf 5436448841)) (lf 3514795)) (node (node (lf 112711552868493) (lf 918826693429919772) (lf 112711552868493) (lf 112711552868493)) (node (lf 101716973740197) (lf 1107970730014720014) (lf 101716973740197) (lf 101716973740197)) (node (lf 1040479) (lf 114362363281476) (lf 1040479) (lf 1040479)) (lf 3375425)) (node (node (lf 3557007381) (lf 105564391079982) (lf 3557007381) (lf 3557007381)) (node (lf 1564851) (lf 1044925283906158628) (lf 1564851) (lf 1564851)) (lf 7986798663) (lf 3187075)) (node (node (lf 1351717) (lf 1144019866924613678) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1130537660042870852) (lf 565315) (lf 565315)) (lf 7852564533) (lf 11275624544))) (node (node (node (lf 4764917767) (lf 711647910793822224) (lf 4764917767) (lf 4764917767)) (node (lf 8707709976289488486540) (lf 1130533257969762312) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12470512450370236071954) (lf 101165002326036) (lf 12470512450370236071954) (lf 12470512450370236071954)) (lf 3408153)) (node (node (lf 3154255887) (lf 810733699665920028) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 1130494776001740822) (lf 31339772796967) (lf 31339772796967)) (node (lf 843843) (lf 129757942218856) (lf 843843) (lf 843843)) (lf 3457353)) (node (node (lf 10671546515) (lf 1376328) (lf 10671546515) (lf 10671546515)) (node (lf 4094074925) (lf 1130531060959739942) (lf 4094074925) (lf 4094074925)) (lf 1621353597059760200) (lf 13087014947)) (node (node (lf 1368103) (lf 9371810779537410097204) (lf 1368103) (lf 1368103)) (node (lf 125357547602052) (lf 1153030366660919366) (lf 125357547602052) (lf 125357547602052)) (lf 140204310421687) (lf 98966985670702))) (node (node (node (lf 92918464454791) (lf 819734300642885648) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943850287122137102) (lf 792718755963994124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 761931) (lf 96768029491236) (lf 761931) (lf 761931)) (lf 3227941)) (node (node (lf 44531361898505) (lf 92369580310558) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 11141341222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990851) (lf 7674674293757002055728) (lf 1990851) (lf 1990851)) (lf 3490145)) (node (node (lf 1286299) (lf 810742497369554988) (lf 1286299) (lf 1286299)) (node (lf 8523358271) (lf 1044931880975925296) (lf 8523358271) (lf 8523358271)) (lf 7315693613) (lf 10939924496)) (node (node (lf 101716168335525) (lf 12214501430) (lf 101716168335525) (lf 101716168335525)) (node (lf 630859) (lf 1099008061853302892) (lf 630859) (lf 630859)) (lf 2089211) (lf 98962489376803))))))
set_option maxRecDepth 524288 in
private def p23938 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e2727cd4b07390f561df83d49c9b06c40f54e23836214dc7114e4b81ee01f20fcc1b903f138060d88e0083f30bd40fc4e498a6e3852723c50b0a62157a722c10300f9377e3248ddf0abd1ce66ef864887cf15241e4806907cd150602985410e71390e2a285688e371d0438d4e41807e022271fc51508ce170a329c73f0ca538f61218511081e38a271dc687051538e601d80889c6f147c36746b38ea61acc1994e158362385271ac51b1c3513e627c85a09c670b8c70b4e3180760212717c1b903f11ce66e285ab0ba21ce43474e2d8bba0c0a715c36d04b10f7e1e383de8d4313ac2d046878d421a1a711c2e303d51b4e1e38e22858f1b6c36985d085830b1c16083529b8b06c46e24e298ad61612713c4f509ee0082712c3c105d637e470b8e099c121b6a711c045083e0f7239cc6bd0e751c1e3a0870709cd1b4e37b87388c6f18dc3694e218ba21c9c70fc73f0e5d38760d880531b8b15046e24e1b8ade163270cc3bf00560f5239ac56f0b411b3e1e38e188ba7199433845cf8e6a1b3a26ec5d309ba173a70cc04907bd385e0d8854303d5385613481e89c27010430d4e11843a022a707c70f0abd38361cb8e0b8992069a38bc7170d1d382637b868c9c0f095420f80cc9c0b141c2b04e038dae1c3a700c26b03d137fe03a8d389bfb16c429485029bf714a46d74705878e1c126f9c2eb1be51c5e35e87170ab9311e0148025188d37e629f83e28c8f1bdc323430580ca0222181c303067e0c126fbc0390226375a6d1c1af1b4537ce0d88df29beb002400281649be714dc02e81ea9be3088c04542db80de0f9a16bc2db066e0b5a6f7c17b09760e2c3088d2d033507e603a81f89a7f139c2e687070e821cc230bc5db0c2d164e1be84bd077502ce00b80b31a7d163e2c984eb0b1d37b625780a31b32160c125874b0d271c8c3494deb8a6a15826f4c23304f9379e29681dc9bcb024c0644de38a0200826f0c5ff01e134de69b827c9bbf1af438b4ddd888628920e1c1af005e091c0e14ddb826605426ecc09301d9375e04980cc9bab0a3c6e9c325011937463ad86bb86661b2c35d46af8e7a1aba0c9c17f0325373e19283b09b9b024c0654dcb830a05fc06547298e821ca2075c09301d537260dd82370041371e694814a9b8b0b940f54dc3878201841f1472b8e421caa6e0c33b069a09626dfc1b90aa2140a6dec5a30c8536ee03e867d8cfa1cd63a086448d4b1cd43524db98abe07a46dbc5a30e1d1a8639f86a09b6b004400b80ea9b670fec1f78a569b6311a43a486f18e7a1bc26d7c3c7007e0f7a2d9c5030c0216cc24f4dad800619ec39f862c8e8b0dec1cf463b8e8a18ec6d5c6fb099d0f4e1df83d28daf1cfc36b4da9835e070a6d3c3bf0a160fd41e94da58c9e19fa6d1c2b30a1a00cc0e24c319862041c07c8c50986330c40808c3c8c3704cc0a6441187fe129420840d389920e5c30d40cf819e001c0694da1889a04321ddc3bb099d367e2ff84c50bc218626cec17b0706056c0cd4d9b82f60e1c070819c9b070dec6c14d9986ce160c3054d9789a20eee1d183b98dfe1c0436341a78302069a0aaca170c4628ba0a7c14f00120552046c3bb066a0ee2045c08d000a022a319c04907b515c600186330c6110162b884049b2b13446c9c6131b231d4437c46618e7a19826c7c521040615a26c6c50d0385185e1ca86169b1706e42a5820903ed362629885629b0f0a9c17f4d85809205426c1c35d074518762ff861c9b030f1c0db804b00411cb66be85608c6f18dc3964d7f95762ae424f4d7d9aee1c426bdc52d00960f726bcc6f70da535de3a0867c8d0b15246b846398c721a1204cc185013135c61e483e69a730f246bb46799ab62a92320c67909a21904381466f9ae219ba374c63d0ce9155669c86e883f717fc0fd85510aaa18726bbc55707cd35d60dc81fa9ae704cc0b246e78dce35c63a986f89ac7358c2684d6182fe35826b7c1b90aae07ea6b6c36f076d35ae368864f8e6a193a6b4c7530dcd1c7639a871c9acf1d0436741f98aae07e26b2c6650df518f631e86e89ac734cc37d4d61896a0dbc0c94d5f8da61bdc3414d1f896a347a30bc5ff0c2d35762b086cf0e821c426adc181030a03aa6acc56f0b15355e354873d0e91355668d874c9aa71d443a14d518186064a6a7c1bb037a0d4a69ec3791a7935366a283a09a971b04332c7470cc9196e6a2839e8c7f18fc32d4d4983920dc412c477787960f3424f47758eee1dd40104d4782f212cc0c44d459a661b026a1c0e110bd350612f81c9053134fe0c9818f06e6054269ec29d05dd34ee25986088e0b14a41ef45a58cf6168e39f868681e3168c27885a481df03bc00780f08d931904364469f8c821a7a317c62f0e0a139a69bcd370c2534e639187569a6f1d5c34dc7230d351a5e3a986969a6b04cc01041a9830206a2699c7470e8934c635f8d2f8ea619ba696c7590cef1c0433b47518ea61d42695c09b04bd34a618f8d2786d60ec2692c37104b5348e273870f0e7e1c12690c3a30ea21d4c35f4d1f82fe031c1ba81929a3b0dec1ad817905060e8c04f86c70316346e31f866a8caf05e404f818b021a0e9e33287470cad0e9625c84d0832305fc0c84327874e0c9c1d24d1982f212a41ad818889ab05ec25e837d0335134e26a847d09a5345e1878379074915d62ba834d093d) (ReplayFast.packedGroup 6 0xaf66ab82bc9dfb184c2aa843a9df70d1c12d469f852a023232fc69f0dd505be32f816e8e9700f404446e38e961b8c2094ef98176064a32fc6650cbd368612c82390b11349e0248c5898f30e341898d269847055c2e583009827028c06d8285033a368432c8674982331e4609806100be3042609cc79184601746094c7980a2014c02a8c789def14647554d3580d634d277ac54303d13bce75581031b753bc60368e869ddf143401486450c8635dc2d186f3038a37b41af82331dd13bb601481031b763b52775c4c7034d3ba629b80531bda393414e83810c9709f434d864a9cb714dc72d4ee780fa191c38a8dea9dcb0e6c04689569dc701bc72f4e6988ce39a2348c06d0e7d13e629b856084e714340148537009e19143218d770b461bcc0e2870b1bda393414e835f04de09cc3598691049513ce27984f89dc30eac1a94ecb8a5a3b2a761c0471d8536de28c8db69dbf131c0d44edd808a0f6a76dc02b1db301f432387151b713b5e2868dea9dab14347554ed380fa39be3238e6e9da314d41f980291d9f14342384ecd8a1a14c43968eaa9bbf377c725c025009e392a765c04b07bd127e0128531020a11c66ef807c88df11c4237849e9d9314b438c4ec78a3e1c62762c0490e091c6602287189c0314f47004ec384321484760c2c903b53afe29e87089d770ad475d4ebd8a320f4a397c54905b503de29e802501ee1cba75dc5170389389628c8e249d730a9c1804eb78a7a07a24a9c30305c6254a75ac53d00a603fc397c27500fa36f40f442c5823a03b215fc5490ad1093e0eb872f09d2076c0ec82bf049a0d4c17981f283af093c16281d69d67155c0fb4eb187de157a6aecd5d07a53abe03181131bb13ab6031811301093aae017823f1b513aa601e821b06093a9e02e82e31c993a9674787109d4713a46b84ea184d2250274dc21b00ce3a6a74fc6d50c72071274ec72d0de53a6e2a581f69d3305640014e978a5a076274acda31d2714343964e919aee1c442ae4e8f9aee0712746c40708a93a2e01f80869cdb0b8c7364e89806e14342af87111ace35dc1e98da9080e08ec6fb4e5b8a1a15826dbc0371cb60712215c5371b6d0bbe35682ee884b1094246842a9d0f15446ba4e858e22359c2218da68d4f133c35386fa9d0713c42c44e81871e0eda73fc5450e6935ae288808f0062090c0548d6b07a539f625a8e569cf710246d34e79872a0d4a73bc6651a31388e02e8e229b6f36dc6fc45638ac637e273ac3971ce713240d44e718ade1c02737c71509ad158e2d185629cdb142c0f54e6b8a12158269ec0311a7939a628a83d49ccf142c3924e65807e147c1ee4e5786de0642724c2a9026d159610380670e7d158e38784d78aca135c2b14e33899206aa201c40301312cf659d8b3d093d389620583d29c13146c2b44db79b6e36e26fecdb90a1600d43888d6707a937e602c8e489bdb14dc0f44db98a16157a6c6c70f0ab935467048e169a7b102c6d34c598a4a0f724f2c9fb061a27923a9c40b0062142c6ae8da68e8f01940424741886210bc62c473f8aa207da39ec5070ab91cde2f5808c8e5f08140fb465786ca195a392c5371b711c8e29b8e568e430d9c6f641fb837207ea2bac6030ae91c661e38e64810701b4041470d80c61cba385c04f1c91150617285408e13014c70a4701878e37f237fc0611c491bde1e08df88deb018471946f3835e3632208c441082106260bc8188833305ec0cc419d82f60672376c4b51aa107060d781c0838f06bc0e341c5835e07120c5c17903150f5e1df83d68d970c2c69e419f82f6067a0cdc17b033507b60d881ec83cb06c40f243e387820f8a0f4c1b103d1079e0d881e68cdb1b2c336465d8d961972372c7010dfd1af638086e48c931af432446358dee18d236dc6f70db5194637b86508dc71c8c37146df8e461b7a32cc7230cb11aa639e86a88d4f1d1c353462d8e8e18b2370c7470dc1121e3a9848681231d4c04846ab8ea61aaa35cc7210e6d0a963a082a48c9b1d04326445f8e7e117a001c73f000516be39285ae8adb1c642b644e78e1a139a35bc70b09cd1ad638484e6890f1bcc24346a78dea121a22fc6ed08bd0cce35c83328c971adc199462d8d6a0cca152c6a7054902463258090800718b400146358c6a000a70bc0611c2d0b6e1e482da9bcf06dc6f341c38a26070a202c3cb0809366e2608d9a8c670f1c3194d8f8a96363a09bc183026d16d630085b48c2b17fc30a46198bfe18620fac1b903e906360bf818c831f05fc0c7419582fe06520eec1b703b9076e0db81da83b306dc0ec41f3837207ca1edc3c707b50abe0de82ae83af06dc0eb41a5830206920d5c1810355068e0c081a29a770da469d43dd878e0f721ecc3c707b1362e0368d8a9b3f0e546cf40d38bfe034a6b7c0751add35ee1e38d7a9ccb10641ee4e63868e0d0417f426382c603ba041c207010507ae29b81b11caa07aa12ec25d0672098a397c21d01070464041463182323842272c7110e1e1d0439f86310e5e000c27285d09cc301a472fc54f1ae139762b785888da71494369466b8cd60ccc38086b89cb70ac40a8468f8d7a1a3a178c2f106a536e60d8826b1b71396601f83049b2b12ec6ca4e579b8a39566db85609ca7001c07641f7837207da059c4b5016539462d585d10e6e1c84389855c8ddf1d1c37741f9840a)) (q (ReplayFast.packedGroup 6 0x2b0c56d804908ea2ce41f68b3a8a3f147c3e48b231eb2070c33f86a50fda06140c080f3153915d67b381268a3f1f4c19d834d04be1e6c3e48b231eb2124424a849d093215d40118a7b1466144c6d4867b0b4625cc28f8a7d0b53014c700451f8ad629ec28980231b5235dc388867b035e002c006833b06922a2c544854b041a35d4540851f15060efc2ef862f0b52140c28e8a9105a61f3615a89808bbf14e429d8a9508e62a1228fca8114f606bc005800d06760d24024851f14e60b4428182b30b521f344b6862f0a72166c54a85df13052a2e298855f07f20fcc5418a850092297623a8a7302ce29d24b9c33b069a097c0c281811ee224c23e9ca77092212743cd803f08520cec1a6825f0f922c8c2b58f59030a06043e98513038619fc38e86a51c7a16147ae87ed17fe2aa23f6c26d01f20a2a3e9c03f030a060459c840f12e624d4136808101d22a8231ac13b0c691f265918491093a06140c18d8108521e6c023803d06760d3412f87d30f92090c49c47d3808e00f40c281831b02008c0e787d304861fb45288ac9020629745a8826b0a7a014c145868703d129760c281831b0207fc0b68b908fdb090c0bf840f0a2238f44b988cb12f61c7c1358d7907a60f5c0a28ac51472080c1fc8ace8fa7011c01e87c9946629cc0c2818101e629c421a8a8502ce1ec623a8a748f370cec1a6825f0306061455b879b036e06fc6c08f631ede00847af87b104863d6c5468a7d04d61fd23d8c3c909221274214817f15162fec5da8bcf0f622d8413587ed014a1e1a3d8c53b006208041018a5d17da040c1f680551db11e6e55b833b069a097c3e98f6b1eb2060c0c287c91ee61e6c5fd8b4104d62d840dc87b100411e6e3e48185030203cc0c18185170606e401083c70f353dce3e4818503022a347b8c26d01e629c27accf711eb22a2a7b5c7d3156e0cec1a6825f093a060c248818508520f1c01081b91ece2e0c3e48f711ed62a2a7b8c23f04862d025c1cb8304da09a45b24b83893a12542488499154609ac6bf47d3956e0cec1a6825f093a060c248818503022e0c53f8b85166a1f4c1238429078e00840dc8b4b0f9209d40798aa4956f0cec1a6825f093a060c248818503022adc5c18a7f1ede2cd412387d308520f1c01081b909ee1e645a58d7103862ddc33d854300c2168c0f480f301c22a923e9cb35048e060c0c287d3081e2dcc1e3802109de0f727b7ca7f17060cec1a6825f093a060c2488185036e36047b1802108522dcc1e4840f16ee209c1f583ed16fe086c5254f6d96a209a45544f6b94fa29c453d826904821f227b1c183030a3d8a55bcab7030606147af8241048629ec0db80211ed313ec27a85a09ecf06140c080f29ecb36f403e4f6383b206dc27680209ebf0cec1a6825f030606143ec87db00411f561be83a08fa7060c0c287d30faa00827aecf5d081a10245414f5d950e103c5d7479b83021f543cd80e11552103c53844db89b61572568c11b1ab52ade0c1818515162adc01081b7168208fc5684be58bd61862568c33b069a097c3ec4ab786760d3412f8f5d16c22a2c0c28181078e0f245da8bcf0062150c0308ad1168208fc28c8da9156e19ea568cb6107922f3c0308543078e2ed401884ed030a06040ec81dd15a22fb410d8a5d02060fb403e8643156f168c70a80f3156d2b465b083c9179e01842a183c7176a0fac2858ad117ca1b6c1f14be58a8606140c0868d0e2a37e47588ab717ca2ffe08d80e895a30f1c5da83c9179e0fac2ad8b6100c200c452e822d02060b24165807d15a22ffc3228d671cd13d760c18185037200841e383c909da3d7c5458bb5179e00c47ae8b4103b208041018a5d17da040c1fc8f6180aa14d476c4f5d847e1ec67b08bed078e2ed428c823f00620f245e787b1041e29741f68f5c9ec30f245e783c7176a0fac3e84f5f9eb609043ed4f5d80aa3bca7adc4ed1eb6090c3ed4f5b830605fc53d81d903fe08045408a3302da053453947c9830606143e487c700413d661208a7a9eaf155c03a81f69eab02940c54f538c4e129c6a6860a9ea31abc3614f3b8952355a691c15f02c200822c0c2cf1e7515ee2c0857b1a453d2e11980df1e953d3e1c984c702c6069a7a6c4a91e793d2e14283890b3a34da7a4cd65099d3d1e269810d1e8b19743814f438a523b141ef80c3818606527a0c19d1e7f19bc2674f3d86ca027c0c54d0f88b21092616cd0f185a0fb46894d239a46157a79cc35905063ce279dc52b03b936662ec84c50c31358e2528d631b313ce6119824a9e6f167413e418f817a063a79ac233050a1c820f9c06d03e511b623687489e670e2c26186129e63149c0ec465f84fa197c21d4f0f82723c3a797c38d076137466e886108d3b1a7413e4f2d86420ed234fc3250d3d3cae2ed86188d5b18b435682ec8d3b19dc34e4f298d2e09f2793c0bd1ac13c962578d988de3170415e446d8de211b235bc6350d6d3c8e1bf86109e4311042654f1f86c617043044f1d852207241124f1b854e0b5278cc52507bd3c5e2e5815706053c566a2860a857b0d8c15e86089e0f130478341db8a4e076a789c369096615dc3054f1183920b4a787c5b705a93c361ff843a9e171b942654f09842e1d2a783c0e1033d1ba6374843a9e0b0e3418d83b09e070e3418d83b49e0315dc12f4eff8b3a184a6abc13f0311) (q (ReplayFast.packedGroup 6 0x6bc11f8ed51dc619ec0948aaf08ea1d9442c808f009e3a64577412f81e6060c0c281cf025e36042adc55b07f20fec5d7455b94b20fd4528412f839e03cc58281850302156c5198a61148a08fc76a867f0d4a1fb451a812f01d1156e0c1818507f20fec1f98f6b175e2a1c5f38c87178e0f1c11f8ed50cfe1a94145826b16b206e423a802115de0124272c1671599073e0798b05014e073c27283f907e6156c5418a85082e349c52e455b96463d9c4778b390ab62aa2477c52517fd156e11f8ed50d461fb218cc49d092a124424c8b3d06322f4a272c1cf160a28cc5308a45063314c42868e911da9073e0798183030a36040e78a3314c2294429883eb14aa3d9c51a8185030606dc1e48021008e28e40478d8114a200c428583bf08e611d46b88a69147a155c02b8131148e157417584e4839f06140c18d81036e2c141fc83f317560f240108f67008e2b245dc817f155209b44a488db039e04fc4d540f3960a060c0c28a410ab6360447780250206301c0798a8b00aa01f4323871506312fb621a8aa886332c8c7238b0e81e7301c520818503020c6407981269517040c0128185030636040c08bd31756391c38a864700fa014c0288bed16aa2bac565816502da2a2a603c55b180e290458288ef014e06140c18d811ad615bc0818e5f1eb614bc2d04d6b9cbe2eaa603ca41160a156c4778103004a2b6e02a8ed291df2c1456d8f6e8f6314946b5455b91de2c14520855b014e1ec401281031d0e301c4af8d3904513a1e29a80551da201f432387150abe36e42828b3917ff105c1ec47b1960a29ec28680290f623d7456dc0f51ab63b9a3d8ce5f151a0c6429880f50abe1ce43d848ef960a29047b588ef1db63dbc53d850d00521ec432387150abe14cc2398bfe91df2c145208e8711de1274248818503063a1c6c08423014e149c0db8a41160a3dac1e4802115b615bc2c681cb10da3d9c0944adb960a290456d8e869d9b11d45734e87960a29047438c071ee62bea743c185030201547768c87086203cc5504c078ab6127424a849109322cf47768ecd00a6013c0288bd316aa2aac57586911d0e0bd411749e197563b4459c48ef9ed612740c18491030a360421188ef17562ebc2188f67155123be01288ef1ec22f1a477c1b7030605fc0c2840b0ea6209c4ae88ef0a6a00840e7804713c204fc5654adb9ee60f240c18185036e36040108047180e2ee45648d890e22359c0b3847515b5301e1e48c070e22359c7ba8d3d02ce11d45774c079c8e36e42998473180d3dd60c18185036e36040108047159a34f45644adb8306061456d8aef1b0234f45734f739dda3dc6027805108ea3d9c54c47b180fa01443d84f6f9db60f240c18185036e00840238a5c9db7060c0c28a851eba14d402a8d811db62a0a7b5c10902062a1a7afc10314ed3d7653d8a851da301547684f5b804a36e438a86471eb301f402a8b128633356c582834d06760d0c1a48ee710d6220c5c185571aea11d4239830103fe0c6412c889b050621da773c0fd020629c2713ca5514c210bc52c4de380c21c926efc6190b3d35ae20b8e1a97ff2a545a38eed009e3d9c55f4bfb80aa0f8a5f6c18302fe011c0a64be58ade36fa5efc50b0a1a2dcc0258b34979f14cc2b04bb58306061427f8de2975314945d1c41707b92d86211858c9683060c0c28e2695af17545f285b492f72a9421a8b84919710d4552479b8f362dda43ccb77085e2dea3cdcb7b08622a92053c0a71609147e083840b10f1029e0538b1e8853023c07c80a8814f0cec1a6825f0f36147c0538a4112f600fc5878491093a00fc214824311952ade58983eb1635265649a897d810221e40838b1692f7008c519803f007a00ec5418f5914f625ec54485f114e629ec541833b06922a4416c897c92f714443798d770e22397c542842787d637aa053ca770a3e1e6c011833b069a097c081842712f6029c4ca8f671565265602a850707e63b9a053c0550782040c1218023011e265455b8bb10096012459f8acf035e070c33d867f0006193c09d80a6956f040c1f68ab6932b141c1f985351bbd25ee0118e5f04862f2c4bd8689132a01245658f67155637e45aa816702da15446ba8aeb15170bd45ca4995893a124421488cb175525ee283849d030612542488499030a359c6bb81c3167a36045d5840f07f20f4a465c40f13311f367378e4a8bbf0fec7718bca884f109c2898eab0d06191c3cd8023030a060434285df1de6392c02a80f31555177e19d85f104860d3412f85df07da1f345de804915ae17ec0b68ba28f9b18142fd833b037e0d2416987cd0bea2ea22efc33b04860d3412f83430bea17ec5ef83b3172a0e6c4c6442784861e6c19d834d04be060c0c284270bbe2a2c6c08047039e08642f88491093a10a40bf8b4112f6232c4ca85c1028a2b5a5a0c40f17222ef456482b713012a2e03c864d8bf608922efc24306760d3412f8938884f090c19d834d04be24e41018f671516040c12180790f36008c5508427011e177c322864d168202a22efc04f0046177c03e4b4180f2101c09384549517363c5454ab7881e35aa545c5fb166d109e19d834d04be127424884270252321c206887892fb119c15c897c8d4735dc351497385ea37d23e4c183030205b40b38b3715b60bd40b2451f8f92147c57d47d3897a3d022efc16d02d6) (ReplayFast.packedGroup 6 0x10fe0c281830f860082211c3eb16750ace55b8b0e82a72c6c095c0f3014e0d3419d851b0ad213c45a0803d04b2162a052c0f3014e1274248843f037221dc2118153014a04ac4288be2825703cc21f81b910ee02945d78183030a04ac159803d00420f245e383eb0f790ace0528b05087e04ac07981b910ee2ebc24e849108460d3419d825917fe24d449983d1126d04ae079843f037221dc0528a87014e054c2b7849d0922108c582834d03060cec0c2820b040209645ff812b004213b42c6412b990e2e6419d817f069200ec0408acd05a225f415988c9014221ca052c49d092203cc21f81b910ee108c582834d03060cec0bf8349030a29dc083812b041e082c1008259127e0f24010803b01020b44052851f07ea2d845648847027e21ca28fcbb1167e08fc28f493f927e2ec459f8bcb081600c411f85191b520fa44c8cd5f07a524fe24e8495092212643bc893f1a7a1d4c36a85350c723b5459e493f97562ce429a89399d263b52095c0f3087e06e443b8991127204ac3bcc3ef07ea2eaa095c939087e054c2ca80f3037221dc0ef812b175610c449f412b830a060c21f81b9132a008458281530d2229dc083849d092203cc43b8423081604ac3bc499592722c144c8843f01e606e443b81530d2229dc1a6833b007a09644ca8d3d0daa18e476a8aa108622cea49ccb05132210fc07981b910ee29dc1a68183067606141e48021007a096449c89951a7a1b5431c8ed515f5265601e8b61126524e61fa8b6112712646053843f093a124407981b910ee108c0a988510d222c1453b834d03060cec0c28bb1081626441e48021007a096459f823f132926465598431179521462b7851b0b11054e079843f037221dc582818302fe214451a820b04022c244c88a7b15122a345418a81006e14341fa8e470e2235dc0e28da3056229cc01d815293232c14079843f037221dc4288a3504022c2469c899118061d024c8c49d160a03cc21f8491037221dc2118851146a0cec1a6820104b22c2469c899096132a1c5d78be717c6321c77b85310a163a4251acb1701e610fc0dc8183030a28d401e802107922c2251acb0501e610fc4288c07037221dc1a6833b04b23acc24e84910846264651a876b081626441f483f517951dae3b58baa9a4f13b427d858c980f08ec6938c0717fd349e01e8f62988f2a2411f8b3e980f301c69c8740980f0f8451a8c03847e10bc5a14bff950e08fc6434b61980e2a0a597c54b1c112c2658b8b1314c310bc5914851887e152c079820f1c12029a413cb2f07362c2221fcf67087d1d0624e849509221264542823f167910fe3a08827162e03cc58280a710a210fc5c18e7f114600bc11f89431daa19fc341864f1af2298469e8f6c94c3149401f83dd080e10a4555803f0fcd250e559826916b9228e5998269154110fe5828851069a1d0419d882704b210fc27b87c7047e35c459d443f962e2c1442881070e8203cc0c1818514c210fc0104877830606141e3803f004121463a08b1701e62c145428a7d14e20404134843f0fcf2d046b8443f893a124401f84230fce221421f88828fcf02044a0843f12851d0658b8f6717fe0d347b3849d16c20cec4138259162e03cc58284910e821f9c2118c030816214411f89908fcf1d040c18185007e2d0401084fd0fce16845c1485188622a823a0c183030a0fa4601803f1682008427e85a117061f1c11f8740814b228c42880a510ed2d8619d834d104e0964053849d09220f1c27684fb16c1301e11f8b38980710c45544bff886229c2413cb17030a060c6c0849d0922108c0db80f3007a00845308a77030a060c0db803d00423604587840b07d2209a530c3c91625295612c858c946b28d45424a478a36356251ac42f151924fe5dc8aa90d222d423b5c42f1771164603e8dbd1c0115d65f383f7177104be093886481e703cc0978b1a83a7060c0bf80470592052a097c12f160a029c1a6833b0a3615d412c81d314c2164449f8a55086a3d9c51a459194c2152c523826b0bf617d42c841d386760d342ba8259025e2c147b381d30ed6363c5c18940966f2d945aa8a8b886a2a8a49fc1b7030606141e48021039615a20e9c12f160a3d9c19d834d0aea09640538d8f17060d0c0c281831b02146c1a485fb0ed615a42a48547168217d417f81d307662a2c49f893b061624f2545cb9507da2e423b5c33b069a15d412c812f160a3d9c6c78b831dce06dc0c1818503960084093876a94d3146c741856890b300940158a828aeb2c1442c8f5f0ae928f658783ed162515d60978b0514d215d47b38a3c94d33d9c5828a5d824e296644388a114a30a0c43d4a3d86860cec4438b830a9607dc10683b094732f5c6018435157928ce5408b9517222cdc02a85191de521660978a611ece28d421a868514a91d966d280a88b23293419d834314da0ecc1cd89bc8b0300a40128a7a839f011c2c0412f81e62c6c2f480a70ade12541a1812f0bea1862097c5450b3d03ce053834d03060cec0c280f3025e073c2c88d8104b21ec22c8ce5f0b220fe41f98d6a8b2329541f58a50839f029c097856f01e62c141a68183067606142ad85251b0209640e78a33148a296411f802f1daa0fbc33f8a550c9e3b8c51a8429080e16420e7c33b069a06140c180f30ab6360412c812f160a06041fd83f31ed62a1c6238c87178e)))) (q (q (ReplayFast.packedGroup 6 0x1b407b804d014a1bfc3ba8a8516aa2bac012807d0c86168c6f9893f17b51dd60528081009a03dc03b806d00d62c7c2b786ff14ee009403e86430dae177e29a83e2887f2c7c2b7808100ee01ac03680f70bbe10fc37fcbcb16ba2bc437f893f17e910fe07b80770bbe02040268005014a1dd4346864700fa0094013843f14e51dd607b8077163e15bc040806b00da24fc3ba8b5515d637cc5ed4775810201dc035806d009a001405287748bbf177c5f183f3178d1dd658f81cd004a1dd43d88b5d15e21bfc5fa477587e63b4a0e6ca8914ea29f454a83f30dfd01de07b81cd00ee2f2c5558b77150a2c7c3a08e4b0c86168c6fc8b5515061dd23e1cd4311051d061fd8741178d1dd65428aab163e1dd45e387cd0e830fe420b8baa80ef01dc0408005163e1d0442c802514e210c45d48a868e83020429a83f3009a029403e86430b031b5c1f141f18a160f4a03bc081009a00140528b1f16fe2a2455980250f6201f432185a300ee2bc40388b5d0a861c2203bcab3010203dc03c815700ee2c7c21a8a8317dd073607b8081009a029458f8581063201f43228d77039a2f2c5bb87410de62cea0e6c081039a01e411481f1014a1f0c4bd8ed10a3d25ee39a8b1e8f87020403c822903e202940268581163e03dc18c807d0c861b5c3228d7700262dfc59f8a8915663bdc77984350dee2ec428b8bef17ea39c45f943199b82020400287c306320fcc3d8c93507e22f8a18ccbcb150a0fec1fc8bc717561ec418c493587e60fb45d48bb08e0325ec5bb41cd814a01e4093886c81ef0294040807900ea01bc07b8229039a04a443641cd80f2020403a80f7045201bc0268005163e029c5d481cd16ba2ccc5a58a7d0e022d420e6c081009a07345c28bef16862a345dc870187f23bb20e6c5811b82020402680a5039a1a34323807d126a09d449881d316c20fe462341d396fe0fe45b941cd8a7a38040f4812f84ea2a9207bc08100de01d4039804d00f22c7c097822d039a029c20b81d3170a2dcc5a58aa516fe29fc1fc80f683a7074c3808ab915662a8c7338aa88e031c0432186470b461c544a1870b1d7e2fba4a1cb5d16ca391c5a841d3963e105c4a183f915ce074c0b38ac8926b2acc1fc8aa8839b01e40408075025e08b40378073000a029409481cd126a01e458f89431e32156a4a1caf103a6059c567493580de01cc03a804d156e2a245788ab316ba250c49a4ab780ea01bc55b8b8311052ade0098b1f0ade149c00a854f0a0601bc0398075009a2adc5518a9914e214dc012807d0c86191c2d187151be6157c55f85090b622af255bc0750e02190c2d18df915fd1c067258a76839b0204037807500e6004c58f8b4b154a2dfc53f8ae116f614dc01283fb1d6a392c5c286450c86191c2b7854f1ace168c38a8d3d1be62dcc5c587011cd62e1a097c08100de029403c812f16fe2adc0948aa703992ade53f808100de2a9403a8b4b009a2c7c55b80f7154e2e1255bc3f9082e2dca097c08100de01d40528079154e2e0c0974417882e35ea553c0a7163d29560218a5494f729ec5cf46378c6e38fa541c5510e6929ee21a8aa694ab149c12b81d8946b161c3ba843517cd265620e8dca9323356c089811901010afe28d82be92fb060c0c284fb09fa008249fc54d0b4124de1298f30926b0094725808f0006190a499c521042a15a2480c0450832372a329c1210072021a0f2c183030a06e403a802082bb146401b8dbb1b51000e0d886530b4607a40f280e309be057400148c987f614dc767487789860672439c06f1ecd177e1f885de90af156c76c8bae90a32dec5f38e0116b1211e25983690c151f4669883a08f872dfc1f98b768f7b250407089008f731dd42c3449f87f6143424f477588661a8e2188bd28b0f127424a849109322abc6bf842f155510fe0c1817f029907360c08857093a1254248849910ca03845528aaf1afe2e0c2178075155504ae76a86a3051503ce1358e3b1c01029e2a78734814b02045828a7701f2040c54e80631481020605380f3014a054c095833b069a10fc12c81cb168207340db8bb50102161c28183c904360acc415443f814e03cc052815302562c140c18343030a10fc0db8527007a080410d81dd00420f243ba8d290566206c14487d08eeb0f240a98183030a1ee415987748f73046c54e82b315fe09a44e1443f814e03cc0528153161e2c1407980a5010229dc203803115f608fc77b867f0c9e10a421f4687806e14644c88ef6887f2b4454e442387622962040c0a701e6108c05281530256020422a44238306061421184ed09de0082211c0a701e602940a9812b069a060c19d81850846008427d843f0436295221fc1850306108c01084fb014e10fc2c6451f968610d4550443f94ee06140c1842300420f245a080a701e602940a9812b160a0d3419d823b04b2080428f843f17561cd45dc8ad117d9147e39a83c917962fbc5688435156510fe1e4843f15a22e0c3f483eb16aa2aac5e98df90d0e1fb221fcb410e69108e053834d067606dc27e8a5482a7149401f8ba28257054c05280f3160a0d3419d812b036e09643d78b61084608fc56881b914fa29c413487b2884713dc0db8d7108461ee2095c33b069a03cc21f803d04b2054c0958b050a3e29dc587823f1daa19fc3528933156e397c7b38b230fda2a7228fc03d15f5) (q (ReplayFast.packedGroup 6 0x1c9218cc07901aa356c07b80f5022e14c45ac805310ad0bee06780f3079201dc03a81e5008210fc07a8b0501fa0bec6ad8a9685f716341e481e5008601d428580fd01ee0c6429887111bfa35dc17d458d80ea397a21fc07701e60f240f28043008201d40678b1f087e2b0c566841d1ece2a5c027815d0476163a21fc0f300ee142c21f86451ace35dc1ea807507920794021850b05f510fe03a8f7100f90c6672380f7893a125424884991afe03dc5f340cf81e601dc18c843f000a16347b380ce85f719f43e4412d83022ce4564850d177214c42af87111aee368c0b38b9112e62b9a067c005008a177c021804107922c7c0678b3915922aa4286804f00fa19143238d770e2a07142af82b90a6614c45de8bc10b622ee2067c0050bbe010c020843d079201e458f817f05f6369c203812d019e08ec36a86450c8e35dc38a86f31c8e36e456185331cd219e236ac07d009e2a7217dc1810daa359c324871100fa36e402780510a662a6455f82fb1be919f60a181c48cf32d0c5a38b450b6315bc2d885231b7d177e0c080f5021203fc0758aa48b1b10fc002858d01ea042407f86788b1b0c64079858d00fa014c028847515b9163603b843f00860104022800b063203cc32387150b1a177c02988c88bbf191c38a86451ace0f2458f8b5112862b142b7854f1cd236e45b385330a462da42d885028b1b2ce459985638a1613e221fc31901e60f2403b8b1f030606140f28563080e107c33e858d0bbe01f432286431ace168c3b58da716722d440db870b004201bc21f45df830606140268053004206dc599458d80ee0c642b1867d01e60f240f285df0b1919f658f817f030a03d408480c90e82357c3b545df963e107c20386450c8e359c38a8da71cb62d422b1c0f30792079418c807702fe06140688dcb047603d42b186f30d06191c2c6c07d00a62bfa2b1cdcb01ea2c7c0c2817f01a2095c1e481e5166a2ccc029853700fa190c32385a30e2a1c2c6dc858c863303cc1e4807700f22c7c0bf8185004600ac0148027063207940e6841f01a2095c59985630b1b21cc21f41cd96722b242938a5504ae0774164822c81e701dc58f80f3039a1634011802b0052177c31cc41f161d177e0bf818501a2095c62c8b388b1b2c7c0bf81850b1a177c33e80f50196265406487750476095c36a8639190d19f62ef858d15b619f23bac40703e2179233ecb1f02fe06145e3841d132a045c0688aab0476095c0278b3b00fa19f437945df8b1a04242ef86451eb1177e0848b1f093a05fc24a8491093206146b38d770bbe2c3c6d3840701a208ec12b86f315b62cf22efcb1f0a4a107c1ee458d963e15bc002804500861dd42c684070172177c6b381f11756179459c81091da11dd60218005047602dc2ef8d770de62bea2efc7750db2177c5894775830a060402a804f01d22aaa2c6c043008201140bf8181019e03d42c6864500fa0154029805115962d54575816d12e62e522c6cb1f1aee1dd45648b390a1a07142c682b90a462ef23bacd6715b62b2c0b68e69172a17cc5eb41cd963e05fc0c28b7700aa073418c807d0c8a191c6b38d770e2a1d043b580d117be37aa3b5c407083a107c5bd8da716e51d0658f823b04ae1bcc59a431982fe061418c41cd80aa2c7c0bf818501ea0734011802b0196107c5b941cd81ea2c7c0bf8185039a032c4ca80c9080e107c5bd823b04ae2dcc6d38b350daa18e631c86f2839b03d429a817f00862cd43a0804516e614d458f841d16f63a146dc40f380ee2c7c07980f5039a2ddc5c280550eea008c3b54775970a265443c476b8a6a2c7c0bf8043166a10bc5bd841d0e83033c11d86f30b0219ea0e6c0f5163e127424a8491093203f408481cd0e8235fc5f38995000a356a3a0c535163e05fc3a085e51b96033c0118045008608ec59c850d1d391d0629a80551c8e16462c0870e839b2c7c0bf8bd3178e10744ca8901019e008c0218bab04762cec7238d7d0de503ce03b818302fe060407981b90b222b6c5e98531039a391c38a864700fa01340288aeb02ca0bd45ca816d1c262b2a0e6cb1f030606145d583c7008a00840e6804d1d9d1bfe12b8c868bcb107420f8bae8b2306e458f818302fe0614011802b005216440e68435087e01b401083c713c2095c068841d085e2eba0e6c49d02fe12542488499030a2cf40e68baa8b2305fc0c28bb9039a2d0a21fc17f030a2aa40e68aa08633008c18c40f7822e356a079c07701e62ddc5c2843501ee2a9218cc02b00522dcc59a81cd883e095c06840f7830221e408b80ee81e703dc03b8b2300a62c7c0bf81851c021c94079868d0a1608ec323807d0046034420e841f0ed62eba07bc077163e05fc0c28b5516ca3b4459982570086034420e842f16b101de58f8081014a001402680f700ee01b421f8319039a29f45aa8b65004a10bc03e8b590c8e1c545d48942839b020403b806d087e2c7c07b83190b2201ac37f802514fe2a1453a81cd151a378c0b585091502179454846ff8a6e02040268005014a2c7c03e86430c8e168c38a8ded0dfe09ac43c8ba91b722dca37fc081009a14dc052807d0c861b5c1f18bd28b23020402680a516fe2a245ae8bef004a164218cc081000a0c6437f87b117951bfe1f98740887f03dc0408005163e10fc37f8319126a1d045e546ff80ee2c7c2b7808100d6) (ReplayFast.packedGroup 6 0x2f920c2c2631de105de0298dec82bb35dc6db412f80ce083c720412d806e14641ea41298a9e167a079c2b90389034617181ea814b146401b80f280ef04a403b806902ee1f9a040c0bf0b1101de03b8a41010202945898b170862264454e40a58102073458f818100c603440528bc71556040409681d30ef102960318a9d039a02040688177163e05fc0c2818103ca1ef4096807f014a040436980c9019605745d7823b080e321c285812e83cb2c7c1f583ef175e074e2928dae825b1ef403f87c281a3018c3cd408182ee034458f8153025a074c040827303ca2c12139c0631539079603382b315fe3a84134807f110507360688b1a82ef001401c808082bb05fc0c28257019104be01b82fa81e739a415c8e9e81a32c7c28d807706760d0c1a480d10a96363c2b485f1041e08342fa82d3149629945228a6d149a0ecc15a839b13b9034658f8495068603442b785450bd217d46ef40d1963e01dc24a849901e60344094806300ca2e0c097815d02ee01fc70481838a8e11ea0bbc0a5069a0cec4388865043609620aec0a506760d0c11d815d00fe088c211415d8a360572097cb1f0a360344002812902fe0614097823b019201fc0aece0909e2162a097cb1f01a2001403b80f3025204b40318b83025e01fc53480bf126104be139849d092a124424c8be717a610c46bf412d82422652094c0771481049e01b85191b51034603b8b1f0102034401c81771c4d034658f80810a3601dc4be85f50b12107406840f394962ddc5c2812d16ee2e1403188ca81a33d9c3808f67068602040c1833b030a389c5c18039076e034411188270fc61f9401040d1830606143d987b5004101de58f80f301a2049c03b81290a962c1428d807906760d0c6c78569041a17d41d9812f00da05740528dc114b905763698a3c825f02044be85890da610740974129963e01dc28d80790252151418c8a470ad207340404129963e03cc068812702ba01dc03c81e5025e1b4c71b808104e604a403583cf07e22b2c0b38aea879f13945774273830203bc3dc8587086a2f1a0f2cb1f01e603440938ba91479074e07a8995014905765e983ed07e22ee45d48be6824f01dc58283c901e607940e9808100de2c7c0ae8b83014a01e419d83430bea17ec1d98127104e22020e9c0770e5e2c7c03b815d01a22c7c36981d30aea2c5c1fb84331551074e58f83c901e6079403b85490a3601e40bf8185083a09cc2b440d1960a03cc58f807701a20f240f2872f014e2e0c4e140d181a22c4a0aec5490e69034603b815d004a009c06888591c6e29ca068cb1f02ba00a401580d10da62ce2068cb1f01e60574015817f030a095c31c80d082bb01540798b1f02fe06142ad85b103a62ea420e8995022e034407a823b04ae147c0ae83ce83a716c42ad83e1160a074c51a818100da03ac07a8a6100aa01f432186d717ce14ec1f141d380aa06040e980ef01ea01f432185a3087d074e1f085870f72074c5ac45b1963e39fc03b455b80aa029403e86430b460204582807700f22c7c18c85b10ab60f84052818102521f0c2c345b1963e01dc040831900aa029403e86430b462c14079851b175216c42f2854b00aa01f46c7851f0c8a35dc1f08569041a28cc75d85f1147117961f08b3717063bd22d8c055014a01f432185a30102156e036843f9646380457f43198026005428d856f0a8a140c2cf849506860d2424c8ad685f70f4c6af8da884e703440e6c5fb04ae0892079c0f3160904b67b388ca81e70014040804100ee03cc0e6854b025a09cc0fb820d05f629ec0b68318879f2fb45dc4319800a02040208ad3086a2a5a17dcacb02da2e52139c0050102356c05b80b90b1e2c7a096c077000a020458f851b025907360e680f3000a020458f80770a3604b40028b5516ca3d9c54541cd83be03cc0028081163e01dc28d8079039a05dc139812d8ade04b2139c023000a3d9c2c381d380a6077c07e807d0c86168c70086a310a105de0028081008605da0e6c0050102010c0228079025e05de20e864d14d104be09783ed07ee2f1a097cbab07e22eba096c589018a162a079c0f300ed03de0a18141109503ce0028684819f1934704407780f22c7c03b80cf0da6074c58d83f307f60fe42ad85e5175603cc0208ac902ce3b32079c3c9163e05fc0c281e5132a03445a881170476095c29b8aa916721c2401485a50de5033e58d807700f22c7c0bf818501e60f2406780f7004600ac014802703ca17940e680d104e61bfa07bc0f3154e01dc07980f7079204bc0f280450082010c096412f80ee03cc06780f7025e2c7c0c1818502ee36041398c8717ce2dec5ac850d087d05de5a8831900a62dcc55480fd02ee01f2139c5250e3105de5b98b830b6104be58f85e5013605dc0bf8185000a013403a806f01a2372c097825701ea2ea459c807d16a209cc55440f7819e03cc03b8b1f02fe06141e782fb01ee0014026806f025e1074053899501a203d411d825700fa057459a88a30b6104be5bd812f16b103de0798aa701ed04be55780fd1eca1c2a07bc2fb0a160f3c06780f3079201dc03c80f716962dec5c280530cf2010c1148f67025e250233ccb1f083a060c0bf8185132a008406880f5036e08ec0ae8b3481ef0c645c180f7009e16c42efc0fd00f916c632186470b461c546f6894281ef2a8c07b843f80a6))) (q (ReplayFast.packedGroup 6 0xa3c69441cd851e02320b8c39902e105d62ed833a82e305d419181710c46250c306862b14fd05d61ae81710c46250c1bf83a30d8234cc306862b01ea1ecc0ba82a70d8a19f20bac0f502e2188c4a1860d0c561ecc49881c906ba188c4a1837f07461afc3a8823b056233d40ba807b14fa27020bacd03184e08841038d0b19fa143429b8e91038105c60e6817f06e20aa40e48175054e0c5433e82d1027205240a3817102aa17fc1ca85db107a0d4c4be82fe82e3250c1ae80f504721d243a786610d921ef41d189cf13820ddc03d85db14ba05c211cc5b70c12181c25084af095615dc51180c709c905d649882a902ea0554191823882eb0aa4191887912860d741ce86c30cc21b0469982a902ea24d603d8a1e82eb072436282d7027205d247ac5dd02c60c02472c3a311871afc45bc75114f916d62618d9c839b250c0e6444786f20c3c1d041cd81ea073430681550c5632bc2da8299062a111a2dac1cd06fe18340aa8a950d8218ac65780f505320c8c1ae8cbb0b6a2a42223c2a706fe0dc41ae83a30d8234cc24c88f514a907360e68323055303d450f8459011601ec2238c1a839b07340aa861f04720a9c1ca85db0c2e186417f84950aa224d211cc9310c3e209c52241cd847207320fdc4c9072e07ea11cc0f506460a642fc8cae839b0dc407a82a90bfe08e44ca88c3039222dc15385db072a075433e82d106020bfc2e2813300e2053400684c5039a187245bc99501ea2a5435f86c11a5e0d742da88d911ca1e6c45b48c391860d6c54542a991f6273c1ae85b50d82360a11cca8d039206041b885ff09920e5c0d38d4f055224dc15385db06a6075433e82d10f920bfc11c85c50aa2140c006814c926f21e449b8a9485530aa409982d0926f13241cb81a702ae24da54ac32707460d6c548493781ea1b0449b8a9106b616d2548c30f11c924de3618661126e04e40b94a8d81ea28bc46184c9072e06a454682a70bb61f2434882fe951b0d6c43c8a8b874616d43604a8981a639cc2ca80d504f92a1e1ae8608950b178430e4a818ba61f8a211c4231451291607a8a4494ff03d43d94a7d897e3bfa539c663125634bc53947b58f6a1d6a53dc6bf14eb34bc3f14a7386fa1f8a538cd2d033529b624e8c23033529a636083a2919306f44644a658136182c530cd55056529760ab83008b6b34cc3328371096612646a382b31a76182c1a38139013616dc2da4a558cfa230a3b5c60304720d4a0eac37103aa171c169434d89861daa13cc34d04f1294603180868b6b15dc2da493790f2250c1ae83a30d8234cc1ae88f5126d1a561cb80d51ce518fe086863f0d2929364ba877511b11ade259860a8b330a6c359442d870e06720f0cd330c15030e0a480c28123037c1c08233050a0d9c0bc84b3013e195c3ba86630cd21a5c35986590d2609dc13e82a10546042c12582490a7a07842cc842d0afe00a404886b69497355469d4a47813e1dd479c86930cd129160778859189529060d4809310a128f603881f69473051c0a48020946b13046ce4a339a960e8a4f0cd31033926561bd837d1221264669181a692fb07bc6e441fb83f601b4739497b9b061afc4b9cd2f1b35250e14389cc8d4313a435041cd8aa206e40e6850304720d4c130804112f924de16b81c912cd1b162db8609095628a2242c8790f9a16544cf89cd0466037c13e869b0d8a24c4242493586e217fc153839506a608e42d045b59a820b5a155c2ab0b6918de31b858692630c3c5004901907a20e428148f58b6e182469d84ab11e9232e2f387c891930aa4010469d9b360e1c34e48a3828e008243cc37b10f1220e6a58326910330c461b8ca501f6312243cc37913651dae06d819c85b31dac16c487381de312442cc0df01ba244242bc7d11b3921460d381a900d603b2413c5d906751f9e22b8cdc84af018c12b47e5818e23e23f1c0dd098206723e6c289133d1c9e39385c28f9313241cb861c8f870c8c4b347bd850e360a3a0c5830e811ee61bc8d4c8f6b1b241d047b3853232ba3d8c0d503511e6e06d815b03311de636483a28eeb12cc79e476b868e09823a9c2c304c116e62dc87068e83028c125471986e60642127c387182507fe0ff824e8e1714dc702470986ba3d4a380c5351d611bfe1fa87528def0fd421540b3800e02ca21fc529087d0d261c783488ddb14245e740f38a2e03ca374c28714a11b5625f8f4a8d470d846ab467d86e23c4233cc02f1c4919360228e0688bf016470a417d878a117a048c17d01210a960da82a489630d94258449d89861272159c369056518e603486528c1f00dc75e45e584122cba2d8c0611de9167e2558f1e8b0f00d4734457586ea3be20ebc21103ad15be02f86f68ab705fc37641d38a4e074a29dc04b1d2d147e0258de689cb06547628d0e896312c47aa449d8716184224cc3690966199469981891e1e34ea248c4ab02820da40c4448586b20a241ce443f87b212d47a14423895a3cf21eac6250976133a1e7c15b09a90ede2ed8300869b1d44309860f090a0ba4359434985260eda1a1c4cf1b22184219dc4c9072e186218cc347066e072412d42fb86e20c8c0e48efb1e210ace259818a84e712d40c942638982186430a83770b2a1ba40ce4257872e38ca0f5c379050608cc1ce833303cb0b7c13b41dd807a084c49b41d38086095c0ee41cd8a46) (q (ReplayFast.packedGroup 6 0x20dc31648c394ba29f243bc325051e287a2bfca17063a0db41478f2e8497259c4e6824b0afe21dc01188c311f6280c4f78a1906b60c2c143839d126b1b0433284ac918724d4125857f10ee055414388c3152924d643b8a16922305146aa859e91eb0c4453286a2916f22dc3314227836e06e411348d99286285a125c8770c56055418e8877049521ce43989ec90ef21dc4b348cd87fe110c21d48a3945e16744e6487781220a3c1c7836d1b9d21ce1888a1690070e5454247758a92140a34ac69504f9199e1c989108aff2a444d98385139d024604888f8890b187c6e9432f872a176c31486188123267c048832f14e61dd2197c091065e1dd43318d2f12561214500432f865e285c1ca80d6865f024453f89cc82e705cc33342a986d2200a048c967012223e4417832f0afe12b433286c10552187c413815485530aa43f1c327142d19ae1858a008aff28041858a16865f0c74154832f0c3e285c41784ad0cca1b041888326865f05d40aa824b905e285c1888cba812323e4048899f0eea198c34b824b139a0a14119857f145d02464cf80230122280447c829d0cd6273213fc38b0fc509ee13f832f04f520de1188f010c15200e3328d331a8e0adc69d418983121b2a256c4b30d4506267a8839c812302444e9414586c212b40a281888fff1b04354c37907410aee33386a9057519ae11983670eea0e04335409180461ffc40188e1135202444bf482f804627b240fc0190016032a3f2c0ff18291f3648f815b13e91f0e00780050199006e00d800d01911ed6261838b03351e6e1c588768e430e8469885b48e33160c51246d58f6a184a35ec5270b1512161c187e280471f0c0114257800a03b20b8c2570109030e25a8373018503ae1ac83a2804705c44e68a4d0d7a17fc075861f00460dcc0bf86d509920e5c6a78931151608cc39084850d26289236ac0f502e21b5414b89cd149a21ca330c67302e719840b9469386e605fc25a855b01661a4a36ac6bd0c5203aa35ec0eb0c3e273454586d5145d1a4e45187188b370e4c47a448582fe1ddc25a882e83d7130c1c58d2f0ea229b2075c1eb01d605c4154859b01ea0a5c33480d306760e5c2ff802306e605fc49f857306a60a9c242466981ea21ca317c3951e55166e0758a168b330e2406f859d097e110c1ff865e83d705c407582a901ea07aa154c7cd0b3226ea0f2c7e5084503ae01183730552008c1b98319125605c40118373133e27341da831914ba0e342cd80db04660a140bd80f506ce28040ad81e5189631bc03580eb1ae606322cdc34d0f36280a209c6bd082516661438285131509e60ef82fe82170e2434b8278804723e408589cd01ea0e640b887cd004612cc14b8cab1516291c3028d1c88470dfc31183a28217042c50b424980d60592085c9cd06d6008c0b8810b054e0b4c16a81bf027229341b48d470cd21a4c4cf809f04660922125c62902e9042e4e6836b00462a2c119809f06ca05c452681790eea198c3348693049206fc50082d307021662011c8f9004605c407a810b052e27345268c9f049631244cf809f186e3794020803918ba05b460a42a39a8a0e8a125c0d501b639d4495410b804616dc0b88837119a236408541eb852e18ac0aa8cae821728bc04f836502f20ac4211838904660a1433186690cca346c34b86b30cb21a4c360827d04ee06d4085824b0492166c2cb80530a2600a40e2867b0b46393415181eb103e18ba46cc1710b6e008c06f88cd9376236431189ce906f262c4ba89a106b61f341bd86230746351469d457f8712037c79b43a78812183a150c38f0351008e466802301b30e3c06bc6291b31008e47c88cd071e2734545809f06ca08cc0bc8171149a0dac15887750cc619a4349824b049220ec41b8a2f0afe06fc1c486b305360b440118935074d008e26380d501b2035c0d581630c36280401182a11b5a0712488c4c702c606aa466c36b0b6e24445408391076a187c4958a4b070e036c0b888cd1a761d0c697879b033226140ab85e11d712a06540891186d616dc0b888d90c3e24441da4a9187020e245014a8d9a361d62525ca4b11f12a2e0b8899e950305c453fc99f14ba24ac47c87750cc634bc1a68a2e949b0a144cf4a4b94961dd20f2c6710cea18b434d81e492230e3448848d991b2292c5264a5d870e0e24496466b82f219aa488c9b31222297452645478a8a151a538c3230cf929966a583a094bb0e0c5404a5581d600146e64a23897e3bf24e0c4ad06b605040c447e59a620d32303c4571949175e006801f02990c661c783b482e305c418c8a168a470da46a343198642181c1c68341067e0dc44e08a2312ce07246a4867d04b6148c046861f0bd60c6411780671aea13c43f285888b8b11842eb85c50555288e4e08607067e259c0e4867d0e6e089a50fc61f01192706147896692fb0e2c2618a711e65256664e82e5197524de1f58c2a8c0f05c449b89590646181a12bc06504ad24de19086069263069c03581a88f670dc40a480c103190c660e4837106d20c6433e82d10b6e04e469d8d551a8d0c662598369068e0c646a4857714c9151e2a3861c8c0f05c430383710762285a3a4c039010903a600380e8874f0acc1d3810a82df0da40b78d468c0f181c4b346c585860d4a361c4990ea9181e0b8828f142d139615385db05fd0aa61c883b48473) (ReplayFast.packedGroup 6 0x14dc30185ff00ba3a9c6f98e01174229cc5d34479840211e423a8a5c88f30804109821714fa11dc53f8a85151211e436b85a31c02180c2ff83e315012a2610b8b0b14fa168c6e28b2c950b08045804a8194e62f5253fc20108ea2c540308b0088ef168c5a68b711c462b8c23b8b8d05ca385c23a8b7888ef168c5b88e2308ee2b8a53ec21b0e1e135c58e4a738a9a169a536c6030c0206dc1e3852d0a05297629a853716ad29365808b071bf22a7a525cbcd17660fb452d4a478a1614245df4a458a86117c2d28126946709046d44a1f8e2e37e250cc067007a080404348a78b06229a213c50b084d28461b7818c8c6f0adc31b49f58ad6091c2c2418986fa0d5c14e839d03121afa330c37d097a365a28bc15b1b3a0c3433041c78066145c0e349db86e21dac2d049d381ea11524e7c45f0852193c34549bb804a39124d9c02900f926a6029807c9343150c6e14995946634624c8c8d91e4526164c2898b914a112c4534985889e113450e4619871e18624bfc15b07061f322e9c5230ba6066a4bac3b909a521367a7884c92af12a442a446d8b3e170423649438e621742272c31709c902ce0bf80b286330dbc18c4941871229f2079c03301e50d261b6834880af0d8479d400380ae000a49ac44b09a524b625d8d93099d247e1bf837b06f226da48cc3670c1107861ae81e09223355479248fb8cca0acc04d837104be0d1c24c442d89320acc1a38d2a81b7036c21648e58df6134243bc5570a051f8e25e86630cca34bc37d819d020213421edc7e310ee30340848c5085b30b641ed48e18976365a46ccf0b0eb12336142898e8a8333fc6128cf91a12150468348c9881e30f212dc1b704b5230e1bf8d94916f025c1a9488386b6062a12dc1bb04b5108e1ae842290e71ae42e8452990e6334a1eccd7b07b218cc29482d68f8f1f1c1ed42d980960b621a1c4bb06851f1e1b98149008a063216ac37311920b5416981b71471108625a84208ed3055c3e647638f8e1da414187628f8f0a2414387c6817302e401048778fc603f40808c1a90e7306c1fc8cbe90cf21ac4a0828712ad21663e4839708f2069a41bc52507b120be034803d010d1f96337819a8fc731243f28ca48f9b12f479f819a8e4317fc1538e788e33017406842d986e2011402482d88d6f1adc61e810318351ade083810918150a8e1ae82a3150d09ce05e82728d5712f41be84d10cde0672066c0930072033234cc7d1033919d61c387d28cd712f41be8f408cd30c3c43343fd80f6113c1fe4189870e05ec0c441db84be011c0ed426f86d2199469982b30d6e026c39041899a5e1aac359819904de0bb20b7cd530c1502464b3809102de2362074c06301d20212048c0910cea19a2048c16f01ea0a5c33a8189012109266da8248831303d4077885901ea347c335416f812206241b7839102dd19d6413818884af001c12b466b88ae3774628419f8602055c0cf41cd897e037c0e64619898e26421a6c389069906264b3866b0312008c30c81890cd60e640aa802313da28041ab86a90d8234cc1cc8155004627b42cf8a288cd70c740c4839902aa32ec1cc802310e5186633589ec8bab0d7430545b384ca0bb21afc5530b6509ee119835f0c5909e61b78e80839b167446641cb81e215620c4c0910312285c19281cd039509de33886750c5a1a6c14d827904ed072e495809106de273452e899f04660d9c01189ed02f628bc1a686710c5a0a747818a008313285c1b7838f02df0c941da41458e32267a09ac31111061a8a062c1cb018902464b388f9105e21dc0a2813501220d540b7861f106e06244ca861f128609ea154c4b311e9062630f8837132a250c18e83a30d820aa4522416f831223840b741899376247c25980db1b3e1f320a2c02313da051430f8135066a0cdc43b8091031221dc46c88c284f724d454a41899cea035430f85db063a1f2417f859503be06244a1827a831323640c4427b83120c443f14189937609ec3f182a90d31051601189ed026a024443b84c9066a18640d381570b960d540ba8a17128621e4500830b031104d647c882f139a22dc09a828710f20d6c50085d50d8219940a28a28826b22dc09a8311063a250c64f48378046276c4888a108023005c00880ec826b23e401189ed11ca21dc09a8a1702df28040b7892a8f9b247c4fa83830f9a20dc0cc48e590ee04d4470c023063a21cc52248b790ee285a09ac8f9004627b404888b7026a0a04461c877095a199436088c31a2e285a461c9b31b0627d209ac61f06c205e41cb8281004627345008381053a04d4118862d0d322a222eac30b073904d619d85d5072e17fc0c084c906a604d415748b7804627b443b88b70c3e0a0401188730fc712b433286c10fc522de0ba809090ef024406bc39101ad20de33886650d451c862bb825c85770d8409f82bb0d450316062825882df0c2c1be84b306c204fc0ad86a302de198c3328d2f0d82066407e839c8dab0e2c390457f86fe1b5215ec45919b9092e0428224826b04d40d341e58b8212ac0a182bc8123259c1258091132a07944e7892d0732055453d87bc83cb27341258091132a008c143857f11c224641ad81e48aff0244125899506ae0a1c1cc815511c90246517882f049602444e6857f142e23e443b828f06da0d840bc8a5d140212cc14e88b70566026c46187551a66))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c4a841d38b4e04a61e486030c0206dc094850307ca074c1fc81b7025204dc0f68a490c060f24249848f09360d441af8a6b004e0d141a58475147e0c1c175895483db009c3a5412983a60fe4295852709d2142c1df82db1d460134039807500d228fc5248a5f14ce28dc29b812914c615ac13a82fd036216ac17584e70d1e07b20e9cb1d01a306dc2908214804f009c6ff80d0839716ac31b40d181a22c5209bc6030c020f2443b40d1826e290c068802704062c72068c3f309ae0fcc29a870f0dae2fea013cb01004e04dc5214027804e168c387868d0c8e094429b80d1042217cc0e9855d00a6141c28481cb171230041fd89bb0da62a4a0e9c0d10be6009c2d1870f04a214dc2fe402780a609440688211004e0fec1fc83f3064608645ba81d316f908666fc8e010432074c5d681291775074e0e9851e84332fa45e48ee31561074e025834f067a094a0e5c5070a12300420b8bea804f03440e58251004e074c1328219164d099602980d10422009c583870f0dae38045dd812913422eb210cc251004e074c3888d67148e14dc0d883bf1c3216e4068821104a2009c58381d30e2a191c01589a902121c446b38053148e386423281f1137605dc1328e010af21004209856c83a7291c27c41cb8c020b2c29585c8804f03441088b0700a6094429b80d1043238040e58de117d204240e982cb0592301456a8509004e157c39c89a883a7014c700852d078e180c24d83510926123c0db854d18120d7c5ea8e6f13762a3c0e98bfd08f21c2a2a6c0531c0237e455d8a6d0b9637cc2ac8af500de15345478e6f1375153602981d301262ff46c0870b02661c5456a8647004e01f20e5c0531c02072c38a8647137637847648a8e8397014c7008a6d0096094406882190e16072c2a68ba917f9072e38580531c0229b42b3854f0395159e20b8bfc8397072c53642539d922ea412f425181a2086458e40d184a2034458e42518ace06dc290821504a62c2c3018601068a0d2c536850304a22d5c2f482ff17ba0b9440a425184a20fb441545539aa22682128c2510bd22f0a128c25116a5094e0688b0b026e06dc52d85210ace180c300850304a617a45354253949209461a2834b0b960b9417f8814842b180c30083c90ee9034606881371d9608545248a5304a611d452b40438086094423bc1151bad094e21383eb00c214dc2c842159d96085429a805507e60f8c588421581a211d458a41e78c06126c1a88493091e2f0c5d683c906bd072e2ff81ca839f1c5c70e4025804a041403e40d1826e079c10a80d1149e2d3c5cd8537039e2e9c1298477172636e42a98473172d154e29b80530b2111de09b8a4f042a2e6c129853700a6180c24d83510926123c0db83c70a5a0d7c5cb8591026e293c10a8b9b04a611dc2f18ba488ef14dc735425387f20fcc5c98b970aa629b20e7c13701a2293c5a78ae503ce08545cd8df30b461c3c12981cf07f23b2c5c941cf8dda2e940e78167158d094e0f3821501a22e6c5a78ae51be6168c387853704a61cf45ce43d3881e0f4a068c1e7042a0344311847702d62bca23bc1e701a2188c23b85330c4638742d1870f0e7a0b3c59046bd96b62d4c20b8b62859f180c16741298c0617fc0944623842a04dc52d8a49147e37cc2d1870f0a6e04dc2ae850b0b4f3b2c52942cf84a61af2068c1e7042a04dc16780d105fb11cc53540d181a211cc5b540d181a2154c17e40d180a60f243018601036e29b428185050b4e188c23980d115ed169e2d3862388e62fda2d3c3f908e62f0a167c1e7042a04dc1678a6d0c46292c2d383f307f22eb22d3c1370b4e295a311cc110c4627ec52d8a491cda294a4fdc16b0c472bcc5768ae914ba0f8e1f18e03084d0b3e09b82cf149211de0b58ade859f04dc167854d14d60bf60b58af6859f04dc60881e7042a0d2c1a282fd0ab20b3c1718a3f15e62bb41f9847708f311e438745a7826e296c51f83eb02d2294c3678a3a859f14bc72685a30e1e08541678137179a2f546c48a571b660fe45e48bad00962ea42f385e317a22f843028bd8859f085409b82ce88ef28fc5798af507e63622167c5ff140a0cf41a289fb0bce0b3c31183b513ed0b3e5fc83f314dd079e09b822d0ace06dc09b822d0a4217a430186010926125c28183c908f504de100821703ce11dc2d3813708e63b2c52e82cf07d62ba45a98b931c46168c38785e30bfb291c2ae42cf94ba17f209bc5a7026e0b3a2fecb9716ae2bb45d685fd1c450b3e249849708f504de2d3847703ce085c1008137059d1b3e29686ce859f2c645858b2d15b22c041fa85331c462c442d18dfb0e1e2c9c284855c826f01a41e485a708ee084c100803d069e126c24983450696125c0db82cf1c6204dc0d3802101de02647648b2d149a2c4429985fd8b46142c6c642cf80d20f241a58345042e169c109821b007a0d3c24d833d091e17fc24b81b7023604841d881930132008409b814f059e18ac2fe45a788ea079c23b8ecb16220fac58a447784362c720f3c2170426080410d8a7d0b46079c5cd8b5f170211dc57985a708ea2f322d3c1e7043629f41008b5f08f31b5c4d044778c0617fc02e8ea71c0214bc2d38bf083cf29f436b85a3042e084c100847708f22a146fc853714e62b9454d8a7f15ee0b9470b81e715da09ac7718af494ff11cc4d08aec94e7) (q (ReplayFast.packedGroup 6 0xd2430f8413001a036441e81af097200541a4861f094e134437c87511282159a006c1af09f613b4793800c81b3036400a81af0692187c1e6400d8b120e3c00a81af05260db41d884ed01760034508825d07ca073a0d7c83d003e0ef441e801b035d13d625c84cc877b0ef441e41af908613d400a8d1f035d13d641e84bb10661294232c4d10df21d444a087f4806300c43c94217871a085a210c3131b0d0f2e64d8ceb04ea315a1e3c0bb04b10d2e3108f24802b20f400a8031803600c200ac0150f25085e1898eb88037007c10b401580363c9c22c80148037114400ac82b09ea13b400a801b069618042b4434b8bce14ba00dc34b09f613b41e583c70036162c210401586960054232801b1c6239f2232c5fd08ca18062fa869e8bfb13d4276856908c9179e222883c8bc718ec305434b907a0d3c1a58d2719a9175e1c4859d01be288a2e4c625118511ce23980568b5b206c312882c82df05bc79944098816102462045a786123ae2295c37b0745139665f88c919a90d961b2824303150f360188794803713ec27683c70036162c21243c986de0ec206cc83d003f007c06c801f072e13242ff83c9079a20942ec8d9908f6187c4158163102a111c29586c709ca1b9449a88328b4b0d741dd401f802a007c2d381650b49169e2ed84c5072a3da430e446588ca0f241e38cbf19920fac66945a587920f3426285d908f51646254835b0cc115b6253835d0cc1119e1e38467198d14ae3c9852b1049159e01887868ab3232c069452f87920f1c2978c2d07d615361f98c288a7717d42f4833a8a5f0f241e38d0d081a344a295c6270061149e1dc83a08a3f12a432b45178286145a282cd6500ad13fe33784cc89cb05fc25a8776801b007c006837509c9139e141823301c21a72272c0bb02a2063226bc295063e02320cac4b5017a06520c7c4b5031d0ede1538395076d126e1f68c1c892f0d8c32d859e888f0d742234493871e3cb2233c3c919a2119c1f58ce488f30c8c0e482d688e7359426943d7871224b21dec4490f010d7e1ca84e4869720cc2c187da85670e3c76f42178c42210a0d7c0310f25061e2178cea806320ac1e483c70826119c0188cbd197e33041f98c17042e061c26986fb0cca148c01683c7079232f41de8015001a0214044812502363284626805b011e0f5c31a81b1035e0d2a0c3c21700620f1c1e48cbd1056104c2338cc107e6305c65f83bd002a00343af82b306be049408d8ca1189a016c047808907ae061c630802d0c69061e0c385d687af1a343418df91daa0d2e648820119050ace01883c7030e0ac4159813f18c10ace00f800d0295085e01883c7079232f4415841308ce33041f98c17197e00540068c3b02420212018c82b0826119c00a847307da0fac6698c1d042e32d4018809b02420acc71886650cda319c37d874f09a634ec15b835e806320ac23983eb08ce0fb460e8015001a0214415841308ce11cc1f58c3f07da307466984fb09da049465380310476090c2c58cde806320ac23983eb0826119c1f68c1d19a6046c6298125194e30fc23c803109f613d427684ff0852193c368834b0df6134c480434b9a660d2c69d851507ad11e627d84ed080e103c2c48cde842f0054006808501120494090811b042e082c6538c3f18a6322464b823f148911ce41583c9082633242338ccb19a20fe460c83c9002a00342f385f90bda333c6588ccd011216ac2998187079211cc64282130402328c6498479079200540068e310e8e318c0b48c7088f3142c1e4811b143e313a239c3c9003e003401b82b51d761a043958e3f029a318a233c3c908ce17d4668446788ce13d427683ed0bea30842f485f10bf633cc67885691976086c1078c8f193a256401b8e170b4a3aea233c3c70bea331a209c82b082617d4232c3c9078e119465e83ef198111961f483f51995104e1e483c7198e0fa4668440d87f224da200c911096105f62d6817d0e4d06d60d981b50c590f9614881c904b90f4e25c84ce87670dfc1d0435f8efa008c4024351881a330a1a7c44110650d2e3328d330a46119c69d434594c2211a179c46707ad0bc617982f085fb050c09f88c0859f25340a088bc8597013c07f83fb00f90b26205868684cb09744c941e78a22079a129c43118ad04c60988dac84a3144c5194219951a250210ac26b02ed07b6092882e83cf00c41e941d380c21c8a0e7c0471d81060e092808a81a300c46ae4027804e03444af41378b3a2882068cecb026e034458a8a4307da2c4209bc0d103da04dc03185ff01e2060c5e48aad08662f520c1c5ff01e2060c558842f1575060e2ff80f1086a10c45f4413781a2009c1a7833d011604840928b15026e0fac588853b02a6097a09bc0d103da018c03280150c0618042498497036e04dc55a85210306140a09bcb150c0618040db8b1d0a42140c2a284351649034606881d3004e00f4094c0690111034609480d1026e3b2c5d9413782520fec10a8ecb004e04dc5df81cf16a638bc03a82dd1cbe11cc5dd8bc30a6239420e7c53700a6157438785a31c9a11d42398ae905d62f0a09bc3c907c2180c30081b70a5617cc09b850303ce2e4c5a9852f039d085609483c907c2009c301849b06a20cf42498345091e0d2c0db85050a0e04dc1af86bd1d96291c0f38bb70be617b416782ff17262f141d98b7505ca) (ReplayFast.packedGroup 6 0x17d465d41e58e720cb40f2460b853a07922dfc5f5044d062e03b818a8b2f0a0c1ce434d86b629944e0434b8fae0a0c3f7433d86ae0d643e5431f8976184a151c4a70545089636386e5067106b639587750ff9062e3b1882082cb1fcc3ec8283104101de0de81b700ee0cd40b2832105a61f0439b822482cb01dc1c688130316059403b839106ee20fc3f9817b0fb2201c14e836309fa13dc277850104661aec3a78901094e188448c418b80ee0e3c3d341658efa01dc1c6839106ee0c7c0bd84bd02ca202c3ee88170fee0d8c119829d0c5a19c46ce40db897a036a0b2c31f03161df403b8621035a0e343f0838f002600740b2815b18ed06b63be8621063e12f40c58077071a0e3c1bb81ad0026007419e86111e6616ac29c8597100e16fc0b2834b0eba21cc35a434b83720d2c67d82eb18f90d2e0dc826b02b631ea19ec31f0efa01dc1c687590cee0cf42da87f8867b1d6433b834d0eaa34cc3328077071a0cf43e7876f0696203479380570f150cf63ac86770b690c7e0c5877d094e01dc1c68391071e0ddc0dc81b70f321e7c3d687a30f3a0d9c25d8621053a08cc18f87430c161674309875504f62d241208b8e863f1d443598613171e09ac5b6418b80ee0e3c3d387d9100e01dc1c8883f00ee0e34409817b00ee187c3f9829d06ee09ec3aa894080ef062c03b833d0761089618f822680ef01dc11287d90f060dac1b783250e4d1e0e3ec8077037606f41a981b715f6090458242258fb208941d847818b0620c2112c07706d60dbc005801d036e201c3c7814b04491c9e00e800b029606dc3c187b7044b04fc62e824118b5062e19287c080ef01dc6a7818b044a002c0098088844b0dbc1b5832509fa06e400581b70032089c04687810bd6146c0648113195232dc6458c9919ce315415a82690fbd062e1b7836b001600740c587cb0f5e1e146e38726831706e40db818b064a0892393c4fd09de04fc2c58c6883170dbc1aa87830e4e062c336874f108e1efc3108d990f89062e25984fd09de06dc0c54727896613f427781b70c3e211c3a68d1b03171c9c0c5478189fa146c0db8c41196e023464587230bd61f2c15a8ce68efb13f427b84ef0a0224023bbc4fd09de06ec0db881f0b120982040c25b010209623bac13f0f191d7e18585dc8e9713f42778d1f06ea162412d47458fb23c9441845dd84de1ffa125c1b90016004c0db824a860f06e40de839302c6177418347398b3e351400d472b8282050c3c4436186c223d2168c00b003a06f40db814d05a10bfe39c872b0f8203d40db81b9044a08ac14b81b9037a0e342f482fe8e7303d4005801301091cae18e87c08e4f162c391c6ed191608fc65446ed848e090c63f42e7888a2292163c8a710f5032e17382c6801f003c00280ca8dab1f440cd46d193ee189c500457592e6198a2adc9b5140215d444c84490ab627dc1bd82870da115d62ba89fe8d270dec4da457594021a4c25c856f0df21bec69787511a66167c4ea8373136a366c4a0891d140a0e5c2ba827313f91b46500855b13ee0d74349897507451af646c89408d3b18ac65746939402156c31389f68cdf0a0c3a2427f84fe19bc19c455b9402156c220844913fa3c9c44c455b8ab6247434984d30df234bc6cd89b4821f3d1408746938d3a0e443498a048d3b280430f86211b3228122bac8130b3e3c944ea89870aea02ec3d98489031a06a40d3800d81ca00322adc6bd14021a742ad86f90ea226d4314894114091af6500869d0ab61bec69989ff06de167c24989d48d3b280430f8621104e2812349c6211401156e4ff836f10261a4c4fe855b01661862349c4b909463c82343c35d1e2a0e8a31dc4bb0946188431d859e8d03189400d465b8c4a196a33cc59d1b29198669784d48cb70dfc1a146579d7616ac33d8e1f0ba1193e0498041001918de0d48635866a064a2efc9670c4e256a2ddc0330abe37f438881431d1d013e02785de81ff336c62b80ff183d15be25184ce8a2b12f43f284cc858f0b1c2b742f18a2a0efc09381c50b7615ea0fac55105e207d2311c1171bad00360068d348c33003430c42d5801a0b5230ec00d1471185600686928c0700346914601801a37222fec00d1b7d140e00685028043003401043a787ee0e9a27cc53700a6143401485fd1c9a0c3475284f88bfb14dc23bc50d1ca9095612a84768bcf014c77785108bc713142ec86148b9f046c52841fd83fa3d5a0f6c21303d916b625384bb0bc511b6255846c8b4b009c57e4593826600ec0ae456986161aa22b3c30f0da9146e28d858a8a5f019c1078e38804b19e42e780248a23014c4d944fb823e3842276c27b0d811286288803704823a7209bc1371385119e10e818288cb04843a4441381f202e21e6c03b0e8d0ef603382071c710ce622483a485fb0df41ad84a9031619943f18a6882570d1c19c82d0817308fc09540af801a02bc05c42cf85fa0b3a1d9c44514390d3e4a08d2d1b35073e1bf84bb094e16920d7c4d30df21d444a0401f9cee1bea00dc35706220e8200ac35d0b2500360068015107a007c00d862b08cd005641e8015003e00342d6882d0fd20dfc06cc4a70b3a24b2018c35b07650056412800d907a006c00a883d001a007c4214015835e005441e84a1095215d43c9400d801a1eac41e84bd08ca06bc41e834f1e4e00c2006c1af002a))) (q (ReplayFast.packedGroup 6 0x1846218003195a0454049864d19d2143406a8b2900520fec38587110e1e35dc2d186f3038a091411e8ee9085e333c0378dd880c303540018b2900c2307c02983fb020a127c2f34061800632b40318119007e000c6568087043a32e43a38e310073042463a400380c2333c0018c1f07ce338c0538c571dc633ac135803901ea044c05c8c42807300e46628003183e0184667803f00d20212053c003183e01846678039198a0f9c67180a719b609a46fc841302021a2c62186a50da60a2c1208ce8814f000c60f8061199e0f9c67185370a1a029c50f8c56814f000c60f8061199e00e4662803f00d2046c04240398006307c0538c570072336c08d80cc8073029c62b8061199e00e47718cea8073029c62b8003183e14f408182c9188600e40898e890c6a338a081c061199e000c60f806907ea040a066c0a718ae00dc0018c1f00c2333c3978e6119c60334379867b0b46147c24440cd8476090411f8ce91886107406640a78006307c0308ccf00d2029c66d86f702071a1467140a78006307c0538c4300c2333c0348464814f01640018c1f00c2333c77b867b0b46380404ace6119d5000e0308ccf0052040c66280a719c611d43978c7518ae025407e80031885029e0818cc50a32014c0308ccf0a6e0fe4250872519d2029c675410380a60184667810319c60f847008df919d63b8c62b43e180521a246bb8ed504a2310c3698ce882ef1cbc62b410380c2333c23a8c7502d6033e2fd8cb8812b09a40308ccf012a09446748103019e338a081c53707f211dc0bb40cf80f201846678281037e077c2a480ce812b014c5958b2d0cf61a0c2d186471c02013c67583f719b60254237841b08a1000e01b82691dee023c001867a80c316040818061183e0fb4662828d9c6e31ac111c5fb183e04860b68cb880c3040c2c0854300c2331401b83e919b604846f88cb904461a246bb82659d761aa2111c45f1d4e315c63a80631ca61d1a030c5810a86018401f826501ea37ec71b8cef18d603cc33d867f0b461a9422f8e4d18ae044c0318c43047e02241118cb9061e0a32132c581007e1d1c6f88e3702a731d408bccb9021305a463541038b020a040df8103183e099466d8109198a054c7638ce904ba184c4c941098b02040c60f826519b604841f085930aa5040e2c080610212336c08b8c430bde040c289847119d239fc675410980521604217810919d614442a286451aee094439a8ce8822f00a42c08ec7198a146408b867b0d9a09446d4860f19d208ec203858e822f150c03085a31c02117c6758c5701e2045c04980ef01da01ac706458199c61604671854307e60fbc1f58c1f19b6331409086eb007e021476a80630cf6315c2d1845e8dd7338c621858107d6331436cc4191db916062a180610b02143470746bb8b463abc6fc8c5684cb150c2188c5704ca338c49c86ba84cb10c462b82650d773abc6214265885e33ac14081bf013608fc73f82648243150c090811b1886315c11f802f08be273c5228689080e33146bb8e650de6338a2c9c59318d61ad605286a98be233ba2c9c5930d271b644d0463587ce1d1c2a9cccf1be231d465c82e30aa516a63428cce88e314446de85a880a314c408483fb085e11c46678051091311d463a441598d6164c3884405804a05b4621864f18d50e6e65c8cad19e602341cd8a08812b025420a8404834706940d184890c69197e2a28932866b112419a43b388820eca249c36b09250bce01a82f28a0f141c714440d87ea1032308c5310e79093e25e824e88430e3421043b7862e0eda0e3c2b9038d156e2ad88e685b320dc16c45f786ce1d022f7c02f1de507fe01381fe8a4f132442c447d889e257a006ce0b001a39d221dc37b08fa11fc21d865f0dd60ca43bc42a98a4e133a12cc9730df102063ec808109fa13bc140836d04b606ec0db82590bee0aa21aac1bb037a17fc1c8835285530a040dd81b706da096404d825b0aee092e1a2878e81031f6441080810fe60a1c3bf4081850206dc0dd83c701021e3c1aa8371100e092c1bd82a884970a040408371036e06ec1e3878f0fde17bc12587e08bef031c2c441e183c21b022f7c35b0ebd0f1e1ba83c68bd31e6c1368f328b7f1674676408189fa13bc0dd81b70101164601787651b51147e02e8e0119d637cc670451b86b60df425e8591074603ec4f0433d86b6265219ac28501be147a183c78f1e9a1f6216bc37f0c4a238216ac44d10610b460dc81bb037a2bfc64e8b011dc1092e313878f0952201c005801d060e0c4409f83610296317c1be831d0f2d08a64a087f282cb0de42538627044a0e820a6c2250745004e0a681650025089e2fc85be835b17ac2f782268027004c00e800b029606b462e418b8cca015a0a6c0130646089c0b2800b003a06dc0c585eb029a0b5a0c5c2d1066a06e4681818b0bd2361a0c5c30f1025059603b81648027002c009801903160c8c11385f105a9062e0dc800b002606dc19e824b031632bc2fb808504510d2e2538224867b06dc30887d710020c4419e831d193e3204120851a867b200418887d7067a204414e834b0fde1a4c3548b0309d9146e27e82270a3632da308c611100d184e37686128d270de41bd87e08c230c4427e84ef036e162c3088227063a1f6439186b50e120de434946b5836e1e0405e86139866090461b46118bf6) (q (ReplayFast.packedGroup 6 0x323428c820f183e00ac1068cb9041232b40dc804d199e01542f78c43005a19146b38d770c1e09440938061080e33a411d8cdb1c6a061a016c005198a00ac027816b005901860028cc5005e080c6468519041232b41078c1f009a333c02a85ef188600ac128812719d208ec20e858e809b0014662802f041e307c015820d197208241018c8d009a19146bb8ebb19de17ac1cd404d800a3314017820f183e00ac1048cad009e05da01ac02f041e307c1068120805f00bc6358223000a33140178c6b006a152c74d8c8d009a310c0308c57011e019466d840b01f601bc656856519d601d4054824700e501d620585190ca21c7c4fa80738bca33a2037cc571886336c07d8005198a102c0478519047e1642032ce0919d2060c6568247000a331420780350852194434185f1038e33ba030c04d188600146628e9b191a14642a5802f18d6362c3488cad19d63824674840f1c7a1c7c6bc85f105e633ba026c0670ca6019c66d85a91d3632340178c6b0d52001466283e90149012e0818c56805f17ec2978c1f1972152c51e802982d631d2002c005005200ba019c221043632b40018c8c805f38dc671402d98ea193c62b4029800a01247628cef0a1200b40178033183e012c64680291d7635dc3888f1919d2184467580611bd60132030c3f3009b1634667404b8d9e0012019c02f000a3b14677802d0a1201241de86331d963c646568407191a33a412082b5038219fc6bb871d0e22136c2c2402f800a3b14677802d0a12326c7658c8d005e1c6427c8c750066307a017c0051d96323464d802d1d8a33bc0178c1f07e600a46678ebb08ea19ec63a85a31c4500be64d80051d9632340018cad00923c64674802d006631d471186891aee070c0178c43023e022a019c04907be13bc099806500660082017c00519363b2c6468003195a012478c8ce90c6600b47628cef038600bc621808508320422017c213023e3234621802f1d7500ce02486330166186a016ccb9000a3b1467780491e3233a42fc8086800b00b463a8005022d00b60028cb918d600b46778dfb02da307a016c005197200b46718c6b009a32346d18d770e22012c667803300de32b40b68e6b183e0fbc01f8747024a336a026c005197201bc6568c6b02da307c1098e588097001465c8c6b02d21222019c06f195a00b46718c6b0a6a14dc2988ccf193633ac23a8565020100160378cad005a338c002853500ea333a002c06f195a2cac5968005193608140198c8d009614b40eb81fd03fe0764667806d049a315c0fa8102806700cc2f98cee806701bc6568005193608140168ce318d601340198c1f007e0452019c3f3199e07e4030400598d606c40828c8d00e600cc60f8089000e00140228c430be633bc07986830c8e144472580f501da315a026c02d19c614340268c6a81130414646802d19c601cc2868c6b0e0a33bc026c72d01e500ce635803300de32b401f8dfb043a18c472c808909f61eec6778c5718ea013462180f3011e04c2039c105191a01bc656802d19c601cc60f803f043a0452039c02d19c6077c0378cad00a60fcc1fd8ccf19b604bc0038005008a397c62180730cf6168c0f482c5079501ce0e18072825f2ea4674812f048e1b64621412f975233a40168ce318d600cc0ef86f30cf619fc2d1871d03d204bc67583cb0a0e0b6c20384e907b904be2a785a109d60f7a082c06f195a00b46718c6b009608440828115183e0fcc667847500c104560448183021301a466d83ef199d018e0348062820b01bc656821112bd01d629b8531193633ac03a82050e7d03361298cda817337fc64d40a781da068445b406f80de0332039c8ef19d101be0378c57005a338c63580330a1a01cc60f810519d2149405387111aee3b543798c430476011420f86231c36336c0288cea814f307c67180b9014e333a05cc0030172326a082cc1f0006326c671803304a235dc38880a70172333a053c3f31dad01ce0018c9b19c601cc6bb87110172029c66740b980da34e2039ced50de60944621823b19d2107c6fb406f9d9632340018c9b18d600cc0378ce904a235dc388802d19c601cc053c50d0a6a1572037cecb191a000c64d802d19c631ac019806f04da33ac2a8850d050214943698c4301f2023c11f8591080e0f74002803f03ee35d460f822f02ce0bd463a406f8006326c2098c4300de01ce6ff8cce80df14d428686d319d23a44128402d98d600b466783e7183e1a14039806182ce31d2016c0a7195a018462b8c6b0172336c7638c43005a01bc7638c430a86000c64684171af633a42038243139d02e60308252814f018462b80a719b602e460f83e7020902e60308c57014e336c05c85f519e610c466782bf0be233a43028cee820b10c466740a78bf632e408280a7183d04161108182820710d46754063999e10c466d406198d601840358063020331d40b38c1e80c30184066cecb1919021e3028cf280c30184037cc9b025e0a32030c0610e5e333a030c003195a018466d811d08b101860018cad00de307c03083f101ea0454288842f188619146758d771cfe070c674406180c2338c0018cad00de307c04380b9843e32e4053c16d1c6e31aa043c06119c6000c656806f183e021c43581051bb2310a043c3f1199e11d471b85fb02a501be031811904423a2a030c061188601bc7578c1e80df) (ReplayFast.packedGroup 6 0x640bf836f1a3e00bc2c582ff0fb220fc409862109760b440198d4f07560ea41c78cbb12b21e9c1718dee80670e142d28a3116622c8411e83af16160b9416f8dd0803300ac410803300320a3c3e040198f1e1dfc005801901921f6404f8a7714f20d546a7883f0756188462240338f1e05e401588210efe13f427781b9001606dc00c83ad06d60db4403858b01920bfc3ec83071026027c331829d188230cc61c8c35047a0b84359402d8efe13f42778589106200b4310883f005e1e3c40f80a114ee31041aa878106da1f62017c17f06de0d52016c77f05aa13bc27e8589094e0a040dd81b7005a05fc1b7835505a220fc25d84d10df61bf469986590e8a09843f9809b021a0e2413a8d94805b20c43c784010fb20db43bb402b894e1dfc1408627029a0dec3f94029894e189c34340259e2e1272002c2f905ee0d4a001c02519c60014662802907d6333c017850b0e2e00946718005198a00a41fc8c1f07ea336c1f58ccf000632340f68cad1cc211d463a851f193608047ab4003805632e40148005198a009467183f519b60fac667802f07f2307c03484651886000c6568dff024a326c7188c6b1b4619ec2d18ea70911000e0128ce3000a331401483f9183e0fac6678e6119d6142c001402b804a338c0028cc500520fe460f83f519b60fac6678e6119d601a4285846708ca32b46218f09191a000e7558003047e19fc64d86a50aae1fb416d8c56805300cc0148ccf000a33140168c1f00560094671850b0e221c546b3864703e2101c01a8c43006e336c73d82cb19d2315c7718ceb0a6200e40288cac80730014662802519c6142c0218255191a01042dd8c6a806f00d4621802519c60014662802d183e00ac3888d6703e2101c01b8cad0246115201bc7150c8e1c3c2d18029199e0014662802d183e00ac0128ce3009e315c77182db19d6155c10a8c9a806b00946718005198a00b460f802b0e22359c0f884070e2a191c0148ccf1a7a392c66d8c5705b6155c64d805313a601f2014c005198a00b460f802b004a338c02a84270e221c546b3864703e201f420380f51d0a00a2019c005198a0094671850b1bd61584667802f804a338c29b80b8805b00b464d8067006a38e4635802f195a00cc667802519c6001466284270e22359c2c38cef0be617b465c8ee519e500d60128ce30066333c29a802d1936001466282010416323465c8035084e3a5420a403598ea017c0128ce30a6a00141f18cc4805f0094671802d193600cc667802f191a081c29a80671c7231ac01a8e95197100d60168c9b040e00cc667863103060332017ca19007a020c0174033805a02e2017c125019900b60168c8d000a33140128ce3005e33a40ee8cad006610ac62b4033805e33a40128ce3000a3314285802d191a07746568033199e00d466d853702361154203841d01a2310a01ac02519c614dc0028cc50a161c0438786ff0d76310a019c02d191a00bc67481dd195a00d40198c56806b0014662802519c6142c02c8725012900ce0168c8d005e33a40ee8cad004a338c0028cc50a163b8c675872500ba1222017c02d191a00f40128ce30a6e0014662850b0abe1c443878d670b46079c621802f199e00cc1098cad1bf23ab462b4033804a338c0028cc5105e18e408f811319b632b437b8c56805f0014662802519c614dc285855f0e22359c0f38c430e1e168c0168c8d0b623abc35d8c57195a037c109811f10d500b60128ce3005e1c44016402f800a331401b802519c6359c6bb81f10de6101c11d802f0b1e33a2017c02519c60014662850b006e35dc0e286f31ace04b40f88003195a14dc0d88079077e39ec2bd840f05e2336c22e829f0b5e049432e8111114900b60028563198900a622a8cda804b00b464d8025183e00bc0198c8d000632b401a8c6b007600a43868c571c72060c0314029805a326c65c8025183e00d4635803b005200bc182895318e900d60198c8d0052001435a8cc4806717ec0128c1f1d5231d408b8025183e3aa463a8029005e00b464d8ec312a632e2014c029005f009460f802d0066326a014c025183e00a4646803d005e04a4667402f804a307c0148c8d007a14840028cc507d2336c72185cf009500a62fd8cb9004a307c0168c9b000a33140018cad0052333c1f4818319b500a60128c1f00d211d471c8038804b033c0168c9b005e009434686db02d631d423a8060804b00a40128c8d005a326c0298005198a00ac5958b2d0dea385c63a82dd006a1b74324816d00fa31ac07a80470266054416182cd00ca0094646802d1936014c62b804d01fa197c656406580d6029c1244035805a268464d4025805a326c0298005198a00ac017816d18d600d432286431ace35dc36b81271d7608ec0128cdb00ca1cbc030406599de147411d8005198a183c20386d70b4600b464d8003195a013470d8ce903ce310c09187c30d0a01864d08cce809b326c67583cb1d6d00960028cc50c1e101c0168c9b000632b4029802b004a0e9c6218ce9008238d412a8ceb1d6a315a01ac02d1936014c0028cc5005e05b4635802b00f205ac03e8c7501ea04cc23a8ccf006a336c07f8405001605743494035800a331413286831af23a34307402f800a00d4662402d800a3314017820f041a307c65c802d006b0fb4014cccf08ea00a2016c03518d60014662802f0406)))) (q (q (ReplayFast.packedGroup 6 0xf5432d892d0df21bec38185391a661b24211835d01fa16b4543814b00ba0b742b5850f0b561744398876701e501b6098812d0056129c03640fd87aa04cc38186c9088d01b61ae837f09760dd41ea865b039e16b415487030b960a042bb83090d92111c099866702c6166c181806d068e0ab407e825e8267225c31d888a826312ec096802b1a3e129c44d889d0896134437d8d33026104b601588b1005605342538133062e0a9c1ea86fb1a662a1c2db867d025904ce25383d50e061b2437d8d3306fe0d7454381cf02661752033c31700cd05360158d1f024e227444d889f07a2112c229862b1a21052e430859f10b5050e21e84d082670a041d085770b6e0bec3344131913e167c44640518916014202cc8ad1126050c4568059112504be1a38752825b21bc432886910d6129c2ce84450b9104a607881371a29049e1ba843f05b1009e01386c4823f30b4206854d1a1902c6058811e824b0c3c18889d68247050c02c4121855e1daa08fc0c100410266246809882370d5c2b440fd816203f208bc3750916118c028819101820542044c4bd01121342015cd1f08ae00aa08ac35d05ad044e18882a882230d044988600821b18844974109888222a2083c621116103b606b88b0800f131c1c781a702be0acc1c7893101da29040038151142104162ca855882070c343054101897a190406d40ff87d6074a07ec0c1002500ae315802a81f7199421640f9897e15fa000c0010b7103ce000870681cf00042b840e5800234fa019c03309c9034611287bc819f07342aa8940819b0e3c13c85f9079101562248054819329ec00d40b9861e215a059c2fd0a3603e408386aa815f0e443148f2c810b0c4c04240a982b61452052c6710ce618b435785b281270724137408f86fe0d644a082831a41021e220859d0b9102161b582a7093201f2041c4b30cc61d0c1b2884681030d040f5407d8ce21d5424e87b500df172c0ab8216800301bc000883b095205e41e283c300fa1a9a035c06b003101be41d862100de210203ec4b9107501be0528627107501ae23082aa809b0e3c263804d0565011626380210355010e0f0801a803b08cc00e40018f22020c41d84a70c4212ec1df83c50786021400086a7099e0cac37d8d330c1201147938b0d0f8e35ec57c863300862b0415c87a0808b129c26786fd0dbe0efc1e0804500861d841fe87a4808b04e402283bf07821dec1fe882880031884040806f094e12ec1df83c507820f0c35384cf008a1bf409c86df00021fec1b9806b0ee60ff440c406b877e09cc58680659dba0632000c4a7078a0efc25d8621099e1bec37784690b6e1c0c36483c30d4e0cac2d68331068624b4022813909c6000426f807d039e111c18486570ba21cc4399871b0d4a0194049806a80cb129c26786fb0dc21be46b483bf09b21384047858500ca1fb4208406b810e01ac3b84093831e2c346bd8af88103207425383c50786188425d86a70656133c37d8d330c121c0c36483310686138c26f84d90102111c71085c2810f0dfc340876c808b0efc1e280868087131c1df83c105660e3c5088093034e010c02284751979013602681a681071e444208083014902161e283c302f612f435340839076129c04180a90bb21ea43e485950972110404240a981061ea431384a7015238340b1880f09720c3c03e40a98c4e38340b0802f101201bc41a40a788c6057c0a38e48814b035c4114083897a129c04140a186ea063204fc1a3012b039c07280128107189c041408f894e0f141e1862705121a9c19883ba811329d437c406f895601ba043c4a308d61bbc6d5408587820f0c21b86e70999020e1e283c302f61a9a03ec3c50786133c03e86f90656121a040c357062201f61e283c305520cc43534079894e189c26740778c4a0e8203acf3308661e6a039ce751dc6149a037c3bf078a167c2e08db080d70dcc78d406986b60c4472786a280cf0a9c2cd406587820f0c221843880c70d743ea406181be0374489405f81be0dec22484b90876365c19c83291e521be202ecd2f0ea217a202ac05508fe175a02cc59f08da1d3424086e50add00de1ae87b9150d00ce019803680ab0e24224867880a7028c11982850c7e17da028c3750325013e14e86f0801b003409f814311e1003646f814113c5002e005800c809b002c327404b801602ba021c00b0c3100f6005861c805f002c30a40218016180a00cc00b0a05004e010800b80321f04009800a80330064005401d871234da00cc01d1041004e00e80190e9600bc009401d80321d2c03b400b8f8200640058077007a0db404d825b0aee092c00c848480171e3c01788210f8200640db800b003a32bc64780430101007600c81bd035a29c4009400b805e1f0400c800b003a052c4038227027e31b2021c23f04820d1201ec019037606dc715807680730dcc1394019803200e401e404189720eea01ec821007a0a04020883f04521d6c36484228083010427e84f70b421562020c7f3104200f4140897b0f4d00f600c802f00730a543e04037881230ea017c4fd09ee13bc280802f120100d673a862a806713942048350805f189c410402d8c4e15b2012c7511a5e130c012819a8057112466e40198efe0a0400c832906ba0da41b388210f1e1f640178d1f107e1fcc2cc8830803320e43bf84fd09de06e40158821005a) (q (ReplayFast.packedGroup 6 0x40c4ef40c586e605240c64045894e045201ac035000e011201ac449006902ce4de8285131900d630f8007020200d407d80f7018a0a144de405180a201540594035820200d407780d50c3e1564253859506721be46b4801114190406003808b01f7001c14b860681ef23344df40e99a2e2622059c971016626e2062c05512e102ce25c8d62813306a41a080990c6d00662e285c7003101464df898f1e6a283a022c457052e262c022403588ae001c14b83b3006a32946288a5900a2022e374828912ed01ee1ae82a8808b163c52c82c71a09005e6998f1301f5001e003886d002e000c147836d064a0ec41c780ee802f005c001828f000e0db41d8839105ce1164078888719ae31441368ca4802f0c94001401189723c32006c4c51005001e006800301ae001c046828f08921164045800f025201ec617400780060c94190800d000e035c007814f059e31b2004c0170012004402240598c422882007c62112d5003600184a70bf2187c1b6811b02220ec47828377001a022c00781f301ed003e23e89030ed20402006c0070006046c088800f06da17e41d8837706820cfc78285f50bda187c06b867d029e003406287470892116402c400d829e129c117822d1d9635bc06380b3001a1f3462f816b181d003e22d8985001e32940748a550d6d044600180d7022104067168903020225fc49e411b800617e406b836d071e0ec4088c44908b203c4147808b19ae306c03d81368197032c48940f788b20f6a06ecda104b9003e1ed8881001e1d22049c4d30df234bc04984bd1b3a269409189b08127024c48740db928a167c49d40b3922e248c31d892480c312f427f80da800f347c059861f0006001c19083190892115c07782b300c102ce2248007094e000c06b80b306420db478283b1071e037407b89128167347c224845719ba000c00380d701e2115c224828f19ae17d4093808b0a5204da003cd1f000e112405940f7897a134437c8d2f1b3a09fc4db40dd8892032c253810081970154497409382462422003c0070005017e3108a0e8007000c02f809281830ffc07082628127189c450405f8006017c013c627004d017e001862708921164001861f104e017a013c6211435000e00188a1004e024a050c6fb0cca23b42488a1280e715bc6b2849080db03843e9405f81de017a013c02700062282013c003004e113c50440278c56009c00180ef08b2017e628805181ba037c48540278006009c73a8e0d04ae112422c861b019631944748141140d000e02f800305ce0af2001c0030b8a009c02f895706e217e431584c500da0b9c22c8b1719660c3c02882a710060e541af81d50ed617f2036c0030c5613142fa85f90182017c1b8855900e639d41cb8e0d05ce1164036801104ae290408880a0816703bc22b80608127112415e405f80be046c25480b306b6024c05889128127046c254822480bf046c25483390df61c0c364835b0006019c02f891f07460a0414380931291017e25483390e061b2437d866506b617643e48595138203dc1d1805f06f226c208fc0211c19046e01384a706721c0c36487bd11b5045e07086aa81630a1c2954003804e000c4ab80b11136223442784450972141426840b180060b9c0138003022e255c25e84d10df6199435580b101c2212208bc0270006045c4ab84b909a21bec33280b18162346208bc9571096211425c84d10e061b2408d884c81ff12a425188ea80071124013823b08b23374315860d0bb2000c07f84070bea17b40a78cd319b2319428485330b5617343988d671aee0bcc0e38cbf1d96321a07fc02708b2337431585d90006183411d85f50bda17e40a78cd319b232cc63285330b560adc2e687311aee1ca40e38e3f190e35ec65f40fd89762642065c5d91cea1f247718cc90a76032a07bc2871395032e669803f07e605c460d403f9992334c1f583f3197e00fc60d40c7818e032c1f5849a8197332c1fc8c18818f32f466083f3182d03062ec862a816303dc429813f111d02867658f1904c1016666e8c6518e617e40b48cb280a3225443f885d005703843354027804e01440158d1f08ae131430685d900060b9c6398cdd0bda17d42fc8cd919a632cc2d585330b9a1cec35c868f0e26388c64a8dff08f6332408b8427024e32fa013c15700a2009c68f845700b211d417383cd018d016668f845700561764001805106ea0634060847505ce3b743a38cdd18ca306c6648cbf0bda17e41f68cd9039632ca013c02b0bb201442ff837502fe209c1cb815f016205843e484750a7617b42fc82e708b202841e68059029218041a98027025e2a0c78c822b023e21aa02cc3cd08ea058c0af8d8502a2047c02381fb00b1028605880a0818f18cc6648c1b197e134c1f686f91136198442f405984560162030c06118a1019627981210b41014601585d90c1a0dd402884751a3e000c224845319ba33242f685f50a7e336466985ab0b9a1ae43898427197e18cc032406d830a33240018cd3196632fc64a850b01fd014601585d90c1a01446ff8d1f000611242298c9519ba31cc17585f50bf213746698cb30e761a3c7114051805601440638edd08a611242ec87e718e632fc66480030bda17d42fc853f19b2334c65985ab07d6032a028c4c50bb2014423d40598532219c2a0402b805604b402c812d005604c403684a706fe) (ReplayFast.packedGroup 6 0x1be00080a101ae27440cb80010142035c053806f01261f1c25284bd09a21be43a88f331a5e065c2288137197e0f4404540a7894a12f426886f90ea212742e58d2f0f6a055c37d8d33000202841c6831b03d6085c19b8f05052a036a037c4a5032e01ba050c00101ae134c37d80a1014e06bc0568021125d02b6190836b01ae02b449784c70566069c03d845101e20ec42fa811908ea335c1ec80c7026d02b61b5833f071e126445c40a78142029c00080d7035e24bc1c784c70566069c0af807b08a217d42fc8475012a32cc01f89e4814f00047a780d7014206bc49740a184b2134a04fc2951a5101ee2288cdc80df134c37c87511a5e236c489807b08e61ed424e806f13550276226810881330354150408b921e16d44d84087894a026203dc91300ef25fc4da401f82d2007a032c6270545018e18881e480bf02cc07a808a80b7009c0aa405186d602ba023c35b0bb901161858188806b0df436a402d86f60dfc1be891480530dec1be891280030ecc0004017894e01ea005c37f0b3a12a44964003827e174a000c0010c4e26f400086270002009c00580010c3e13142ec892101822832000c00b0052011c01a8017000600b425380fd0b9214e425e84d10df234bc6ce86fb1a6601143f589c50baa2a1c2b585bd0b5600044a14045894e03f42e4853906fa12f426886f91a5e066c0ac87030d92006c6ce86fb1a6605ec1ae85d5150e15e42be85ab0ba21cc415280f303661aca016c37d094e12f426887030d92006c37c8d2f1b3a1bec69989c9136e26b41538d63150e018c4bc85b7061219f44a54003894e243448a837f097613446b186fb0e06241469986c9000602ec2ea801b0aee24241f288fe802f129c00b84bd06fa134437c86fb0e0634bc3328d330d92066c00d802d11ae234c04f8d63150e0c5c15388c70b6e19f445d4017894e243448a88b306fe12ec6b1804506c21344482828112121bec38186c9002d00c618883570afd005e1b880310612005a016c35b1a3205a43ea4029806a00a425e837d008e129c26886f90df61c0c6978d330d92066c0ab83cf003600b41ae85d50c120a042bb85b700a226bc1db89a680a3006c6b18051076e26aa028c0a112de0bec49e4047805200d4253811680770a6c18040298016249c0058913006a002c1bd803b0052241a01dc4a500760e941dc8d8280770dec140890306ba0e9437d87031a661b242ea8609003615dc2db82fb123500d64de800b141a12e425284d10df234bc6cd8920806721c44428087111100466b18f250b06120c371400b8016009c05b800b806a004400580331392129c1bf84bb09a21c0c3648681088e269c03389ae806712e4019803b094e134201dc6f90e061d44364894100a2266a019c4b906f6000c25384d10df21bec38187510d92250400d896313d20a4401081c904de23ca005c011006a002c25384b909a21c0c3648447135e27140918067134d002e0088035001612e4253835d06f6365c141899880170e5c0088035098e060400180ad00660dd40108e0d031a15647a7815f0016361401d86a100ca011c2a3854f01ba031c148895c806712e425380ad06f6134437d87031a661b2400d835d0baa360c1d0857705020c244f383e511f622fa008c035002200cc02d805f00ed021e25d8d6280ef129425c8f210e061b241ae8d63088e25e44b7837f01fa1a0403b839302c6172c2d3896c80bf0dec043805e80b700cc01a805b094a12e479086f90e0635a436480b51ac6027202dc03300b600d2014c2830b0600a2019c0350022000c0108f4f0066247c04389750143006c22389a4810f3d3c01084a50972021c79081250e061b241ae83a08067000c1ba80bb031a3d3c0108181072e383473a800b0ab2057c02380490d42019406e84f1023a162401940118022029c25284b91e421c0c36480a111ba027c1ae837f01fa1a0403b839302c6172c2d388d28143129425c8f210df634cc33286f907fe05e468c89c10d460282053c37b094a12e41ff80871e421be437d87030d9223f400d8d330cca12940bc8d191382028609d85d5150e121c2be817c8023004402d84a509723c8437c86fb0e0635a433286c9016a027c258809d888e25ba02dc35d06f6129425c8f211b2e1be438182831ad21b2405a83a1061e261a008c00301ea12940cb84b907fe3c8437c86fb0e0635a433286c9016a15642ca84370022016c050809f1a32220c09e813b013a038c32a87f101cd0286252837b0036029c1ad80a107420c3c4ea40a7888e156a050c37106f60d6c1d08d9706120a0400b409f888e235202fc37b094a12e40438f210e061b2400d805110fa260c143806701d101461bd828301d500d6253803500a2017c4dc4051806a031425c809f004e01446b18874813f00d401380a1006a129c05340358142209c04f8034818b02840018021013e03145078a0b0c762762062c4a7004e029e7a7802109723c8405386f90ea225044de409f813e02de30f882680bf283c02f80988143129c25c80a1099902b605b80ad023d02d626388030cce165407b40ab86b219ba053c0ef13f1027e0108f4f094e156473a859501aa027c4f989d90206282a04fc4b9002218f437e84ca813312ec35e4021898e029c04c80b50156025401081a48133131c05380c5013e008404a809881ef035400840ef942a))) (q (ReplayFast.packedGroup 6 0x41c030c44900bf129c0304055894e01fa026c6c3128100f601580130016035c253810d006624ba015c00b0056189c01b861f004e36646cf89f7094e0ddc02680a8806f189c490402b8016004c02a8037094e00aa01bc037117212e40398928806f01541bd892909460d7402f84b90776005c01b830f120600f448e405f80aa24a425180d110c5015649083871426128c0364039817e097201bc9210506241a002c3b7065e0d7c04e8495000900be253827e802726ac017801300a201ea017c0130016014448984a712fe12f425384cf0df234bc4e8838b06861ed42e58157042e26d2009c0130c4e26f2009c00b0026244c4de801f11b5004e000800b005e00dc48984a706e606540a380c3097a133c37c897f136a0c5c4e889490716004a01bcd1f00be0a5c34e402f8016129c48984bd099e1be46978077076e055c26a89bc802b129c00a400b801600bc01b89ab000226f401c805111b6124c30f89d1097601cc4e54037805e26ac01b802f00aa01ec4438065000e236c25483390df619947a6897680cb0dac023405580a200de017800b137900be01b806500aa00bc314869f129d00de032802f00aa00dc1b6838f05260ec4192894e806f00dc03c89f1010603541594083928216743ab87510d3626041c48de90106238a032c02f0016277202ac02f0016015406b89dc80ab00bc01b80b9112100de31089f0805f00dc005802f00a200844768087011e284a017c02f00a200da017c03709920e5c0058055064639d4706893104ae001c000829700be00bc07f861b193e3174450816d00c90156005895a809b11145044037801600dc026805501160e3c04f88c48117015403ccf2700010156000803911d9013601b800b009a187c249805480cb112406f810f016d01560058037004e0136026806500aa2282032ca1b009b0dac0008041009a015442a404d80020c841c788fd07923584140809b1162112404540478002010625a8e57009a064a01bc0370c3e124c0134037895200cc060400b801626ac0008627006e002c1bd84a706ba238c68f84b907760a0c4c040378c4e002c04789ea8017000401b800b008200e446d40418016189c02086fb0cca27044e5404189520f4a005c0370016010402380af06f6189c2ad830f018d011e31380af00ca0a0404789ff12ca0c3c0e4804680cb189c1bd833d00ca04e40a085b708f22592020c0010c4e00e402080c51b061b1c37284b900f1031614188ce808312e41ad84a906f601cc1dd82831339002e1cc80270016010406280011a3e23f2062c041018328b4047c4b900e5002e313800a80830e6431580c4801700dc005837304e60002005c37b0016010404788fc80830364468400b86ba010400589a280830a0c254837b008102e602a89f0816f112427a4037806e02dc03389aa816f02dc0338890816f0dec31382870f7a1afc3a886970172001c0338667098e26044f880d5100616546f440378c4e129c01b88990ab626d468e8007130d00de31380b7094e0e6422386c7000e1b9414b805f01a618340fd85d9006e0ce444340378c4e111c1bc830f0e12129c01b850f0d820d7406d8323018221b206dcb6f19ee34040da81e305d216ac316823501c9034e1cc800700be0a5c313830f0c56340c19180db01a6221a06dc627088e1afc3a880b912d5034e1ae8164818f12e400b40c18c4e129c11284468173189c4a040b78c4e129c05b888b01a2269205bc37906ba189c25389ab11220a1c1878225073d02960bd815b014a066413482670d59020614e838104f60bba034c4b300d1012e1c38f068053020450b89ed062200a414089cd06f6125c514402993da016c30f82810bbe0a440148e0d01a60cec0ba81570b2a172c43c899f139a280411986cb0d621a6c34a40298bbe0a441ab805b0c3e0a044cf892b139a00a40bd823300960c741ca80c08097177c148804a81030a544b3404582b60112025c0b9125500961be80b70035004e6978081004a1e6c0f780d50096100c00940b982f602e2062c0f10b7d02e64e6899f13da02e45004081868e0202060c5db0c2e18bc2ca84b701c2192c13b829b033d01761bf86630cca017453440b986f60c2c14e84ed015902de02e86be816b129c26640b38c3e05d2053c0a70d45027631486170ae60272057c5db0f920d7c2a882a703020e544ed40ad86b20dec2cb40a7827e05ca051c36b1e05028631088fc80bf017c52c409d927e16842a8842081330a4c1e4407f81c219d2016c02d003500f605d8291062a07246a4812b046e00f403f81ef1e39025635f808301d5024e1be80b8803f0d6c25484bd06fa133c154801f0f99021e30f882700b5014e31089a2802312f428b40018002035c029801100f718844e840538002035c03d8a27010e001c03d8011000202740838093125e131c02989a28127093c4d140538132014a043c00101ae004403d861f0d3e25aa01fc3410d3e00fa03dc621002100fe1b780bb078e076c5084011807e004400080d7144d00fe00889c7094e00ce2ce83d680231104043803301461294008403380f600fc003800101ae00ca043c07b007e001c4bb407b807e0004043807b1e6a035c00389a28117037c7a3407b810e03b2037c59d125d00fe03780010142244c06b838f098e0acc0d3815f00f6114407885f508ea025466b803f026d) (q (ReplayFast.packedGroup 6 0x19c400f809f067e12640178f27006d00660118015071e027c00f4011800a00c40ab815b00ea005a007c0270022008c00a800706ba0014018830f06f200640078447073a187c140801f1b32178c009833f068202b401581d50392352469280bf1cb9003e00280310d7e34bc0078a35002d003e0028031000e0c3c1bc8023002a021c010802f069a003a00cc023002a001c1ae80050062002c02d8567088e005c36080210cca00bc4e0800e8023009c191801e801b00bc002803101760dd40c6803b001d001600c80151e9e005c008800706fa003400280c9004d006600280270022001c1ab8f4f002e0034012831102ae00d2008cf4f002e003400980d7069e002a006c00500a6187c016801500520034059808d00b50036002861f005a0054014802700a6005c02c804f00b5001601182a7002a0014003800d0c3e016c05986170c5e0e541af80170b2a154424a89db0056139c009400d80ce005c0118015000a001c1ae82a700a60df4006802f002200cc005862b0f6a32ec0b4852300ba004a006c053001a0124005400d86e605fc15383950e4217840068e63060215442b9807103ee006402b82d28067008c00a8005000e0df41db8157054e014c00884c1033500463388d2f093202541b8802a800b0014005801100260dac15380530066005c00e804d005d00ce63c80430056021403e802f1a663c9c7928032804b014c0138029008e005c012804f871a0f2401784ad009e198a012c047002e009c0148007004a015402cc61f1b3d0096003831100a6002c315805b1a060094009404780b238340234059872600a40138053079200bc009808d1c1a12b430f8219001500d6260803480ab018c0074053863a007a027cd2f00a901261a78012808f0004078862b00b633b2021c291003d00de0178321006e026414980bb0682352400f403781ae002c01984af00a600ac1b3803680830294022403d89660d8201dc139009d00e6314800a806f00040b7401d803a008401480cc803b005406b8037005a187c1c7801d1e9e01240238103008608e401c40378082014c2c780f508ae016466a401d802603d415980d5071e131c0d3804106de05fc25f859d04ae21445208097031a064c6ed848f05820ec41da82810c3e0074067803d047200dc067803a80b3110c019405783a201aa02acd9b0025000600088a280530004014405380020512011c001004501260008a02808f00045154043800227ba01ec001132d00ee0008946807300044b4403780022582019c001144900c60008a00805f000447c402d80020242015c001133d009e00089ec803f00044b34017800224aa00ac001115d004e00089cc801f0004514400b800228ba003ca170003000425d80070016003c01380150026011c00340138026001c0058001097626f41bf84a7002d005646d8013894e003c0198001801e001c0058123000228b2003c001001e005400f8013122a12ec00388b3004f12a47a48056800f0054000801f122a12ec0078007002601e44858357062215fc000806c803f0054015891b004e007c1c480150002003c036831f0eaa062c45c40278056005448d801f097600540078007004e01e449040278b3a00c200fc015000224ba00ac015004e004c25e800f005a12a400f402d805a009c46d402d800e009c009800f000200bc01686c70dca003c03284d2805f01e44de4015802a009e007834f0056009c017800113e100be2ba8056804f009c00088fc804f003c1a78026802f0d5c00b4027800e01e40158001004e000450d402793e2003c1c384bd06ae0c44037401f80b2015a00bc00f0225001e000800f000e032c00b401b86ae02c200bc863000f003c003802f002a0184003c887001e0d3c003401580022742003c8b100030004005802b1236003c01580010026001c1bd817b097a007c253835d0126156c2ec839513d615bc00b80150cd61f34372830904ce055c01d8332800f000406b802b13b90006003800f0002006c25480570cda1d3c01b831106c204d41968281057606fc09188470aee090401c899c800f00dc18880071c1a055c00d84a9014d006e00d800f024623da003c037001e009c254801f026a001c02a8862804f00dc00d800f0246014c45a401b801e009c00080bd006e0ac42538123007a38344e5818f1bb60dec024801b00861b1c2bb84b90dca050c212403d801e048c49480370622003c25e837d002d009e01e8037001e01cc1888123001e009c02f4073801e048c455405f86960c9a02ac289120d014e253800f06fa01540078063115500de06b800f0246284a013c8ab05122672008c61f0145003e01b8027006e00440838449006e003c30f8073064a0c64086807b0022017c083400f806e01ec01b8011020e028430f800f1baa0cd40294075871e3baa008c0110c3e1a7c039c00f006f035c008c011005601ca008c627010e00dc02d861f1b3e1b440088a1280e7189c4ee404b84f619c4025406f81c21a62036c06f1225019622289c2809f12ac02740158c4e0052023c36f008d01061b7804080b3198c33288e51a5e1d4403a405588920222015c2b1005500161b585ff000900f668f8000805700ac01e80550026019406b84bd1b3634bc02c86f9088a02d2032c0d700023c9c07084bd070e067433b87590fa612a44a088fc80ab00ac00980d700aa) (ReplayFast.packedGroup 4 0x200ac0028031000e005c0ad838302f6003c14e804b0025000600180010072000c30f80050062001c00b815b070605ec007830d053a25f43da86710ce61abc1b182ed0c5a09c40094003800a00c4003801702b60e0c000800f056200b400a80290982000c017803f1ad9001e0008007005a002400a83490055001e0038629000100260038001003a00bc0bc80050062003c186833b0b9600440408012800f0004003861f005a005434f801e800f002c000801d005e004c4a087550cca12b400740018026003c0038357000a00c4186800d002e0024005805b000203e2006c00f06ae00140188379061a0a7402040098032001c0048287002a021c002803106f2003c186803d0019002600c80050062001c1bc800f061a002400a808700d20032004c00700320e5c0c085ff001e03d401680df0012187c00d86bf0d2e1564002803106f2003c158859509e609f4157823106a60dd4034802e803300140188007001e00ac1418045002e021c00380050062003c015830d01561afc34b8007000a00c4007802b0506011400b8019072e13241bc81050f6237a200cc007000a00c4007828304660d5c186800b00b602ac35f80010215003e013800f0032187c011801509ae007a00cc023002a004400c801706420dac028800b0f6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23938 : (runProg 6 (evenMask 217) (s23938,get4 s23938 0) p23938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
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
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h20 h39 h56 h62 h76 h80 h87 h100 h103 h107 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s23938 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4450 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1018,(R (R (R Z5698 u56 56) u112 112) u120 120),Z1018,Z1018⟩,⟨(R u45 Z1879 45),Z6680,(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z179,(R Z4815 u87 87),Z179,Z179⟩,⟨Z1201,Z6058,Z1201,Z1201⟩,⟨(R u45 Z2302 45),(R (R Z7400 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3493⟩,⟨⟨Z363,(R (R Z5198 u20 20) u100 100),Z363,Z363⟩,⟨Z1409,(R (R Z6300 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u113 Z2519 113),Z7641,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3763⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5439 u56 56) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z6472,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2753,(R (R Z4036 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4538 u56 56) u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,(R (R (R Z5785 u56 56) u100 100) u120 120),Z1034,Z1034⟩,⟨Z1971,(R (R Z6792 u16 16) u80 80),Z1971,Z1971⟩,(R u62 Z3267 62)⟩,⟨⟨Z262,(R (R Z4855 u56 56) u120 120),Z262,Z262⟩,⟨(R u29 Z1266 29),Z6114,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2329,(R (R Z7424 u16 16) u80 80),Z2329,Z2329⟩,Z3545⟩,⟨⟨Z392,(R (R Z5264 u56 56) u120 120),Z392,Z392⟩,⟨(R u124 Z1452 124),(R (R Z6332 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u113 Z2552 113),Z3823⟩,⟨⟨Z767,(R Z5502 u112 112),Z767,Z767⟩,⟨(R Z1629 u16 16),Z6520,(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R (R (R Z2836 u87 87) u103 103) u120 120),Z4203⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4719 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1108,(R (R Z5970 u16 16) u80 80),Z1108,Z1108⟩,⟨(R u39 Z2032 39),(R (R Z6941 u16 16) u80 80),(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z3339⟩,⟨⟨Z290,(R (R Z5081 u20 20) u106 106),Z290,Z290⟩,⟨Z1336,(R (R Z6173 u16 16) u80 80),Z1336,Z1336⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7447 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3615⟩,⟨⟨(R u12 Z472 12),(R (R (R Z5330 u20 20) u87 87) u100 100),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1490 93),Z6382,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2590 49),Z3868⟩,⟨⟨(R Z905 u20 20),(R (R (R Z5546 u87 87) u100 100) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6562,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u62 Z2965 62),(R (R (R Z4298 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4777 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1146,Z6014,Z1146,Z1146⟩,⟨(R u109 (R u107 Z2121 107) 109),(R (R Z7192 u16 16) u80 80),(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z3434⟩,⟨⟨(R u39 Z320 39),(R Z5122 u112 112),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1365,Z6246,Z1365,Z1365⟩,⟨(R u49 Z2500 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3672⟩,⟨⟨(R u107 Z556 107),(R (R Z5385 u20 20) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2652 u20 20) u60 60),Z3983⟩,⟨⟨Z953,(R Z5608 u100 100),Z953,Z953⟩,⟨Z1765,Z6600,Z1765,Z1765⟩,(R u107 Z3044 107),(R Z4374 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4455 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1022,(R (R (R Z5713 u56 56) u100 100) u120 120),Z1022,Z1022⟩,⟨Z1936,Z6696,Z1936,Z1936⟩,(R u62 (R Z3181 u61 61) 62)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4825 u87 87),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1215,Z6078,Z1215,Z1215⟩,⟨(R u109 Z2313 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3500⟩,⟨⟨Z372,(R Z5222 u87 87),Z372,Z372⟩,⟨Z1413,(R (R Z6306 u16 16) u80 80),Z1413,Z1413⟩,⟨(R u49 Z2524 49),Z7665,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3771⟩,⟨⟨(R Z694 u16 16),Z5453,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z6484,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R (R Z2781 u120 120) u126 126),Z4138⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4563 u100 100) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1038,(R (R (R (R Z5843 u56 56) u106 106) u112 112) u120 120),Z1038,Z1038⟩,⟨Z1975,Z6840,Z1975,Z1975⟩,(R u124 Z3297 124)⟩,⟨⟨Z270,Z4875,Z270,Z270⟩,⟨(R u93 Z1286 93),Z6130,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2333 45),(R (R Z7429 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3566⟩,⟨⟨Z402,(R (R (R Z5294 u56 56) u106 106) u120 120),Z402,Z402⟩,⟨(R u29 Z1470 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u113 Z2556 113),Z3843⟩,⟨⟨(R Z774 u80 80),(R (R Z5516 u87 87) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1637,Z6530,Z1637,Z1637⟩,Z2893,(R (R Z4239 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4754 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,Z5980,Z1116,Z1116⟩,⟨(R u39 Z2039 39),(R (R Z7070 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,Z3359⟩,⟨⟨Z294,Z5089,Z294,Z294⟩,⟨Z1347,Z6194,Z1347,Z1347⟩,⟨(R u109 Z2424 109),(R (R Z7453 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3619⟩,⟨⟨Z502,(R (R (R (R Z5336 u20 20) u56 56) u87 87) u120 120),Z502,Z502⟩,⟨(R u93 Z1494 93),Z6397,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2604 113),Z3876⟩,⟨⟨Z920,(R Z5558 u87 87),Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6572,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R (R Z2997 u106 106) u126 126),(R Z4316 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4788 u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1154,Z6022,Z1154,Z1154⟩,⟨(R Z2157 u44 44),(R (R Z7197 u16 16) u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3455⟩,⟨⟨(R Z347 u87 87),(R Z5138 u100 100),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1375,Z6256,Z1375,Z1375⟩,⟨(R u113 Z2506 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3684⟩,⟨⟨(R u12 Z568 12),(R (R Z5411 u20 20) u112 112),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6442,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R (R Z2677 u100 100) u120 120),(R Z3994 u87 87)⟩,⟨⟨(R Z959 u20 20),Z5624,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1819,Z6616,Z1819,Z1819⟩,(R u124 (R u108 Z3086 108) 124),(R (R Z4384 u87 87) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4494 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1026,(R (R Z5733 u106 106) u112 112),Z1026,Z1026⟩,⟨Z1946,Z6766,Z1946,Z1946⟩,(R Z3234 u61 61)⟩,⟨⟨Z218,(R (R Z4834 u56 56) u120 120),Z218,Z218⟩,⟨Z1239,Z6090,Z1239,Z1239⟩,⟨(R u109 Z2317 109),(R (R Z7413 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3527⟩,⟨⟨(R Z379 u16 16),(R (R Z5230 u87 87) u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u12 Z1425 12),(R (R Z6312 u16 16) u80 80),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u49 Z2528 49),Z7747,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3794⟩,⟨⟨(R Z720 u80 80),(R Z5464 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1583 93),Z6494,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2785 u126 126),(R (R Z4175 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4606 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z5894 u16 16) u80 80),Z1042,Z1042⟩,⟨(R u39 Z1984 39),(R (R Z6886 u16 16) u80 80),(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z3319⟩,⟨⟨Z281,(R (R Z4900 u56 56) u120 120),Z281,Z281⟩,⟨Z1307,Z6140,Z1307,Z1307⟩,⟨(R u45 Z2338 45),(R (R Z7435 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3577⟩,⟨⟨(R u1 Z408 1),(R (R Z5313 u20 20) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),(R (R Z6348 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2576 49),Z3852⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5525 u87 87) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z6546,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u113 Z2921 113),(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4758 u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1133,Z5990,Z1133,Z1133⟩,⟨(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R Z7074 u16 16) u80 80),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2077 u100 100) u103 103) u112 112) u120 120)⟩,Z3378⟩,⟨⟨Z298,Z5101,Z298,Z298⟩,⟨Z1354,Z6214,Z1354,Z1354⟩,⟨(R Z2459 u16 16),(R (R Z7460 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,Z3635⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5352 u20 20),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1498 93),Z6410,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u113 Z2614 113),Z3880⟩,⟨⟨Z924,(R (R (R Z5583 u56 56) u87 87) u120 120),Z924,Z924⟩,⟨Z1723,Z6584,Z1723,Z1723⟩,(R (R Z3023 u43 43) u60 60),(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4799 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1161,Z6030,Z1161,Z1161⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z7298 u16 16) u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3462⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R (R Z5150 u100 100) u106 106),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,⟨Z1388,Z6270,Z1388,Z1388⟩,⟨(R u113 Z2511 113),(R (R Z7487 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3710⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5420 u87 87),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1531 93),Z6452,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2719 113),Z4003⟩,⟨⟨Z972,(R (R Z5649 u56 56) u120 120),Z972,Z972⟩,⟨Z1825,Z6660,Z1825,Z1825⟩,(R u124 (R u108 Z3092 108) 124),(R (R (R Z4405 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4515 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1030,(R Z5746 u112 112),Z1030,Z1030⟩,⟨Z1963,(R (R Z6784 u16 16) u80 80),Z1963,Z1963⟩,Z3260⟩,⟨⟨Z244,(R (R Z4845 u56 56) u120 120),Z244,Z244⟩,⟨(R (R Z1252 u87 87) u120 120),Z6106,(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u109 Z2324 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3538⟩,⟨⟨Z385,(R Z5242 u112 112),Z385,Z385⟩,⟨Z1444,(R (R Z6320 u16 16) u80 80),Z1444,Z1444⟩,(R u49 Z2532 49),Z3808⟩,⟨⟨(R Z745 u16 16),(R (R Z5477 u56 56) u120 120),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6502,Z1606,Z1606⟩,(R u39 Z2803 39),Z4194⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4694 u56 56) u112 112) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z5962,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u39 Z1999 39),(R (R Z6935 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z3328⟩,⟨⟨Z286,(R (R Z5069 u56 56) u120 120),Z286,Z286⟩,⟨Z1327,Z6154,Z1327,Z1327⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7442 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3595⟩,⟨⟨Z459,(R (R (R Z5323 u20 20) u56 56) u120 120),Z459,Z459⟩,⟨(R u93 Z1486 93),Z6362,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2586 49),Z3856⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5533 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1657 u80 80),Z6554,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u62 Z2952 62),(R (R Z4274 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4769,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1142,Z5998,Z1142,Z1142⟩,⟨(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),Z7091,(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u100 100) u103 103) u112 112) u120 120)⟩,Z3395⟩,⟨⟨Z306,(R (R Z5110 u87 87) u112 112),Z306,Z306⟩,⟨Z1358,(R (R Z6236 u16 16) u80 80),Z1358,Z1358⟩,⟨(R u49 Z2493 49),(R (R Z7465 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3644⟩,⟨⟨(R u12 Z513 12),(R (R Z5368 u20 20) u112 112),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1502 29),Z6418,(R u29 Z1502 29),(R u29 Z1502 29)⟩,Z2626,Z3885⟩,⟨⟨Z932,Z5599,Z932,Z932⟩,⟨(R (R Z1759 u100 100) u106 106),Z6592,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u124 (R u107 Z3031 107) 124),(R (R Z4354 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z4804,Z141,Z141⟩,⟨Z1170,(R (R Z6044 u16 16) u80 80),Z1170,Z1170⟩,⟨(R u107 Z2235 107),Z7323,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3467⟩,⟨⟨Z356,(R (R (R Z5183 u56 56) u112 112) u120 120),Z356,Z356⟩,⟨Z1403,(R (R Z6293 u16 16) u80 80),Z1403,Z1403⟩,⟨(R u113 Z2515 113),Z7570,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3758⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5430 u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1554 29),Z6460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u62 Z2742 62),Z4016⟩,⟨⟨Z986,Z5662,Z986,Z986⟩,⟨Z1834,Z6672,Z1834,Z1834⟩,(R u124 (R u108 Z3097 108) 124),Z4422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4451 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1019,(R Z5701 u112 112),Z1019,Z1019⟩,⟨(R u109 Z1906 109),Z6690,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z188 u76 76),(R (R Z4816 u87 87) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1203,Z6062,Z1203,Z1203⟩,⟨(R u45 Z2303 45),(R (R Z7401 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3495⟩,⟨⟨Z365,(R (R (R Z5204 u20 20) u56 56) u120 120),Z365,Z365⟩,⟨Z1410,(R (R Z6301 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u113 Z2521 113),Z7642,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3764⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5442,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1565 29),Z6474,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u62 Z2754 62),(R Z4126 u20 20)⟩⟩,⟨⟨⟨Z35,(R (R Z4539 u56 56) u120 120),Z35,Z35⟩,⟨Z1035,(R (R Z5797 u106 106) u112 112),Z1035,Z1035⟩,⟨Z1972,Z6809,Z1972,Z1972⟩,(R u62 Z3268 62)⟩,⟨⟨Z263,(R Z4859 u100 100),Z263,Z263⟩,⟨(R u29 Z1267 29),Z6118,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2330 45),(R (R Z7425 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3546⟩,⟨⟨Z395,(R (R Z5270 u100 100) u106 106),Z395,Z395⟩,⟨(R u124 Z1454 124),(R (R Z6334 u16 16) u80 80),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u113 Z2553 113),Z3830⟩,⟨⟨(R Z771 u80 80),(R (R Z5505 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1630 u16 16),Z6522,(R Z1630 u16 16),(R Z1630 u16 16)⟩,(R (R (R Z2837 u87 87) u103 103) u120 120),Z4206⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4720 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1111,(R (R Z5972 u16 16) u80 80),Z1111,Z1111⟩,⟨(R u39 Z2034 39),(R (R Z6944 u16 16) u80 80),(R u39 Z2034 39),(R u39 Z2034 39)⟩,Z3351⟩,⟨⟨Z291,(R (R Z5083 u20 20) u112 112),Z291,Z291⟩,⟨Z1341,Z6178,Z1341,Z1341⟩,⟨(R u45 Z2398 45),(R (R Z7448 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3616⟩,⟨⟨(R u12 Z475 12),(R (R Z5331 u20 20) u87 87),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1491 93),Z6386,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u49 Z2591 49),Z3873⟩,⟨⟨(R Z906 u20 20),(R (R (R (R Z5547 u56 56) u87 87) u100 100) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6564,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2970 u60 60),(R (R (R Z4300 u20 20) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4780 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1147,Z6016,Z1147,Z1147⟩,⟨(R u109 (R u107 Z2122 107) 109),(R (R Z7193 u16 16) u80 80),(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,Z3451⟩,⟨⟨Z321,(R (R Z5123 u56 56) u120 120),Z321,Z321⟩,⟨Z1368,Z6248,Z1368,Z1368⟩,⟨(R u49 Z2502 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3675⟩,⟨⟨(R u107 Z557 107),(R Z5389 u20 20),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6432,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60),Z3990⟩,⟨⟨Z954,(R (R Z5610 u100 100) u106 106),Z954,Z954⟩,⟨(R Z1789 u43 43),Z6606,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u124 (R u108 Z3081 108) 124),(R Z4378 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4466,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5718 u106 106),Z1023,Z1023⟩,⟨Z1937,(R (R Z6716 u16 16) u80 80),Z1937,Z1937⟩,(R u62 (R Z3182 u61 61) 62)⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4826,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6082,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u109 Z2314 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3501⟩,⟨⟨(R Z374 u16 16),(R Z5224 u87 87),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1414,(R (R Z6308 u16 16) u80 80),Z1414,Z1414⟩,⟨(R u49 Z2525 49),Z7722,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3773⟩,⟨⟨(R Z695 u16 16),(R Z5459 u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z6486,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R (R Z2782 u120 120) u126 126),Z4142⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4576 u56 56) u100 100) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1039,(R (R Z5846 u106 106) u112 112),Z1039,Z1039⟩,⟨Z1976,Z6848,Z1976,Z1976⟩,(R (R (R Z3314 u112 112) u120 120) u126 126)⟩,⟨⟨Z275,(R (R (R Z4885 u56 56) u106 106) u120 120),Z275,Z275⟩,⟨(R u93 Z1287 93),Z6134,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7431 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3572⟩,⟨⟨(R Z403 u80 80),(R (R (R Z5303 u56 56) u112 112) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u29 Z1471 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2557 113),Z3847⟩,⟨⟨Z776,(R (R (R Z5517 u56 56) u87 87) u120 120),Z776,Z776⟩,⟨Z1641,Z6534,Z1641,Z1641⟩,(R u49 Z2895 49),(R (R Z4240 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4755,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z5982,Z1119,Z1119⟩,⟨Z2041,(R (R Z7071 u16 16) u80 80),Z2041,Z2041⟩,Z3361⟩,⟨⟨Z295,Z5093,Z295,Z295⟩,⟨Z1348,Z6198,Z1348,Z1348⟩,⟨(R Z2456 u44 44),(R (R Z7455 u16 16) u80 80),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3620⟩,⟨⟨(R Z506 u76 76),(R (R Z5339 u20 20) u87 87),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1495 93),Z6402,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2605 113),Z3877⟩,⟨⟨Z921,(R (R (R (R Z5568 u56 56) u87 87) u106 106) u120 120),Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2999,Z4318⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4789 u20 20) u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1155,Z6024,Z1155,Z1155⟩,⟨(R Z2158 u44 44),(R (R Z7200 u16 16) u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3456⟩,⟨⟨(R Z348 u103 103),(R Z5141 u106 106),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1380,Z6258,Z1380,Z1380⟩,⟨(R u113 Z2507 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3688⟩,⟨⟨(R u12 Z573 12),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1527 93),Z6444,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u49 Z2682 49),(R Z3996 u87 87)⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5634 u56 56) u106 106) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,Z6620,Z1821,Z1821⟩,(R u124 Z3089 124),(R Z4385 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4498 u56 56) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,(R (R (R Z5734 u56 56) u106 106) u120 120),Z1027,Z1027⟩,⟨Z1948,Z6770,Z1948,Z1948⟩,(R Z3235 u61 61)⟩,⟨⟨(R u65 Z221 65),Z4837,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,Z6092,Z1241,Z1241⟩,⟨(R u109 Z2320 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3531⟩,⟨⟨Z380,(R (R (R Z5231 u56 56) u87 87) u120 120),Z380,Z380⟩,⟨Z1440,(R (R Z6314 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u49 Z2529 49),Z7770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3797⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5469 u56 56) u100 100) u120 120),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1591 93),Z6496,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2786 u120 120) u126 126),(R (R Z4176 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4608 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1044 29),Z5954,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1987 39),(R (R Z6932 u16 16) u80 80),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z3320⟩,⟨⟨Z282,(R Z5059 u87 87),Z282,Z282⟩,⟨Z1321,Z6146,Z1321,Z1321⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7436 u16 16) u80 80),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3589⟩,⟨⟨(R u65 Z434 65),(R (R Z5317 u20 20) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u29 Z1483 29) u61 61),Z6350,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u49 Z2577 49),Z3853⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5527 u87 87) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1654,Z6548,Z1654,Z1654⟩,(R u113 Z2933 113),(R (R Z4258 u20 20) u87 87)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4761 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1134,Z5992,Z1134,Z1134⟩,⟨(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R Z7076 u16 16) u80 80),(R (R (R Z2078 u100 100) u103 103) u112 112),(R (R (R Z2078 u100 100) u103 103) u112 112)⟩,Z3382⟩,⟨⟨Z299,(R Z5102 u87 87),Z299,Z299⟩,⟨Z1355,Z6218,Z1355,Z1355⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7462 u16 16) u80 80),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3639⟩,⟨⟨(R Z510 u106 106),(R (R Z5353 u20 20) u100 100),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1499 93),Z6412,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2615 113),Z3881⟩,⟨⟨Z926,(R Z5593 u112 112),Z926,Z926⟩,⟨Z1735,Z6586,Z1735,Z1735⟩,(R (R Z3024 u43 43) u60 60),Z4334⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4800,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1165,Z6034,Z1165,Z1165⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z7299 u16 16) u80 80),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3463⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z5164,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,⟨Z1391,Z6272,Z1391,Z1391⟩,⟨(R u113 Z2512 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5422 u87 87),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1532 93),Z6454,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2720 113),Z4007⟩,⟨⟨(R Z983 u87 87),Z5654,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1828,Z6662,Z1828,Z1828⟩,(R u124 (R u108 Z3094 108) 124),(R (R (R Z4406 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4516 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5749 u56 56) u120 120),Z1031,Z1031⟩,⟨Z1965,(R (R Z6785 u16 16) u80 80),Z1965,Z1965⟩,Z3261⟩,⟨⟨Z247,(R Z4849 u100 100),Z247,Z247⟩,⟨Z1254,Z6108,Z1254,Z1254⟩,⟨(R u109 Z2325 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3540⟩,⟨⟨Z386,(R (R Z5243 u56 56) u120 120),Z386,Z386⟩,⟨(R u124 Z1446 124),(R (R Z6326 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u113 Z2549 113),Z3811⟩,⟨⟨(R Z747 u16 16),Z5480,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1624,Z6512,Z1624,Z1624⟩,Z2805,Z4196⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4695 u56 56) u112 112) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,Z5964,Z1095,Z1095⟩,⟨(R u39 Z2001 39),(R (R Z6936 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z3331⟩,⟨⟨Z287,(R (R Z5074 u20 20) u87 87),Z287,Z287⟩,⟨Z1328,Z6156,Z1328,Z1328⟩,⟨(R u45 Z2385 45),(R (R Z7443 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3596⟩,⟨⟨(R u12 Z460 12),(R (R Z5327 u20 20) u87 87),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1487 93),Z6366,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2587 49),Z3857⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5537 u87 87) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1658 u80 80),Z6556,(R Z1658 u80 80),(R Z1658 u80 80)⟩,Z2956,(R (R Z4275 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4771,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1143,Z6008,Z1143,Z1143⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R Z7188 u16 16) u80 80),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,Z3397⟩,⟨⟨Z308,(R (R (R Z5111 u56 56) u87 87) u120 120),Z308,Z308⟩,⟨Z1359,Z6238,Z1359,Z1359⟩,⟨(R u49 Z2495 49),(R (R Z7466 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3649⟩,⟨⟨(R u12 Z518 12),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1503 29),Z6420,(R u29 Z1503 29),(R u29 Z1503 29)⟩,Z2628,Z3886⟩,⟨⟨Z933,(R Z5603 u112 112),Z933,Z933⟩,⟨(R (R Z1760 u100 100) u106 106),Z6594,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u124 Z3032 124),(R (R Z4356 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4809 u56 56) u120 120),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1171,Z6046,Z1171,Z1171⟩,⟨(R u107 Z2241 107),Z7331,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3488⟩,⟨⟨Z357,(R Z5186 u112 112),Z357,Z357⟩,⟨Z1406,(R (R Z6294 u16 16) u80 80),Z1406,Z1406⟩,⟨(R u113 Z2516 113),Z7577,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3759⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5434,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1555 29),Z6462,(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2744,(R Z4023 u106 106)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5668 u56 56) u100 100) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1837,Z6674,Z1837,Z1837⟩,(R u124 (R u108 Z3098 108) 124),Z4427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4452 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1020,(R (R Z5704 u56 56) u120 120),Z1020,Z1020⟩,⟨(R Z1920 u103 103),Z6692,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u62 Z3169 62)⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z4817 u87 87),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1204,Z6066,Z1204,Z1204⟩,⟨(R u45 Z2305 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3496⟩,⟨⟨Z366,(R Z5208 u87 87),Z366,Z366⟩,⟨Z1411,(R (R Z6302 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2522,Z7662,Z2522,Z2522⟩,Z3765⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5449 u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1566 29),Z6478,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R Z2757 u56 56),Z4130⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4540 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,(R (R (R Z5807 u56 56) u112 112) u120 120),Z1036,Z1036⟩,⟨Z1973,Z6821,Z1973,Z1973⟩,Z3274⟩,⟨⟨Z267,(R (R (R Z4864 u56 56) u100 100) u120 120),Z267,Z267⟩,⟨Z1278,Z6122,Z1278,Z1278⟩,⟨(R u45 Z2331 45),(R (R Z7426 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3547⟩,⟨⟨Z398,(R Z5276 u100 100),Z398,Z398⟩,⟨(R u124 Z1457 124),(R (R Z6336 u16 16) u80 80),(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2554 113),Z3841⟩,⟨⟨(R Z772 u80 80),(R Z5509 u87 87),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1631 u16 16),Z6524,(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R (R (R Z2838 u87 87) u103 103) u120 120),(R Z4215 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4751,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5974,Z1113,Z1113⟩,⟨(R u39 Z2035 39),(R (R Z6945 u16 16) u80 80),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z3352⟩,⟨⟨Z292,(R (R (R Z5084 u20 20) u56 56) u120 120),Z292,Z292⟩,⟨Z1344,Z6182,Z1344,Z1344⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3617⟩,⟨⟨Z478,(R (R (R Z5333 u20 20) u87 87) u106 106),Z478,Z478⟩,⟨(R u93 Z1492 93),Z6390,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2602 113),Z3874⟩,⟨⟨(R Z907 u20 20),(R (R Z5552 u87 87) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6568,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u124 Z2976 124),(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4785 u20 20) u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,Z6018,Z1149,Z1149⟩,⟨Z2153,(R (R Z7194 u16 16) u80 80),Z2153,Z2153⟩,Z3452⟩,⟨⟨Z328,(R Z5133 u112 112),Z328,Z328⟩,⟨Z1369,Z6252,Z1369,Z1369⟩,⟨(R u49 Z2503 49),(R (R Z7478 u16 16) u80 80),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3677⟩,⟨⟨(R Z559 u76 76),(R (R (R (R Z5399 u20 20) u56 56) u106 106) u120 120),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1508 29),Z6434,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R (R (R Z2654 u20 20) u56 56) u60 60),Z3991⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5613 u56 56) u100 100) u120 120),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u107 Z1811 107),Z6610,(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R u124 Z3082 124),(R Z4380 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4478,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1024,(R (R Z5721 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1940,(R (R Z6733 u16 16) u80 80),Z1940,Z1940⟩,Z3211⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4827,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1227 u20 20) u56 56),Z6086,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨(R u109 Z2315 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3505⟩,⟨⟨(R Z377 u16 16),(R Z5226 u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u12 Z1416 12),(R (R Z6309 u16 16) u80 80),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2526 49),Z7733,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3774⟩,⟨⟨(R Z718 u80 80),(R (R Z5460 u56 56) u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1580 93),Z6488,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2783 u120 120),(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4588 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1040,(R (R (R Z5849 u56 56) u106 106) u120 120),Z1040,Z1040⟩,⟨(R u39 Z1980 39),Z6857,(R u39 Z1980 39),(R u39 Z1980 39)⟩,Z3317⟩,⟨⟨Z276,(R Z4888 u106 106),Z276,Z276⟩,⟨(R u93 Z1292 93),Z6136,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2336 45),(R (R Z7432 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3574⟩,⟨⟨(R Z404 u80 80),(R Z5306 u112 112),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u113 Z2558 113),Z3848⟩,⟨⟨Z830,(R Z5520 u87 87),Z830,Z830⟩,⟨Z1643,Z6536,Z1643,Z1643⟩,(R u49 Z2901 49),Z4250⟩⟩,⟨⟨⟨Z88,Z4756,Z88,Z88⟩,⟨Z1122,Z5986,Z1122,Z1122⟩,⟨Z2045,(R (R Z7072 u16 16) u80 80),Z2045,Z2045⟩,Z3373⟩,⟨⟨Z296,(R Z5097 u112 112),Z296,Z296⟩,⟨Z1350,Z6202,Z1350,Z1350⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z7458 u16 16) u80 80),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3632⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5345 u20 20) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1496 93),Z6404,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2612 113),Z3878⟩,⟨⟨Z922,(R (R (R (R Z5577 u56 56) u87 87) u112 112) u120 120),Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6580,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z3020 u43 43) u60 60),Z4319⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4795 u20 20) u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z6026,Z1158,Z1158⟩,⟨(R Z2159 u44 44),(R (R Z7201 u16 16) u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3458⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R (R Z5144 u56 56) u120 120),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,⟨Z1381,Z6260,Z1381,Z1381⟩,⟨(R u113 Z2509 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3697⟩,⟨⟨(R u12 Z579 12),(R Z5418 u87 87),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1528 93),Z6445,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R Z2705 u61 61),Z3999⟩,⟨⟨Z962,(R (R (R Z5643 u56 56) u112 112) u120 120),Z962,Z962⟩,⟨Z1822,Z6654,Z1822,Z1822⟩,(R u124 (R u108 Z3090 108) 124),(R Z4388 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4500 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1028,(R Z5737 u106 106),Z1028,Z1028⟩,⟨Z1954,(R (R Z6781 u16 16) u80 80),Z1954,Z1954⟩,Z3258⟩,⟨⟨(R u65 Z227 65),Z4838,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1244,Z6094,Z1244,Z1244⟩,⟨(R u109 Z2321 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3533⟩,⟨⟨Z382,(R Z5234 u87 87),Z382,Z382⟩,⟨Z1441,(R (R Z6316 u16 16) u80 80),Z1441,Z1441⟩,⟨(R u49 Z2530 49),Z7814,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3799⟩,⟨⟨Z722,(R Z5474 u106 106),Z722,Z722⟩,⟨(R u93 Z1592 93),Z6498,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2787,Z4188⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4659 u56 56) u106 106) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1057 29),Z5958,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z1996 39),(R (R Z6933 u16 16) u80 80),(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3325⟩,⟨⟨Z284,(R Z5066 u106 106),Z284,Z284⟩,⟨Z1322,Z6148,Z1322,Z1322⟩,⟨(R u109 Z2364 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3591⟩,⟨⟨(R u65 Z446 65),(R Z5318 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1484 93),Z6354,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2578 49),Z3854⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5528 u56 56) u87 87) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1655 u80 80),Z6550,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2942,(R (R Z4260 u20 20) u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4764 u56 56) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,Z5994,Z1137,Z1137⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R Z7077 u16 16) u80 80),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3384⟩,⟨⟨Z300,(R Z5103 u87 87),Z300,Z300⟩,⟨Z1356,Z6220,Z1356,Z1356⟩,⟨(R (R Z2461 u16 16) u44 44),(R (R Z7463 u16 16) u80 80),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,Z3641⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z5359 u20 20) u56 56) u120 120),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1500,Z6414,Z1500,Z1500⟩,(R u113 Z2616 113),Z3882⟩,⟨⟨Z927,(R (R Z5594 u56 56) u120 120),Z927,Z927⟩,⟨Z1736,Z6588,Z1736,Z1736⟩,(R u124 Z3026 124),Z4336⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4802,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,Z6038,Z1167,Z1167⟩,⟨(R u108 (R u107 Z2224 107) 108),(R (R Z7305 u16 16) u80 80),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,Z3464⟩,⟨⟨Z353,(R (R Z5173 u106 106) u112 112),Z353,Z353⟩,⟨Z1394,Z6280,Z1394,Z1394⟩,⟨(R u113 Z2513 113),Z7521,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z5426 u87 87) u112 112),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1534 93),Z6456,(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2731,(R Z4010 u100 100)⟩,⟨⟨(R Z984 u87 87),(R Z5658 u112 112),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1830,Z6666,Z1830,Z1830⟩,(R u124 (R u108 Z3095 108) 124),(R (R (R Z4408 u56 56) u87 87) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4527 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,(R (R (R Z5757 u56 56) u100 100) u120 120),Z1032,Z1032⟩,⟨Z1966,(R (R Z6787 u16 16) u80 80),Z1966,Z1966⟩,Z3263⟩,⟨⟨Z256,Z4850,Z256,Z256⟩,⟨(R u29 Z1255 29),(R (R Z6110 u16 16) u80 80),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2326 109),(R (R Z7422 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3542⟩,⟨⟨Z389,(R (R Z5254 u56 56) u120 120),Z389,Z389⟩,⟨(R u124 Z1448 124),(R (R Z6328 u16 16) u80 80),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u113 Z2550 113),Z3813⟩,⟨⟨(R Z748 u16 16),(R (R (R Z5490 u56 56) u106 106) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1627 u16 16),Z6516,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u39 Z2807 39),(R Z4198 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4696 u56 56) u112 112) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,Z5966,Z1102,Z1102⟩,⟨Z2030,(R (R Z6938 u16 16) u80 80),Z2030,Z2030⟩,Z3335⟩,⟨⟨Z288,(R Z5075 u20 20),Z288,Z288⟩,⟨Z1330,Z6158,Z1330,Z1330⟩,⟨(R u45 Z2386 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3613⟩,⟨⟨(R u12 Z470 12),(R (R Z5328 u20 20) u87 87),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u93 Z1488 93),Z6368,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2588 49),Z3861⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5538 u56 56) u87 87) u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,Z6558,Z1659,Z1659⟩,(R u62 Z2963 62),(R (R Z4276 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4772,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1144,Z6010,Z1144,Z1144⟩,⟨(R u45 Z2089 45),(R (R Z7190 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z3399⟩,⟨⟨(R u39 Z309 39),(R Z5114 u87 87),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1360,Z6242,Z1360,Z1360⟩,⟨(R u49 Z2496 49),(R (R Z7467 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3651⟩,⟨⟨Z524,(R (R Z5373 u20 20) u100 100),Z524,Z524⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6426,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3927⟩,⟨⟨Z934,(R (R Z5604 u56 56) u120 120),Z934,Z934⟩,⟨(R Z1761 u100 100),Z6596,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u124 (R u107 Z3035 107) 124),Z4366⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4812,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1172,Z6050,Z1172,Z1172⟩,⟨(R u45 Z2297 45),Z7342,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3489⟩,⟨⟨Z359,(R (R Z5189 u56 56) u120 120),Z359,Z359⟩,⟨Z1407,(R (R Z6296 u16 16) u80 80),Z1407,Z1407⟩,⟨(R u113 Z2517 113),Z7587,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3761⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5436 u106 106),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1556 29),Z6464,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u62 Z2751 62),(R Z4032 u112 112)⟩,⟨⟨Z1016,(R (R Z5676 u56 56) u120 120),Z1016,Z1016⟩,⟨(R Z1840 u44 44),Z6676,(R Z1840 u44 44),(R Z1840 u44 44)⟩,(R u124 Z3100 124),(R Z4442 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4454 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1021,(R (R Z5710 u100 100) u106 106),Z1021,Z1021⟩,⟨Z1924,Z6694,Z1924,Z1924⟩,(R u62 (R Z3180 u61 61) 62)⟩,⟨⟨(R Z190 u100 100),(R (R (R Z4822 u56 56) u87 87) u120 120),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1209,Z6070,Z1209,Z1209⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z7403 u16 16) u80 80),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3498⟩,⟨⟨Z369,(R (R Z5218 u56 56) u120 120),Z369,Z369⟩,⟨Z1412,(R (R Z6304 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u49 Z2523 49),Z7664,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3767⟩,⟨⟨Z671,(R (R Z5450 u56 56) u120 120),Z671,Z671⟩,⟨(R u29 Z1567 29),Z6482,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2770,(R Z4136 u87 87)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4556 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1037,(R (R Z5813 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1974,Z6838,Z1974,Z1974⟩,(R u62 Z3280 62)⟩,⟨⟨Z268,(R (R Z4872 u56 56) u120 120),Z268,Z268⟩,⟨(R u93 Z1281 93),Z6126,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z7428 u16 16) u80 80),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3555⟩,⟨⟨(R Z400 u80 80),(R (R Z5281 u56 56) u120 120),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z6340 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2555 113),Z3842⟩,⟨⟨(R Z773 u80 80),(R Z5512 u87 87),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1632 u16 16),Z6528,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R (R Z2839 u87 87) u103 103),(R (R Z4238 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4753,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨(R u39 Z2037 39),Z6951,(R u39 Z2037 39),(R u39 Z2037 39)⟩,Z3357⟩,⟨⟨Z293,(R Z5088 u87 87),Z293,Z293⟩,⟨Z1345,Z6192,Z1345,Z1345⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z7452 u16 16) u80 80),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3618⟩,⟨⟨Z491,(R (R (R Z5335 u20 20) u87 87) u112 112),Z491,Z491⟩,⟨(R u93 Z1493 93),Z6394,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2603 113),Z3875⟩,⟨⟨Z908,(R (R (R Z5555 u56 56) u87 87) u120 120),Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6570,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u124 Z2987 124),(R Z4314 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4787 u20 20),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1151,Z6020,Z1151,Z1151⟩,⟨Z2156,(R (R Z7196 u16 16) u80 80),Z2156,Z2156⟩,Z3454⟩,⟨⟨Z331,(R (R Z5134 u56 56) u120 120),Z331,Z331⟩,⟨Z1370,Z6254,Z1370,Z1370⟩,⟨(R u49 Z2505 49),(R (R Z7480 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩,⟨⟨(R u12 Z567 12),(R (R (R (R Z5408 u20 20) u56 56) u112 112) u120 120),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6438,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u124 Z2663 124),(R Z3993 u87 87)⟩,⟨⟨(R Z958 u20 20),(R (R Z5621 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6614,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u124 (R u108 Z3084 108) 124),(R (R Z4382 u87 87) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4479,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1025,Z5724,Z1025,Z1025⟩,⟨Z1943,(R (R Z6749 u16 16) u80 80),Z1943,Z1943⟩,(R Z3233 u61 61)⟩,⟨⟨(R u1 Z195 1),(R Z4831 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1238,Z6088,Z1238,Z1238⟩,⟨(R u109 Z2316 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3506⟩,⟨⟨(R Z378 u16 16),(R (R Z5228 u87 87) u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u12 Z1419 12),(R (R Z6310 u16 16) u80 80),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u49 Z2527 49),Z7742,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3793⟩,⟨⟨(R Z719 u80 80),Z5463,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1582 93),Z6489,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2784 u120 120) u126 126),(R (R Z4174 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4604 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R (R (R Z5865 u56 56) u112 112) u120 120),Z1041,Z1041⟩,⟨(R u39 Z1983 39),Z6862,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z3318⟩,⟨⟨Z277,(R (R (R Z4894 u56 56) u112 112) u120 120),Z277,Z277⟩,⟨Z1304,Z6138,Z1304,Z1304⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7433 u16 16) u80 80),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3575⟩,⟨⟨(R Z405 u80 80),(R (R Z5309 u56 56) u120 120),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z6346 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,Z2575,Z3850⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5523 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,Z6538,Z1650,Z1650⟩,(R Z2916 u61 61),(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4757,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1132,Z5988,Z1132,Z1132⟩,⟨Z2048,(R (R Z7073 u16 16) u80 80),Z2048,Z2048⟩,Z3375⟩,⟨⟨Z297,(R (R Z5098 u56 56) u120 120),Z297,Z297⟩,⟨Z1353,Z6210,Z1353,Z1353⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7459 u16 16) u80 80),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3633⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z5348 u20 20) u56 56) u120 120),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1497 93),Z6408,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2613 113),Z3879⟩,⟨⟨Z923,(R (R Z5580 u87 87) u112 112),Z923,Z923⟩,⟨Z1712,Z6582,Z1712,Z1712⟩,(R (R Z3022 u43 43) u60 60),Z4322⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4798 u20 20),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1160,Z6028,Z1160,Z1160⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z7296 u16 16) u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3460⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z5148 u100 100),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,⟨Z1383,Z6262,Z1383,Z1383⟩,⟨(R u113 Z2510 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3708⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z5419 u87 87),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1529 93),Z6449,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R u113 Z2708 113),Z4002⟩,⟨⟨Z970,(R Z5646 u112 112),Z970,Z970⟩,⟨Z1824,Z6658,Z1824,Z1824⟩,(R u124 Z3091 124),(R (R Z4402 u87 87) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4510,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1029,(R (R (R Z5743 u56 56) u112 112) u120 120),Z1029,Z1029⟩,⟨Z1962,(R (R Z6783 u16 16) u80 80),Z1962,Z1962⟩,Z3259⟩,⟨⟨(R u65 Z232 65),(R Z4842 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1251 u87 87) u120 120),Z6102,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 Z2323 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3536⟩,⟨⟨Z383,(R Z5237 u100 100),Z383,Z383⟩,⟨(R u124 Z1443 124),(R (R Z6318 u16 16) u80 80),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2531 49),Z3800⟩,⟨⟨Z724,(R Z5476 u112 112),Z724,Z724⟩,⟨(R u93 Z1595 93),Z6500,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2802,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4693 u56 56) u112 112) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z5960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z1998 39),(R (R Z6934 u16 16) u80 80),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z3326⟩,⟨⟨Z285,(R Z5068 u112 112),Z285,Z285⟩,⟨Z1323,Z6150,Z1323,Z1323⟩,⟨Z2382,(R (R Z7439 u16 16) u80 80),Z2382,Z2382⟩,Z3594⟩,⟨⟨Z455,(R (R Z5320 u20 20) u106 106),Z455,Z455⟩,⟨(R u93 Z1485 93),Z6358,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2579 49),Z3855⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5531 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1656 u80 80),Z6552,(R Z1656 u80 80),(R Z1656 u80 80)⟩,Z2946,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4768 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1140,Z5996,Z1140,Z1140⟩,⟨(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R Z7080 u16 16) u80 80),(R (R (R Z2080 u103 103) u112 112) u120 120),(R (R (R Z2080 u103 103) u112 112) u120 120)⟩,Z3393⟩,⟨⟨Z303,(R Z5106 u87 87),Z303,Z303⟩,⟨Z1357,Z6222,Z1357,Z1357⟩,⟨(R u49 Z2490 49),(R (R Z7464 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3642⟩,⟨⟨Z512,(R (R Z5363 u20 20) u100 100),Z512,Z512⟩,⟨(R u29 Z1501 29),Z6416,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2617 113),Z3884⟩,⟨⟨Z930,Z5597,Z930,Z930⟩,⟨Z1737,Z6590,Z1737,Z1737⟩,(R u124 (R u107 Z3028 107) 124),(R Z4350 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4803 u100 100),Z139,Z139⟩,⟨Z1169,(R (R Z6042 u16 16) u80 80),Z1169,Z1169⟩,⟨(R u108 (R u107 Z2225 107) 108),(R (R Z7306 u16 16) u80 80),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3465⟩,⟨⟨Z354,(R (R (R Z5174 u56 56) u106 106) u120 120),Z354,Z354⟩,⟨Z1400,Z6288,Z1400,Z1400⟩,⟨(R u113 Z2514 113),Z7567,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩,⟨⟨Z618,(R (R (R Z5427 u56 56) u87 87) u120 120),Z618,Z618⟩,⟨Z1553,Z6458,Z1553,Z1553⟩,Z2734,(R Z4012 u100 100)⟩,⟨⟨(R Z985 u87 87),(R (R Z5659 u56 56) u120 120),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1831,Z6668,Z1831,Z1831⟩,(R u124 Z3096 124),(R Z4418 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4535 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1033,(R (R (R (R Z5779 u56 56) u100 100) u112 112) u120 120),Z1033,Z1033⟩,⟨Z1969,(R (R Z6791 u16 16) u80 80),Z1969,Z1969⟩,Z3264⟩,⟨⟨Z261,(R Z4852 u106 106),Z261,Z261⟩,⟨(R u29 Z1261 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2328 109),(R (R Z7423 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3543⟩,⟨⟨Z391,(R Z5263 u112 112),Z391,Z391⟩,⟨Z1450,(R (R Z6330 u16 16) u80 80),Z1450,Z1450⟩,(R u113 Z2551 113),Z3816⟩,⟨⟨Z750,(R (R (R Z5499 u56 56) u112 112) u120 120),Z750,Z750⟩,⟨Z1628,Z6518,Z1628,Z1628⟩,(R (R Z2834 u103 103) u120 120),Z4202⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4718 u56 56) u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1107,Z5968,Z1107,Z1107⟩,⟨(R u39 Z2031 39),(R (R Z6940 u16 16) u80 80),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z3337⟩,⟨⟨Z289,(R Z5079 u20 20),Z289,Z289⟩,⟨Z1335,Z6162,Z1335,Z1335⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7445 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3614⟩,⟨⟨(R u12 Z471 12),(R (R Z5329 u20 20) u87 87),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1489 93),Z6378,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2589 49),Z3866⟩,⟨⟨Z883,(R Z5541 u87 87),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6560,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u62 Z2964 62),(R (R Z4294 u20 20) u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4774 u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1145,Z6012,Z1145,Z1145⟩,⟨(R Z2107 u43 43),(R (R Z7191 u16 16) u80 80),(R Z2107 u43 43),(R Z2107 u43 43)⟩,Z3433⟩,⟨⟨(R u39 Z310 39),(R Z5117 u100 100),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1362,Z6244,Z1362,Z1362⟩,⟨(R u49 Z2497 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3656⟩,⟨⟨(R u107 Z551 107),(R (R (R (R Z5378 u20 20) u56 56) u100 100) u120 120),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1505 29),Z6428,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R (R Z2651 u20 20) u56 56),(R Z3954 u112 112)⟩,⟨⟨Z936,Z5607,Z936,Z936⟩,⟨(R (R Z1762 u100 100) u106 106),Z6598,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z3038,(R Z4370 u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4814 u87 87),Z173,Z173⟩,⟨Z1173,Z6054,Z1173,Z1173⟩,⟨(R u45 Z2299 45),(R (R Z7399 u16 16) u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3491⟩,⟨⟨Z360,(R (R Z5194 u20 20) u87 87),Z360,Z360⟩,⟨Z1408,(R (R Z6298 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u113 Z2518 113),Z7635,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3762⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5438 u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1557 29),Z6470,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u62 Z2752 62),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z1017,(R (R (R Z5689 u56 56) u106 106) u120 120),Z1017,Z1017⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6678,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4449 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23938 ok23938)
