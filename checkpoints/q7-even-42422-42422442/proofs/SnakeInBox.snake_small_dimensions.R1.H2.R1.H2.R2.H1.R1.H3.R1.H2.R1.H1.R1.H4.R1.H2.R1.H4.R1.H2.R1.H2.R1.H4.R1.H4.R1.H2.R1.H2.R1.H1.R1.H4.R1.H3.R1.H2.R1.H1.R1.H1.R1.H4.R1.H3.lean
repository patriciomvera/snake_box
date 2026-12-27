import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s15920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129752774836272) (lf 57349) (lf 57349)) (node (lf 35737416622121) (lf 972878680487821360) (lf 35737416622121) (lf 35737416622121)) (lf 1908965) (lf 864778000074801176)) (node (node (lf 1006739467) (lf 1130534363923857512) (lf 1006739467) (lf 1006739467)) (lf 4362592303) (lf 17248985273) (lf 698140414741495816)) (node (node (lf 13745439023113) (lf 7969885229540465754124) (lf 13745439023113) (lf 13745439023113)) (lf 114912724033677) (lf 3211569) (lf 828747553117241358)) (node (node (lf 22542605918217) (lf 108863999754296) (lf 22542605918217) (lf 22542605918217)) (lf 141302345474257) (lf 878296496611885096) (lf 16846094424))) (node (node (node (lf 7158066364012550996100) (lf 891820488761327684) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025317) (lf 7674728341350577111096) (lf 134702591025317) (lf 134702591025317)) (lf 17114718443) (lf 1144019868669444120)) (node (node (lf 10671480971) (lf 7231799291609604079624) (lf 10671480971) (lf 10671480971)) (lf 581699) (lf 1153061709118619886) (lf 1130517864806744072)) (node (node (lf 828746454143238280) (lf 9932505108) (lf 828746454143238280) (lf 828746454143238280)) (lf 14430150867) (lf 3228009) (lf 1130493676355878932)) (node (node (lf 57727649128457) (lf 127557308317776) (lf 57727649128457) (lf 57727649128457)) (lf 1925315) (lf 11544059948) (lf 1130504672546062372))) (node (node (node (lf 11074117765) (lf 1130517868967493702) (lf 11074117765) (lf 11074117765)) (node (lf 12953526441) (lf 9445705851019532632132) (lf 12953526441) (lf 12953526441)) (lf 140753462165712) (lf 963864889531924520)) (node (node (lf 14161191059) (lf 6789140484234552836104) (lf 14161191059) (lf 14161191059)) (lf 117661100425350) (lf 3219847) (lf 738675560435449868)) (node (node (lf 319523) (lf 738672805482364950) (lf 319523) (lf 319523)) (lf 135804250415303) (lf 3342711) (lf 10403102742)) (node (node (lf 3154485291) (lf 828752495148138532) (lf 3154485291) (lf 3154485291)) (lf 15638241477) (lf 918841538044854318) (lf 1153011674963247140))) (node (node (node (lf 11208302727) (lf 1130531063778312272) (lf 11208302727) (lf 11208302727)) (node (lf 2056363) (lf 9445831973799331790956) (lf 2056363) (lf 2056363)) (lf 17114783987) (lf 7084360467899201519662)) (node (node (lf 117110136316053) (lf 9445624753240890982408) (lf 117110136316053) (lf 117110136316053)) (lf 5436383241) (lf 3490077) (lf 1130531059214909452)) (node (node (lf 8412526037914533249156) (lf 11140464678) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 15101272217) (lf 123156242300952) (lf 1130538756467507222)) (node (node (lf 1062952877763625100) (lf 828753594659766310) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 7986798631) (lf 2080931) (lf 1130534359494672422)))) (node (node (node (node (lf 1106053) (lf 134150821412912) (lf 1106053) (lf 1106053)) (node (lf 1369129474381414440) (lf 936856480001851440) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 7449976939) (lf 1144006674529714200)) (node (node (lf 42333143932939) (lf 1130537662727225452) (lf 42333143932939) (lf 42333143932939)) (lf 17114325167) (lf 17248887001) (lf 1130493675550572552)) (node (node (lf 31337759285257) (lf 8707836057283482812428) (lf 31337759285257) (lf 31337759285257)) (lf 8117504253868195217548) (lf 3277113) (lf 1130512367651176462)) (node (node (lf 57727649128487) (lf 140749837434936) (lf 57727649128487) (lf 57727649128487)) (lf 140752589652184) (lf 810740302842593320) (lf 16846258284))) (node (node (node (lf 2483101701) (lf 972885282054144068) (lf 2483101701) (lf 2483101701)) (node (lf 9002857885867424759972) (lf 7674737348549831868472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 16040960233) (lf 6420223628153316507676)) (node (node (lf 9597722761) (lf 90169080578056) (lf 9597722761) (lf 9597722761)) (lf 1728707) (lf 2105473) (lf 1130531058946473992)) (node (node (lf 1269907) (lf 140747421515796) (lf 1269907) (lf 1269907)) (lf 64327403610181) (lf 3244397) (lf 882790749048438804)) (node (node (lf 128105521160359) (lf 140751984918616) (lf 128105521160359) (lf 128105521160359)) (lf 8929278100447367282850) (lf 918828892922937388) (lf 1130512369127571492))) (node (node (node (lf 13221798021) (lf 1130531063107223622) (lf 13221798021) (lf 13221798021)) (node (lf 1564861) (lf 9445705852119044259910) (lf 1564861) (lf 1564861)) (lf 16577880275) (lf 963865989043568680)) (node (node (lf 15944596496403) (lf 6789149491433807593480) (lf 15944596496403) (lf 15944596496403)) (lf 5436399685) (lf 3514795) (lf 85221546786828)) (node (node (lf 1466531) (lf 8560226081394077073430) (lf 1466531) (lf 1466531)) (lf 1108004270019068102) (lf 3391869) (lf 1130494776001740822)) (node (node (lf 1417261) (lf 8560118002699601379364) (lf 1417261) (lf 1417261)) (lf 15906676901) (lf 139649654218798) (lf 1130504672680280102))) (node (node (node (lf 13355835527) (lf 1130534362313244752) (lf 13355835527) (lf 13355835527)) (lf 4362575901) (lf 16577781975) (lf 1835222)) (node (node (lf 7822230220957885309074) (lf 9445804897225986129928) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7047159889) (lf 3227941) (lf 1130534357749841932)) (node (node (lf 88859811084653856798556166) (lf 129753513033766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 2056403) (lf 774708756574732316) (lf 16845684774)) (node (node (lf 26941189316623) (lf 1153012772662280230) (lf 26941189316623) (lf 26941189316623)) (lf 15638257863) (lf 123158390112320) (lf 1153059504457252902)))) (node (node (node (node (lf 1138823) (lf 891813891691561016) (lf 1138823) (lf 1138823)) (node (lf 31339638579221) (lf 1153030364848504880) (lf 31339638579221) (lf 31339638579221)) (lf 7315497005) (lf 95667712540696)) (node (node (lf 11610988683) (lf 9445363544462503018504) (lf 11610988683) (lf 11610988683)) (lf 11806492703664705601592) (lf 1108019664322756792) (lf 137997836484616)) (node (node (lf 84122774184073) (lf 140747018862606) (lf 84122774184073) (lf 84122774184073)) (lf 5436399631) (lf 3547567) (lf 1044920335231418382)) (node (node (lf 31339370061861) (lf 127556503011396) (lf 31339370061861) (lf 31339370061861)) (lf 106994141370981130044981282) (lf 117660831776808) (lf 16846340214))) (node (node (node (lf 4630618117) (lf 1062957274601717828) (lf 4630618117) (lf 4630618117)) (node (lf 9002857885867424645268) (lf 7674737355146901635140) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 16040927441) (lf 14362574876)) (node (node (lf 9530605704) (lf 108860778528776) (lf 9530605704) (lf 9530605704)) (lf 1026937276964839618) (lf 141304358772929) (lf 1130534357481406472)) (node (node (lf 156134677913612) (lf 1153002877057630228) (lf 156134677913612) (lf 156134677913612)) (lf 119311307415701) (lf 3285391) (lf 936833944576983060)) (node (node (lf 128104447385737) (lf 140753863966836) (lf 128104447385737) (lf 128104447385737)) (lf 7047258149) (lf 117660831809580) (lf 1130531060825522212))) (node (node (node (lf 2617319431) (lf 1130534361642156102) (lf 2617319431) (lf 2617319431)) (node (lf 2056381) (lf 8560262142076933308496) (lf 2056381) (lf 2056381)) (lf 7852433461) (lf 123159664984104)) (node (node (lf 46732801155093) (lf 828737101985349640) (lf 46732801155093) (lf 46732801155093)) (lf 5973352519) (lf 3195149) (lf 1130511268005314572)) (node (node (lf 88255274378863047984037892) (lf 11006246948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1108003719927611542) (lf 3383707) (lf 1130511268676403222)) (node (node (lf 59926403915789) (lf 8560172045895129923620) (lf 59926403915789) (lf 59926403915789)) (lf 1892455) (lf 954862087988478004) (lf 1130512369261789222))) (node (node (node (lf 1122313) (lf 1044953871208480856) (lf 1122313) (lf 1122313)) (lf 499741) (lf 17249001705) (lf 963886881375420480)) (node (node (lf 1252013892092182534) (lf 129751768203276) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 15772262603) (lf 3162407) (lf 698140415144149006)) (node (node (lf 783718705347707014) (lf 13153894448) (lf 783718705347707014) (lf 783718705347707014)) (lf 1126020867216195738) (lf 864780749122306076) (lf 16845832248)) (node (node (lf 131403384938639) (lf 9445561719338782097446) (lf 131403384938639) (lf 131403384938639)) (lf 16040911015) (lf 117661972848724) (lf 138001863180336)))) (node (node (node (node (lf 1204363) (lf 1071957876786708536) (lf 1204363) (lf 1204363)) (node (lf 64325255864341) (lf 1062968266563715120) (lf 64325255864341) (lf 64325255864341)) (lf 15906676941) (lf 1144013271599579160)) (node (node (lf 13758603405) (lf 7305577260705321746440) (lf 13758603405) (lf 13758603405)) (lf 140750441922744) (lf 8658002029) (lf 1130511267736879112)) (node (node (lf 119307280507017) (lf 9445615749340171108366) (lf 119307280507017) (lf 119307280507017)) (lf 663629) (lf 3195235) (lf 1130534357884059662)) (node (node (lf 57728185999397) (lf 118760544075846) (lf 57728185999397) (lf 57728185999397)) (lf 1925351) (lf 783720904101576748) (lf 1130494776941264932))) (node (node (node (lf 10000343173) (lf 1130537660042870852) (lf 10000343173) (lf 10000343173)) (node (lf 35737953443865) (lf 8560226106682844512324) (lf 35737953443865) (lf 35737953443865)) (lf 17248919761) (lf 6641602578033813061672)) (node (node (lf 13959790728) (lf 134149546344456) (lf 13959790728) (lf 13959790728)) (lf 8412670172895966150788) (lf 17248821441) (lf 698136016963354636)) (node (node (lf 8117414155484147122316) (lf 7674737328758622568468) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 9003002018649834406036) (lf 3162487) (lf 1044920335634071572)) (node (node (lf 1044928033423917192) (lf 8560036937906308562980) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 7852564549) (lf 864786796906020910) (lf 1130534359360454692))) (node (node (node (lf 2617434119) (lf 1153059506604736582) (lf 2617434119) (lf 2617434119)) (node (lf 2056383) (lf 8707908156658962727000) (lf 2056383) (lf 2056383)) (lf 16443416757) (lf 7822230229749414133804)) (node (node (lf 117108257235091) (lf 7231952413996934955016) (lf 117108257235091) (lf 117108257235091)) (lf 5973270537) (lf 3326231) (lf 1130517865075179532)) (node (node (lf 99517413499013) (lf 127554355527716) (lf 99517413499013) (lf 99517413499013)) (lf 15101272279) (lf 10939990040) (lf 1130517865746268182)) (node (node (lf 1062952877763674276) (lf 9445624768634053771300) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 7047274535) (lf 14228414548) (lf 1044926383417786406))) (node (node (node (lf 10268778629) (lf 1130537661385048152) (lf 10268778629) (lf 10268778629)) (lf 12685058221) (lf 16577798329) (lf 698136016694919176)) (node (node (lf 963853893275631750) (lf 972854491231944716) (lf 963853893275631750) (lf 963853893275631750)) (lf 44535388872717) (lf 3309863) (lf 747682759824424974)) (node (node (lf 1035923583015338118) (lf 15838576688) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14832804045) (lf 107213927727148) (lf 16845946950)) (node (node (lf 1071961176664260750) (lf 7969930279830390702118) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1908841) (lf 17047486627) (lf 138002668585008))))) (node (node (node (node (node (lf 90119) (lf 138004547862576) (lf 90119) (lf 90119)) (node (lf 35737416605737) (lf 1044936275599491120) (lf 35737416605737) (lf 35737416605737)) (lf 15638241449) (lf 139648581173272)) (node (node (lf 11476787339) (lf 1099005862830047336) (lf 11476787339) (lf 11476787339)) (lf 12953575599) (lf 16443580633) (lf 10402988040)) (node (node (lf 31337759301653) (lf 9445624755439914237964) (lf 31337759301653) (lf 31337759301653)) (lf 130306155323533) (lf 3244337) (lf 882790748645785614)) (node (node (lf 57727112241189) (lf 114361557975096) (lf 57727112241189) (lf 57727112241189)) (lf 141302345441489) (lf 783718705078321192) (lf 15570526312))) (node (node (node (lf 1089541) (lf 1130512371275055172) (lf 1089541) (lf 1089541)) (node (lf 134702591025301) (lf 7969876246530466807864) (lf 134702591025301) (lf 134702591025301)) (lf 17114718439) (lf 963882480644489240)) (node (node (lf 11745222795) (lf 7674521149379438624776) (lf 11745222795) (lf 11745222795)) (lf 1614019) (lf 1153061709118619838) (lf 972862740790706184)) (node (node (lf 7969822186296669536392) (lf 107762072190996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 16309199059) (lf 3342697) (lf 747682760227078164)) (node (node (lf 92919941079177) (lf 129756331606096) (lf 92919941079177) (lf 92919941079177)) (lf 1925283) (lf 864785697394393132) (lf 882795697320525860))) (node (node (node (lf 13221601413) (lf 972886381565771846) (lf 13221601413) (lf 13221601413)) (node (lf 12953526425) (lf 9445795923012080205892) (lf 12953526425) (lf 12953526425)) (lf 140753327947984) (lf 95668786282536)) (node (node (lf 12013723795) (lf 9002749773083725561864) (lf 12013723795) (lf 12013723795)) (lf 126457193447558) (lf 3260675) (lf 1130493675819008012)) (node (node (lf 1351843) (lf 828744798566744086) (lf 1351843) (lf 1351843)) (lf 119311441649815) (lf 3187075) (lf 16845553686)) (node (node (lf 11745468587) (lf 972867685371478052) (lf 11745468587) (lf 11745468587)) (lf 15638241445) (lf 123156980588590) (lf 91269867372582))) (node (node (node (lf 13355786375) (lf 1062963871671484496) (lf 13355786375) (lf 13355786375)) (lf 9224227824150015983770) (lf 16577880279) (lf 7527082325669036064814)) (node (node (lf 99516339626117) (lf 9445669789237164769288) (lf 99516339626117) (lf 99516339626117)) (lf 7047159877) (lf 3522845) (lf 1062934733606715404)) (node (node (lf 8412526040113556504708) (lf 101166210285606) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1810643) (lf 139651064201240) (lf 11007123492)) (node (node (lf 1433647) (lf 972868784883105830) (lf 1433647) (lf 1433647)) (lf 6912794663) (lf 918839888039215168) (lf 1098969578946330662)))) (node (node (node (node (lf 1204357) (lf 135250333057072) (lf 1204357) (lf 1204357)) (node (lf 12148170899) (lf 972885277557686320) (lf 12148170899) (lf 12148170899)) (lf 16040960235) (lf 94568200896536)) (node (node (lf 42334217805837) (lf 1130537662861443182) (lf 42334217805837) (lf 42334217805837)) (lf 17114325151) (lf 17248886969) (lf 747682759421771784)) (node (node (lf 48929945329673) (lf 9445705820233207054348) (lf 48929945329673) (lf 48929945329673)) (lf 8707854109071898132620) (lf 3359035) (lf 936833944174329870)) (node (node (lf 31338833174537) (lf 108864805060676) (lf 31338833174537) (lf 31338833174537)) (lf 140752589652176) (lf 11275624488) (lf 15973179502))) (node (node (node (lf 4630585349) (lf 1130522266879852612) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759956) (lf 7969930289725995352120) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17248936173) (lf 7822176177757792567324)) (node (node (lf 14026924173) (lf 91268592222216) (lf 14026924173) (lf 14026924173)) (lf 1613893) (lf 2105599) (lf 1062934733338279944)) (node (node (lf 1269899) (lf 9445471637450629873684) (lf 1269899) (lf 1269899)) (lf 48933972254741) (lf 3260781) (lf 1130511268542185492)) (node (node (lf 128104447402121) (lf 134156257230956) (lf 128104447402121) (lf 128104447402121)) (lf 7315726437) (lf 918841537910636588) (lf 972867689868099620))) (node (node (node (lf 1105927) (lf 1062958374113345606) (lf 1105927) (lf 1105927)) (node (lf 1548467) (lf 9445795924111591833670) (lf 1548467) (lf 1548467)) (lf 9224480056519836713138) (lf 98967321215016)) (node (node (lf 29139004465171) (lf 7231871349203642138632) (lf 29139004465171) (lf 29139004465171)) (lf 5973270597) (lf 3178761) (lf 137998104920076)) (node (node (lf 1351717) (lf 9445669796933746163734) (lf 1351717) (lf 1351717)) (lf 972895731106496662) (lf 3416479) (lf 85222217875478)) (node (node (lf 26941055082509) (lf 9445561718239270469668) (lf 26941055082509) (lf 26941055082509)) (lf 16443547845) (lf 12080930868) (lf 882796796832153638))) (node (node (node (lf 11208417415) (lf 1098992668690514000) (lf 11208417415) (lf 11208417415)) (lf 4094074925) (lf 1144050111280365782) (lf 2080982)) (node (node (lf 7822230218758660702340) (lf 9445831918823750402056) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 5973352457) (lf 3260709) (lf 1098963530625744908)) (node (node (lf 10847144904496058220550) (lf 134151559610406) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 1728667) (lf 878297595318222876) (lf 1269808)) (node (node (lf 61026184060967) (lf 7231952430489609371686) (lf 61026184060967) (lf 61026184060967)) (lf 15638257831) (lf 954875282128011340) (lf 101165472088112)))) (node (node (node (node (lf 1204359) (lf 1130512370469748792) (lf 1204359) (lf 1204359)) (node (lf 64325255864371) (lf 972891874627551280) (lf 64325255864371) (lf 64325255864371)) (lf 13429720636300764741676) (lf 1144009973064646680)) (node (node (lf 13758472331) (lf 9445372551661757775880) (lf 13758472331) (lf 13758472331)) (lf 141300197728441) (lf 2089211) (lf 828747552714588168)) (node (node (lf 101715094462613) (lf 7969732108252646506510) (lf 101715094462613) (lf 101715094462613)) (lf 7449747471) (lf 3293509) (lf 1130531059349127182)) (node (node (lf 26940786647049) (lf 129755526299716) (lf 26940786647049) (lf 26940786647049)) (lf 1892581) (lf 123156577935400) (lf 17181139072))) (node (node (node (lf 2483200005) (lf 1130533261996294212) (lf 2483200005) (lf 2483200005)) (node (lf 1515577) (lf 8560181070686570725444) (lf 1515577) (lf 1515577)) (lf 17248936145) (lf 918828892587393068)) (node (node (lf 114358739894408) (lf 114358336749576) (lf 114358739894408) (lf 114358739894408)) (lf 954875284410613892) (lf 2105569) (lf 1130537656016338952)) (node (node (lf 990878240020267148) (lf 9002839851673342902292) (lf 990878240020267148) (lf 990878240020267148)) (lf 134704470204565) (lf 3482023) (lf 1130517865612050452)) (node (node (lf 128105521160329) (lf 140753998184566) (lf 128105521160329) (lf 128105521160329)) (lf 7852630117) (lf 139651064365100) (lf 1062939682415673380))) (node (node (node (lf 4764803079) (lf 1098987171132375110) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 9445705857616602398800) (lf 1564851) (lf 1564851)) (lf 13724904574675183108148) (lf 6641611587432091074604)) (node (node (lf 46732801187861) (lf 972852292208689160) (lf 46732801187861) (lf 46732801187861)) (lf 7047094343) (lf 3244301) (lf 891797947766325260)) (node (node (lf 88255274414891845003001860) (lf 101166076067876) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 5973385241) (lf 756694357796782104) (lf 891797948437413910)) (node (node (lf 90673421238059478307651596) (lf 9445615761434799013924) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7449944167) (lf 123157383241780) (lf 936839992360697894))) (node (node (node (lf 2751668233) (lf 1130531064315183192) (lf 2751668233) (lf 2751668233)) (lf 12953559221) (lf 17249001689) (lf 17047486678)) (node (node (lf 711652314142883974) (lf 738667307924226060) (lf 711652314142883974) (lf 711652314142883974)) (lf 1053954476615417994) (lf 3211559) (lf 10403037198)) (node (node (lf 1035923583082487970) (lf 13288128560) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 15101305045) (lf 954852741669879836) (lf 13154607172)) (node (node (lf 855780147877691534) (lf 7969876236634862157862) (lf 855780147877691534) (lf 855780147877691534)) (lf 16577781959) (lf 139652205404244) (lf 108862053597232)))) (node (node (node (node (lf 1335435) (lf 1130534360702631992) (lf 1335435) (lf 1335435)) (node (lf 64324987297813) (lf 1071975465952673840) (lf 64324987297813) (lf 64324987297813)) (lf 15906676909) (lf 112160387203096)) (node (node (lf 13758734477) (lf 7674512142180183867400) (lf 13758734477) (lf 13758734477)) (lf 140750441906360) (lf 208915800162364) (lf 891797947497889800)) (node (node (lf 101715094446217) (lf 9445669792535699652622) (lf 101715094446217) (lf 101715094446217)) (lf 15101206733) (lf 3342691) (lf 1130485979774369812)) (node (node (lf 57727112224777) (lf 127556637229126) (lf 57727112224777) (lf 57727112224777)) (lf 1990887) (lf 783720897659125804) (lf 90170355744804))) (node (node (node (lf 11074084997) (lf 1107993270875504708) (lf 11074084997) (lf 11074084997)) (node (lf 1405154423310975000) (lf 9445669822222513602628) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 17248886993) (lf 94569274638376)) (node (node (lf 1204243) (lf 140746616209416) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 3162371) (lf 698139315498287116)) (node (node (lf 104464276209814) (lf 9445705824631253565460) (lf 104464276209814) (lf 104464276209814)) (lf 9002984002601856041108) (lf 3211639) (lf 1098963531162615828)) (node (node (lf 8560118005452542083208) (lf 8781397866791225835556) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 7852564517) (lf 878307492130979886) (lf 1098968479434702884))) (node (node (node (lf 4765048839) (lf 972891879123910736) (lf 4765048839) (lf 4765048839)) (node (lf 1466523) (lf 9445795934007196483672) (lf 1466523) (lf 1466523)) (lf 1103514964915290292) (lf 7822338316140471222316)) (node (node (lf 99516339626131) (lf 7674674271766769500168) (lf 99516339626131) (lf 99516339626131)) (lf 7047012361) (lf 3375389) (lf 972862741059141644)) (node (node (lf 6641602578041397330052) (lf 129753378816036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 14564384921) (lf 864780748853870616) (lf 1044920335768289302)) (node (node (lf 1062944631225090188) (lf 8560262117887677497380) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 7986864231) (lf 1753251) (lf 1130531060959739942))) (node (node (node (lf 11342520453) (lf 1130538760896692312) (lf 11342520453) (lf 11342520453)) (lf 12685058205) (lf 16577667257) (lf 1130481580922486792)) (node (node (lf 963857191877664902) (lf 1062926485121531916) (lf 963857191877664902) (lf 963857191877664902)) (lf 59928820162573) (lf 3326247) (lf 1130494775464869902)) (node (node (lf 1384489) (lf 16375513136) (lf 1384489) (lf 1384489)) (lf 14832738461) (lf 1335454) (lf 13959913552)) (node (node (lf 1071961176664227982) (lf 9445669805729839185958) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1621353597059760168) (lf 85772107743256) (lf 118757658394672))))) (node (node (node (node (node (lf 286739) (lf 130852286480432) (lf 286739) (lf 286739)) (node (lf 1369121227842879528) (lf 1098979471933243440) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 1908905) (lf 92369177608216)) (node (node (lf 7453250302387237781643) (lf 1071986464089030764) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 17114341567) (lf 16443580601) (lf 16845438984)) (node (node (lf 48929945346069) (lf 9445669791436188024844) (lf 48929945346069) (lf 48929945346069)) (lf 130305886822541) (lf 3309873) (lf 1130511268139532302)) (node (node (lf 31339370061863) (lf 118759604551736) (lf 31339370061863) (lf 31339370061863)) (lf 1153045214430691536) (lf 783718698635870248) (lf 16846225512))) (node (node (node (lf 872488965) (lf 936856485035114564) (lf 872488965) (lf 872488965)) (node (lf 134702322458773) (lf 8560172056890246201400) (lf 134702322458773) (lf 134702322458773)) (lf 17114718383) (lf 1144026465739309080)) (node (node (lf 11745353871) (lf 8559964864919107715080) (lf 11745353871) (lf 11745353871)) (lf 1630403) (lf 1153061709118554302) (lf 1130522262853320712)) (node (node (lf 1286299) (lf 129752305074196) (lf 1286299) (lf 1286299)) (lf 8929188018558074372242) (lf 3178861) (lf 1130494775867523092)) (node (node (lf 128104447402149) (lf 140751448047696) (lf 128104447402149) (lf 128104447402149)) (lf 1990819) (lf 878307491996762156) (lf 1130511269615927332))) (node (node (node (lf 11074183301) (lf 1130522267014070342) (lf 11074183301) (lf 11074183301)) (node (lf 864792845361676440) (lf 9445804930211334963268) (lf 864792845361676440) (lf 864792845361676440)) (lf 1990771) (lf 7084333443002902364200)) (node (node (lf 7748434236364146507923) (lf 9445471630853560107016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1035945575395639430) (lf 3293443) (lf 747682759690207244)) (node (node (lf 1368227) (lf 7674728322658879438870) (lf 1368227) (lf 1368227)) (lf 135804250415255) (lf 3219847) (lf 738675561106538518)) (node (node (lf 15772000427) (lf 1044925280483147812) (lf 15772000427) (lf 15772000427)) (lf 16443613413) (lf 139649654046755) (lf 137999849750566))) (node (node (node (lf 10134610055) (lf 1130533262801600592) (lf 10134610055) (lf 10134610055)) (lf 1548349) (lf 17114783975) (lf 14362722350)) (node (node (lf 6641530511650192507012) (lf 9445705818034183798792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 5973254153) (lf 3178789) (lf 1130533258238197772)) (node (node (lf 10846892702916925472774) (lf 114360350015526) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 2056413) (lf 89620802142236) (lf 16845668388)) (node (node (lf 26941189349415) (lf 1044926379994775590) (lf 26941189349415) (lf 26941189349415)) (lf 16040927463) (lf 117660831973440) (lf 1130537658029604902)))) (node (node (node (node (lf 1335429) (lf 882806692436803640) (lf 1335429) (lf 1335429)) (node (lf 16308936883) (lf 1153029265336860720) (lf 16308936883) (lf 16308936883)) (lf 9224444023324234301610) (lf 7527046284777389129752)) (node (node (lf 9887652997285959254020) (lf 1130538762373087342) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1581121) (lf 17248755897) (lf 1130494775062216712)) (node (node (lf 48932092846101) (lf 90169483231246) (lf 48932092846101) (lf 48932092846101)) (lf 8707854107422429315212) (lf 3350935) (lf 972862741193359374)) (node (node (lf 57728185999399) (lf 114362363281476) (lf 57728185999399) (lf 57728185999399)) (lf 140752589619408) (lf 864783498371137576) (lf 16846274670))) (node (node (node (lf 1409392645) (lf 1044942876092203076) (lf 1409392645) (lf 1409392645)) (node (lf 9002839869819446395028) (lf 8560226100085774745656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 16040960209) (lf 6641602571436743295004)) (node (node (lf 14026924169) (lf 9127198728) (lf 14026924169) (lf 14026924169)) (lf 5704884293) (lf 17249067233) (lf 1130533257969762312)) (node (node (lf 1279055281468375052) (lf 828743699055116308) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 64327135043605) (lf 3309933) (lf 891797948303196180)) (node (node (lf 101716168319113) (lf 140753327095916) (lf 101716168319113) (lf 101716168319113)) (lf 7852597349) (lf 954857689941966892) (lf 1130522264732368932))) (node (node (node (lf 1006706695) (lf 1130533262130511942) (lf 1006706695) (lf 1006706695)) (node (lf 1548459) (lf 9445804931310846591046) (lf 1548459) (lf 1548459)) (lf 2007157) (lf 7822230227550390878248)) (node (node (lf 29139004497941) (lf 8560036922513145774088) (lf 29139004497941) (lf 29139004497941)) (lf 7047012421) (lf 3211529) (lf 828747552983023628)) (node (node (lf 29140078370853) (lf 9445705825730765193238) (lf 29140078370853) (lf 29140078370853)) (lf 1108004270019068054) (lf 3506557) (lf 1130504671606538262)) (node (node (lf 59926672416805) (lf 7305793448880598712356) (lf 59926672416805) (lf 59926672416805)) (lf 16443547813) (lf 864790095440904244) (lf 1130511269750145062))) (node (node (node (lf 13355901063) (lf 1130537660848177232) (lf 13355901063) (lf 13355901063)) (lf 4094074909) (lf 16577896681) (lf 2080992)) (node (node (lf 7822230220957885309060) (lf 107761535320076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 7047094281) (lf 3309861) (lf 1130538755796418572)) (node (node (lf 10847144907794593103878) (lf 140748629475366) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 2056395) (lf 810737553593761820) (lf 2056240)) (node (node (lf 61026184060943) (lf 7969822193439333613606) (lf 61026184060943) (lf 61026184060943)) (lf 16577847527) (lf 117661435977804) (lf 138001057775664)))) (node (node (node (node (lf 1335431) (lf 1130517868027969592) (lf 1335431) (lf 1335431)) (node (lf 31339638464533) (lf 1153035862406725680) (lf 31339638464533) (lf 31339638464533)) (lf 15906726093) (lf 7084360455804573614104)) (node (node (lf 11610988677) (lf 81372987424776) (lf 11610988677) (lf 11610988677)) (lf 1153027620231151800) (lf 2056435) (lf 1130504670667014152)) (node (node (lf 119307280507029) (lf 7969741115451901263886) (lf 119307280507029) (lf 119307280507029)) (lf 7449665551) (lf 3318163) (lf 1062934733740933134)) (node (node (lf 57727649128485) (lf 140750642741316) (lf 57727649128485) (lf 57727649128485)) (lf 1876163) (lf 139651064332328) (lf 17181925504))) (node (node (node (lf 4630814725) (lf 1071964473856475204) (lf 4630814725) (lf 4630814725)) (node (lf 35737953542185) (lf 9445624786226239815748) (lf 35737953542185) (lf 35737953542185)) (lf 17248919785) (lf 1835166)) (node (node (lf 13959807116) (lf 118756383326216) (lf 13959807116) (lf 13959807116)) (lf 1026932878448541828) (lf 2105537) (lf 1107970729612066824)) (node (node (lf 990895282651873428) (lf 7305793440084505690132) (lf 990895282651873428) (lf 990895282651873428)) (lf 9003002018649834406084) (lf 3277173) (lf 972862741596012564)) (node (node (lf 828755251310133384) (lf 747687701318516772) (lf 828755251310133384) (lf 828755251310133384)) (lf 7315693637) (lf 810743601377476654) (lf 1130533259848810532))) (node (node (node (lf 1543626759) (lf 1130537660177088582) (lf 1543626759) (lf 1543626759)) (node (lf 1564843) (lf 9445804936808404729936) (lf 1564843) (lf 1564843)) (lf 16443662549) (lf 7527055302971760164908)) (node (node (lf 83418980840614172431630340) (lf 1044909887320358920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 5436399625) (lf 3277077) (lf 1130512367516958732)) (node (node (lf 88255274414894044026257412) (lf 108862657576996) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 123709622509781) (lf 774708756306296856) (lf 1130512368188047382)) (node (node (lf 130303739076749) (lf 7969885242734605287460) (lf 130303739076749) (lf 130303739076749)) (lf 7986815079) (lf 139650057658420) (lf 1130517866820010022))) (node (node (node (lf 9740061028098481635332) (lf 1130533263338471512) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12953559213) (lf 17249001657) (lf 698134917183275016)) (node (node (lf 7895918115861830975622) (lf 747674507178983436) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1679437) (lf 3227943) (lf 16845488142)) (node (node (lf 8486285992611741450374) (lf 13959299120) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 15101305037) (lf 139651064234012) (lf 16845930564)) (node (node (lf 1071961176664260774) (lf 9445615762534310641702) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16577781927) (lf 15034138819) (lf 138001997414448)))) (node (node (node (node (lf 1335443) (lf 1130537659237564472) (lf 1335443) (lf 1335443)) (node (lf 103916265447573) (lf 1153040260453302320) (lf 103916265447573) (lf 103916265447573)) (lf 15906480301) (lf 15033630744)) (node (node (lf 112711552966797) (lf 9445399573259522048008) (lf 112711552966797) (lf 112711552966797)) (lf 1597507) (lf 208915800096828) (lf 1130512367248523272)) (node (node (lf 119307280490633) (lf 9445705821332718682126) (lf 119307280490633) (lf 119307280490633)) (lf 1712333) (lf 3178857) (lf 16845537300)) (node (node (lf 31339370061833) (lf 140750776959046) (lf 31339370061833) (lf 31339370061833)) (lf 1892547) (lf 878297596391964716) (lf 137999715532836))) (node (node (node (lf 13221568645) (lf 1153029267149291588) (lf 13221568645) (lf 13221568645)) (node (lf 12416622761) (lf 8560262135479863541828) (lf 12416622761) (lf 12416622761)) (lf 130857723298000) (lf 7084324435803647606824)) (node (node (lf 1543675923) (lf 6125057697579801018376) (lf 1543675923) (lf 1543675923)) (lf 127008023044231) (lf 3187075) (lf 698140415009931276)) (node (node (lf 104464276209806) (lf 9445831925420820168724) (lf 104464276209806) (lf 104464276209806)) (lf 9003002017000365523092) (lf 3252619) (lf 1130537656821645332)) (node (node (lf 1044936279962468488) (lf 9002758795676143108132) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6778560549) (lf 918829986595848227) (lf 1130537657895387172))) (node (node (node (lf 9597689991) (lf 1130522267685158992) (lf 9597689991) (lf 9597689991)) (node (lf 2056371) (lf 9445804941206451241048) (lf 2056371) (lf 2056371)) (lf 205616661282918) (lf 963882481986666540)) (node (node (lf 99516339658901) (lf 8560117987306438590472) (lf 99516339658901) (lf 99516339658901)) (lf 5973352517) (lf 3391773) (lf 1130522263121756172)) (node (node (lf 8412526040113757855906) (lf 134151425392676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 15101272277) (lf 918823944382414872) (lf 1071941933532561430)) (node (node (lf 1062952877763674252) (lf 8781623046772594769956) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 7449927751) (lf 1835171) (lf 1062940781927301158))) (node (node (node (lf 11342651529) (lf 1062977065811017832) (lf 11342651529) (lf 11342651529)) (lf 12684992669) (lf 17248985321) (lf 698139315229851656)) (node (node (lf 963857191810515078) (lf 7305793435686459179020) (lf 963857191810515078) (lf 963857191810515078)) (lf 59928551661581) (lf 3457325) (lf 85221681004558)) (node (node (lf 26940786663461) (lf 17180917808) (lf 26940786663461) (lf 26940786663461)) (lf 123709890961617) (lf 15033720990) (lf 16846028880)) (node (node (lf 8781505959233624260750) (lf 8781623047872106397734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1908967) (lf 1144000077459849240) (lf 138003205521456))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 138004682096688) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1369129474381430824) (lf 891820483057057840) (lf 1369129474381430824) (lf 1369129474381430824)) (lf 1925227) (lf 7527028270378879615000)) (node (node (lf 1155085) (lf 1130534364192292972) (lf 1155085) (lf 1155085)) (lf 12819226783) (lf 16443449529) (lf 738675560167014408)) (node (node (lf 31337759301641) (lf 8560262104693537964044) (lf 31337759301641) (lf 31337759301641)) (lf 8707854109071898132676) (lf 3178809) (lf 891797947900542990)) (node (node (lf 26940786663433) (lf 129754720993336) (lf 26940786663433) (lf 26940786663433)) (lf 123709823844560) (lf 878297596123529256) (lf 15838961772))) (node (node (node (lf 1409359877) (lf 1130517868833275972) (lf 1409359877) (lf 1409359877)) (node (lf 6936804533563976614036) (lf 9445615772429915291704) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1144045712696983726) (lf 1144030863785885720)) (node (node (lf 783713206178758790) (lf 9445408580458776805384) (lf 783713206178758790) (lf 783713206178758790)) (lf 1663171) (lf 1148555360443678910) (lf 1044920334828765192)) (node (node (lf 1302683) (lf 134150351650836) (lf 1302683) (lf 1302683)) (lf 1744981) (lf 3195245) (lf 1130504671472320532)) (node (node (lf 101716168335497) (lf 127557845188696) (lf 101716168335497) (lf 101716168335497)) (lf 1597603) (lf 918828887084204067) (lf 891802896575283236))) (node (node (node (lf 13221666949) (lf 1044943975603830854) (lf 13221666949) (lf 13221666949)) (node (lf 1414164371881738282) (lf 9445669823322025230406) (lf 1414164371881738282) (lf 1414164371881738282)) (lf 7986913395) (lf 7527055300772736909352)) (node (node (lf 1220629) (lf 747672308155727880) (lf 1220629) (lf 1220629)) (lf 1035945575395639430) (lf 3350935) (lf 1130494775330652172)) (node (node (lf 1400995) (lf 8560172038198548529174) (lf 1400995) (lf 1400995)) (lf 135804116066455) (lf 3375485) (lf 747682760361295894)) (node (node (lf 8633859947400709554314) (lf 1098968476816900132) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 15906676933) (lf 139649655005230) (lf 828753601303609382))) (node (node (node (lf 11208351879) (lf 1071971070926241872) (lf 11208351879) (lf 11208351879)) (lf 4362575917) (lf 17114783959) (lf 14362771508)) (node (node (lf 7822122132367603810436) (lf 9445795890026731372552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7046995977) (lf 3195173) (lf 1071941932861472780)) (node (node (lf 10847144907794660253730) (lf 127554489745446) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1810587) (lf 756694358065217564) (lf 11141341222)) (node (node (lf 61026184060971) (lf 1098969576328527910) (lf 61026184060971) (lf 61026184060971)) (lf 16577798375) (lf 123158188548160) (lf 1130538757541249062)))) (node (node (node (node (lf 1597573) (lf 1130511270958104632) (lf 1597573) (lf 1597573)) (node (lf 1482805) (lf 972886377069330480) (lf 1482805) (lf 1482805)) (lf 1941613) (lf 1144008873553002520)) (node (node (lf 9887797121270128132100) (lf 1130538762775740532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 70922862534705) (lf 15638143161) (lf 85221278351368)) (node (node (lf 48932092846089) (lf 129751902421006) (lf 48932092846089) (lf 48932092846089)) (lf 7449747527) (lf 3408193) (lf 1130522263255973902)) (node (node (lf 57727112241161) (lf 118760409858116) (lf 57727112241161) (lf 57727112241161)) (lf 942115) (lf 954855490918711336) (lf 16846323828))) (node (node (node (lf 2483134469) (lf 1130531062973005892) (lf 2483134469) (lf 2483134469)) (node (lf 9002857884217955877012) (lf 9445669815625443835960) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 17248936169) (lf 7527046286976412385308)) (node (node (lf 14026907785) (lf 107761266884616) (lf 14026907785) (lf 14026907785)) (lf 97926681115943859833552900) (lf 17249067233) (lf 1071941932593037320)) (node (node (lf 156134677913620) (lf 972858889278455828) (lf 156134677913620) (lf 156134677913620)) (lf 134704738771141) (lf 3342701) (lf 1130512368053829652)) (node (node (lf 128105521160357) (lf 140753461313646) (lf 128105521160357) (lf 128105521160357)) (lf 7047258181) (lf 954870334929666092) (lf 1044925283906158628))) (node (node (node (lf 1543577607) (lf 1071965573368102982) (lf 1543577607) (lf 1543577607)) (node (lf 1548443) (lf 9445831952908610863174) (lf 1548443) (lf 1548443)) (lf 7852679221) (lf 14362673192)) (node (node (lf 46731190542357) (lf 9445480638052814864392) (lf 46731190542357) (lf 46731190542357)) (lf 4765294601) (lf 3293449) (lf 882790748511567884)) (node (node (lf 88255274414894044227608610) (lf 91270471270436) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1108004270018969750) (lf 3539325) (lf 882790749182656534)) (node (node (lf 59926672416781) (lf 7969876235535350530084) (lf 59926672416781) (lf 59926672416781)) (lf 15369543845) (lf 918833290969448500) (lf 891803996086911014))) (node (node (node (lf 13356032135) (lf 1130538760359821392) (lf 13356032135) (lf 13356032135)) (lf 4094009373) (lf 16577896665) (lf 963882483328843840)) (node (node (lf 1237015) (lf 114358605185036) (lf 1237015) (lf 1237015)) (lf 7047159817) (lf 3326245) (lf 698139315632504846)) (node (node (lf 127005338443943) (lf 12348489776) (lf 127005338443943) (lf 127005338443943)) (lf 1663131) (lf 10940022812) (lf 12349300792)) (node (node (lf 61026049777679) (lf 8560118003799113007142) (lf 61026049777679) (lf 61026049777679)) (lf 16040911047) (lf 139651668533324) (lf 107762541953072)))) (node (node (node (node (lf 1597575) (lf 1130522266074546232) (lf 1597575) (lf 1597575)) (node (lf 64325255864357) (lf 1044953867785797680) (lf 64325255864357) (lf 64325255864357)) (lf 15906726061) (lf 7527082313574408159256)) (node (node (lf 11611119757) (lf 7231790284410349322248) (lf 11611119757) (lf 11611119757)) (lf 140750441922748) (lf 2056427) (lf 882790748243132424)) (node (node (lf 101715094462601) (lf 972855590743572494) (lf 101715094462601) (lf 101715094462601)) (lf 1712209) (lf 3162467) (lf 1071941932995690510)) (node (node (lf 31338833158153) (lf 114362497499206) (lf 31338833158153) (lf 31338833158153)) (lf 1876131) (lf 783720896249823267) (lf 747687708499165220))) (node (node (node (lf 9463472261) (lf 1130534361507938372) (lf 9463472261) (lf 9463472261)) (node (lf 35737953542169) (lf 7969930296323065118788) (lf 35737953542169) (lf 35737953542169)) (lf 15906709713) (lf 6420241649148895789096)) (node (node (lf 13959807112) (lf 127552476479496) (lf 13959807112) (lf 13959807112)) (lf 1026937276495052932) (lf 17248821441) (lf 1130538755527983112)) (node (node (lf 990895282651873420) (lf 7674728321559367811092) (lf 990895282651873420) (lf 990895282651873420)) (lf 8117540287063797563540) (lf 3342709) (lf 1130522263658627092)) (node (node (lf 1044936279962468516) (lf 6789149506826970382372) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 7315693605) (lf 11678277678) (lf 1071946881670430756))) (node (node (node (lf 2617368583) (lf 1153030366660919366) (lf 2617368583) (lf 2617368583)) (node (lf 1564827) (lf 9445831958406169002064) (lf 1564827) (lf 1564827)) (lf 16443662517) (lf 7527082324569524437036)) (node (node (lf 99516071190675) (lf 1152996279987863560) (lf 99516071190675) (lf 99516071190675)) (lf 7047159879) (lf 3277079) (lf 936833944040112140)) (node (node (lf 99517145063557) (lf 114360215797796) (lf 99517145063557) (lf 99517145063557)) (lf 14564384981) (lf 810737553325326360) (lf 936833944711200790)) (node (node (lf 846771849111306380) (lf 8560181053094384680996) (lf 846771849111306380) (lf 846771849111306380)) (lf 7047274567) (lf 12886237248) (lf 1130522264866586662))) (node (node (node (lf 11342520455) (lf 1130534362850115672) (lf 11342520455) (lf 11342520455)) (lf 12953559197) (lf 16577798361) (lf 1130480481410842632)) (node (node (lf 963857191877664914) (lf 828739301008605196) (lf 963857191877664914) (lf 963857191877664914)) (lf 59928820162629) (lf 3260711) (lf 738675560569667598)) (node (node (lf 1035920284480454790) (lf 15570108464) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 15101304989) (lf 94568940027948) (lf 13288824902)) (node (node (lf 1071952929991475342) (lf 9445624769733565399078) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 15503777959) (lf 17047404739) (lf 114359611818032)))) (node (node (node (node (lf 1597587) (lf 1130538758749208632) (lf 1597587) (lf 1597587)) (node (lf 101716973625493) (lf 7305793459875714990136) (lf 101716973625493) (lf 101716973625493)) (lf 1067481769849749676) (lf 17046896664)) (node (node (lf 7527046286980775231620) (lf 675614714117668872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 565315) (lf 208914994790460) (lf 936833943771676680)) (node (node (lf 119309428007049) (lf 90169885884436) (lf 119309428007049) (lf 119309428007049)) (lf 1843409) (lf 3211625) (lf 738675560972320788)) (node (node (lf 57728186064937) (lf 118761215164496) (lf 57728186064937) (lf 57728186064937)) (lf 1892515) (lf 810742501865848876) (lf 828752501791981604))) (node (node (node (lf 10000375941) (lf 936857584546742342) (lf 10000375941) (lf 10000375941)) (node (lf 12416622745) (lf 8707836088069808390212) (lf 12416622745) (lf 12416622745)) (lf 140753462198480) (lf 7527046293573482151976)) (node (node (lf 10134659219) (lf 738665108900970504) (lf 10134659219) (lf 10134659219)) (lf 126458200121538) (lf 3195139) (lf 10403020812)) (node (node (lf 303139) (lf 140747555733526) (lf 303139) (lf 303139)) (lf 9003002018649834291348) (lf 3277175) (lf 1130538756333289492)) (node (node (lf 1044936279962452104) (lf 9445480653445977653284) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 15906709733) (lf 918829986596020270) (lf 1130538757407031332))) (node (node (node (lf 10134560903) (lf 1044949473161969744) (lf 10134560903) (lf 10134560903)) (node (lf 1400987) (lf 9445831962804215513176) (lf 1400987) (lf 1400987)) (lf 205616661282918) (lf 1144026467081486380)) (node (node (lf 117108257235077) (lf 9445615746041636225032) (lf 117108257235077) (lf 117108257235077)) (lf 7047094341) (lf 3473693) (lf 1044920335097200652)) (node (node (lf 8412490009117514285188) (lf 140748495257636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14564368537) (lf 954852741401444376) (lf 1130537656955863062)) (node (node (lf 8707709974640019669132) (lf 9445705833427346587684) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 7449927719) (lf 1835203) (lf 1071947981182058534))) (node (node (node (lf 756688309476966532) (lf 1071984265065775208) (lf 756688309476966532) (lf 756688309476966532)) (lf 864795044384964764) (lf 17248985305) (lf 1130484879457419272)) (node (node (lf 1253401) (lf 7969876222341210996748) (lf 1253401) (lf 1253401)) (lf 130306155323589) (lf 3178801) (lf 137998239137806)) (node (node (lf 31338833174565) (lf 107764488110136) (lf 31338833174565) (lf 31338833174565)) (lf 141302345474265) (lf 774711505823563816) (lf 14496784472)) (node (node (lf 35737416622125) (lf 9445705834526858215462) (lf 35737416622125) (lf 35737416622125)) (lf 15638257833) (lf 10604445720) (lf 127553751547952))))))
set_option maxRecDepth 524288 in
private def p15920 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2c061f1816895a7019c5694aff80d22b322a1c0670a852be6020815e89cf0f3c57c415383260eec10d807509ce054a10fc045043d2bf61d88aec95f70d0c5384af980920ada57bc3c103c1299e0238a6683c3010c0f0454187be150210fc1af0786087c0b04af580de13ba578c21715e12bce1f4823095e30eec0a94aef87ee05d2576c02f03962a3a575c39314f1070e13c81c295d32b3421e4ae780be045c03f4ae5836201845704ae38786057a103c05703d20f641034ae187d62aea56fc3cf02c12b761e7815e95b70b0456cca7d0a3e0fea56bc3d9031e05a256ac41d08792b4e0f88ad187e2037a2a1c1f10a852aae02c8aaa959f0a2c09e4ab583d205a2559c03d07820ad24e4c51702c9255613b81348a8b15144e489b703122702486c95512192a3605e802d01020d1a4aaca8b12aa255a533c33314cd2a2e0318a7a93af018c29849d18f4e1ea41b844c5898a13e24e6c9d113ae0b7c4e64a8980ae07a41ec816894ff0fbc5394a6f8a3a0fea4aac31112a9274616982c913a127561e382b4937312dc14c45458a8a27140c289b88a8b06340cf89b48a870fc40ba453f8a7e275416489ce8a7f0b7416889cc89ab0eac1fd400789aa001a298c3e914e5146e02e8a78881b125c20641e18546078228ac0511565144609f8a88829f04fc0a74155827e05520a9c13f02a50abe14f82ae82db05040b64165828205920b4c14102d1059e0a0816689c7144427144c58a2a1312268c5310a7d130e2a284d08977150c25d43918a360e42003c4c3000d12ee25d8006898b1314003453980b62ad2118c2a504610c8e24a832282a30edc0a842c183322a32036c06d058112fe1518a8a818b04a4062444b892a112a0e3c147038d128624984a08947124c25144a5892612920bac14502e905ce0a2817285e70a9c1794133824a04ca09cc1250271058e0a1816282c3050c0b0415d828605720afc14302bd05c60a2817085670a8c15942b985460ae2192c2a90649056e0a1815a893709c424d42b585460ad2158c2a3056106a603581a88277124c09d430180de29ba126c2a314fd078618082b483b7076c12681e0871f147c28e85450a8612fc29c8007071e117a566c3ef14f10b16152834105892b061e38ac08a1b01840bbc14507e205da27dc50d09f52aae0c68aaa957f0d8c1a440f1888e03c226cc03d1549135e0c684d681e303c422f8abf09b12b260a283f502e505e60a2817888bb0fcc22e416b828205aa555c14107b205aa2a0c1411555046e08d8ac88a7714f403a424b80b2092a28cc3e905870a9403182c2800b0f6c204845f0a7615042a2850d0a3213641c8800501e1149e2a28526958f073c1da82fd158d2b2e2788204840f0504103411d823a2b2601c807e956f0f04285453789f6114c28685368aa312bc1c5450b86622ada123c5510a16091a559c141030e2aca536c14514d90cfe088807e86770cec1b1833e89ff028c01042b785460ada103c169040e13c627f84f095830a8c5604ac78812104a562c39d073e0082561c2a5077e2b0602183050569118623083a8957f14342a04abd8a8a14641c84abb828a05da1f0c14100a20f82542c11315092ade1518ab6957305041f0c3e102d52ade02382b6956b05041f1816a83530fac0d44ab383d205a2558c1e3014d2abe107823a955b0a2c07645238a4613ea26bc2190536135a555c1eb02d12a461528a90955301bc53a4aa787960cbc5494a678546299a291c50d0a460fea267c515099d2a9608c805f00fd0b161f9806305892a3609f8a8c89af050426b4aa38016002407944d787b201640b542bf854a0afa125c141017a040c0b580f109ee14c426b423180d20b0a116c231049608b2536c06f14d911761a082be81f70e4422e85190a8a14ea07bc0fb002603da494c9b112be086c4944aa1912a22e410d88a88a6702fc07244fd8a6613f20a8c13f005e07440a84a9f896a0a6254ec241053104de092813686470c8c2254a9b802a0ea229ac5310a692a660a283f1075114f628b84ca89cf139c2a284cc8a0714f428144ff8a8613fa54bc2ed05a61a7254ac81d042a1cf2549c2a3152300f415b497792ee2a444b3817d12b12a460ca8189129d25de4a8897703062582547c13f02a12a3610a83b10066054a14dc23b09e2150c283413b85161292076c127027503a6074800b01d90a6614d8249053113062668347800e130425f42c780da0a941a383f3058d2a2e1e082b0835305140d4817695130ec40a84a8788b21242542c0bf01f1129e24984a68a1314c428442c1854a0b02541c2a30286012401047178e321c5c1b84a8194fa147a53fc3cf00920ad2289c5150a2529f62a284e685830d0c16044ef87d229e2263c4c709dd0216095808494f70a941604a79854a0b0a53bc3f703e929d615283f7058505e61fa817681bf05140bc40d981b2037c0104a73854a0b1a538c2a507ee0b1a537c14507ee05e2269c53d09a5135629884d48a5314f42944a6d87ee05da2a5c4c90a9915260a3814904c5070e0e181dc8a1f152414844dd8a1e152c26e4a6b854e0aa41b84a69854a0fbc03682c28a93152428740dd84f6037409a4a6787960ada532c4e50a2f150c27844bd897a145c1c8413d824e04f2531c321067115262a5854889c309e40ec44c98992138209ac12502691036206825f06e1) (q (ReplayFast.packedGroup 6 0xf40bd81550f460bf432a81eb07ea1e5a0aac17b007a06540be815505fa20b428987ca82ab05f41db817b0072102401181250c5e104c29784c700f20fd40aa860d019a1c8a296c2fd0c7d0abe157878a8a270fac0ba42af86ce0dbc095812915060c341de80450076008c127825f03ba0abc28986cf0cea1aec29686c502ea0fac2bc452d830e15da289c12b024e073c28982fd0caa0fd405387de87eb095c0ba83f5094e197a289c1cf0d2e144c3e5817507ee0fac5ab88208a2707ac0c38636855f011401d812b02522a0c011817b02ae16a40e782af0d2e144c3e583df83d60f7c028820509e205a2289c12b02522a0c0d2882d05b60c0441042af839e049417e83b5158e195431786570a5a07ac28982af01a61c8c33e81a505ce1ce22d4c17b008a00ec09581291506008c36786750d7615dc36281a50af32d3c36f45778256049c0f583df00a205a427c84cf05ca1b6c05386b9062a2c0c369810100da1af21dec24f04be07741b7812906ce04ac1de85770286052c5418b5916d6008418682a5156a15e40e78b550d9e1b4c5a686df03622d9a2bcc2a506ce0dbc186825f024a095c37188851062212c2bc81f50fba07ac2e0808b0ad515e60d18b5e8aef0ef4127825f03ba04a412b812b0aee2d9440085a90af207e40fa814500420a8c3558b630f662d4c36f843b094a16ca3d9c2a305fa1dca355c2a30dc61ecc41882f916ba218c43e80ad16c2064c3554579900216740958127014e04a409587df028a15e4010480190022d443714b658aee0ef4127825f03ba0dbc094825706ce04ac18682a3004205140fa86c90fbe16744008b650dc520060e581cf0f651f7e40081ed03d21f7a400c36f06ce0dac37c81eb0e2d1b260958127014d15de1de824f04be07741b7812904ae0d9c095812710021b24402879b16da074418682a3004205140fa87c30b3a07bc05386fc877b093c12f81dd06de04a41b3812b024e0ef440086c916d61e6c0e88b6d061a0a8c2bb4b6d8f360744094812b0b520bf43f782a300420e5c15a4b6b849e097c0ee81290256050c5418b5900421fbc15287f3059a0b3c3ff81b10d1d2da63e581e90e052d9636286b90d8207a40e6859c96b304a40958b64877b0ef4127825f03ba2d64094812b156a07340e786c102862a0c01086cf054a1b4c5b482c90dad2da60e782a50da604ac09481cd0d822a0c367836706de0c34362825f04ae2da40f986b903d210442e04b69815a2d9e167867496cb057c0a1839500412ad6127825f03ba2ad22d4c129025616a42d5802096c72d8c17d82f70d9d2d8e36b82fd10492c26094812b015a2d8c0108b090b552d8e2d48b0986321dea55ac1290256049c2bc85778aee00822bcc1270af12ac6558817d03261a2a558c797030e1a1a38ac715032a06243cb47158f5e05f43ec43bd849e097c0ee8b5906de04a41b3812b0dc61f741de802102860e5c1cf87b302fa2ac44188a7910960ad4185871509e629f457e8b6295631f740a187b302fa1b8c1cf8b0909ca145c38a8a7910951c56095812707c6016c38a43bd849e097c0ee8b590fba1b8c095812705460a94418884b00620f8c02d8ab50f66072c1de817d151e2ac42724ab5854a212c1518831072a057c5ae887d03622d7a558c5170e2b2ad40b48ab10e292d661b7812906ce04ac0a2802105460e541868b590dc620c45b287b302be068c0d286ab05ce21f25b2c2a31062072c2d582f910c62d745b1c43110f92d86151883103960a94425858103562d7e16786aa96bb0a9442582a3059a20c25acc36706de0a8c18682a516aa07342d58b590d9e1b4c5ae82cd0dbd2d761b3836f05460c340e685ab16b21b3c17b84310dad2d66151802f05fa0bec4128b5916b710c44164b59839a0a941518821076e0f5c0ca8ad90a212d561ca82a505462d540e785ab05fa1e8c410815f0346069434b8b5785b620b25aac6cf0d82057c0d181a50cea0b9c36f4b5396a62d3637386e3049e097c0ee86c90252095c09586c503ea07ac2ce81cd0d82050c5418b4d00411676094812b0b3a16640104b53825204ac0a2802105462d365a686ce96a307343604b4f825604a454186cf00760b9c33a4b4d854a2d2e16686d282bb08840ae4419811604c220ac41508320ea25a4c147028a07ca133c2a3054e0c1a0fdc359166d070613381ff038107de23384a283a707ec12a81f6838307040e94b47895e109414484a481bb0ddc06e4133813204ca5a2c06702e12d061e4815e825b09bc096845109c6153c5a04b43879205722a8c31b06ea15425a0c411093d2cfe1bb8b3d895a0c7c1c54417882e0ea204ac35d166d024604a809096770d8459b40918122008259cc3c7056d2cde2598b24966b038419c4b33895e2c92598c3f102e52cbe03381f8961f09f45874b2d83022792587c377161d2c6e13a8b1a965709d41414b2986420d2a593c4b516452c9618f838c9647090c14c4b21896a0a5a589c0b50172075c02e81ad16252c7e20e809b03b92c5e1438b16963b0fcc15f4b1b850a12c414b4b1986b20e22141c283052d09ae25b8b14825b09ac04580d302592c561ae8b14962f029409e4b1586e60e22589c03b00fd2c461f982c285e70bcc1b84b0f812e04da586c04713a92c2e1e1815c96130ef45764b07878600ec0af4b0583222bb2581c04d00e9) (ReplayFast.packedGroup 6 0x97c12b82ef03420b9c16d88290d9e20d44108025054a0084022872907ea07e43818081009a07b421c84a500da1d3c04480bd0b92171426043f584be095c0958127014e29dc1184075899a01d21f1c3150e050f765668820877b29d40dc40f581ea1d3a1dbcaff01650ed607a86bc86a71a6c357830f0d3d0d0e0ca8afc866f060c3cd40f58252049c1a180f4855f0f1c155c2ff056907c63fd82a505461fbc1b3836b090a11e4404833506920ca42f84169825204ac56241558dfa0c5440240c981921fca0a5c399083d037e21b807881931fdc18886fc80f31dac03c87868113013c080807480f30ef4127825f03ba037c044814b02aa0dac1b3803d00720cdc1b7830d0192073c03c82fd0cb605a439a82cb159a1cb20b4c32b0efd01e61b58367007a00e419b81cf105205a45b1865b06a601e43064169959a208416b8b5a82bb0204047415581121a0a0a5c24f04be07741de80df01121a0c064803d0ee60d9c1b7803d061a00e401d81cf05fa052c127825b159a1cb41668739090608bc1da414b959a052c0a8c777059a1e0a0a5c03d007600e424181250c5e093c1b3825b06d608bc19e865701a6196a064c36f06ce19d401e803b00720c34367880101921b7c0a5843116c6120c35d86cf06ce0dac36d83370656196a0a5c6bb0d821b3c127836704b60dac375822f067a0aba064cacd1695022635f80df077a02240a5805301920b6c38886c903c607c43ec818707c605a427982cf14fa20b40a880490f5d032602982a1039e008c04082db059e20b402480470f5e1ce409f819302a2139427484ed0976134c267808d019201d20a5cacd039e211c0d0814b09e6140410281e30d921c1c5448ad10f9d052e1b7812906ce0dac0958a7d02a2274454182e7104102260e780df077a008c127825f03ba0dbc092836704b605540a5813f076e064c57684e509da133c0ae82ab06160f74150805300ea0b3c16a882510d6011c1178731043618b432b8089019212ea1eec15d00e202cc57f8853085e126442b42ab8862037a0aec43100e202cc57f848302af055c41f82eb1085055e16a82d910b5055606f81cf077a008c127825f03ba0dbc0948367025605540ae817b05562a0c0228157035e0c341da83dd05fa20343e587290212014403a84cb0a2e2ae4236883a87bb0494317865706ce0dac1ee80d30cb6120c19b43dd8e52120c1728734876b0d9c1b7830d024a0dac19e83dd0cae18bc32d845101a61cea155c071036a121415587ba82bb05540e7807101be093c12f81dd06de0d9c0ae8ab108620c2c4ab82fb0c7d0aae24c842f0f8105760e780df077a093c12f81dd06de04a41b3836b02562a0c02283c316160c3415583b502ba0cf41fa81870f961c8c3f182fd065a196a1fac63f07bb10c45b143b5839e1f1c40681870a590aae0e7824f04ae096c119819d045618fc23e82fd052a20f4147863c82ab037c0aa812b024e07c4053415581be01c421880b281bf0ef4006800f049e097c0ee836f04ae0d9c12d836b081a037c0fa815502f60aac0c981a1033a0fd41da87b710fe0f7440c43f584b60dac36086df0d9a0f761e183eb02f2149a1dac36706de0ef41b5840d04be095c06f81f502aa05ec1558193034206741fa830d03f20034007824f03ba0ed43c183dd05fa2bcc41043dd839e049c31943b5876a0b3c41643b587ba0a840e7840907d6144c3cf880d07860ed456382fd075214942d384450979144e1f5825b06d606a40bc85130786149e1d4815d0895144e15d836b06a21e8c17e865c87eb0034007825b06d601243d785790f3d0aae0aa817b04be095c06f81f506ce0dbc1b5840d077a0034007825b0a26149c15583f5032a064435386930af30fac1e081790752121422545278a2619d40e7824f04be07741b78367024e0c3434b82fd0c65144e12f825701be07e43c580ad087a13bc3bd830f0eed0abe196821b0cb1055612f80df03c60ef412781dd02aa008c15785270cea00f401d86cf10021b041da85128a5329f42804527839e0814280852714fa2b1c0a883f587ea012401e868687eb1a5c01d87a2855f0dbc1b386e70d5e073c01e830d07ea20d20aac25f04ae037c0fa81f903c60ef401182af100205541db8513951e1416274850304090abe12f825701be07d40fc83bd049e07741b7812906ce04ac541830d008a04ac0948a8303c6008c09382af0a2614a40e782050a02141429384cf158e01d439480ff02022a8c3a745298d9e0b3c29445138dce20d40e782fd0c7e0694173887e855f04ac0948a8300a614a428982af109d14a615786d28a27073c10285010a4e2b1c41082af87ee08c20aac02306de0d9c1b588010d821edc0aa82050a02141429384cf158e1e8c023871f055e01d40298512855f04a409380ff020203cc3a240df855e037c3b14513846227420aac3f707d61e9c16d87ae81bf055415780df02f62ac40c9819502ea0fac35340df81be0abc3c5880102a213a428185770256049c05386f281bf05541de82af0f16200401186c10cea0edc0c98a8f09ca145c06f86c500a2150206fc5130dbe0fac06f451385b60c0436941558d7e0d9c1b783bd007a0c34127825f03ba0abc3c584091002055428983b702a213a42948503158e104c5b18577015a1c0a2bbc1ed0409144e01e87a307eb0bf403d863e82ab))) (q (ReplayFast.packedGroup 6 0x14ee057804500c210dc25d452d891e08aa294c18703d2041c581853d02c91496094812b028a01bc01044c3825204ac261451b8fee219c2a087d2893b09c424e45058ffe0b6c3f944f185ce0bbc414436f89d20dba276c06f15dd13a61898311109d0dbe1b7836706d61c2c38b830f0e0d12ee3b5878303121d9a1f1c3e30f8606843ec43e3830e063c3ff42ab8a0a0d0a0a8c19d0f8d035600a801707ca0f7205ac1eb1596150203dc1850c85001e00380d480f3119c1a44045808a0c7403d404580f601e4127825f008a054401d81d7085a037c05a817b0ed6095c35f878b055607e40fa83f503560fc2155c03b0ec6072c05686f303da14920aec2ab02ba0b3417188428557208441682d7105105760ae884682a301e403d84370d7e04ac094815100420a9403c804500f6037c05a876b049e095c155842d08720f8c0d381a3052a12ec276830903960b343d744bb899616921f1c25f024a095c0fa80ad0fbe15ac2ce808b0b810aae095812902a200841528079008a01ec06f80b502f61dac12f824f0392075c0d184bb055620842168835015a0f8a25dc42d054a211c43f80ad062a1c42155c2a5085a02b416687cf0e0e213c54484f10aed054603c804500f61dac12f8257028a10b421c84a503ea02b43ef85c681bf0f1c01e82aa816b037c05a807b008a1dac12f824f02a2050c0a281d70e2a15fc27684bb039602b40a286c504ae2d2435c81e90b0512ee1cf814314f2146a0a8c529008a12ec06f80b50ed614b435f877303960d0c274850302a22b341fa878b0aee1bca296c03b0ec514a602284bb0076037c3b581950ec512ee09581290976008228dc2cd0f4d12ee15280b507e305443b9415d859621c206fc783016b037c03dc079097602d403d842910bd01ee0ae84bb07e22aec022815d028a149c05a8825025204ac03d8021054a0b3441f40b5808a05740a28527025204ac05a81ab0a360a9403d80208a37134c41682c9108d134e16982df104102d60ae84bb0a8602d225dc77b008a057426981450a4e29d425d82c905be211a25dc4bb1041144e01d8b5889db144c36744d384be095c0ae83eb008a06ac0ba81f90a3613363bd8777061e1e2a265c793051e1dba1dec76303221dba0aec15d071e05741de8aff0eed0c261b7836706d61b4c0e589d082bb0ef4266877b008a1dac03c84ed06121f7c21484cb005e072c294834309d2134c0ae82df16d105761e3803d056a0bd40ae8707007a12f2294c71103d21f62265c79703d21bda184c76b09da095c12f81f3077a093c26681d706120e7c2cc81cb14f21e9a184c77b0ed613b412b825f03e60ef412784cd03ae0114094812b0a4e132c01083090e2a14940e587a305be1eba292c07b0c6d0c261b7836706d60c2427785248a4f04a409582a3007a0082292c7cf02fa2742276c25704be07cc1de84cd0ef601143b586d30d8a1ae4360817d03d20c2425ec16914f10c261b78367007a0c2403d83190c8d0ef61de877b06221bca1dec4ed049e097c26681d70ef601143b58079097a0e3c1de852505a60b244164525825204ac01e8021049e096c16982d116721ebc438832f0662072c4418739045e086c2cf438f84be095c1c744bd85760b4c36f8429097913b63bd82a309da0b2436744ed89da093c12f84cd03ae0dbc1b382a30612003c3bd80450ed62c24164851383961e8a276c25f00f20dbc1b382a306121dec3b5825703e613b428987df0852149416987d88a4b07a416487028a27170417c83110e0513b618886b8899b1dec09581290286011401d8021099604ac0948a8305921dca265c2a50eed130e0a1803b0041130610b8638897b12f4369408f8986023a25ec30f0dcd12ee1878834808b011405c445d88f20d321eec3bf04b60dac20583a9090a11e422543bd885201e21dbc0510a7615021dac86705c220d2022c04501be1e0a1c7c1f50d910d1e0c9819d0f3d023604682d9059e20a2046c82105ca210a022c079008a10b404640cb959a032c17382db07b9032e34d82cd0d2d023603c804508161dac12f8129049e04ac03a83c71506075c04686750d0e1a7c0e5802f032a2bf416984e90d36134c57f867902ba0bd420f408d808a0bb416d83b7107d01d603a82e705da209203ac69f05be1a5a022c045017101360448730808b1dac03c825f049e01140eb838f05de0b9c16d80750db61b0436786d300520f1c17f8b0d05620fd435d832f0d721bac026815301fe04041da4075881a1e2c1fa81a1019601d43d5808d0e19032e3d1808d0e0501d61fa81a1049e096c1e382af05fe011c158832f045e01d438f86ef011b072c57e85290aed01d612f825707ea07e401281a107f2049404681cb0dee020402681ed068e022c33180cb019a01d21a3c3bd0c51032e04580cb0b7a16fc1a3408d804a068422e84c314fa0d0c37b8081009a07b404685970b36194c065834688bb00942668501011215dc10286f115f61f7a206c1a106de0d9c1b589d1109e0ec457e83d315b10e3e022876b0cea1abc34383d30762065456c8afc808b1dac12f812904ae04ac541840d0cea1abc34b83d3059a0b8c34d86a307ea19e40fc804502f60624577868a808b04ac0948143054a0084022867d01022a0c34b8031075e0a7c22e806d0d6a1a0402a80bd071e0fea206c12b02522a0c0a1876b00f2) (q (ReplayFast.packedGroup 6 0x4e62a5812a813b027409c41a984e204bc2a5849a81c7070427e84de81b7036c071802081af035c01041a1841a112a0bcc20b004104e61bd813880cf07d403381f882eb0104571406780ce2aea0b9c1c5075105a622483a882a701840b840838106071a019c03302a505760c383b682af014429441558312081a0a8c10309ad04fe1378418825709c4098412980b62c02080c189151103be0248adc819706c458340c984e204ba059c37506360e12058c6dd0db60dc2003c081005a001a055c28b0945023622c8b3481130dec09b407188ca1182026c28b0276128c2118460808b014456b403f80be02fc08880f8804f009c341803f00ba12ea01fc03f0f0e0114031804d0f0e00fc022806300e2210c386882901be0c4442d40718f0e00fc022806100ee017c031807101be01d2038c36b007e0d2c12b825f03e6035404480710c9102263c382d105d21c1c42384290626213a022c53d008a05a40578ac114f20224421883f05ba2082044c08910520b44412408985960b2442d40758ee601363bf82cb0eed00fe026803f00c614f425e403f804e1a0c01f80750eee1dec18884bb0de501d601f853d00ea03543c3824f04b6018402e8089011a1f3c41f8707151207a427a850309a608141e38aa715262b040e483090662057c0b181ad0455023602e86f300ea00fc044806100be012c15080d50f0e0b3416988250fa61d5c1e38a931582050454483310dae13cc546873081130174064403f807e1e1c06f83f080eb00fc3c1407181de1fda026c0270d0500fe1fe8787085210d421b802701aa00fc026838f02a20e3c12f825703ea0114094824f02560d4c3ef8037052e01c40d984cb0b7216ec0104071825204ac2c18587004101361a9804504be095c05481ab03f205d201fc787085210dc21a802701aa00fc030806702b900fe01f84e90d1d00fe12f825703ea0d4c02e87df049e095c03b8297091e132c32240278f0e096c1b5803f00ea02c40268027028a0fac21b80ab0546275459c8415065e11dc22540278f0e00fc214878700ea02c4013804d811a0abc0ab40278f0e01d405881010ed600fc03880d5019602ac5608ab7008a012c0598065011213e4267804d004a009c35d40898a82146c16a87ce809b013416a872d01121d4a026c04d0ead040642782cf05aa20d41578866816302c401f8af30f0e00fc21487871582032c1da877b05c20c4c38140f5802e2a6a065c787086e00fa03ac787007e01d406584370999032e01f84290f0d02ae05582cf05c220fa055c82105aa209203ac00909de00fe03880d50f0e097c12b8155158204fc3c182db05da0b9c03a84f102e620840558009004600fc0658729106a0fd40fc80f5076e0c043e540f581fe040407a40ab854a03543c381250256149404f87cb015607240ea83d90e061e8c28a802914ca14420b9c303060a20920aac78701620114004817302f20554423417985b60bb441f82e701f620820b9c045001214140b982db02ab055416a885e82e7211c36982ed107e10b4206415585b60b3c157882c82a305543f9413f8ffe0b9c3f740b1808a01a403880b081f70bfc12640ef8fa607a438540d58f0e05ec07d80d507c604fc077804500de05ec07d80d5027e03bc02283e300ce05440d08711108e0c54188887f085a217a0a8c0fb01aa0f8c0bd813f01de011403387f30dfa0c541888805085a1fda09fc13f0ffe066c3cd413f8342064c3d740d581aa1a0a07dc42901aa1a0c09f80fb100a067440c40fb81aa05ec07d80ef0d0604fc022815100de05e4033831502e505e63f9819d102105ce380819d0df904fe23c813f01f605ec1df80ef008a00240b080d50d060fac0a88221043e0fa41b3836b091e0ce459c808c827f03ec0bd80ef008a002457183bf02c2005c0a1825b06d605cc110813e82e705ec1df80fb01de01140048161002e0354341814304be095c12d836b02a2019c0b981f908160ea422b844a82a305e40a887c282f3061c0c587ea827f112c20b40ef808203ba07dc0d5066e03ec347868703221a4c0d480d503221a4c245825706ce0dac2478479069a128c21b83850ce503ee06a833701f61e6c1a3848f0f5610dc175895681f705ec0cb81930fd607c409f848b01f504fe12f825715922cbc0bc40fb84ae07c42528805035204fc1f58145077e096c1b5880b15ea12141ed87f306a2202422582a1088e0eec07d41f187d605141ee848f03e103ee07d85f7080e0ea219bcab10f861e6c0c0868e82bb0dbc34f40ef879207540af40d581de1d9c03080d502f61dac0228513077903be06a876f030a1daa06ac17b06d603bc08f811701aa0cdc0a281790a4e0d345708a7102b90cde0778117023e0dac253833708ba275a19bc0d5094e0a942618336897702a402244a781de12ec08b836b023e0d2c23c8429094d03560778117023e018403184bb06d60d2c06a8479094d150e0f78664894f095c253866a81df03bc2b5805d00c2018c02f87470e961bc43a981890a8515ae0778129024e03cc3a0451383aa144a2a1c75b01aa0c543ae40ef81de14f60048037008914ee073822e89d301742a140ef8a7a14ec0bd807f01de0dac02e806100c60cdc06a847906a224342a1817d0fa613a437c45438fee13a437e43378e2a1ffc19b87c28a7b14ec0bd83c902be075412f824f1625) (ReplayFast.packedGroup 6 0x210203dc87501be217202cc7690eda040437a40538fae1ff4080870e809f0ebc1d6883880930eac2914047808e0b3416b88fe808f23f41718900806709bc0cd818f129d00ae19d8b290053017c01c833e804710140114025853614e2011c3e7004a002455d847108ee0fac0128029008e00f403d846d08f201241168043004600240278093086e10c40ed802b00b200cc47588e711ae085c0e686388067032c16c805314be2874019893a819728444fb815d1499024e03d8093058e048c30240938126032c52482d514a5032e16c82eb148d024e47288e305a2238203dc07b11ca043444e407b821e042449d4059918a277c16c89d8809f065c0c5817f118900a6012800907ce11dc238802914f200de0e18a47146a0b745244029804a0fac23c846d08ee11c421b8029007200dc01d833b045a076c03d8a6d01c2013c0c8805880f700940148037086e00ec0ed846d08f200e41168477067600241f584710056038406c804f00b3016410a8217127901663268639039a0ca2027ca1d14220b2c506402b87ce29e2014c3e7004a002423b84710196013c53c807a804b10041f3847108ee024c0128029086211b41f5817308f2013c03d8af300b229b416381d30056291450681f103da190a015c2e5005627fc50e8157129901ee51a82e51491016648e82e51231013e21883eb08e2238457988e911ae224c0f68aa9119e074c03d40298052237c47282dd11c500a601482eb05ca28ea014ca4105c2294a012c47108ee0f9c236840107d6024c0b982b500b223945248af5058e27fc4a68107004a013c18b810700a2062c50e843f15fe24740f4815702ca00a427b89df0a122abc1844025860a10a44858a1d14ba00940ae405988020ad4238847707ce11b41f5809302e60164175810f009e0bfc1828429148e28544828a5515ea00940ae89fa809f100415a83eb08f211b4238831d148e0ef450a843f058e2bd40ce8aff129627ec11d891b009e141c0f489c880b311c4470847115ea233c16388a700b2100415b82b506f20fac46b818502ea2b0c214841d112223a45a080b5039623120bac471119e0fac46b8185058e229c02c88e7055e2bfc218889307e207a40b284f50a0608140e481cd02ea2312157c31d087d05ce06582a3056e0ad419382f505760b4416c88eb11c62bdc15784311122239c46b88e9039e0ecc20484130a5614bc29a84c7160a23140a1830902be083c13c845303ba11140b942bb91ca0b5418e8a528197032c47282cf1481032e16582d911bd024e23b84710126032c4d48221859626520e1c1c314820b2452941c385760b441f140e1876e277a06cc17f03220f6c4f140cb87ce11c4161899c812710041f5847105460adc15a837907ea024c18e81c3019603841fb806307e20cbc201801b032203620e1c31d06f210041f38471083a0c2c21f81db05e2050c0e140e188e211b4527840107ce0ad418e82b705460fac06583f701c2064450840e1842e0eec481802f06f20c9c57884eb0a6a114c222822101c201fc00a80f5082a0bc418542218b1218e420a81d11495024e1fa83ff08020ad42388093133a036620082b5056e0de4151846d00c6275c03f82210b160362201c51914210ffe20082b507ce0fac238809b038a032c1fb819102fe27a21fbc51913b10fd623883f507ee0b4457b89a487ef11dc23889a887eb11c423b83e708020fac15a83f512160c7450e83ff038a27fc02d83f70852107452e80cb016a072c4ef43f788e211dc20082b5056e0de4151830b05e202cc1fb43ff830a06444ff8ae513bd0fde20083e707ed070e03883090386109a1fbc6510b26118c1d443f585a2100415a8471063a26921dec20f02c20ef21f8c40107ce0c2c58e84ef05e2118c07a43eb88e211e44c443e994520b2c51043e394760b2c52343dd839a053a1edc9f7059627d2194c32914c10ef64ab8a57042e28ba194ca5b0652290a1dbc9d90596274a105c3e9057d03c602d80f0826309a409841c1854a05140e040e1847e0382098c20b026107c60f889eb030e23620f8c19d03e10ed61fb83a8871f0bf447740c18182039a1c2c143028e0762197c2a507e60cbc539436f881e009a0e0c3f70829036e13d81c1045608a40a180da86cf050c1b3436b856a00341d4414b8726052a0ffc58303fe15fa1b3c14503690d4e006809e85630f1c15840d78072035c03f4347879208b20bcc17f12a1049613d81250a9205e4131409983da07a44fe40898132022219bca1911f207444e14297851607dc07c4169850a0a5a090ca6b02d20dc2035c17102a601ac090409d84fa0272197c46308d210520eac40303a906f620281bc8543050c0a281b6852f09d414b4129854204a2191c3e9075104a602d84c5025101060ec804106130f0c0b0412f88aa0c8a069c26d01a604ba181c04915bd0a46148803b044d0c060a3814503e90a46113825b02bd05de0fc817703e509be45b88ab030622a212fc25b15f2089a12dc227079a08aa127c3d907f508861ab8a62843f1014221420d83322792105c4dd0521081e10389c5165a2352103c207031e066c4da4207917e060c463401f801e007c07341f1830a232a032c0ed00ca04f20eac3ff0751071e3f687c503161a420cbc9f1119e065c4df41c580c22aea070c45901c208b2026c13b084201320e0c14902f1)))) (q (q (ReplayFast.packedGroup 6 0xdb4130803f0076001c010801900fe012c128825d0286048c08e811f005a024412f815a805b00fc01d807f00960db413080070042048c08f811d02ea125c24a825104ba050c04280a3022a2d14148825b03920ea4016877505921de2016c8610ff220543ea80e107ca061405a8868804302bc0568084800f00fc01d807f01fe012c24b826106da1254128825906ca09741b48143004202ec081808d015e02b408a820f01ae031408b829104b605dc0ee83a900d6037c0b28007108a21cc3fe80b110561c3c40b87d707ca02640188081030a05040944007805a1f4436a870910461cbc0a08057053e0cac003402d85961b4438287cd0fe21cac407802d010205040f481850251023601f803b00fe012c1b2836902460c0c04684e6826f0ba416888488247048c09b88450592217209bc2dd05962102091c823104e0b444154115807e0984128815b02c20f240ee4103954a0474062404b80961dd4037c03f04c2094403740fb954e013a037c0ef163e0932025c2a5092e098424a8259028603ec173804b013a0ea41f7806f00d2018c15e81fd0cf61a342a186b080df03ec17381430096027417182df00de125424b82a507520fbc01f80598d621a34130825903ea1a440c4805880df050c24a8497054a0ea41f783d1013a00fc130836d04ba0da401d807f02be07240378aa5023a047c06280210122021405687f90faa1d6439988150312092a037c85d10ee02b438787fd0fae062402b80b4809f047408f822a809703ec17182e7079a0f241c983af053e08c4575804b00de018c34686a50d5a1acc33d83d9021e1ac420481ef0206013c35b41038282111c1c884fb02d903ee3c281430786040202cc1eb0c85013e24a849307e6016201fc04f155200fc3bc409d892e125415283b4807f00fc34282db009e06943c2404f8ed200fc027868480a31a8417486a4809f014428b851d020605ec027809d01e30bbc176885c813b027417382ef1055027612783ab05de03ec43a404f80a2145c28e810307b202740bd8487009e0fec1768114809f027424380510a2e147408183d9009e03c208ac3ab075a222407d886c80a3040c0bd83d900a205aa087c49704c2096424983ef15fe07cc2134103813a06bc3c24101892e1254152832281e305ec1fd40d9817e045407c40bd8a460f8204ec03f037901661a0846a809321cc16d86a4807f05ec0d181ad021e00fc02c8b110091016e091882b05be2172024c05b04b2098424a849306d2032c1a5816508d60fb40fa80490fea1f4408c885080930b5c16987d700f6012429c407d902e0b5c409405b858a016c06c84e7154e0cc403e88130fa204f43aa407d858a016c1988aa705a60574128825d04560fb4065825908e60d7c14a83fb0a3a145c03e87ed0f92206c080854080fb14e43e287490e4a1f943f4810304320a3c30a405b8196016c16687510f9a203c55585170a3a11bc02783fa80b7032c03e4059807e043c0d681a3036205ec02c80cb00b6027405e807d90261f443aa882300fa2aaa05ec2cd0ee902761b483510076094412e83cf09ce0ad45538327066208ac0b1809d017a207c3f387610e7e054444740bd84a2097411580cb026e1f243a688130e4e207405e80f10cce03343184137819604dc39287e50432199a09bc1370ebe1c6c3aa83ad0432111c29b8538826f2aac27b84d1026d04f642a81510e5d04de125866708be113c39e405b8196059402d84e710261f443aa824b0e5e0ccc2484059807e0da402c834d1515048e17182e9104d04660f5866481d31e04174877c80b300fc08781ad034605ec02c877d0ee21e443a1876905be0f5455587750a2e2a9c28e878f075a0fea03ec517075e29ba02cc063054a068c12e803f021e00ec0bd826106da09441b28369028601f405680af026e021401080c5151629e41e883930a160d5c0748225009e0fec28e851700b100fe01f806d023200fc16382a5021e06b40d181b1092e12540a18491079a0ea41e883ef02f6048c171877482471f5c3fe8877105607ac1d7852302cd0466130803f01b20fbc01d83cf056a2a440d682c70362094409180df03c2077408c412395aa04665438162807f068c0d6810f02f600fc08c80d906d2048c234834882470464273833102e504663ba80f7859a1de201fc123007e055408c80f702e604f40bac17505a60b7c411417590820b34413413d84b202b409e417380760984128825d079e0ad4553822b163e058a0aac0cb02ca1de402dc2d705a61f5c43d807b00b6012455c4123824605940aa80d882cb059416682d71055059642282e31045055601d826104a20d941b4839302aa211417182e91046210401f84e701be078419c81dd08b2058a0aac2d70f01048e130825902ca204c3fa87d102aa0fb40fa885103d61fd4409825104b20974239846f052a216442a803f051e1cbc115812282ab0364411847305be2164420828f015a05543844165892a124c16682d308d60fb41c9803b04c2094412e803f08e611bc1158163039205740b287f10ff2037c0f081dc82cb032c1fd85210a0608240b2828f0f2905963e4881b020202d20aec3ab075a013c436815781be2222091c2190cc1043e0d88784821307ac0b341019026016c3e440e18faa016c42040d9892e12540a182a3079e0ea2065c3d707b21f42049c84d01be) (q (ReplayFast.packedGroup 6 0x4f424780ba827b0a8c07d8994827326dc4e08187118104a64f08183140503be2ef84af063e00140778975051e260c09489a3026710a405d4129800a103c2478442821f177c1b0800482070be417b88f0806f033c01b40ff931a0e3c4d140d7800e076205dc129054a0a8c03ac98d132e0b344d04055852e2ab2023c28b03ed00de156892280571144493402588a2257200bc37b0265003e4e389bd030e230a002c00500aa12d45918017001e2a7403f4005800a17a418f8025006e0a9406b802505a2040a002c02b0952009405d82d100ea03fc002804681ff009405d82d700ea00ac151843b1321035e151898a81770a8c03a82a5131501d601584a9004a0b2c17182dd054a00144cd402b804a00ac06b80bb01fe01d207dc97f051e25c205dc0fb017503fe02a800f15ce0a9423c831f069e17d207dc2e305960a944cd40d7804a01541528075036602ec16582e3133502ee15282a313220b5c4c5407580ea0094152899d0546088203cc377071101d601282a500ea260415182cb12fd01d614782a300ea0b2c4b84075854a25ca015c025005600de15282cb05ba265a015c2a5054600dc0128055008e01d4015800f00aa0a945738479069e0e342fa4075808e0a9415181b3005700ac1478a0705a22822023c2a50546011c51982e91461011e16b82d1147100ae15282a307d20b4450f4025804a101406b402580f20e54007802b02c2005c02a807f01ae08fc023815f00ea009405780ad086202ec07d8185130903ee4fe83151229009603a800f002e015403f80ff0056011c1ca8161073a08fc01282c914562aec0c289f8804b0e540078161073a083c00b82a314462aec4f981850049035e151898f00f20b344d34079854a2662023c2a50546011c06b8a0e808f015415282a3141e011c0568431122e0c5450d402b854a2664151802b00f2035e50b82cd141501e601582a300f2011c02a82a3015e10dc18e81db11f2282c07d8a1880f300ac02a8079015e10dc19b40798546011e50982c9141500ae0158047086e043a023c2a3134e0b344c7402b80aa0a8c0158079015e076c023858101ae269a023c2a5054604e41668047039e28fa09cc9db039a2962015c02b0862043e03a8017073a0a94151810f059214fc0be813c821f0e7400b895702fa2aec4fc402b80aa0a8c03a80d7021e04e405781db005504e621f848b02720b244ab8191145504e64e78191144500ae1ce82a300ea035c087801700aa02b418e813902fa00ac09ecabb13e504e64ee8315122500ae0be8191005607340e5890880570e7400b8055054a0a8c2d582ad0b6216bc0158abb090a27b2087c055054610f451e89db14b202bc18e81cd03b6241c07dc2fd0b55035e1668195139d01e603c8a37059a294203cc2d3059228f203ac59100f2165202ac2a300aa01d416c82cb115d01d602a8075054a0a8c172898a80eb0a944584055854a0a8c4c78999059e22d201ac37504cd008e15282a30046015401a80750eee0b240774055854a1de416682c9000a1e1201ac03500460a9c154805501ae0dfc1b840d7854a04e4002808480ab0a9c154838106e100d601182a5133a043c16580ef1351008e06b82a505461dd44ca898b0ee60b4407d898e800b0a94002899708762672002c13d053a005c00782cf059605444d289a91176008c241848f136626c41dc8447006a10c421b807f154a26bc4d680ad01fe24fc4888055000900d64c4817b036206ac4af896d006a14e45328af082a304f416584890876267a09ec2a3132a10ec4c6413985ba0b244cc4129854a0a8c08cc11513160b4c4c8411585920b7c4cd410f854a0a8c4ca82c9133903be077877b0efa03ec4d24079854a0aa403c40d78206035c15183810eea1dcc53541038546263207dc37f14d503de17d8992818f113406381a881df0e0c3c9838306fa1e5453540e18272127206bc2a3132902ee572843703b5028e06880cd0c550266030811a81230d9c2c6408d84ee0a0a042c085134e267c1698998810b02144d082d7132d021617482d113350206138850f093901be187880680d71234422404583d60112027c1e303d613b4346404b9552043a01fc1890ed100c601887c9033e1f12018c18d03121fb2005c26104b20184056817702a50026005800901f1001e018806b007e0c0c27380070096013c55b87790d0a0b643c0406b800e012c3bc8685059e1dd2027c25106ca09741b484590a5a0ce2018c7850096001c016c77905b61a1200cca970d420b6c4204007800e0174025802d002e125c24a814300de05d400c88410e1221241e1803107510066003804b005a01bc0ba8017092e12540a18019078600ee1fe83a880630f941898850805b012c01f826104a202bc3bc802d059a1dd407780df03b900b6025800700ba018402f80170ef2125c24a8143005a1f6c37d83c307520f9418a87e0805b096413081f3092e12541b48143005a1c4c37f83c307520f9c1f2835102321c62016c779092e12540a1878507860ea41f283150f19001e01d804b007e0984128807f000e0a8c1ca815f02c200b405781dd0062059421b887310920b2c417403180fe094412e804f09061e1407b82a30ee900b6128825d024605d402784830043212400cc82f05922182003c03f007601fc130836d04a2097400380210032023407d83028033) (ReplayFast.packedGroup 6 0x1400387ad03320ec40a28497092a0f2c53383a90e6e0f4456d4039828a0bbc16d82e710f22114094882a805f051435286b305ae0b8c34e81290d3100a600183f900021e54003826104a20974018804f037600bc01c802900b61a2435286b305c61a641e58a6708720784113867f0d5a19dc0ef805280b7001c130836d04a20d9412e836905de0b9c3d6887910560f2c533843903c2089c39b887503be02c4029c21503a218e201cc81705de1a52014c00704ba0944226822907f206ec0148689042e00e2014c00704ba0944226822905de1eb40228028809f000c000804f0f29014611387650ee21c7410a864a809f001c1fc81b70062098412880e90eda02bc21c81d701de18ea01dc04505ae00ea022c817042e21e201fc771042e1e3a01dc855042e204a014c81700521f5a01cc0070d121a54346802982fe192a001c7850f2a00a424484950f2a000401c847d000e125c1308251008a000c1e083bf03b200ec3fe869105ca1fc201dc0070076013c01f80510f5a0b943d2405180a2073443a82e51065014631c821710720b9443c404f8076001c34a8689027a1304359403b800e013c34a81910d11000e24a8497008a001c130825104b210bc01d8145060210d425a81d900a2014c001804f0d11014e0ff809080a305140e3858a8077001424a84970075013e0038193033a1e82022c00506ce075201fc817101e0b9434a4039800e094412e803880531e140008795000e094412e8029007311f411440298f2a00043c28045091211f4128836506d200a41e0803d15660adc19c8111011214ca014c00504a2125401c8007092e09841b68365086a10ec200840507fa0764183803f00520ea4005813500360d4a022c7950002013c2388044809f12243ca40398912083c23e8037007209441b2836908e2011408880bf0a6603ac0448ab3066901160028369069a275c12c80ed000e125c1308495085e10ec200840507fa019c0e283a901ea006c053890d008a01bc3fa40458006162a01bc007006e1e843de82190e4100fe2cf8101024500de54a821704361c9a005c00701de1e7436581d11005000e0c8817d0f91000600081510f090006005876d000200fc3ca848108ea123401a82ef00a221ec3eb804b07aa21dc29180448003002c3b6800302a21e5401b804b007e001c2408475006a013c05780010dda1f9c02f87be8003012c01a826104b207d401f800707aa0fec28f800114fa016c3cc400187aa0984128800703ae00d4025851f0a3a29f428b843901de014c0358343151e1ba4000854080d7050400387b90f7a07ac20484470b362af2029c0070f6a0d0c05786e4809f00d4130825903ea00fc003868d03721adc35886b302820f64027844707f6161428f8abd0872102435640378eda002c00187950902123401a8037019600fc00380530f520fec28f8a7d00d5014e065803f000e0db41b2836905ae1eb41fd851f0a3a29f428b834300a602a40584077800e1eb40e6807b02c901ae1a180af0da9016e1a186c68017000c3ca800b155200dc3ca8aa900a100de01b869c80a30bbc16d806a806f0b5c0aa400b834e002a01ac00707620eb43de402f81e20142001c0030ed900860ba8020800705443ca836506d2016c05d803d006a2b0459c89d505ea10ac00181a700c2026403f811f09020ce2001c36d06ca0da400186e10db20ba40ad4003800e01dc00189570f620ba40a94003806e00bc0e580850fb607ac05a82050006023c28040858ed20d0c272851707a6042203bc00711021ee43f081950762017e1a183d915b100de0ca817d0fb500d63ca815100b602ec042815d00c6018409b817d00be00d41b48077091a00dc1a58640810b1e540a8848d010904de3ed87d105a61f52042cae9010900de01b81cd026e21d205dc1510176006443086a905aa212209ec0070d12073435640bb8f2a054405d805a806f00dc43240bb817610f457f80b681df001c077813d0f6903be0e681cb0dc902ee01a8007092e12541e38ac1083e10ac0e081b901de057c4ab86d910d21f540f580ba82bf098412c81f502c206240af416185da1a320afc00702be0584176868882c3072c176867682bf18dc17681eb0d6103be00387b10d521b8444087db01de072c1ef4035800e098412881d7158200d202dc1510f0a016c3ca415d800e1d920adc48d0161055624686a480b7123402d4153891a1eb20a8c48b0f2904f60e786c28267190c31d81eb026501be03787f88267001c3dc81cd110d04a61e5809c82430c841aa8334817706540e582aa804727344ab401f93260cb44d540058bbe00141ac85f7004612a4002801f074e0e841ce8395054e124c25284a104ae048423b837d017504561b2838a821f025c0eb40d78a8a035c0c8819502fa27ba06bc12902fe083201bc00712ae07343fc403584c2035a00fc01f0bbe0ddc01a84a9006e0e2a01ac0230bbd007e00f85df063604cc01a401f803e00de18f85de803f177c00f84b907420e7401b8b2b02d2109a077c19302fa06544664037803e0e841ca841f0bbe12e40028443091e26e200fc01f0bbe00141ac85e4803f03bc2ef810f000a0a8c1ae801f0bde15d42f980370ac503be2ef80ef063e00141ac85ed004604f400282a505ee05440a984290229054e4bc828f130d0546152848f022904f62ef84af000a))) (q (ReplayFast.packedGroup 6 0x153411984c9007e03242e58211042a091c0f281e7137e10ac4dd4033806615ea02ec27d021d016e11e801e80b305140a1813902fa064c464402b8056009201dc145028e00ea025c04b0b95015e0a2814311e623d40bf88f680ab0c94179403b851200ea029c149028609e41134051895602aa023c015003a011c027c0f300a20d3a002c3a3073e0e5c1d28373000a048201fc279007d005e2f0828d009e005a022c045001a00740a4814306ba121c29d404f967612b4006801d0292050c58a8b3701ce013c2518249045e121c113404f88f611bc116403f8292050c11480c7044d009e0938026806705140a382870065009e249828b0a91009601282850bc100960128251164100960128a9f004e0054006824100fd00e6006801500fd009e54f8b2105262c8a012c027096a2c8414c827704e6090401c8b23007e00942bf403f828a050c029800e804b007400680e50286159c2c48553019a009201cc04f164600fc24c81430071013e226800d003a050c59180e5009e167c24c8928809f050c24c892b039a24c201cc97d039a257a012c921039a247a007c025001d00ce05281f2804f009c2a4803900650136468818113c100e60a2817b001a005401c804d12c200bc0c0824300fe22b2026c17b028a003400a817d0322064c4558963048601fa01cc143028a25dc0bd800d002a253c4ad8951030e10d44548b2300fd00de0a2814312d625ec0be895c806700dc019800d002a2c9c03f403384e609040a2814702860a8414c803308fa10d40548979130e256c4b489ab03e6243c10b81e90b6900de0a281430b1609040da4033853210d40a188f1130e0a644ad803908fa167c10b89aa8057051c0a48275070a0dbc131402592d6060445c401f802e2cec006801d003e0ddc4aa809501d5007e00b84b7153a007c59d8397074a050c135845b0056155c2aa855f004a154a015c01d001a03941cb83a508b600ac1cb800d002a01cc03f82b700b100ae1cb83a508b6163c2c480a30055007e5878b3b001a0074072801704ea12dc59d83a3073e0e5c0a2800d028e00541d28143153a0a640eb809b166e0c7c002807f06ba0d64247803314e6163c2c4855301a2013200bcb3b07460e5c006801d074a050c0278377003e025422d80eb026a09f400b841f006e015402b84110aaa03442d640578aba03442f5405592b6086c4d54037924a249c2288037082216b200fc04f16762c3c04a859f07460e5c006801d074a116c07585d1002e173c15c841f0822007c492404f96760e5c006801d074a039404a845b00ae016c2b685d1019e013c02a85d480b7016c06880cd0ae5016e49384510bb10156256805480b3050c4578895154222e419685d080af2cec2ac4055802a007402a4053890a00ce019826f12ce06044ac4047895a011a028c39f002a29e2027c4b30ab2007400680e50aca172c22880d309c6153c1cb83a5064e116c13685d7046e127c499840f048a0c7c10f404d809a013c49c82e11269013e16782d5126d013644c88970592226a025c2350bad012620282a0808b003400e8149028608a4113845901cd00fe2cf8555019a15a2017c02f006900ee21281f4807300e44ad81cb12f100e60e881cf12a100de2e784510bd500960a68024806b05140a1803192a6258c0be896e805f05140a1817912c100b62588285094500a60348a7a800b00141b54021800a036a00cc0050249002e002804c800f00140384003800a0ea2000c0290f2a11cc01080010006002c018802907f2001c128825d036e00b43b4801900ba0474028401987b200c4003801915fe00bc176895710de0ec405e402f800e0fe40db8058805b002c3b487950002001c005800307f206dc0188259000e0984128876d086610e40fa81d9026500860008003001600a43ca847f006a11cc01887690dea1e441ec80570a462ae2005c007000200a43ca847f005e0084001800b155200b2005c795000600a423f803508e610cc21c8039001605ec1fd851f14fa001c3b6876507ba1e22005c061001605c2010caa9004100b63bc82d30ef9002e554800b004300b4001400b800a096401d825d00521e5423f814504c20da4030811d0a1a07e400584d9007a031427f400b84a20d940308029023a000401b800704ba08a43ca800315520fe41b4833d001610e4010400b84a20d9400183f9000e09841b681d9087a02bc005830d0cb2195c156877480770004001816f0076098412c81f9007e00140018aa9092a125c0a283a907f210f41e38020807f0fe400380ad037d00ee5548ad30f2a10cc3bc877d06221bd201cc3d507a62232017c03f0ec900a6014800300a61e540008003005200e4017844d000e0eb401d87ad03320114554884507ae2b6442282d307f2012400387ad029e01dc3fe403b807200bc2268007075a0bbc16b82e915521ea401d869d1082066406f884d086621441e984d50a3e29f40a781cd0fe900e6554807c805f0514017881700fa2074171809d0796203a017c039005e051402782d705d20b8c025805b00be019c04e809302c9019e1e583c51065017e43681571071012e17182d7028a017c04e80670796012c4454067809620da02fc005092e12540b2885510a20f2c54c405b809e0b5c00383d31552059442a87a914ce066439784d515020b02027c879009e014e5548164809f) (q (ReplayFast.packedGroup 6 0x7c01b8009000a000c0108405003a008c4c0401f8012001c54f8021004e19bc00f8670806f0024003801280470b244c140078012009c0118025000d00ce0368012802b00cc00a82e705da251200bc00b05da005a01aca7f088100ce45188a105be2292007c9d7001e02da010c359004100c618d8020805f0e34010402d87160082015c37d004100a61ba8020804f0d740104001804200042548114804b12cc0104023807a010c05c400586b60012004c31f00120c7c33640218cda00260048668803f0ab418c898c803b08e4327401b915e0b7c45b40198036006417082df11b9006e51088db05ce28b200cc8d905da289200bc2e1132100564a482e1128d002e00588b28027046403a40118c3e18742a8800280172684173898c801300440058359095a119c58c800914d20082008c0170c69001e00382b6801b0afc1cd839914f60044009805480132afc1c4400787820f1c2214005967619a2001c61d0006001400d861b09720c7c5928b1b13722a7424784411662182418c802a800b000c30e8007003212e418f8b25050626e41398a9d06ba0d64247801d0052110c5a180050c1a185c0048606800b2d1c0024009829a008a003c4b9063e2c944dc847b091e00b401240058c1e18642fe812d0c4d000e30e8009002a2c3c18f861f000a0034259843f0886108420080070006128c129824904aa04bc0ec802702b2115c0d080c106c608ac2478386802b0c7c00f861f000b106c00285fe8013187400a8008805300a415f401d856212fc2214015962e2d1c301400d895e108c00e40098c3a0024312861d0012184c004860f063e12cc00a80090c42104403785fc80130c7c2578b3f005e02ac59e8aad159e2ccc1a283730142188c257813b08422b3c0418aad01560d141458065024e124c002847b08de0a5c00480d901860acc04f8263001a0d1c13f402f8c3618443008b3f0c16104403785fa805300a41f78aa903a5002e233800a804b110c0a58024805726844b2818912e9009e02081dc804b1104030842680430d8c1a6401f8966087a006c00d01fd007623284a0803712dc59540198972023200bc46700a100561bb838a801f01a4298400d80d601c2005c4ad09410016002800a800f0014003400380060016024800d001e0012006c00d000a005425a8038802b00d4024400d8092005400284a9002e00340174017828a01240a1801501ae001400c801b002e009200dcb3b0bcd006612482510056175a00bc435070900560028049001f05140a1848b12ed0036024820300650016002802504ea01241c2840f01aa017c2f04005809205140a18005001a003c00a8185032226fa00ac049028a050c4e5817d13e1003e00781450092050c0068005002a005c2ad8027009a01cc0c281911179005e59d800e802b01240a28143051e00c2007c0050092175c100801d0b8500362eb800f009205140a1801d003e005c006831f010225da006c00d028e005400d84930512006200ec03b0bf1003e0028049028e050c2eb82030402166402e803e800b00842ed8005006e119c00f8359047e011a002c005004208fc00f85f8800b0084007804902f6051400a8143000a046c10340058042176c0028015003a11e4247804e8073012402c85d6806f00142be4027809205ec0068015167601fa010c02f009100162ee800f000a01240a2814301ae003400e8027162a039c0108078804f0014024801f028a050c06b814700ee0d8406e8389071a0dd4029843709c10016007804902f605140a18005155a17e400f823f004e01e42478039040d009e00f821d047e011459b4005803a00540078113052e01240bd800d150a091411185f906b202cc03c800501cd003e0248145002a00740a1800f006e17e4013824903ee03f407c80ab0096045c23c8206809701240a2814301ae11b4116804b1382016c4964027804e15f201bc00f002a007400f8037047e07ec07c405387460e5c006801b083e027c03385a300f623ea01bc01f009205140a4814301ae089c116805304f6120c00b80b30092003400d809f00ce015a007c049028605144bb8143001e123c241822d003e1772007c049028a050c007892f1386278c0c0817f11a600dc500400f9242003c0a18941020a01f2007c00f00fa0414086894280b7050c116805b0436007c2e9407d8ab2175c03b85dc80b701240a289e702fe2812007c049028a050c01b805b00fa1214007407d889a086c0a4814300fa02142ab822f04f6005c2b04085847e01dc2e9407d80fa156a02dc1050216227a01bc04902f6003400a807f090a2cec11f85d3043600da024c58b0bba016c02440818bf2123c1c6407d847e173203dc4110bc5008600680150036007c241848f004101de00f80dd002d01c608188ec80df022c071813e80d703fc08180f680cf168c2b8808b0bc5016611c8558809b05140a1813900b20132030c4410816110a005c4ab001500fe00b85c2806716840198275028e050c0eb8097007d017e0a3814909260a14131403f828e050c13a81d7010e0e14207805e806700cc2d08147028600fc1c281db09c2099413e85d70b96021c2b785b7050204c40438145028604ac26d84e30a9e126c1098217048e07944a7403f8066168401f85d680bf03842b7403f8b6e051c0a1805d050215bc134840f028a050c24e80810a8e) (ReplayFast.packedGroup 3 0x25001200bc010800700120004247848d000a000c0318034800b000424780368007002c00b801a80030004018800100061224014802c8007001c00180050066004400680148007001c0108a8b002500060038021000a000c00e8023003e0004015800f1516003600c8107003622ca000c01d00422a2c0008023003e007400280030042009c006876f020e1a0a000c0090001008e036801c801f008400e802b001d007e010801f0416007200fc007003e002400a401f803a0084545401d8046007c01b800500061224003802101f6101400e8a268047)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15920 : (runProg 6 (evenMask 217) (s15920,get4 s15920 0) p15920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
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
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h36 h39 h46 h47 h62 h72 h80 h88 h91 h100 h103 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u61 := (R u47 (R u45 Z2304 45) 47)
  have u13 := (R u47 (R u45 Z2305 45) 47)
  have u111 := (R u47 Z2382 47)
  have u48 := (R u47 (R u45 (R u39 Z2384 39) 45) 47)
  have u43 := (R u47 (R u45 (R u39 Z2393 39) 45) 47)
  have u63 := (R u47 (R u45 (R u39 Z2396 39) 45) 47)
  have u15 := (R u47 (R u45 (R u39 Z2397 39) 45) 47)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s15920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6474 u88 88),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1206,(R Z7636 u88 88),Z1206,Z1206⟩,(R u124 (R u120 Z2665 120) 124),(R Z4926 u15 15)⟩,⟨⟨(R u1 Z195 1),Z6660,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u29 Z1555 29),(R u124 Z3091 124),Z5966⟩,⟨⟨Z567,Z7002,Z567,Z567⟩,Z1963,Z3546,Z6126⟩,⟨⟨Z992,(R (R Z7435 u16 16) u80 80),Z992,Z992⟩,Z2475,Z4256,(R (R Z6324 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6534,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1348,Z7689,Z1348,Z1348⟩,(R u120 Z2815 120),(R Z5011 u63 63)⟩,⟨⟨(R u72 Z328 72),Z6769,(R u72 Z328 72),(R u72 Z328 72)⟩,(R u49 (R u1 Z1675 1) 49),(R Z3258 u111 111),Z6000⟩,⟨⟨(R Z612 u80 80),(R (R (R Z7190 u16 16) u80 80) u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,(R u109 Z2110 109),Z3795,Z6180⟩,⟨⟨Z1008,(R (R Z7462 u16 16) u80 80),Z1008,Z1008⟩,(R u113 Z2516 113),(R (R Z4322 u27 27) u91 91),Z6360⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u124 Z1457 124),Z7753,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u120 (R Z2891 u88 88) 120),(R Z5321 u43 43)⟩,⟨⟨(R u65 Z441 65),Z6795,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1813 u100 100) u103 103),Z3320,Z6046⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z7308 u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2223,Z3857,(R (R Z6234 u16 16) u80 80)⟩,⟨⟨(R u29 Z1044 29),(R Z7501 u88 88),(R u29 Z1044 29),(R u29 Z1044 29)⟩,(R u113 Z2551 113),Z4388,Z6398⟩⟩,⟨⟨⟨(R u65 Z117 65),Z6608,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1497 93),Z7847,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u124 Z3026 124),Z5510⟩,⟨⟨Z501,Z6855,Z501,Z501⟩,(R u36 Z1831 36),Z3456,Z6080⟩,⟨⟨Z933,(R (R (R Z7411 u16 16) u80 80) u88 88),Z933,Z933⟩,(R u124 Z2287 124),(R Z4102 u48 48),Z6288⟩,⟨⟨(R Z1147 u88 88),(R Z7567 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u49 Z2590 49),(R (R (R Z4510 u27 27) u63 63) u91 91),Z6436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6482 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z7644 u88 88),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,(R u49 Z2682 49),(R Z4951 u63 63)⟩,⟨⟨Z256,Z6680,Z256,Z256⟩,(R u93 Z1594 93),(R u124 Z3095 124),Z5976⟩,⟨⟨Z579,Z7017,Z579,Z579⟩,Z1972,Z3585,Z6136⟩,⟨⟨Z996,(R (R Z7443 u16 16) u80 80),Z996,Z996⟩,(R (R Z2484 u80 80) u111 111),Z4262,(R (R Z6332 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1355,Z7697,Z1355,Z1355⟩,(R u120 Z2867 120),Z5074⟩,⟨⟨(R u72 Z380 72),(R (R Z6779 u16 16) u80 80),(R u72 Z380 72),(R u72 Z380 72)⟩,(R u113 (R u65 Z1705 65) 113),Z3264,Z6008⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z7201 u16 16) u80 80),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,Z2150,Z3813,Z6194⟩,⟨⟨Z1024,(R (R Z7473 u16 16) u80 80),Z1024,Z1024⟩,(R u113 Z2521 113),Z4334,Z6368⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6580,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1484 93),Z7781,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2933 113),(R Z5334 u43 43)⟩,⟨⟨Z460,Z6807,Z460,Z460⟩,(R u36 Z1819 36),Z3337,(R Z6054 u88 88)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7371,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R Z2236 u111 111),Z3874,Z6244⟩,⟨⟨Z1095,Z7516,Z1095,Z1095⟩,(R u113 Z2555 113),(R Z4419 u63 63),Z6408⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6616,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u29 Z1503 29),(R u124 Z3033 124),(R (R (R (R Z5693 u27 27) u43 43) u48 48) u91 91)⟩,⟨⟨Z508,Z6880,Z508,Z508⟩,(R u36 Z1835 36),Z3491,Z6088⟩,⟨⟨Z959,(R (R Z7418 u16 16) u80 80),Z959,Z959⟩,(R u109 Z2323 109),Z4130,(R (R Z6300 u16 16) u80 80)⟩,⟨⟨Z1154,(R Z7577 u88 88),Z1154,Z1154⟩,(R u113 Z2604 113),(R Z4536 u48 48),Z6448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6498,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1310,(R Z7659 u88 88),Z1310,Z1310⟩,(R u62 Z2754 62),(R (R Z4967 u27 27) u91 91)⟩,⟨⟨(R u72 Z276 72),Z6730,(R u72 Z276 72),(R u72 Z276 72)⟩,(R Z1629 u16 16),(R u124 Z3102 124),(R Z5984 u88 88)⟩,⟨⟨Z593,(R (R Z7081 u16 16) u80 80),Z593,Z593⟩,(R u39 Z1984 39),Z3620,Z6146⟩,⟨⟨Z1000,(R (R Z7447 u16 16) u80 80),Z1000,Z1000⟩,(R u49 Z2505 49),(R Z4292 u43 43),(R (R Z6344 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1359,Z7733,Z1359,Z1359⟩,(R u120 Z2872 120),(R (R (R Z5132 u27 27) u43 43) u91 91)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R (R Z6784 u16 16) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,(R Z1759 u100 100),Z3300,Z6016⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R Z7237 u88 88),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,Z2177,Z3823,Z6202⟩,⟨⟨Z1031,(R (R Z7487 u16 16) u80 80),Z1031,Z1031⟩,(R u49 Z2526 49),(R Z4348 u43 43),Z6380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6588,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1488 93),Z7797,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u62 Z2965 62),(R (R Z5403 u43 43) u48 48)⟩,⟨⟨Z475,(R Z6818 u88 88),Z475,Z475⟩,(R u36 Z1823 36),Z3373,Z6064⟩,⟨⟨Z906,(R (R (R Z7399 u16 16) u80 80) u88 88),Z906,Z906⟩,(R Z2241 u111 111),Z3881,Z6256⟩,⟨⟨Z1114,Z7525,Z1114,Z1114⟩,Z2575,Z4442,Z6416⟩⟩,⟨⟨⟨Z141,Z6630,Z141,Z141⟩,(R u62 (R u29 Z1510 29) 62),(R u124 Z3083 124),(R Z5732 u43 43)⟩,⟨⟨(R (R Z536 u27 27) u43 43),(R (R Z6941 u16 16) u80 80),(R (R Z536 u27 27) u43 43),(R (R Z536 u27 27) u43 43)⟩,(R u109 Z1905 109),Z3498,Z6106⟩,⟨⟨(R Z983 u91 91),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z983 u91 91),(R Z983 u91 91)⟩,(R (R u109 Z2328 109) u111 111),Z4146,(R (R Z6308 u16 16) u80 80)⟩,⟨⟨Z1193,Z7587,Z1193,Z1193⟩,(R u113 Z2614 113),(R Z4652 u43 43),(R Z6456 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6518,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1323,(R Z7668 u88 88),Z1323,Z1323⟩,(R u120 Z2772 120),(R Z4990 u63 63)⟩,⟨⟨(R u72 Z288 72),Z6755,(R u72 Z288 72),(R u72 Z288 72)⟩,(R (R Z1657 u80 80) u88 88),(R u62 Z3169 62),Z5992⟩,⟨⟨Z600,Z7136,Z600,Z600⟩,(R u39 (R u36 Z2031 36) 39),Z3767,Z6156⟩,⟨⟨Z1004,(R (R Z7454 u16 16) u80 80),Z1004,Z1004⟩,(R u113 Z2511 113),Z4314,Z6352⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6560,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1430,Z7742,Z1430,Z1430⟩,(R u120 Z2880 120),Z5314⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R (R Z6790 u16 16) u80 80),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,Z1763,(R u120 Z3310 120),Z6030⟩,⟨⟨Z722,Z7257,Z722,Z722⟩,Z2185,Z3850,Z6210⟩,⟨⟨(R Z1038 u88 88),Z7495,(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u49 Z2530 49),Z4378,Z6388⟩⟩,⟨⟨⟨(R u1 Z102 1),Z6600,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1492 93),Z7818,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u124 Z2988 124),Z5436⟩,⟨⟨Z489,Z6829,Z489,Z489⟩,(R u36 Z1827 36),Z3430,Z6072⟩,⟨⟨Z926,(R (R Z7405 u16 16) u80 80),Z926,Z926⟩,(R u124 Z2274 124),(R (R Z4074 u27 27) u91 91),Z6264⟩,⟨⟨(R Z1143 u88 88),Z7538,(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u49 Z2579 49),(R (R Z4486 u27 27) u91 91),Z6426⟩⟩,⟨⟨⟨(R u72 Z178 72),Z6644,(R u72 Z178 72),(R u72 Z178 72)⟩,(R u93 Z1531 93),(R u124 Z3087 124),Z5958⟩,⟨⟨(R Z562 u91 91),(R Z6975 u88 88),(R Z562 u91 91),(R Z562 u91 91)⟩,Z1937,Z3505,Z6118⟩,⟨⟨(R Z988 u91 91),(R (R (R Z7429 u16 16) u80 80) u88 88),(R Z988 u91 91),(R Z988 u91 91)⟩,(R u109 Z2360 109),(R Z4196 u15 15),(R (R Z6316 u16 16) u80 80)⟩,⟨⟨(R Z1198 u88 88),Z7605,(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2628,(R (R Z4706 u48 48) u63 63),(R Z6464 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6476 u88 88),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1212,(R Z7637 u88 88),Z1212,Z1212⟩,(R u120 Z2667 120),(R (R Z4936 u15 15) u63 63)⟩,⟨⟨(R u65 Z232 65),Z6662,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u93 Z1581 93),(R u124 Z3092 124),(R (R Z5970 u16 16) u80 80)⟩,⟨⟨Z568,Z7008,Z568,Z568⟩,Z1966,Z3547,Z6130⟩,⟨⟨Z993,(R (R Z7436 u16 16) u80 80),Z993,Z993⟩,Z2478,Z4258,(R (R Z6326 u16 16) u80 80)⟩⟩,⟨⟨⟨Z35,Z6536,Z35,Z35⟩,⟨Z1349,Z7690,Z1349,Z1349⟩,(R u120 Z2818 120),(R Z5023 u43 43)⟩,⟨⟨(R u72 Z329 72),Z6771,(R u72 Z329 72),(R u72 Z329 72)⟩,(R u113 (R u65 Z1695 65) 113),(R Z3260 u111 111),Z6002⟩,⟨⟨Z615,(R (R Z7192 u16 16) u80 80),Z615,Z615⟩,(R u109 Z2115 109),Z3800,Z6182⟩,⟨⟨Z1018,(R (R Z7463 u16 16) u80 80),Z1018,Z1018⟩,(R u113 Z2517 113),Z4326,Z6362⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u124 Z1458 124),Z7762,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u120 (R Z2892 u88 88) 120),(R (R Z5328 u27 27) u91 91)⟩,⟨⟨(R u65 Z446 65),Z6803,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1814 u100 100) u103 103),Z3323,Z6048⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z7332 u88 88),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2224,Z3866,(R (R Z6236 u16 16) u80 80)⟩,⟨⟨(R u93 Z1070 93),(R Z7505 u88 88),(R u93 Z1070 93),(R u93 Z1070 93)⟩,(R u113 Z2552 113),(R Z4402 u48 48),(R Z6402 u88 88)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6610,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u93 Z1499 93),(R u124 Z3028 124),Z5512⟩,⟨⟨Z502,Z6862,Z502,Z502⟩,(R u36 Z1832 36),Z3458,Z6082⟩,⟨⟨Z934,(R (R Z7412 u16 16) u80 80),Z934,Z934⟩,(R u109 Z2314 109),(R Z4120 u63 63),(R (R Z6294 u16 16) u80 80)⟩,⟨⟨Z1148,(R Z7571 u88 88),Z1148,Z1148⟩,(R u49 Z2591 49),Z4518,Z6438⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6486 u88 88),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1286 93),(R Z7645 u88 88),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u113 Z2708 113),(R (R Z4954 u27 27) u91 91)⟩,⟨⟨Z267,Z6692,Z267,Z267⟩,(R u93 Z1595 93),(R u124 Z3096 124),Z5978⟩,⟨⟨Z580,Z7021,Z580,Z580⟩,Z1974,Z3589,Z6138⟩,⟨⟨Z997,(R (R Z7444 u16 16) u80 80),Z997,Z997⟩,(R (R Z2485 u80 80) u111 111),(R (R Z4266 u27 27) u91 91),(R (R Z6334 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6544,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1356,Z7705,Z1356,Z1356⟩,(R u120 Z2868 120),Z5081⟩,⟨⟨(R u72 Z383 72),(R (R Z6780 u16 16) u80 80),(R u72 Z383 72),(R u72 Z383 72)⟩,Z1712,(R u124 (R u120 Z3295 120) 124),Z6010⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z7214,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,Z2151,Z3814,Z6196⟩,⟨⟨Z1025,(R (R Z7480 u16 16) u80 80),Z1025,Z1025⟩,(R u49 Z2523 49),Z4336,Z6374⟩⟩,⟨⟨⟨Z88,Z6582,Z88,Z88⟩,⟨(R u93 Z1485 93),Z7790,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2942,(R (R Z5340 u27 27) u91 91)⟩,⟨⟨Z465,Z6808,Z465,Z465⟩,(R u36 Z1820 36),Z3351,(R Z6056 u88 88)⟩,⟨⟨Z883,Z7376,Z883,Z883⟩,(R Z2237 u111 111),Z3875,(R Z6246 u88 88)⟩,⟨⟨Z1107,Z7521,Z1107,Z1107⟩,(R u113 Z2556 113),(R (R Z4422 u27 27) u91 91),Z6410⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6618,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u29 Z1505 29),(R Z3051 u91 91),(R (R (R (R Z5697 u27 27) u43 43) u63 63) u91 91)⟩,⟨⟨Z509,Z6882,Z509,Z509⟩,(R u36 Z1836 36),Z3493,Z6090⟩,⟨⟨(R Z960 u27 27),(R (R Z7420 u16 16) u80 80),(R Z960 u27 27),(R Z960 u27 27)⟩,(R u109 Z2324 109),Z4136,(R (R (R Z6302 u16 16) u80 80) u88 88)⟩,⟨⟨Z1155,Z7578,Z1155,Z1155⟩,(R u113 Z2605 113),Z4594,(R Z6450 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6500,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1311,(R Z7660 u88 88),Z1311,Z1311⟩,(R Z2757 u56 56),(R Z4978 u63 63)⟩,⟨⟨(R u72 Z277 72),Z6747,(R u72 Z277 72),(R u72 Z277 72)⟩,Z1645,(R u109 (R u93 Z3147 93) 109),Z5986⟩,⟨⟨Z594,Z7088,Z594,Z594⟩,(R u39 Z1987 39),Z3639,Z6148⟩,⟨⟨Z1001,(R (R Z7448 u16 16) u80 80),Z1001,Z1001⟩,(R u113 Z2506 113),(R Z4294 u48 48),(R (R Z6346 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6552,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1413,Z7735,Z1413,Z1413⟩,(R u120 Z2874 120),(R Z5213 u15 15)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z6785 u16 16) u80 80),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,(R Z1760 u100 100),(R u124 (R u120 Z3307 120) 124),Z6020⟩,⟨⟨(R Z719 u80 80),Z7245,(R Z719 u80 80),(R Z719 u80 80)⟩,Z2182,Z3830,Z6204⟩,⟨⟨Z1035,(R (R Z7488 u16 16) u80 80),Z1035,Z1035⟩,(R u49 Z2527 49),(R Z4368 u63 63),Z6382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6590,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1489 93),Z7802,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R Z2970 u60 60),Z5418⟩,⟨⟨Z478,(R Z6822 u88 88),Z478,Z478⟩,(R u36 Z1824 36),Z3375,Z6066⟩,⟨⟨Z907,(R (R Z7400 u16 16) u80 80),Z907,Z907⟩,(R u36 Z2257 36),Z4058,Z6258⟩,⟨⟨Z1119,Z7530,Z1119,Z1119⟩,(R u49 Z2576 49),(R Z4450 u48 48),Z6418⟩⟩,⟨⟨⟨(R u36 Z161 36),Z6632,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u93 Z1527 93),(R u124 Z3084 124),(R (R (R Z5856 u43 43) u48 48) u63 63)⟩,⟨⟨(R Z559 u91 91),(R Z6947 u88 88),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1920 u103 103),Z3500,(R (R Z6110 u16 16) u80 80)⟩,⟨⟨(R Z984 u91 91),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z984 u91 91),(R Z984 u91 91)⟩,(R u109 Z2356 109),Z4162,(R (R Z6310 u16 16) u80 80)⟩,⟨⟨(R Z1195 u88 88),Z7590,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u113 Z2615 113),(R Z4672 u63 63),(R Z6458 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6520,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1327,(R Z7669 u88 88),Z1327,Z1327⟩,(R u120 Z2773 120),(R (R Z4993 u27 27) u91 91)⟩,⟨⟨(R u72 Z289 72),Z6756,(R u72 Z289 72),(R u72 Z289 72)⟩,(R (R Z1658 u80 80) u88 88),(R u62 (R (R Z3181 u46 46) u61 61) 62),Z5994⟩,⟨⟨Z605,Z7151,Z605,Z605⟩,(R u120 Z2070 120),Z3774,Z6172⟩,⟨⟨Z1005,(R (R Z7455 u16 16) u80 80),Z1005,Z1005⟩,(R u113 Z2512 113),Z4315,(R Z6354 u88 88)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1437 u27 27) u60 60),Z7747,(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,(R u120 Z2883 120),(R (R Z5315 u27 27) u91 91)⟩,⟨⟨Z406,(R (R Z6792 u16 16) u80 80),Z406,Z406⟩,Z1765,Z3317,Z6034⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z7277,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z2186,Z3852,Z6222⟩,⟨⟨Z1039,Z7497,Z1039,Z1039⟩,(R u49 Z2531 49),Z4380,Z6390⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6602,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1494 93),Z7826,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R Z2997 u126 126),Z5474⟩,⟨⟨Z491,Z6831,Z491,Z491⟩,(R u36 Z1828 36),Z3451,Z6074⟩,⟨⟨Z930,(R (R Z7406 u16 16) u80 80),Z930,Z930⟩,(R u124 Z2278 124),Z4078,Z6270⟩,⟨⟨(R Z1144 u88 88),Z7546,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u49 Z2586 49),(R (R (R Z4490 u27 27) u43 43) u91 91),Z6428⟩⟩,⟨⟨⟨(R u72 Z179 72),Z6648,(R u72 Z179 72),(R u72 Z179 72)⟩,(R u93 Z1532 93),(R u124 Z3088 124),Z5960⟩,⟨⟨(R Z563 u91 91),(R Z6977 u88 88),(R Z563 u91 91),(R Z563 u91 91)⟩,Z1940,Z3506,Z6120⟩,⟨⟨Z989,(R (R (R Z7431 u16 16) u80 80) u88 88),Z989,Z989⟩,(R u109 Z2364 109),(R (R (R Z4206 u15 15) u27 27) u91 91),(R (R Z6318 u16 16) u80 80)⟩,⟨⟨(R Z1199 u88 88),Z7611,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R (R Z2650 u56 56) u60 60),(R (R Z4909 u27 27) u91 91),(R Z6466 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6478 u88 88),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z7640 u88 88),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,(R u124 (R u120 Z2672 120) 124),(R (R Z4940 u27 27) u91 91)⟩,⟨⟨Z244,Z6674,Z244,Z244⟩,(R u93 Z1583 93),(R u124 Z3093 124),(R (R Z5972 u16 16) u80 80)⟩,⟨⟨Z569,Z7015,Z569,Z569⟩,Z1969,Z3550,Z6132⟩,⟨⟨Z994,(R (R Z7437 u16 16) u80 80),Z994,Z994⟩,(R Z2482 u111 111),Z4259,(R (R Z6328 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6538,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1353,Z7691,Z1353,Z1353⟩,(R u120 Z2822 120),(R Z5028 u63 63)⟩,⟨⟨(R u72 Z334 72),Z6773,(R u72 Z334 72),(R u72 Z334 72)⟩,(R u113 (R u65 Z1701 65) 113),(R Z3261 u111 111),Z6004⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z7197 u16 16) u80 80),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,Z2133,Z3810,Z6184⟩,⟨⟨Z1019,(R (R Z7467 u16 16) u80 80),Z1019,Z1019⟩,(R u113 Z2519 113),Z4328,Z6364⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6576,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1460 u91 91),Z7765,(R Z1460 u91 91),(R Z1460 u91 91)⟩,Z2893,Z5329⟩,⟨⟨Z455,Z6805,Z455,Z455⟩,(R Z1815 u100 100),Z3325,Z6050⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7354,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2225,Z3868,Z6238⟩,⟨⟨(R u93 Z1077 93),(R Z7506 u88 88),(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R u113 Z2553 113),(R Z4417 u63 63),(R Z6404 u88 88)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6612,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1500,(R u124 Z3030 124),(R (R (R Z5526 u27 27) u43 43) u91 91)⟩,⟨⟨Z506,Z6868,Z506,Z506⟩,(R u36 Z1833 36),Z3488,Z6084⟩,⟨⟨(R Z957 u27 27),(R (R Z7415 u16 16) u80 80),(R Z957 u27 27),(R Z957 u27 27)⟩,(R u109 Z2316 109),(R Z4122 u15 15),(R (R Z6296 u16 16) u80 80)⟩,⟨⟨Z1149,(R Z7572 u88 88),Z1149,Z1149⟩,(R u113 Z2602 113),(R Z4532 u43 43),Z6440⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6494,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1287 93),(R Z7651 u88 88),(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2731,Z4957⟩,⟨⟨(R Z268 u8 8),Z6696,(R Z268 u8 8),(R Z268 u8 8)⟩,Z1606,(R u124 Z3097 124),Z5980⟩,⟨⟨Z581,(R (R Z7068 u16 16) u80 80),Z581,Z581⟩,Z1975,Z3613,Z6142⟩,⟨⟨Z998,(R (R Z7445 u16 16) u80 80),Z998,Z998⟩,(R (R Z2486 u80 80) u111 111),Z4270,(R (R Z6336 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1357,Z7706,Z1357,Z1357⟩,(R u120 Z2869 120),Z5089⟩,⟨⟨(R u72 Z386 72),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u72 Z386 72),(R u72 Z386 72)⟩,(R u36 Z1723 36),(R u124 Z3296 124),Z6012⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R Z7227 u88 88),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,Z2156,Z3816,Z6198⟩,⟨⟨Z1029,(R (R Z7482 u16 16) u80 80),Z1029,Z1029⟩,(R u49 Z2524 49),Z4342,Z6376⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6584,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1486 93),Z7793,(R u93 Z1486 93),(R u93 Z1486 93)⟩,Z2946,Z5345⟩,⟨⟨Z471,Z6812,Z471,Z471⟩,(R u36 Z1821 36),Z3352,Z6058⟩,⟨⟨Z894,Z7382,Z894,Z894⟩,(R Z2238 u111 111),Z3878,Z6252⟩,⟨⟨Z1108,Z7522,Z1108,Z1108⟩,(R u113 Z2557 113),Z4426,Z6412⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6620,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u29 Z1506 29),(R u124 Z3080 124),(R (R (R (R Z5701 u27 27) u48 48) u63 63) u91 91)⟩,⟨⟨Z511,(R (R Z6936 u16 16) u80 80),Z511,Z511⟩,(R u36 Z1837 36),Z3495,Z6096⟩,⟨⟨(R Z962 u27 27),(R (R Z7422 u16 16) u80 80),(R Z962 u27 27),(R Z962 u27 27)⟩,(R u109 Z2325 109),Z4138,(R (R (R Z6304 u16 16) u80 80) u88 88)⟩,⟨⟨Z1158,Z7581,Z1158,Z1158⟩,(R u113 Z2612 113),(R Z4600 u43 43),(R Z6452 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6504,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1321,(R Z7666 u88 88),Z1321,Z1321⟩,(R u120 Z2763 120),Z4980⟩,⟨⟨(R u72 Z285 72),(R (R Z6749 u16 16) u80 80),(R u72 Z285 72),(R u72 Z285 72)⟩,(R Z1654 u88 88),(R u109 (R u93 Z3150 93) 109),Z5988⟩,⟨⟨Z595,Z7100,Z595,Z595⟩,(R u39 Z1996 39),Z3756,Z6150⟩,⟨⟨Z1002,(R (R Z7452 u16 16) u80 80),Z1002,Z1002⟩,(R u113 Z2509 113),(R Z4312 u63 63),(R (R Z6348 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6554,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1424,Z7740,Z1424,Z1424⟩,(R u120 Z2877 120),(R (R (R (R Z5253 u15 15) u27 27) u48 48) u91 91)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z6786 u16 16) u80 80),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,(R Z1761 u100 100),(R u124 (R u120 Z3308 120) 124),Z6022⟩,⟨⟨(R Z720 u80 80),Z7248,(R Z720 u80 80),(R Z720 u80 80)⟩,Z2183,Z3847,Z6206⟩,⟨⟨(R Z1036 u88 88),(R Z7489 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u49 Z2528 49),Z4370,Z6384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6592,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1490 93),Z7814,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u124 Z2975 124),Z5422⟩,⟨⟨Z483,(R Z6823 u88 88),Z483,Z483⟩,(R u36 Z1825 36),Z3417,Z6068⟩,⟨⟨Z908,(R (R Z7402 u16 16) u80 80),Z908,Z908⟩,Z2269,Z4062,Z6260⟩,⟨⟨Z1140,Z7532,Z1140,Z1140⟩,(R u49 Z2577 49),(R Z4466 u63 63),Z6420⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6636,(R Z162 u8 8),(R Z162 u8 8)⟩,(R u93 Z1528 93),(R u124 Z3085 124),Z5954⟩,⟨⟨Z560,(R Z6959 u88 88),Z560,Z560⟩,Z1924,Z3501,(R (R Z6112 u16 16) u80 80)⟩,⟨⟨Z985,(R (R (R Z7426 u16 16) u80 80) u88 88),Z985,Z985⟩,(R u109 Z2357 109),(R Z4188 u63 63),(R (R Z6312 u16 16) u80 80)⟩,⟨⟨(R Z1196 u88 88),Z7596,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u113 Z2616 113),(R (R Z4676 u43 43) u48 48),(R Z6460 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6524,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1345,(R Z7672 u88 88),Z1345,Z1345⟩,(R u120 Z2776 120),(R (R (R Z4997 u27 27) u48 48) u91 91)⟩,⟨⟨Z293,Z6763,Z293,Z293⟩,Z1659,(R u62 (R (R Z3182 u46 46) u61 61) 62),Z5996⟩,⟨⟨Z606,Z7157,Z606,Z606⟩,(R u120 (R u72 Z2072 72) 120),Z3793,(R (R Z6176 u16 16) u80 80)⟩,⟨⟨Z1006,(R (R Z7460 u16 16) u80 80),Z1006,Z1006⟩,(R u113 Z2513 113),Z4316,(R Z6356 u88 88)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u124 Z1454 124),Z7748,(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u120 (R Z2889 u88 88) 120),Z5316⟩,⟨⟨(R u1 Z408 1),Z6793,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1811,Z3318,Z6038⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7291,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z2187,Z3854,Z6224⟩,⟨⟨(R Z1040 u88 88),Z7498,(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u49 Z2532 49),Z4385,Z6392⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6604,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1495 93),Z7829,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R (R (R Z3020 u43 43) u60 60) u63 63),(R Z5475 u43 43)⟩,⟨⟨Z497,Z6833,Z497,Z497⟩,(R u36 Z1829 36),Z3452,Z6076⟩,⟨⟨Z931,(R (R Z7408 u16 16) u80 80),Z931,Z931⟩,(R u124 Z2280 124),Z4086,Z6278⟩,⟨⟨(R Z1145 u88 88),Z7548,(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u49 Z2587 49),(R (R (R Z4494 u27 27) u48 48) u91 91),Z6430⟩⟩,⟨⟨⟨(R u72 Z184 72),Z6654,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u93 Z1534 93),(R u124 Z3089 124),Z5962⟩,⟨⟨(R Z564 u91 91),Z6992,(R Z564 u91 91),(R Z564 u91 91)⟩,Z1943,Z3531,(R Z6122 u88 88)⟩,⟨⟨Z990,(R (R (R Z7433 u16 16) u80 80) u88 88),Z990,Z990⟩,Z2472,(R (R Z4234 u15 15) u48 48),(R (R Z6320 u16 16) u80 80)⟩,⟨⟨Z1200,Z7614,Z1200,Z1200⟩,(R u124 (R u120 Z2659 120) 124),(R Z4920 u63 63),(R Z6468 u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z6480 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z7643 u88 88),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,Z2681,Z4943⟩,⟨⟨Z247,Z6676,Z247,Z247⟩,(R u93 Z1593 93),(R u124 Z3094 124),Z5974⟩,⟨⟨Z573,Z7016,Z573,Z573⟩,Z1971,Z3581,Z6134⟩,⟨⟨Z995,(R (R Z7439 u16 16) u80 80),Z995,Z995⟩,(R (R Z2483 u80 80) u111 111),Z4260,(R (R Z6330 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1354,Z7696,Z1354,Z1354⟩,(R Z2839 u103 103),(R Z5041 u63 63)⟩,⟨⟨(R Z352 u103 103),Z6778,(R Z352 u103 103),(R Z352 u103 103)⟩,(R u113 (R u65 Z1704 65) 113),(R Z3263 u111 111),Z6006⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z7199 u16 16) u80 80),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,Z2136,Z3811,Z6192⟩,⟨⟨Z1023,(R (R Z7468 u16 16) u80 80),Z1023,Z1023⟩,(R u113 Z2520 113),Z4333,Z6366⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z7775,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,(R u49 Z2895 49),Z5331⟩,⟨⟨Z459,(R Z6806 u88 88),Z459,Z459⟩,(R Z1817 u103 103),Z3328,Z6052⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z7356,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2235,Z3873,Z6242⟩,⟨⟨Z1091,(R Z7509 u88 88),Z1091,Z1091⟩,(R u113 Z2554 113),(R Z4418 u63 63),Z6406⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6614,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u29 Z1502 29),(R u124 Z3031 124),(R (R (R Z5592 u27 27) u43 43) u91 91)⟩,⟨⟨Z507,Z6877,Z507,Z507⟩,(R u36 Z1834 36),Z3489,Z6086⟩,⟨⟨(R Z958 u27 27),(R (R Z7417 u16 16) u80 80),(R Z958 u27 27),(R Z958 u27 27)⟩,(R u109 Z2317 109),Z4126,(R (R Z6298 u16 16) u80 80)⟩,⟨⟨Z1152,(R Z7575 u88 88),Z1152,Z1152⟩,(R u113 Z2603 113),(R Z4534 u48 48),Z6444⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6496,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1307,(R Z7653 u88 88),Z1307,Z1307⟩,Z2734,(R Z4965 u63 63)⟩,⟨⟨(R Z270 u8 8),Z6704,(R Z270 u8 8),(R Z270 u8 8)⟩,Z1624,(R u124 Z3098 124),(R Z5982 u88 88)⟩,⟨⟨Z585,(R (R Z7077 u16 16) u80 80),Z585,Z585⟩,(R u39 Z1983 39),Z3615,Z6144⟩,⟨⟨Z999,(R (R Z7446 u16 16) u80 80),Z999,Z999⟩,(R u49 Z2503 49),Z4286,(R (R Z6340 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6548,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1358,Z7711,Z1358,Z1358⟩,(R u120 Z2871 120),Z5093⟩,⟨⟨(R u72 Z392 72),(R (R Z6783 u16 16) u80 80),(R u72 Z392 72),(R u72 Z392 72)⟩,Z1737,(R u120 Z3298 120),Z6014⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R Z7231 u88 88),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,Z2176,Z3817,Z6200⟩,⟨⟨Z1030,(R (R Z7485 u16 16) u80 80),Z1030,Z1030⟩,(R u49 Z2525 49),Z4344,Z6378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6586,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1487 93),Z7795,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u62 Z2953 62),(R (R (R Z5357 u27 27) u43 43) u91 91)⟩,⟨⟨Z472,Z6817,Z472,Z472⟩,(R u36 Z1822 36),Z3357,Z6062⟩,⟨⟨Z905,(R (R Z7398 u16 16) u80 80),Z905,Z905⟩,(R Z2240 u111 111),Z3879,Z6254⟩,⟨⟨Z1111,Z7524,Z1111,Z1111⟩,(R u113 Z2558 113),Z4434,Z6414⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6624,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u29 Z1508 29),(R u124 Z3081 124),(R Z5719 u43 43)⟩,⟨⟨Z512,(R (R Z6938 u16 16) u80 80),Z512,Z512⟩,(R u36 Z1838 36),Z3496,Z6102⟩,⟨⟨Z969,(R (R (R Z7423 u16 16) u80 80) u88 88),Z969,Z969⟩,(R u109 Z2326 109),(R (R Z4142 u27 27) u91 91),(R (R Z6306 u16 16) u80 80)⟩,⟨⟨Z1167,Z7582,Z1167,Z1167⟩,(R u113 Z2613 113),(R Z4620 u63 63),(R Z6454 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6508,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1322,(R Z7667 u88 88),Z1322,Z1322⟩,(R u120 Z2764 120),Z4982⟩,⟨⟨(R u72 Z287 72),Z6754,(R u72 Z287 72),(R u72 Z287 72)⟩,(R (R Z1656 u80 80) u88 88),(R u109 (R u93 Z3151 93) 109),Z5990⟩,⟨⟨Z599,(R Z7111 u88 88),Z599,Z599⟩,Z2030,Z3765,Z6154⟩,⟨⟨Z1003,(R (R Z7453 u16 16) u80 80),Z1003,Z1003⟩,(R u113 Z2510 113),Z4313,Z6350⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6556,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1425,Z7741,Z1425,Z1425⟩,(R u120 Z2878 120),Z5313⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R (R Z6787 u16 16) u80 80),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,(R Z1762 u100 100),(R u124 Z3309 124),Z6024⟩,⟨⟨(R Z721 u80 80),Z7249,(R Z721 u80 80),(R Z721 u80 80)⟩,Z2184,Z3849,Z6208⟩,⟨⟨(R Z1037 u88 88),Z7490,(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u49 Z2529 49),(R (R Z4374 u27 27) u91 91),Z6386⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6598,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1491 93),Z7816,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u124 Z2976 124),Z5434⟩,⟨⟨Z488,(R Z6828 u88 88),Z488,Z488⟩,(R u36 Z1826 36),Z3427,Z6070⟩,⟨⟨Z923,(R (R Z7403 u16 16) u80 80),Z923,Z923⟩,(R u124 Z2271 124),Z4070,Z6262⟩,⟨⟨(R Z1142 u88 88),Z7533,(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u49 Z2578 49),(R (R Z4470 u27 27) u91 91),Z6424⟩⟩,⟨⟨⟨(R u72 Z173 72),Z6640,(R u72 Z173 72),(R u72 Z173 72)⟩,(R u93 Z1529 93),(R u124 Z3086 124),Z5956⟩,⟨⟨(R Z561 u91 91),(R Z6971 u88 88),(R Z561 u91 91),(R Z561 u91 91)⟩,Z1936,Z3503,Z6114⟩,⟨⟨(R Z986 u91 91),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u109 Z2359 109),(R Z4194 u15 15),(R (R Z6314 u16 16) u80 80)⟩,⟨⟨(R Z1197 u88 88),Z7604,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u113 Z2617 113),(R (R Z4692 u43 43) u63 63),(R Z6462 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1347,Z7688,Z1347,Z1347⟩,(R Z2785 u126 126),(R (R (R Z5001 u27 27) u63 63) u91 91)⟩,⟨⟨Z298,(R Z6767 u88 88),Z298,Z298⟩,(R u49 (R u1 Z1669 1) 49),(R u62 (R (R Z3183 u46 46) u61 61) 62),Z5998⟩,⟨⟨Z611,(R (R Z7188 u16 16) u80 80),Z611,Z611⟩,(R u120 (R u72 Z2076 72) 120),Z3794,Z6178⟩,⟨⟨Z1007,(R (R Z7461 u16 16) u80 80),Z1007,Z1007⟩,(R u113 Z2514 113),Z4318,Z6358⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u124 Z1455 124),Z7749,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u120 (R Z2890 u88 88) 120),Z5318⟩,⟨⟨(R u65 Z434 65),(R Z6794 u88 88),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1812 u100 100) u103 103),Z3319,(R (R Z6042 u16 16) u80 80)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7306 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2188,Z3855,Z6228⟩,⟨⟨(R Z1041 u88 88),Z7500,(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u113 Z2549 113),Z4387,Z6396⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6606,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1496 93),Z7831,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R (R Z3023 u27 27) u43 43) u60 60),(R Z5480 u63 63)⟩,⟨⟨Z500,Z6847,Z500,Z500⟩,(R u36 Z1830 36),Z3455,Z6078⟩,⟨⟨Z932,(R (R Z7410 u16 16) u80 80),Z932,Z932⟩,(R u124 Z2284 124),Z4094,Z6284⟩,⟨⟨Z1146,Z7551,Z1146,Z1146⟩,(R u49 Z2588 49),(R (R (R Z4496 u27 27) u48 48) u91 91),Z6434⟩⟩,⟨⟨⟨(R Z191 u100 100),Z6658,(R Z191 u100 100),(R Z191 u100 100)⟩,(R Z1552 u126 126),(R u124 Z3090 124),Z5964⟩,⟨⟨Z565,Z6994,Z565,Z565⟩,Z1962,Z3545,(R Z6124 u88 88)⟩,⟨⟨Z991,(R (R Z7434 u16 16) u80 80),Z991,Z991⟩,Z2473,Z4254,(R (R Z6322 u16 16) u80 80)⟩,⟨⟨Z1203,Z7617,Z1203,Z1203⟩,(R u120 Z2661 120),(R (R (R Z4925 u15 15) u27 27) u91 91),(R Z6470 u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15920 ok15920)
