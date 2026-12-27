import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34237 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408153) (lf 7969822183543728963604) (lf 286725)) (node (lf 352291) (lf 7822104113566684741648) (lf 352291) (lf 352291)) (node (lf 4362592303) (lf 131952938975276) (lf 4362592303) (lf 4362592303)) (node (lf 8389369933) (lf 1130533258909286422) (lf 8389369933) (lf 8389369933))) (node (node (lf 42333143965709) (lf 3424597) (lf 129753513033766) (lf 42333143965709)) (node (lf 59926403915789) (lf 9664692240) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035937878814244998) (lf 1008905280899776564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638241477) (lf 138004279394352) (lf 15638241477) (lf 15638241477))) (node (node (lf 1220629) (lf 89619862355984) (lf 9002758795676143108132) (lf 1220629)) (node (lf 92487031301390908245950482) (lf 98966515908636) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 925713) (lf 8265096218100487585864) (lf 925713) (lf 925713)) (node (lf 8523751535) (lf 15570108424) (lf 8523751535) (lf 8523751535))) (node (node (lf 7896026205551489900690) (lf 963875879145463872) (lf 1153056753127964720) (lf 7896026205551489900690)) (node (lf 9076653869361651826838) (lf 109961766567966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441649815) (lf 1269768) (lf 119311441649815) (lf 119311441649815)) (node (lf 65427854778423) (lf 129751768203276) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 1335443) (lf 3391789) (lf 118757322850326) (lf 1335443)) (node (lf 1368103) (lf 8264852992934283558928) (lf 1368103) (lf 1368103)) (node (lf 70922862534705) (lf 105564793733166) (lf 70922862534705) (lf 70922862534705)) (node (lf 778271) (lf 16845946950) (lf 778271) (lf 778271))) (node (node (lf 774698310208405636) (lf 3490145) (lf 118759604551736) (lf 774698310208405636)) (node (lf 8707709974640019669132) (lf 95667712540696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 4899512329) (lf 109963377180726) (lf 4899512329) (lf 4899512329)) (node (lf 16040927463) (lf 1153022670079524920) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235091) (lf 810733699330375708) (lf 8707755005684329529380) (lf 117108257235091)) (node (lf 93091568025198314593337380) (lf 900805695837372444) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 116556688949324) (lf 14430134419) (lf 14430134419)) (node (lf 62129856946281) (lf 882796790993436680) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10330573028832560988180) (lf 116559171977292) (lf 9445831945212029468728) (lf 10330573028832560988180)) (node (lf 106115288703129) (lf 1080950780309930014) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348761) (lf 127553751547912) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672121417788) (lf 8707754992490189996044) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 1071939182068629526) (lf 13221666949)) (node (lf 3825524745) (lf 95667175669776) (lf 3825524745) (lf 3825524745)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 843877) (lf 137999715532836) (lf 843877) (lf 843877))) (node (node (lf 6420178585566483398790) (lf 3277173) (lf 127556637229126) (lf 6420178585566483398790)) (node (lf 131403384971407) (lf 109961363914776) (lf 131403384971407) (lf 131403384971407)) (node (lf 127557845983428) (lf 1008906380545622070) (lf 127557845983428) (lf 127557845983428)) (node (lf 1080992019110461640) (lf 1108019656671526939) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7822230220957885309074) (lf 89620801486878) (lf 1107976775717486630) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1008892086894460956) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311307530389) (lf 123159530176596) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990184) (lf 140746078683144) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 253979) (lf 14228414548) (lf 8781713156148537688168) (lf 253979)) (node (lf 1548443) (lf 810742499382820908) (lf 1548443) (lf 1548443)) (node (lf 123709622395033) (lf 1044920335097200652) (lf 123709622395033) (lf 123709622395033)) (node (lf 70926889394241) (lf 135249460641806) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 4899151881) (lf 3227973) (lf 91270471270436) (lf 4899151881)) (node (lf 3154485291) (lf 864770301748576272) (lf 3154485291) (lf 3154485291)) (node (lf 1026937276696404162) (lf 7822320306140008218676) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1990891) (lf 891803996086911014) (lf 1990891) (lf 1990891))) (node (node (lf 10035244958226898321416) (lf 3408255) (lf 130857722298476) (lf 10035244958226898321416)) (node (lf 7583703087) (lf 86871887822876) (lf 7583703087) (lf 7583703087)) (node (lf 909383) (lf 954868682440998976) (lf 909383) (lf 909383)) (node (lf 68726792478765) (lf 972858889278226440) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118207768879251) (lf 11677491246) (lf 972885277557686320) (lf 118207768879251)) (node (lf 93696104730989123407757334) (lf 8264952079822667284510) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 1080987064327864416) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 1098987168514752520) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 963864884029259820) (lf 4362575901) (lf 4362575901)) (node (lf 2056415) (lf 1071941932995690510) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3440925) (lf 9002893894868871446548) (lf 1106053)) (node (lf 1400995) (lf 6346382602065745772560) (lf 1400995) (lf 1400995)) (node (lf 4228309023) (lf 94566456721452) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 11007123492) (lf 15101304989) (lf 15101304989))) (node (node (lf 42334217805837) (lf 3424599) (lf 12348489776) (lf 42334217805837)) (node (lf 90673421238059478307651596) (lf 7379400274593406222360) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 4899528773) (lf 12080611380) (lf 4899528773) (lf 4899528773)) (node (lf 15906676901) (lf 134150821412912) (lf 15906676901) (lf 15906676901))) (node (node (lf 29139004497941) (lf 734173610880778264) (lf 891802890870849572) (lf 29139004497941)) (node (lf 12282388627) (lf 7896026204447548293148) (lf 12282388627) (lf 12282388627)) (node (lf 7584096333) (lf 8855446071655795523656) (lf 7584096333) (lf 7584096333)) (node (lf 69826438324271) (lf 16509747208) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1253401) (lf 13087801408) (lf 9445615772429915291704) (lf 1253401)) (node (lf 3825655861) (lf 1008893184392658974) (lf 3825655861) (lf 3825655861)) (node (lf 135804116066455) (lf 91269867290632) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 140746884644876) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 872488965) (lf 3408175) (lf 134150485868566) (lf 872488965)) (node (lf 819750800901554310) (lf 711647914417700880) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11806492703664705601584) (lf 900815591442022446) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 14967038111) (lf 15838961772) (lf 14967038111) (lf 14967038111))) (node (node (lf 1171471) (lf 3228003) (lf 134152767569976) (lf 1171471)) (node (lf 26941189316623) (lf 7379508360984463310872) (lf 26941189316623) (lf 26941189316623)) (node (lf 7047159881) (lf 1080963973643862070) (lf 7047159881) (lf 7047159881)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527))) (node (node (lf 86321931657349) (lf 107212853313564) (lf 8707908128071660404772) (lf 86321931657349)) (node (lf 101716973740181) (lf 1080949679992700956) (lf 101716973740181) (lf 101716973740181)) (node (lf 46734814781461) (lf 15033172044) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584210993) (lf 1062940778772611080) (lf 7584210993) (lf 7584210993))) (node (node (lf 101715094462613) (lf 131948912148547) (lf 8560262135479863541828) (lf 101715094462613)) (node (lf 101717040857240) (lf 7084333445201925619756) (lf 101717040857240) (lf 101717040857240)) (node (lf 48933972287513) (lf 138004682096648) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457138711704186634616894) (lf 6051207674188580175886) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764803079) (lf 3473723) (lf 7969822184643240591382) (lf 4764803079)) (node (lf 3288637449) (lf 7084360451406527102992) (lf 3288637449) (lf 3288637449)) (node (lf 1630403) (lf 1008901982364893230) (lf 1630403) (lf 1630403)) (node (lf 942187) (lf 1130512369127571492) (lf 942187) (lf 942187))) (node (node (lf 783713206245908614) (lf 3449251) (lf 140750776959046) (lf 783713206245908614)) (node (lf 855780147877691534) (lf 83571205832728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15772246155) (lf 900825483691229248) (lf 15772246155) (lf 15772246155)) (node (lf 131957033566408) (lf 747675606019325960) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1237015) (lf 10940039198) (lf 9445615762534310641702) (lf 1237015)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510599237781) (lf 14228095060) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986913395) (lf 1044936275599491080) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269899) (lf 116556554731587) (lf 9445840982098098176110) (lf 1269899)) (node (lf 1564827) (lf 7896026213243641315372) (lf 1564827) (lf 1564827)) (node (lf 1008925627771322520) (lf 16845488142) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 17248944320) (lf 747675606690611214) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 5033271307) (lf 3211591) (lf 118758262374436) (lf 5033271307)) (node (lf 15772000427) (lf 1080943082922934288) (lf 15772000427) (lf 15772000427)) (node (lf 1026937276495052932) (lf 954862082686812212) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 1130531060959739942) (lf 1990819) (lf 1990819))) (node (node (lf 9731948684) (lf 3539327) (lf 135255903092846) (lf 9731948684)) (node (lf 3288702993) (lf 774704906136551452) (lf 3288702993) (lf 3288702993)) (node (lf 7449698319) (lf 963875881829974080) (lf 7449698319) (lf 7449698319)) (node (lf 68726792233005) (lf 828744798566531080) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834823) (lf 12080930868) (lf 1153030364848504880) (lf 100615582834823)) (node (lf 105015777091751) (lf 7379517371482252951582) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 16107143280) (lf 65426915254295) (lf 65426915254295)) (node (lf 134706416615636) (lf 1153040260453302280) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10551960965571011592206) (lf 1015875) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 94566456328236) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 828747553519894548) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 108861583835156) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 9003074038853966594068) (lf 1597573)) (node (lf 6778429477) (lf 7822122127965194256400) (lf 6778429477) (lf 6778429477)) (node (lf 8523341855) (lf 819750794793762862) (lf 8523341855) (lf 8523341855)) (node (lf 6510338135) (lf 393243) (lf 6510338135) (lf 6510338135))) (node (node (lf 95117487743115) (lf 3359067) (lf 15570108464) (lf 95117487743115)) (node (lf 130303739125925) (lf 702645113209454616) (lf 130303739125925) (lf 130303739125925)) (node (lf 5973286983) (lf 864791189114060854) (lf 5973286983) (lf 5973286983)) (node (lf 9003074085041038983332) (lf 140747891277872) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 29139004465157) (lf 10939990040) (lf 1071946878650023972) (lf 29139004465157)) (node (lf 1482805) (lf 864776895462899740) (lf 1482805) (lf 1482805)) (node (lf 12396716473472743178256) (lf 131954818023496) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192090799) (lf 891802890870751240) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 31337759301641) (lf 109956263641123) (lf 9445624779629170049080) (lf 31337759301641)) (node (lf 3825655833) (lf 116558836432926) (lf 3825655833) (lf 3825655833)) (node (lf 9076770979996205891734) (lf 101165472088072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805122822326) (lf 891789696731316236) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 7969732112650693017622) (lf 2483134469)) (node (lf 8486322024707295297670) (lf 7822194185559232315408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 11677564974) (lf 141300197728441) (lf 141300197728441)) (node (lf 141302345490649) (lf 16375832692) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 3154370575) (lf 3178857) (lf 118760409858116) (lf 3154370575)) (node (lf 61026049777679) (lf 8264961083723387158552) (lf 61026049777679) (lf 61026049777679)) (node (lf 119310502125765) (lf 116560447045686) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781927) (lf 1130531063107223622) (lf 16577781927) (lf 16577781927))) (node (node (lf 117108257235077) (lf 10940022812) (lf 9076870031144286797860) (lf 117108257235077)) (node (lf 103916265447589) (lf 8265096193911231774748) (lf 103916265447589) (lf 103916265447589)) (node (lf 51132995510293) (lf 131949717749836) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969261) (lf 101158828245000) (lf 8657969261) (lf 8657969261))) (node (node (lf 101165338640532) (lf 1597516) (lf 9076770970644182138950) (lf 101165338640532)) (node (lf 499755) (lf 783720901484331052) (lf 499755) (lf 499755)) (node (lf 119311441764553) (lf 140747891277832) (lf 119311441764553) (lf 119311441764553)) (node (lf 70927023841393) (lf 9529851918) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355835527) (lf 3375425) (lf 9076680872263355498518) (lf 13355835527)) (node (lf 7046733833) (lf 810727106220032016) (lf 7046733833) (lf 7046733833)) (node (lf 46734412161093) (lf 11677974574) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 1071946881670430756) (lf 1925349) (lf 1925349))) (node (node (lf 1140973581) (lf 3391869) (lf 134154915053656) (lf 1140973581)) (node (lf 1071961176664227982) (lf 8855446045267516456984) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 59928551710733) (lf 963875879145537600) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 1152999578522468360) (lf 15906726091) (lf 15906726091))) (node (node (lf 30238650327059) (lf 783720904101576748) (lf 9003056034351061729318) (lf 30238650327059)) (node (lf 65424767508503) (lf 94568603549726) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510330671253) (lf 1008923972597448790) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 891820483057057800) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606860) (lf 14362894422) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 864785691555921964) (lf 2056371) (lf 2056371)) (node (lf 104576584825608356753915930) (lf 85221681004558) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3162371) (lf 7305739393590442262542) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11476787339) (lf 3408207) (lf 134151425392676) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 116557896908816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839052807) (lf 98964368621620) (lf 5839052807) (lf 5839052807)) (node (lf 7047258181) (lf 1153012774474874918) (lf 7047258181) (lf 7047258181))) (node (node (lf 1543675923) (lf 774708755769425936) (lf 140753998184566) (lf 1543675923)) (node (lf 62125695672337) (lf 8264925057125391384604) (lf 62125695672337) (lf 62125695672337)) (node (lf 794701) (lf 1008911878103760960) (lf 794701) (lf 794701)) (node (lf 132507057823917) (lf 1153003976569045000) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118208171532435) (lf 954863187500105782) (lf 1062977062656868400) (lf 118208171532435)) (node (lf 135802102669463) (lf 100066161770526) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 108862054031430) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1103514964915290292) (lf 1153052355081388040) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 105014031999119) (lf 1597566) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953559221) (lf 954857687458938924) (lf 12953559221) (lf 12953559221)) (node (lf 1810525) (lf 1130534358286712852) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 130851816718356) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 10066722838) (lf 1597575)) (node (lf 1026919682631049378) (lf 6420178585559972954128) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 12819292335) (lf 819750798149206062) (lf 12819292335) (lf 12819292335)) (node (lf 778327) (lf 16845832248) (lf 778327) (lf 778327))) (node (node (lf 95118293082253) (lf 3539291) (lf 16509747248) (lf 95118293082253)) (node (lf 846771849111306380) (lf 8264916047727113371672) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 48933166964745) (lf 864791192335286326) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1044936279022436408) (lf 7047274535) (lf 7047274535))) (node (node (lf 83418980840614172431630340) (lf 89620399243288) (lf 8707691955289546227748) (lf 83418980840614172431630340)) (node (lf 64325255864357) (lf 900805692481929244) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 963886874261880908) (lf 14430150867) (lf 14430150867)) (node (lf 131957436268718) (lf 1098968476816801800) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 48929945329673) (lf 13423370312) (lf 8781695115361749106744) (lf 48929945329673)) (node (lf 4362543129) (lf 123155906297886) (lf 4362543129) (lf 4362543129)) (node (lf 53332287348821) (lf 108862053597192) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 1152998479011119116) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 747680004737122326) (lf 10000375941)) (node (lf 7046750245) (lf 7084333429808762830864) (lf 7046750245) (lf 7046750245)) (node (lf 140750441922748) (lf 116559910174766) (lf 140750441922748) (lf 140750441922748)) (node (lf 1153045214564942040) (lf 17181925504) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96216999387271) (lf 3309933) (lf 134153572876356) (lf 96216999387271)) (node (lf 91277957943850287122137102) (lf 8265006119719660945432) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118760746303684) (lf 117659958689846) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584161865) (lf 1130533264412213352) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136348821) (lf 85770363232284) (lf 972868784883105830) (lf 117110136348821)) (node (lf 134702591025317) (lf 8265105201110486532124) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726248130400632852) (lf 8456732748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 127550328537096) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 118759605084310) (lf 10939777100) (lf 9445777919608686968920) (lf 118759605084310)) (node (lf 94905178124558540946620442) (lf 8264952087519248678956) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 119311441666201) (lf 1130494775330652172) (lf 119311441666201) (lf 119311441666201)) (node (lf 70927023743041) (lf 127552879132686) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 891803995751956615) (lf 3522881) (lf 8781713111068560949270) (lf 891803995751956615)) (node (lf 7046897673) (lf 100065222246416) (lf 7046897673) (lf 7046897673)) (node (lf 97926681115941660810297348) (lf 7822284277342989189172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925351) (lf 137999849750566) (lf 1925351) (lf 1925351))) (node (node (lf 26939175837705) (lf 3506557) (lf 130857453863016) (lf 26939175837705)) (node (lf 26941189365777) (lf 10201563160) (lf 26941189365777) (lf 26941189365777)) (node (lf 59928551661581) (lf 105561438388288) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 81367081844744) (lf 15772246187) (lf 15772246187))) (node (node (lf 84022336846697872777953286) (lf 11544059948) (lf 882806686598234160) (lf 84022336846697872777953286)) (node (lf 93694038668630720082395158) (lf 8855220868584682405918) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002018649834406036) (lf 14362329174) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007157) (lf 1098986069003108360) (lf 2007157) (lf 2007157))) (node (node (lf 846763051944411276) (lf 15033720928) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 105564659515436) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056413) (lf 1130511268139532302) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 82473304375316) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1155085) (lf 3162451) (lf 101166210285606) (lf 1155085)) (node (lf 59926403964941) (lf 123154966773776) (lf 59926403964941) (lf 59926403964941)) (node (lf 127007083520135) (lf 954862085371232308) (lf 127007083520135) (lf 127007083520135)) (node (lf 7852564517) (lf 108862053597232) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013723795) (lf 1080943082922860560) (lf 7969741127546529169444) (lf 12013723795)) (node (lf 62126769446929) (lf 7379508363183486566428) (lf 62126769446929) (lf 62126769446929)) (node (lf 925769) (lf 12885934144) (lf 925769) (lf 925769)) (node (lf 131957302050988) (lf 12348489736) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 118209782210711) (lf 100066497904694) (lf 1099008059235991600) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 864777998329970718) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 85221680726024) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975260727) (lf 9395634188) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 999903581552459918) (lf 6420151563962208682000) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058205) (lf 8855446056262632734764) (lf 12685058205) (lf 12685058205)) (node (lf 6510321693) (lf 85222217875478) (lf 6510321693) (lf 6510321693)) (node (lf 3178773) (lf 8707601874500905631764) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 9002839851673342902292) (lf 548869)) (node (lf 417827) (lf 7895891089861657165840) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 1080958477025542188) (lf 4362592287) (lf 4362592287)) (node (lf 6241755165) (lf 1071941933532561430) (lf 6241755165) (lf 6241755165))) (node (node (lf 42334217707533) (lf 3539285) (lf 130853024677926) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 9664708624) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8486466154191170060422) (lf 1008905281033994292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 138004547862576) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496403) (lf 89619862372368) (lf 9076545771971115532324) (lf 15944596496403)) (node (lf 12282405043) (lf 810733703155580956) (lf 12282405043) (lf 12282405043)) (node (lf 6510190665) (lf 116561655005256) (lf 6510190665) (lf 6510190665)) (node (lf 69826572574767) (lf 15838576648) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026202252887867526) (lf 1080969471201927232) (lf 7305793459875714990136) (lf 7896026202252887867526)) (node (lf 9076653868811560468630) (lf 900806795214782494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 2056200) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390102) (lf 130851279847436) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1597587) (lf 3440941) (lf 127553416003606) (lf 1597587)) (node (lf 3691372583) (lf 8855148803294062952464) (lf 3691372583) (lf 3691372583)) (node (lf 11806208975238779568176) (lf 864786794422992942) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8523603999) (lf 14496522328) (lf 8523603999) (lf 8523603999))) (node (node (lf 774704907479523466) (lf 3514795) (lf 127555697705016) (lf 774704907479523466)) (node (lf 1062952877763625100) (lf 783709906368053272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 57730333745221) (lf 954863182198439990) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577798375) (lf 891820488761327684) (lf 16577798375) (lf 16577798375))) (node (node (lf 99516339626131) (lf 864776894858919964) (lf 9076689887159191650340) (lf 99516339626131)) (node (lf 93091568025198314593337364) (lf 954848888547278876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16309182611) (lf 14362001484) (lf 16309182611) (lf 16309182611)) (node (lf 7584211053) (lf 891803990382395400) (lf 7584211053) (lf 7584211053))) (node (node (lf 84628054252196339615170568) (lf 116553870311491) (lf 7969885260326791331908) (lf 84628054252196339615170568)) (node (lf 864792845495992472) (lf 1080950780444147742) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 48934106505241) (lf 138004279394312) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852565098911132447113276) (lf 8707836057283482812428) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221798021) (lf 3359035) (lf 1098960780235505686) (lf 13221798021)) (node (lf 7046897703) (lf 783705508321542160) (lf 7046897703) (lf 7046897703)) (node (lf 614467) (lf 963865986225324078) (lf 614467) (lf 614467)) (node (lf 942181) (lf 828752501791981604) (lf 942181) (lf 942181))) (node (node (lf 711647915559436422) (lf 3162487) (lf 129755660517446) (lf 711647915559436422)) (node (lf 105015105872015) (lf 954846689524023320) (lf 105015105872015) (lf 105015105872015)) (node (lf 630859) (lf 131953610063926) (lf 630859) (lf 630859)) (node (lf 131957033582820) (lf 9395339272) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7822230218758660702340) (lf 954852741804097566) (lf 1153012772662280230) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 131951865233436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 117112149942421) (lf 1008922873085821012) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663541484) (lf 882806686598234120) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1286299) (lf 14227767363) (lf 9445795942803289505896) (lf 1286299)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 1008925627905638552) (lf 1071941932861472780) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 70926084087873) (lf 140747018862606) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 79791760533807327459983364) (lf 3293509) (lf 11006246948) (lf 79791760533807327459983364)) (node (lf 7181033515) (lf 8265042144118633463824) (lf 7181033515) (lf 7181033515)) (node (lf 954873085387358340) (lf 8265042163909842763828) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1925315) (lf 1130512369261789222) (lf 1925315) (lf 1925315))) (node (node (lf 9731948684) (lf 3441023) (lf 134156257230956) (lf 9731948684)) (node (lf 35737416622097) (lf 7084324429206577840156) (lf 35737416622097) (lf 35737416622097)) (node (lf 581647) (lf 954868682575216704) (lf 581647) (lf 581647)) (node (lf 68727060930637) (lf 1062930883167813640) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 87421443301511) (lf 95668451393582) (lf 1153029265336860720) (lf 87421443301511)) (node (lf 101717107957927) (lf 98966650126366) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254355) (lf 15033401440) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101522781798484) (lf 1153030364848504840) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302559) (lf 16107724912) (lf 1302559) (lf 1302559)) (node (lf 8389140541) (lf 1008900880974053420) (lf 8389140541) (lf 8389140541)) (node (lf 1826971) (lf 1130534357884059662) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 9932505108) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138821) (lf 3473693) (lf 9002983966861419020308) (lf 1138821)) (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 8523341879) (lf 8264952088618760306734) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 16845668388) (lf 14832803997) (lf 14832803997))) (node (node (lf 81000834017446539126980612) (lf 3490135) (lf 13153894448) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 8264843990133075312664) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 48933166964805) (lf 12080627764) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443547845) (lf 138005084799024) (lf 16443547845) (lf 16443547845))) (node (node (lf 46731190542357) (lf 810737553325326360) (lf 972867685371478052) (lf 46731190542357)) (node (lf 16308953267) (lf 8264961085922410414108) (lf 16308953267) (lf 16308953267)) (node (lf 6510190609) (lf 123158724870216) (lf 6510190609) (lf 6510190609)) (node (lf 8523735143) (lf 17180917768) (lf 8523735143) (lf 8523735143))) (node (node (lf 13745439023113) (lf 105561438314560) (lf 7969885253729721565240) (lf 13745439023113)) (node (lf 31339772813337) (lf 1080950779504328734) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076798002144061571270) (lf 137999849668616) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259798) (lf 7305649320498383061004) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 135249997512726) (lf 1409359877)) (node (lf 1035927981531652258) (lf 6420241635954756255760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11806492703664705568816) (lf 954858784151928878) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1843297) (lf 16846258284) (lf 1843297) (lf 1843297))) (node (node (lf 25840603766799) (lf 3260771) (lf 135252279214136) (lf 25840603766799)) (node (lf 61026184060967) (lf 8264952076524132401176) (lf 61026184060967) (lf 61026184060967)) (node (lf 5973286921) (lf 12214435894) (lf 5973286921) (lf 5973286921)) (node (lf 16040911047) (lf 1071964473856475204) (lf 16040911047) (lf 16040911047))) (node (node (lf 99516339658901) (lf 954852741669879836) (lf 9003056033251550101540) (lf 99516339658901)) (node (lf 134702591025331) (lf 10469605404) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610181) (lf 123153624596556) (lf 64327403610181) (lf 64327403610181)) (node (lf 70926084186217) (lf 1071947978161569800) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 119307280507029) (lf 622627) (lf 9445705851019532632132) (lf 119307280507029)) (node (lf 105565532897432) (lf 783720898263105580) (lf 105565532897432) (lf 105565532897432)) (node (lf 53332287234073) (lf 138005084798984) (lf 53332287234073) (lf 53332287234073)) (node (lf 115457138711704186097745982) (lf 675618012652552206) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 1543626759) (lf 3506491) (lf 9002839852772854530070) (lf 1543626759)) (node (lf 7046832165) (lf 7822230214356251344912) (lf 7046832165) (lf 7046832165)) (node (lf 1663171) (lf 1008901982499110958) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 972867689868099620) (lf 942147) (lf 942147))) (node (node (lf 783713206178758790) (lf 3187075) (lf 127557845188696) (lf 783713206178758790)) (node (lf 1071961176664260774) (lf 8265096191712208519192) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128656485138570) (lf 8265042170506912530496) (lf 128656485138570) (lf 128656485138570)) (node (lf 1925227) (lf 78068546912264) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 10603749406) (lf 8781541983078813581350) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 774706002426953758) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704738771141) (lf 14228111444) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986896979) (lf 1098979471933243400) (lf 7986896979) (lf 7986896979))) (node (node (lf 1286173) (lf 116559172321364) (lf 1286173) (lf 1286173)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 778333) (lf 738675560569667598) (lf 778333) (lf 778333)) (node (lf 17248813248) (lf 828740400520232974) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 9597722763) (lf 3342663) (lf 127554355527716) (lf 9597722763)) (node (lf 11745452171) (lf 9664299024) (lf 11745452171) (lf 11745452171)) (node (lf 1630279) (lf 1008905279020564532) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1130533259983028262) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1187982) (lf 1335363) (lf 140753461313646) (lf 1187982)) (node (lf 7583703085) (lf 6715398554930970476572) (lf 7583703085) (lf 7583703085)) (node (lf 7449665551) (lf 8855446067257749012544) (lf 7449665551) (lf 7449665551)) (node (lf 110016824881924623630630988) (lf 972859988789870600) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 118207768879239) (lf 12080144436) (lf 1062968266563715120) (lf 118207768879239)) (node (lf 105015777091735) (lf 819741998700740638) (lf 105015777091735) (lf 105015777091735)) (node (lf 47834326425623) (lf 16107159664) (lf 47834326425623) (lf 47834326425623)) (node (lf 134706416615604) (lf 1062977062656868360) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 10551960982613777399830) (lf 1597564) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 7896161321232462676012) (lf 4094009373) (lf 4094009373)) (node (lf 2056395) (lf 891797948303196180) (lf 2056395) (lf 2056395)) (node (lf 3227913) (lf 118757188632596) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3408159) (lf 9076897043945958047764) (lf 1138823)) (node (lf 99517413499013) (lf 85771570872336) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575607) (lf 7822239238048180518958) (lf 12953575607) (lf 12953575607)) (node (lf 794719) (lf 1269808) (lf 794719) (lf 794719))) (node (node (lf 95118293049483) (lf 3391835) (lf 15838576688) (lf 95118293049483)) (node (lf 130303739125901) (lf 8264852997332330070040) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028807) (lf 7822284278442500816950) (lf 7047028807) (lf 7047028807)) (node (lf 7449944167) (lf 882806692436803640) (lf 7449944167) (lf 7449944167))) (node (node (lf 46731190509573) (lf 10201096216) (lf 1098968476816900132) (lf 46731190509573)) (node (lf 29140480991253) (lf 7822284264148849655836) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1080973870188331080) (lf 1728595) (lf 1728595)) (node (lf 132507192058031) (lf 972867685371379720) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 48929945346057) (lf 109964249628744) (lf 9076770962947600744504) (lf 48929945346057)) (node (lf 4362543157) (lf 8855401012569777553438) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061472918) (lf 138001057775624) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 972854491231944716) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630618117) (lf 3277107) (lf 8707601875600417259542) (lf 4630618117)) (node (lf 3288653861) (lf 8855211853688846254096) (lf 3288653861) (lf 3288653861)) (node (lf 106115624304824) (lf 95665967956014) (lf 106115624304824) (lf 106115624304824)) (node (lf 141302345474265) (lf 16510050422) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 87420906365067) (lf 3211625) (lf 127556503011396) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 100065759117336) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 954863184882860086) (lf 128106595147973) (lf 128106595147973)) (node (lf 15503777959) (lf 1098987171132375110) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136316053) (lf 10469531676) (lf 9076897052742051069988) (lf 117110136316053)) (node (lf 103916265447573) (lf 8855392004271011168284) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 131949851967564) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194609) (lf 107756703318024) (lf 7584194609) (lf 7584194609))) (node (node (lf 118757524684948) (lf 8322121763) (lf 9445705852119044259910) (lf 118757524684948)) (node (lf 516147) (lf 783720901618548780) (lf 516147) (lf 516147)) (node (lf 119311441764505) (lf 698136016963354636) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023841377) (lf 101164599672846) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208417415) (lf 3408193) (lf 9076689879462610255894) (lf 11208417415)) (node (lf 3825606665) (lf 7084369458605781860368) (lf 3825606665) (lf 3825606665)) (node (lf 97926681115943860034904130) (lf 8264961099116549947444) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1107975678689460260) (lf 1990885) (lf 1990885))) (node (node (lf 26939175854089) (lf 3416479) (lf 135254426697816) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 123155503644696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7315497029) (lf 1008911876090331200) (lf 7315497029) (lf 7315497029)) (node (lf 15906726059) (lf 675621309442588680) (lf 15906726059) (lf 15906726059))) (node (node (lf 47830836371463) (lf 954857689941966892) (lf 9445777892120896274470) (lf 47830836371463)) (node (lf 30239992635415) (lf 774706005648179230) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704470204565) (lf 131955757547606) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 972885277557686280) (lf 16577880243) (lf 16577880243))) (node (node (lf 85837127663780156267462668) (lf 117656066375747) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 7822284272944942678060) (lf 1400987) (lf 1400987)) (node (lf 1827037) (lf 137998239137806) (lf 1827037) (lf 1827037)) (node (lf 3195139) (lf 8781478919489890746382) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624270987) (lf 3457359) (lf 135250937036836) (lf 13624270987)) (node (lf 1417261) (lf 954842294296150032) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 98964502839348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852630117) (lf 101165472088112) (lf 7852630117) (lf 7852630117))) (node (node (lf 10134659219) (lf 783715955024183312) (lf 747687701318516772) (lf 10134659219)) (node (lf 4362477585) (lf 95667980976156) (lf 4362477585) (lf 4362477585)) (node (lf 925773) (lf 131954281152576) (lf 925773) (lf 925773)) (node (lf 131957302051044) (lf 11006148616) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 118209782145171) (lf 1080963977066709046) (lf 1099005860212703280) (lf 118209782145171)) (node (lf 100617327796375) (lf 864777994974527518) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 130852286586990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134705476960436) (lf 78074720927756) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 855771350710796430) (lf 10939777148) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 8265105209906579554348) (lf 12953559213) (lf 12953559213)) (node (lf 6510321749) (lf 10403102742) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 134150351650836) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1204363) (lf 3522847) (lf 101165136543766) (lf 1204363)) (node (lf 1026915284114751620) (lf 6715326490739862650896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12819292319) (lf 864786791067549742) (lf 12819292319) (lf 12819292319)) (node (lf 8523604055) (lf 13154607172) (lf 8523604055) (lf 8523604055))) (node (node (lf 95118293049477) (lf 3318163) (lf 17180917808) (lf 95118293049477)) (node (lf 1062952877763674276) (lf 94568200896536) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 57729259986953) (lf 864791192469504054) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 1130531062167699512) (lf 7986864231) (lf 7986864231))) (node (node (lf 83418980840616371454885892) (lf 734173611149213724) (lf 9002839860469435924516) (lf 83418980840616371454885892)) (node (lf 64325255864341) (lf 7822320292945868685340) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 1008922871206674508) (lf 16309199059) (lf 16309199059)) (node (lf 131957436235950) (lf 1153011673150554120) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 48932092846101) (lf 109964250021960) (lf 9445777902016500924472) (lf 48932092846101)) (node (lf 106115288719541) (lf 1008893186271871006) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603593) (lf 138001997414408) (lf 48934106603593) (lf 48934106603593)) (node (lf 70926889558125) (lf 7231952416195958210572) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 11074117765) (lf 3506485) (lf 9076545764274534137878) (lf 11074117765)) (node (lf 3825606695) (lf 783705505100316688) (lf 3825606695) (lf 3825606695)) (node (lf 140750441922744) (lf 954858786970566702) (lf 140750441922744) (lf 140750441922744)) (node (lf 140752589668572) (lf 747687708499165220) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 96217938927759) (lf 3285391) (lf 135253084520516) (lf 96217938927759)) (node (lf 91277957943849737030778894) (lf 105563317338136) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 127556839325892) (lf 963870384137617462) (lf 127556839325892) (lf 127556839325892)) (node (lf 13282160193960349040712) (lf 1130534363923857512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 117110136283269) (lf 783715955963707422) (lf 1062940778772693030) (lf 117110136283269)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726246480931749908) (lf 117661971955796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303419363561) (lf 129749620228104) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118759605084308) (lf 963886874261880899) (lf 9076870059731589120088) (lf 118759605084308)) (node (lf 1564861) (lf 8855247897879028072492) (lf 1564861) (lf 1564861)) (node (lf 123709622493385) (lf 137998104920076) (lf 123709622493385) (lf 123709622493385)) (node (lf 70927023611969) (lf 129751902421006) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1677860873) (lf 3547567) (lf 9076870023447705403414) (lf 1677860873)) (node (lf 10920724719606016802824) (lf 864770298393133072) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 125908377215173) (lf 8265006135112823734324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990887) (lf 828753601303609382) (lf 1990887) (lf 1990887))) (node (node (lf 1140957193) (lf 3539325) (lf 134155988795496) (lf 1140957193)) (node (lf 62125695688749) (lf 10201579544) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344827939107644646129676) (lf 105561572606016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 9224444023324234301610) (lf 828743699054886920) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 84023517546404981246148614) (lf 94568939749420) (lf 891813885987192880) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855654) (lf 95668115193886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9002984002601856041108) (lf 117656200904790) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329415253) (lf 1153029265336860680) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 990878240020267148) (lf 15033172035) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 900814488574951468) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 1044920335231418382) (lf 1810587) (lf 1810587)) (node (lf 3326211) (lf 6789077440436839301140) (lf 3326211) (lf 3326211)))) (node (node (node (lf 24740957888523) (lf 3293523) (lf 107763280150566) (lf 24740957888523)) (node (lf 26941055082509) (lf 1008885489824694288) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023044231) (lf 8265105214304626065460) (lf 127008023044231) (lf 127008023044231)) (node (lf 6778560549) (lf 138001997414448) (lf 6778560549) (lf 6778560549))) (node (node (lf 14161207443) (lf 10939924496) (lf 8560036937906308562980) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 810733699934355484) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 598033) (lf 954873077803089992) (lf 598033) (lf 598033)) (node (lf 130307833233580) (lf 13153894408) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 118209782145159) (lf 100064014393398) (lf 1108016358136594480) (lf 118209782145159)) (node (lf 9076653869361651925158) (lf 7822320294045380313118) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610110881991) (lf 137998238859272) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975162455) (lf 101164465455116) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 8191210140077751713934) (lf 6641512492847125954576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12684992669) (lf 123156845821996) (lf 12684992669) (lf 12684992669)) (node (lf 6241820749) (lf 828747553654112278) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 882786895388868628) (lf 3195157) (lf 3195157)))))) (node (node (node (node (node (lf 548883) (lf 3375389) (lf 9445561709443177447444) (lf 548883)) (node (lf 1351843) (lf 83572547584016) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 11543740460) (lf 8523358271) (lf 8523358271)) (node (lf 8389369885) (lf 1130534358420930582) (lf 8389369885) (lf 8389369885))) (node (node (lf 24740957888517) (lf 3359063) (lf 135251071254566) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 79173293932560) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035945575395639430) (lf 131953475846196) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443613413) (lf 130852286480432) (lf 16443613413) (lf 16443613413))) (node (node (lf 29139004465171) (lf 734172511369134104) (lf 9445480653445977653284) (lf 29139004465171)) (node (lf 12148170899) (lf 7084369465202851627036) (lf 12148170899) (lf 12148170899)) (node (lf 7583932489) (lf 954873080621727816) (lf 7583932489) (lf 7583932489)) (node (lf 7584210991) (lf 15972810760) (lf 7584210991) (lf 7584210991))) (node (node (lf 7896026205551489900678) (lf 12886237248) (lf 7969876246530466807864) (lf 7896026205551489900678)) (node (lf 1515577) (lf 954849988058906654) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 90170355646472) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 134149814779916) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 129752439291926) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 86871082516496) (lf 100617059360903) (lf 100617059360903)) (node (lf 96718788228421268288241712) (lf 8855337970971087274030) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15101321431) (lf 15570526312) (lf 15101321431) (lf 15101321431))) (node (node (lf 774704907278172292) (lf 3539297) (lf 129754720993336) (lf 774704907278172292)) (node (lf 1433647) (lf 783709906502271000) (lf 1433647) (lf 1433647)) (node (lf 48933166948361) (lf 963870381587398710) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257863) (lf 1130512371275055172) (lf 15638257863) (lf 15638257863))) (node (node (lf 117108525670547) (lf 900827138327379996) (lf 8707836070477622345764) (lf 117108525670547)) (node (lf 93091568025198314593222676) (lf 963856087936237596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8929188018558074372242) (lf 117656066375756) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946225) (lf 972868784883023880) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10330573028832560988168) (lf 117653516156995) (lf 8560181070686570725444) (lf 10330573028832560988168)) (node (lf 105565532897460) (lf 10604216350) (lf 105565532897460) (lf 105565532897460)) (node (lf 53332287332425) (lf 138004547862536) (lf 53332287332425) (lf 53332287332425)) (node (lf 70927023792239) (lf 8781713105571002810380) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 1543577607) (lf 3391803) (lf 1107967979624464406) (lf 1543577607)) (node (lf 7046750217) (lf 783705508455759888) (lf 7046750217) (lf 7046750217)) (node (lf 680003) (lf 8855446057362144362542) (lf 680003) (lf 680003)) (node (lf 827427) (lf 1130504672546062372) (lf 827427) (lf 827427))) (node (node (lf 783705509597364358) (lf 3211639) (lf 130855172161606) (lf 783705509597364358)) (node (lf 131403384938639) (lf 1080947480969445400) (lf 131403384938639) (lf 131403384938639)) (node (lf 876619) (lf 12214829110) (lf 876619) (lf 876619)) (node (lf 128108541542600) (lf 9529573384) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 8560118003799113007142) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 10469998620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510599237829) (lf 1008922873220038740) (lf 121510599237829) (lf 121510599237829)) (node (lf 140753663541480) (lf 891813885987192840) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1302683) (lf 14228676692) (lf 9445804950002544263272) (lf 1302683)) (node (lf 1564851) (lf 819749695282135084) (lf 1564851) (lf 1564851)) (node (lf 977398781112287384) (lf 1130534357749841932) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141303419248833) (lf 6125057700878335901710) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1006739467) (lf 3342661) (lf 101166076067876) (lf 1006739467)) (node (lf 11745468587) (lf 109960827043856) (lf 11745468587) (lf 11745468587)) (node (lf 1026930679425286276) (lf 109963242962996) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925283) (lf 972868789379727398) (lf 1925283) (lf 1925283))) (node (node (lf 9731948684) (lf 3473791) (lf 135255768875116) (lf 9731948684)) (node (lf 62126769446959) (lf 774704902915325980) (lf 62126769446959) (lf 62126769446959)) (node (lf 909327) (lf 8265105220901695832128) (lf 909327) (lf 909327)) (node (lf 68727060930605) (lf 1153002877057400840) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 100615985504407) (lf 954862087988478004) (lf 972886377069330480) (lf 100615985504407)) (node (lf 101717107957911) (lf 810734802667208734) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 15033417824) (lf 65426915254343) (lf 65426915254343)) (node (lf 13724904574675183108148) (lf 1044953867785797640) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 34636696838159) (lf 131949717749827) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074925) (lf 11543347244) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 9445705824631253565460) (lf 1204357)) (node (lf 1351717) (lf 6641530507245635469328) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 98967723868206) (lf 4228243487) (lf 4228243487)) (node (lf 123160135106716) (lf 11141341222) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 81000834017453136398098436) (lf 3539287) (lf 13288128560) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 85772107743256) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259987013) (lf 98964503232564) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 135250333057072) (lf 16443547813) (lf 16443547813))) (node (node (lf 46730922074117) (lf 89620398833688) (lf 1044925280483147812) (lf 46730922074117)) (node (lf 16308920467) (lf 100066027552796) (lf 16308920467) (lf 16308920467)) (node (lf 7583932433) (lf 1008916276016054344) (lf 7583932433) (lf 7583932433)) (node (lf 69826438291503) (lf 747687700647411720) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 31337759301653) (lf 105561572532288) (lf 8781541992974418231352) (lf 31337759301653)) (node (lf 4362543159) (lf 10603823134) (lf 4362543159) (lf 4362543159)) (node (lf 8191327264458147414166) (lf 10402267144) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928259766) (lf 7969732107153134878732) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 140747555733526) (lf 4630585349)) (node (lf 1035923583015338118) (lf 7084324422609508073488) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11806492703664571351088) (lf 1008901980485681198) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 8657838169) (lf 15973179502) (lf 8657838169) (lf 8657838169))) (node (node (lf 2080514063) (lf 3309923) (lf 140749837434936) (lf 2080514063)) (node (lf 61026184060943) (lf 98966247473176) (lf 61026184060943) (lf 61026184060943)) (node (lf 7047028745) (lf 100063880249398) (lf 7047028745) (lf 7047028745)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015))) (node (node (lf 117108525703317) (lf 1080949679992627228) (lf 9445777891021384646692) (lf 117108525703317)) (node (lf 99517816152213) (lf 85770229088284) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 123153758814284) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194665) (lf 1098969576328445960) (lf 7584194665) (lf 7584194665))) (node (node (lf 119309428007063) (lf 1335372) (lf 9445777908613570691140) (lf 119309428007063)) (node (lf 105565532881048) (lf 8264925065921484406828) (lf 105565532881048) (lf 105565532881048)) (node (lf 12691760790363645214744) (lf 135250333057032) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457101795695841518534718) (lf 9445408583757311688718) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3522875) (lf 9076626829067826954262) (lf 10134610055)) (node (lf 3825508361) (lf 98965710602256) (lf 3825508361) (lf 3825508361)) (node (lf 1728707) (lf 131953073193006) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 1044925283906158628) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1187857) (lf 3219847) (lf 129756868477016) (lf 1187857)) (node (lf 1071952929991475342) (lf 116558433779736) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 59928551710789) (lf 109964048269376) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449976939) (lf 828740400519954440) (lf 7449976939) (lf 7449976939))) (node (node (lf 47830836387863) (lf 89620801880094) (lf 9076689888258703278118) (lf 47830836387863)) (node (lf 1499191) (lf 8264916051025648255006) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 116556689277012) (lf 119311307415701) (lf 119311307415701)) (node (lf 7986896947) (lf 1107986671322202120) (lf 7986896947) (lf 7986896947))) (node (node (lf 33537050976269) (lf 14362632278) (lf 33537050976269) (lf 33537050976269)) (node (lf 1466539) (lf 100067101294636) (lf 1466539) (lf 1466539)) (node (lf 778323) (lf 747682759824424974) (lf 778323) (lf 778323)) (node (lf 141303352131776) (lf 1044913185855242254) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11476770955) (lf 3375437) (lf 129753378816036) (lf 11476770955)) (node (lf 15772016811) (lf 79173159321616) (lf 15772016811) (lf 15772016811)) (node (lf 5839069255) (lf 1080962874132234292) (lf 5839069255) (lf 5839069255)) (node (lf 1876069) (lf 1071947981182058534) (lf 1876069) (lf 1876069))) (node (node (lf 1187980) (lf 734170311808974864) (lf 135256305746036) (lf 1187980)) (node (lf 35737416605713) (lf 7084333436405832597532) (lf 35737416605713) (lf 35737416605713)) (node (lf 12322920488879004368910) (lf 123158187999296) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 110016382146554406048989228) (lf 1098960780235292680) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 118209782161559) (lf 98966986276916) (lf 1108004263508508720) (lf 118209782161559)) (node (lf 101717107859607) (lf 8264961087021922041886) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003799) (lf 131949852065904) (lf 65426781003799) (lf 65426781003799)) (node (lf 134706416484532) (lf 1099005860212703240) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 10551960982613777399822) (lf 1335422) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 8265096202707324796972) (lf 8389107757) (lf 8389107757)) (node (lf 1663131) (lf 1044920335634071572) (lf 1663131) (lf 1663131)) (node (lf 3326217) (lf 127553281785876) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204359) (lf 3440927) (lf 90170020102166) (lf 1204359)) (node (lf 125906229502117) (lf 702640715028725776) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575599) (lf 8264961095818015064110) (lf 12953575599) (lf 12953575599)) (node (lf 8523620447) (lf 1007664) (lf 8523620447) (lf 8523620447))) (node (node (lf 86321394720901) (lf 3440987) (lf 15972810800) (lf 86321394720901)) (node (lf 130303739076749) (lf 86871619387416) (lf 130303739076749) (lf 130303739076749)) (node (lf 4899528713) (lf 8265006136212335362102) (lf 4899528713) (lf 4899528713)) (node (lf 7986815079) (lf 891813891691561016) (lf 7986815079) (lf 7986815079))) (node (node (lf 46732801187861) (lf 13087473688) (lf 1153011673150652452) (lf 46732801187861)) (node (lf 64324987412517) (lf 105563585773596) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 13422788680) (lf 5839167571) (lf 5839167571)) (node (lf 131957436268774) (lf 1062939679260966920) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 48932092846103) (lf 1080973874818842696) (lf 9445705844422462865464) (lf 48932092846103)) (node (lf 35737953542169) (lf 117658348077086) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 107762541953032) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 1071933684510490636) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 9002749780780306956310) (lf 4630683653)) (node (lf 3825524773) (lf 94567664025616) (lf 3825524773) (lf 3825524773)) (node (lf 1153027620231151800) (lf 7896161322331974303790) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1153045214564942040) (lf 16846340214) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96216999387275) (lf 3195245) (lf 129755526299716) (lf 96216999387275)) (node (lf 91277957943850287122169894) (lf 819738703387082776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 128107668906183) (lf 954863185017077814) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 1044953871208480856) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 13087506460) (lf 828753594659766310) (lf 99516339626117)) (node (lf 134702859493557) (lf 116558702215196) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974726248130400632900) (lf 1015884) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161841) (lf 108856349163528) (lf 7584161841) (lf 7584161841))) (node (node (lf 972878684850667668) (lf 10939760716) (lf 9445777909713082318918) (lf 972878684850667668)) (node (lf 516139) (lf 7084360466799689891884) (lf 516139) (lf 516139)) (node (lf 123709622509769) (lf 10403020812) (lf 123709622509769) (lf 123709622509769)) (node (lf 70927023841345) (lf 107761669537806) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13355901063) (lf 3473729) (lf 9445705825730765193238) (lf 13355901063)) (node (lf 7046897713) (lf 7822239221555506102288) (lf 7046897713) (lf 7046897713)) (node (lf 97926090784102505085681668) (lf 100067638165556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876163) (lf 1153011674963247140) (lf 1876163) (lf 1876163))) (node (node (lf 1140973577) (lf 3441021) (lf 140751984918616) (lf 1140973577)) (node (lf 3288719405) (lf 1008889887871205400) (lf 3288719405) (lf 3288719405)) (node (lf 5167947789) (lf 1080969471202000960) (lf 5167947789) (lf 5167947789)) (node (lf 16040943819) (lf 9932275720) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 1080958476085649452) (lf 9076870032243798425638) (lf 47832447049751)) (node (lf 65424633258007) (lf 7084333437505344225310) (lf 65424633258007) (lf 65424633258007)) (node (lf 9003002018649834406084) (lf 1080981566769725526) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16309182643) (lf 1044942872669356040) (lf 16309182643) (lf 16309182643))) (node (node (lf 103914386137229) (lf 117660831432790) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 8265006130714777223212) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 828747553117241358) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 9076870019049658892302) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13624500363) (lf 3211601) (lf 140748495257636) (lf 13624500363)) (node (lf 26941055131685) (lf 8265105194513416765456) (lf 26941055131685) (lf 26941055131685)) (node (lf 127008023060679) (lf 8265096207105371308084) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 138001057775664) (lf 7315693637) (lf 7315693637))) (node (node (lf 12013707411) (lf 864770297789153296) (lf 6789149506826970382372) (lf 12013707411)) (node (lf 7583834161) (lf 783712105391308828) (lf 7583834161) (lf 7583834161)) (node (lf 630801) (lf 1080969472007602240) (lf 630801) (lf 630801)) (node (lf 1080994218402152620) (lf 11140382728) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 100615985488007) (lf 12215148598) (lf 1153049056546455600) (lf 100615985488007)) (node (lf 135801968418967) (lf 8265006123018195828766) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151126) (lf 85221546491912) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 999886538786652302) (lf 5756068777307456864272) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 8855401020266358947884) (lf 12953559197) (lf 12953559197)) (node (lf 6510321741) (lf 16845553686) (lf 6510321741) (lf 6510321741)) (node (lf 3408145) (lf 135249863294996) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1335435) (lf 3457321) (lf 107762206408726) (lf 1335435)) (node (lf 1026919682161262724) (lf 7084261372214724771856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12819226783) (lf 7822284274044454305838) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 16845930564) (lf 6376054815) (lf 6376054815))) (node (node (lf 6346382602072256233604) (lf 3375457) (lf 107764488110136) (lf 6346382602072256233604)) (node (lf 1062944631225090188) (lf 774702707113295896) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5973286981) (lf 7896107283534492270646) (lf 5973286981) (lf 5973286981)) (node (lf 7986798663) (lf 1071957876786708536) (lf 7986798663) (lf 7986798663))) (node (node (lf 86321931657363) (lf 783712101566103580) (lf 9445561718239270469668) (lf 86321931657363)) (node (lf 64324987297813) (lf 8265042150715703230492) (lf 64324987297813) (lf 64324987297813)) (node (lf 14295916691) (lf 14227767372) (lf 14295916691) (lf 14295916691)) (node (lf 131407344877742) (lf 91262686642184) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 48932092846089) (lf 109964250038344) (lf 8781713129760258621496) (lf 48932092846089)) (node (lf 101717107974297) (lf 1008893186406088734) (lf 101717107974297) (lf 101717107974297)) (node (lf 48934106603545) (lf 118757658394632) (lf 48934106603545) (lf 48934106603545)) (node (lf 70926889558077) (lf 8707691942095406694412) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 972859988790083606) (lf 13221601413)) (node (lf 3288653833) (lf 7822203192758487072784) (lf 3288653833) (lf 3288653833)) (node (lf 140750441906360) (lf 8265105211006091182126) (lf 140750441906360) (lf 140750441906360)) (node (lf 140752589668568) (lf 1130494776941264932) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 96217938911371) (lf 3482023) (lf 140750642741316) (lf 96217938911371)) (node (lf 96218744414351) (lf 7822320290746845429784) (lf 96218744414351) (lf 96218744414351)) (node (lf 1044953874296258756) (lf 963870384271835190) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 132506789404873) (lf 1130534364192292972) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6641530511650192507012) (lf 819744752982736926) (lf 1071947978161651750) (lf 6641530511650192507012)) (node (lf 134702859460773) (lf 963856090620674076) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 963886876812034132) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303419347177) (lf 130849266073608) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 1080980466318344259) (lf 9076897081329353392216) (lf 1269787)) (node (lf 1548467) (lf 98967589650476) (lf 1548467) (lf 1548467)) (node (lf 123709622493337) (lf 828747552983023628) (lf 123709622493337) (lf 123709622493337)) (node (lf 70926889525345) (lf 130851414065166) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 40133852274697) (lf 3178821) (lf 9076897045045469675542) (lf 40133852274697)) (node (lf 10920940896786848202788) (lf 7822284257551779889168) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 117111478853765) (lf 105565196386356) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892547) (lf 882796796832153638) (lf 1892547) (lf 1892547))) (node (node (lf 3288473613) (lf 3359103) (lf 135255500439656) (lf 3288473613)) (node (lf 4362477615) (lf 7379409283991684235292) (lf 4362477615) (lf 4362477615)) (node (lf 614471) (lf 7896161332227578953792) (lf 614471) (lf 614471)) (node (lf 1941613) (lf 882786895388639240) (lf 1941613) (lf 1941613))) (node (node (lf 87421443301523) (lf 94568939765804) (lf 1062950674377408560) (lf 87421443301523)) (node (lf 93696104730989123407855638) (lf 783713205037154334) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002017000365523092) (lf 131956428636256) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329300565) (lf 972886377069330440) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 990895282651873428) (lf 15033983072) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 109962706092076) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 1130531059349127182) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 7969669061156398088212) (lf 3416479) (lf 3416479)))) (node (node (node (lf 42333143932939) (lf 3375445) (lf 108862791794726) (lf 42333143932939)) (node (lf 59926672416805) (lf 131951059927056) (lf 59926672416805) (lf 59926672416805)) (node (lf 1035945575462789314) (lf 117659824472116) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906709733) (lf 118757658394672) (lf 15906709733) (lf 15906709733))) (node (node (lf 14161436819) (lf 9664225296) (lf 8707610890496253411364) (lf 14161436819)) (node (lf 1466419) (lf 7896017197248293535772) (lf 1466419) (lf 1466419)) (node (lf 925793) (lf 1008916274136842312) (lf 925793) (lf 925793)) (node (lf 131957302001836) (lf 13288128520) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 6715326495144419672198) (lf 105558217089088) (lf 1153052355081388080) (lf 6715326495144419672198)) (node (lf 9076653869361651925142) (lf 7896107270340352737310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881943) (lf 85222083428360) (lf 122610110881943) (lf 122610110881943)) (node (lf 69826975162423) (lf 107761535320076) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1335331) (lf 6715299469142098378768) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 1008900882853265452) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 3277077) (lf 1044916484390125588) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3391773) (lf 7305793440084505690132) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 684626316519211024) (lf 1368227) (lf 1368227)) (node (lf 4228309039) (lf 11543756844) (lf 4228309039) (lf 4228309039)) (node (lf 15101305045) (lf 1107970730551590934) (lf 15101305045) (lf 15101305045))) (node (node (lf 42333143932933) (lf 3408215) (lf 140748629475366) (lf 42333143932933)) (node (lf 90673421184014633310388236) (lf 7084252369413516525592) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1646665) (lf 1080962874937835572) (lf 1646665) (lf 1646665)) (node (lf 15906676933) (lf 138004682096688) (lf 15906676933) (lf 15906676933))) (node (node (lf 46731190509587) (lf 702645109250031640) (lf 828752495148138532) (lf 46731190509587)) (node (lf 16308936883) (lf 819740899189112860) (lf 16308936883) (lf 16308936883)) (node (lf 5167980561) (lf 117661166649416) (lf 5167980561) (lf 5167980561)) (node (lf 8523735147) (lf 16375513096) (lf 8523735147) (lf 8523735147))) (node (node (lf 7896026205551422750854) (lf 12885450816) (lf 8707746009480191049784) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 963857187447865374) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164759) (lf 137999715434504) (lf 135804116164759) (lf 135804116164759)) (node (lf 135805995245751) (lf 135249326424076) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 1089541) (lf 3359023) (lf 130851950936086) (lf 1089541)) (node (lf 127005875364007) (lf 711647914283483152) (lf 127005875364007) (lf 127005875364007)) (node (lf 11806492703664705601592) (lf 109962840309806) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15101321375) (lf 16846225512) (lf 15101321375) (lf 15101321375))) (node (node (lf 774704907479523460) (lf 3195235) (lf 130854232637496) (lf 774704907479523460)) (node (lf 26941189349415) (lf 7084360455804573614104) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729259970569) (lf 1008906378532192310) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 1044942876092203076) (lf 15638257831) (lf 15638257831))) (node (node (lf 117110136283283) (lf 85767007789084) (lf 9076770951952484466724) (lf 117110136283283)) (node (lf 101716973740197) (lf 1008892084881031196) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 1080987063388209228) (lf 1744981) (lf 1744981)) (node (lf 7584211049) (lf 1044926379994693640) (lf 7584211049) (lf 7584211049))) (node (node (lf 10330573028832560971784) (lf 131948912148515) (lf 9002902928456405270596) (lf 10330573028832560971784)) (node (lf 864792845495992472) (lf 10604232734) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332377) (lf 130852286480392) (lf 53332287332377) (lf 53332287332377)) (node (lf 115457138711704186634747998) (lf 82472901722126) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617319431) (lf 3440955) (lf 7305739397988488773654) (lf 2617319431)) (node (lf 3825606693) (lf 6715425569931664982032) (lf 3825606693) (lf 3825606693)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 843843) (lf 891802896575283236) (lf 843843) (lf 843843))) (node (node (lf 783713206245908618) (lf 3252619) (lf 135253218738246) (lf 783713206245908618)) (node (lf 131404458745999) (lf 10201169944) (lf 131404458745999) (lf 131404458745999)) (node (lf 614411) (lf 12214845494) (lf 614411) (lf 614411)) (node (lf 131957033582792) (lf 738668406630367240) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 7822230220957885309060) (lf 10603487262) (lf 9445561719338782097446) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 10470015004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 131955623329876) (lf 134705007239381) (lf 134705007239381)) (node (lf 140753663525096) (lf 972878680487821320) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1269907) (lf 116559172304980) (lf 9445804952201567518828) (lf 1269907)) (node (lf 1564843) (lf 7822239236948668891180) (lf 1564843) (lf 1564843)) (node (lf 1008925627905540248) (lf 698139315632504846) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 17248944352) (lf 738668407435853838) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 2885787659) (lf 3162439) (lf 107763145932836) (lf 2885787659)) (node (lf 11611234443) (lf 954842291477512208) (lf 11611234443) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 900818889976905780) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 1044926383417786406) (lf 1990851) (lf 1990851))) (node (node (lf 9731948684) (lf 3506559) (lf 140753327095916) (lf 9731948684)) (node (lf 4362477613) (lf 94568469331996) (lf 4362477613) (lf 4362477613)) (node (lf 5033746447) (lf 117660629778496) (lf 5033746447) (lf 5033746447)) (node (lf 62129722466349) (lf 10066509832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 118208171548823) (lf 12080021539) (lf 1062958370958917680) (lf 118208171548823)) (node (lf 135802102669491) (lf 810734802801426462) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 123153759043680) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 1071975465952673800) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551816850382935736334) (lf 1335420) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 94566322110508) (lf 4094074909) (lf 4094074909)) (node (lf 2056403) (lf 747682760227078164) (lf 2056403) (lf 2056403)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 9445777882225291624468) (lf 1335429)) (node (lf 3557138469) (lf 7084252365015470014480) (lf 3557138469) (lf 3557138469)) (node (lf 8523341871) (lf 7084369475098456277038) (lf 8523341871) (lf 8523341871)) (node (lf 1826911) (lf 16845684774) (lf 1826911) (lf 1826911))) (node (node (lf 86321394720907) (lf 3178841) (lf 14496235568) (lf 86321394720907)) (node (lf 95119232770189) (lf 702645113075236888) (lf 95119232770189) (lf 95119232770189)) (node (lf 40136939708425) (lf 7379562420672666271798) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 138005219033136) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801155093) (lf 954852741401444376) (lf 1062939679261065252) (lf 46732801155093)) (node (lf 8929043885775664726162) (lf 819740902410338332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583899665) (lf 1008916276150272072) (lf 7583899665) (lf 7583899665)) (node (lf 8523735087) (lf 882795691481792520) (lf 8523735087) (lf 8523735087))) (node (node (lf 48929945346069) (lf 107215269642304) (lf 9076689898154307928120) (lf 48929945346069)) (node (lf 35737953558553) (lf 86869740716062) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571222) (lf 16844718088) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805928128694) (lf 8781388846397831544844) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 1409392645) (lf 3244337) (lf 7305649325995941199894) (lf 1409392645)) (node (lf 1035927981061849222) (lf 774698305845559312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744825) (lf 1080959575597350958) (lf 141300197744825) (lf 141300197744825)) (node (lf 12987084341976450695256) (lf 16846274670) (lf 12987084341976450695256) (lf 12987084341976450695256))) (node (node (lf 3154255887) (lf 3342691) (lf 108864805060676) (lf 3154255887)) (node (lf 61026049810447) (lf 810731504132325400) (lf 61026049810447) (lf 61026049810447)) (node (lf 57730333745161) (lf 7896161326730020814902) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781959) (lf 1044943975603830854) (lf 16577781959) (lf 16577781959))) (node (node (lf 99516071190661) (lf 1080971123422527516) (lf 8781713118765142343716) (lf 99516071190661)) (node (lf 134702322573461) (lf 7896161312436369653788) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327403610133) (lf 16107044940) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695729) (lf 1153012772662198280) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 119309428007061) (lf 622659) (lf 8560262136579375169606) (lf 119309428007061)) (node (lf 516157) (lf 95669054717996) (lf 516157) (lf 516157)) (node (lf 123709622509781) (lf 138005219033096) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105473) (lf 91268994875406) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208351879) (lf 3350935) (lf 9445561710542689075222) (lf 11208351879)) (node (lf 7046897701) (lf 810727106085814288) (lf 7046897701) (lf 7046897701)) (node (lf 1613893) (lf 11677958190) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 1130531060825522212) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854093) (lf 3375485) (lf 130856380121176) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 117657945423896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 42336231399437) (lf 954868679756578880) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 972855590743293960) (lf 16040960235) (lf 16040960235))) (node (node (lf 47832447000599) (lf 89620801896478) (lf 8707908129171172032550) (lf 47832447000599)) (node (lf 31339772698647) (lf 8855211861385427648542) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704738771093) (lf 123159664394326) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577896691) (lf 1153022668266995720) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164998020038606868) (lf 14362001475) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 819749698637578284) (lf 1466523) (lf 1466523)) (node (lf 1007711) (lf 1130494775464869902) (lf 1007711) (lf 1007711)) (node (lf 141303352131776) (lf 1152999578522746894) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13624254603) (lf 3457357) (lf 130852890460196) (lf 13624254603)) (node (lf 15771984011) (lf 79173293539344) (lf 15771984011) (lf 15771984011)) (node (lf 6912925767) (lf 12080218164) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 1130534359494672422) (lf 7315726437) (lf 7315726437))) (node (node (lf 1204243) (lf 734173610343907344) (lf 140753863966836) (lf 1204243)) (node (lf 62126769446957) (lf 783712102170083356) (lf 62126769446957) (lf 62126769446957)) (node (lf 630857) (lf 1008911877969543232) (lf 630857) (lf 630857)) (node (lf 132507057873069) (lf 1107967979624251400) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 100615985488019) (lf 98964502765620) (lf 1153040260453302320) (lf 100615985488019)) (node (lf 135802102669479) (lf 8855256897381701435422) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 1032316) (lf 65426780905495) (lf 65426780905495)) (node (lf 1103514964915290292) (lf 1153049056546455560) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86441664369572064459407374) (lf 1032259) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 116559775957036) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956932425629850) (lf 1071941933398343700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1335431) (lf 3473695) (lf 91269531746326) (lf 1335431)) (node (lf 810742502000967812) (lf 702640715162943504) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 12953575583) (lf 100067235512366) (lf 12953575583) (lf 12953575583)) (node (lf 6510338079) (lf 2056240) (lf 6510338079) (lf 6510338079))) (node (node (lf 95117487743109) (lf 3490139) (lf 16375513136) (lf 95117487743109)) (node (lf 130304812884109) (lf 711652312464211992) (lf 130304812884109) (lf 130304812884109)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 972878684984377400) (lf 7047274567) (lf 7047274567))) (node (node (lf 83418980732527781374738436) (lf 89620399226904) (lf 8560118002699601379364) (lf 83418980732527781374738436)) (node (lf 64324987412501) (lf 864776898818342940) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438002440724053245970) (lf 13422805064) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1080995317913796782) (lf 1071946878649925640) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 31337759285257) (lf 13422362691) (lf 8707908139066776682552) (lf 31337759285257)) (node (lf 3825639449) (lf 963857190132301854) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 138001863180296) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1098955282677366796) (lf 2056435) (lf 2056435)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 9076536757075279380502) (lf 4630814725)) (node (lf 2617548809) (lf 774698309066784784) (lf 2617548809) (lf 2617548809)) (node (lf 1153027620231151800) (lf 8265096203806836424750) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 123709958095064) (lf 17181139072) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 87420906365063) (lf 3244397) (lf 130855037943876) (lf 87420906365063)) (node (lf 91277957943850287122169870) (lf 7822284261949826400280) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 128107668906181) (lf 8855401025763917086774) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 1130533263338471512) (lf 7047258185) (lf 7047258185))) (node (node (lf 117108525670533) (lf 89620667678748) (lf 882796790993518630) (lf 117108525670533)) (node (lf 101716973625493) (lf 954848891231698972) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762089264516544363790356) (lf 1032268) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 118753161773064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 972878684850667668) (lf 8322121795) (lf 9076897071433748742214) (lf 972878684850667668)) (node (lf 417835) (lf 810742496027377708) (lf 417835) (lf 417835)) (node (lf 123709622509721) (lf 747682759690207244) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023743073) (lf 108861181181966) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13356032135) (lf 3506497) (lf 9445777883324803252246) (lf 13356032135)) (node (lf 7046832137) (lf 8264961079325340647440) (lf 7046832137) (lf 7046832137)) (node (lf 97926681079912863791333380) (lf 864790089602433076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876131) (lf 91269867372582) (lf 1876131) (lf 1876131))) (node (node (lf 3288473615) (lf 3473789) (lf 129757942218856) (lf 3288473615)) (node (lf 35737416622125) (lf 131951596797976) (lf 35737416622125) (lf 35737416622125)) (node (lf 7315496973) (lf 12885524544) (lf 7315496973) (lf 7315496973)) (node (lf 16040943787) (lf 738671705165299720) (lf 16040943787) (lf 16040943787))) (node (node (lf 47832446984199) (lf 11543085091) (lf 9076897053841562697766) (lf 47832446984199)) (node (lf 65424633159703) (lf 8264925058224903012382) (lf 65424633159703) (lf 65424633159703)) (node (lf 8117540287063797563540) (lf 14362312790) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9224480056519836713138) (lf 1062957271447273480) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 121506572181645) (lf 15033172003) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 8855301941074556616748) (lf 2056347) (lf 2056347)) (node (lf 1810635) (lf 882790748645785614) (lf 1810635) (lf 1810635)) (node (lf 3260675) (lf 9076897040647423164430) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7453250302387237781643) (lf 3244369) (lf 11140464678) (lf 7453250302387237781643)) (node (lf 59926672416811) (lf 117657408552976) (lf 59926672416811) (lf 59926672416811)) (node (lf 118210990497927) (lf 116560312827956) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 138001863180336) (lf 7852564549) (lf 7852564549))) (node (node (lf 14161191059) (lf 79169938022416) (lf 7305658340891777351716) (lf 14161191059)) (node (lf 7583703057) (lf 7084360458003596869660) (lf 7583703057) (lf 7583703057)) (node (lf 794697) (lf 12885917760) (lf 794697) (lf 794697)) (node (lf 1080994218402152620) (lf 393224) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 118208171532423) (lf 13087719478) (lf 1071986461069115440) (lf 118208171532423)) (node (lf 135801968320663) (lf 105563719991326) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 137998104625160) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 90169349013516) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 999903581552459926) (lf 5829855753602429288464) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12685058221) (lf 117659287601196) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 738675561106538518) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 140747421515796) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597579) (lf 3375405) (lf 108861718052886) (lf 1597579)) (node (lf 8412526040113556504708) (lf 7822131135164449013776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 8265006131814288850990) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 13288824902) (lf 1040479) (lf 1040479))) (node (node (lf 702640716170477700) (lf 3408225) (lf 108863999754296) (lf 702640716170477700)) (node (lf 1062952877763674252) (lf 8264925054926368129048) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7047028805) (lf 8265042165009354391606) (lf 7047028805) (lf 7047028805)) (node (lf 7986798631) (lf 1130534360702631992) (lf 7986798631) (lf 7986798631))) (node (node (lf 99516071190675) (lf 810737553593761820) (lf 7969885242734605287460) (lf 99516071190675)) (node (lf 93089501971846011145191444) (lf 109961632350236) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309215443) (lf 116556554731596) (lf 16309215443) (lf 16309215443)) (node (lf 1974385) (lf 828753594659684360) (lf 1974385) (lf 1974385))) (node (node (lf 10330573011789929414664) (lf 116553870311459) (lf 9076897063737167347768) (lf 10330573011789929414664)) (node (lf 106115288719513) (lf 131951999451166) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348809) (lf 138003205521416) (lf 53332287348809) (lf 53332287348809)) (node (lf 114852675792889672658288700) (lf 9445561705045130936332) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 1062931982679670806) (lf 11074183301)) (node (lf 7046832167) (lf 8264925050528321617936) (lf 7046832167) (lf 7046832167)) (node (lf 565315) (lf 8855401021365870575662) (lf 565315) (lf 565315)) (node (lf 140752589652184) (lf 90170355744804) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 96217938911367) (lf 3195253) (lf 118760544075846) (lf 96217938911367)) (node (lf 131403384971431) (lf 8265042148516679974936) (lf 131403384971431) (lf 131403384971431)) (node (lf 127557845983430) (lf 123157516910646) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789388489) (lf 1099009161364930670) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7822122132367603810436) (lf 900827138461597726) (lf 1098969576328527910) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 123155772080156) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771155) (lf 963886876946251860) (lf 134704738771155) (lf 134704738771155)) (node (lf 1153054011731837160) (lf 134148203610120) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 237595) (lf 14227767331) (lf 9445840970003470270552) (lf 237595)) (node (lf 1548459) (lf 810742499248603180) (lf 1548459) (lf 1548459)) (node (lf 119311307448473) (lf 891797947766325260) (lf 119311307448473) (lf 119311307448473)) (node (lf 70926889525313) (lf 134149948997646) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 4899086345) (lf 3195205) (lf 9445840933719586553878) (lf 4899086345)) (node (lf 1400875) (lf 105562780467216) (lf 1400875) (lf 1400875)) (node (lf 125908377182341) (lf 900818886621462580) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892515) (lf 1130511269750145062) (lf 1892515) (lf 1892515))) (node (node (lf 3288473609) (lf 3383707) (lf 140753058660456) (lf 3288473609)) (node (lf 3288719377) (lf 8264852999531353325596) (lf 3288719377) (lf 3288719377)) (node (lf 909387) (lf 116561118134336) (lf 909387) (lf 909387)) (node (lf 68726792478797) (lf 891794094777597960) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 100615582834835) (lf 11678277678) (lf 1153022668266995760) (lf 100615582834835)) (node (lf 93696104703966975552176150) (lf 810734799445983262) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9003002018649834291348) (lf 1080987064193646688) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 68727329300533) (lf 1044943972181000200) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 990895282651873420) (lf 123156242071648) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 900814491796176940) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 1130533258372415502) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 90169885884436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 127554489745446) (lf 24740957921293)) (node (lf 59926672416781) (lf 1080943083728535568) (lf 59926672416781) (lf 59926672416781)) (node (lf 963880284776317062) (lf 123157382692916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443580645) (lf 127553751547952) (lf 16443580645) (lf 16443580645))) (node (node (lf 7748434236364146507923) (lf 13087408144) (lf 8781397866791225835556) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8264952078723155656732) (lf 3691421747) (lf 3691421747)) (node (lf 794641) (lf 13422395464) (lf 794641) (lf 794641)) (node (lf 1957999) (lf 14496235528) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 954868679756505152) (lf 1153055653616320560) (lf 7895918115861830975622)) (node (lf 9076626847213796245654) (lf 8265042151815214858270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415303) (lf 85222217662472) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 118756651761676) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 303139) (lf 684626313297985552) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 1008900882987483180) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 1044920335768289302) (lf 6241820701) (lf 6241820701)) (node (lf 3162391) (lf 1107966880112836628) (lf 3162391) (lf 3162391)))))))
set_option maxRecDepth 524288 in
private def p34237 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b1298cc01b01494c5e1b7822ea62b10fc0168458a4ff06a493f53138e6e1a8438b53118e6e499a987c07901d94c162239304a61b164c379530b900e204a959c26d07b1217e959885ea61307540a2530580824c12983c6a725214c1625b8466a607153409f457d8cc21c722bcc57d0af217ba2c9c6610ed116462c885dd0b254c0602081b0a4cb015c93252ff8b6614642c7471b888e1c6a1c0c69d0ade11ca1bfc37f078a0e0297ec67f0d894bee2c08482a5f30034004817c890300240bf447d889211f21a5c05109010d1e1a583bd068d4bde0e087950c2a10443d491df03d54bd630392f38c4a18da923c057248d4bc60b386290b1d4bbe096860b0ab123162bf847c8f0719343c188a7119a23120c2c1851fca06648504185832e06747f54181830a00540c052ed87264b92835d2ed25de41ac12690a2a5df094412c9064a5db3c0477c824f1de50c768779075063a3fda975ced51e0e0c7477952e9840a00ec10b52e78806185c94d52e5955a0e6462e47738ec22cd23b6c6070b7618da37ec7730ca61db237cc6fd0ca21be2971c7930c02020c94e86e905124b8646b8825917a209296fc1db01e647ea468c7c90c79150e2a185ee90530adc46888d310514b76035809ca5b71d3c3b552d98e9e1a2c3b552d788320de296ac0f302fd47ce15b879523e54b4e07981428f2301ac050478f8f1e196c3c8520d838a48342f752cb824a4b2a968c41524ad18fe223860708d118f631f85d30c79213647483b910b62132967c35d259b238c420c8c910814b2e305842aa5930dc42c641df8386077a963c6270c6d4b16035809ea587146c3ab48bf919a22fa960c06b01854afe194813ca57b105421952bb802e19aa460c8bb11814ae618183d8a56f010409f52b5840e1ab433552b3919a1fa2417c8c7105d4ac606e8f84a55f005400d80c2a55b099416452ab91aa22064648880a5531a8436152a7880210923eec8d10fba227c3174457887e115a433c8cb10cd280e4fe8a0320fe08cc8354a03849608fc83049fda0c6424411c907693ef280c4fe815513ed4a9635086c0a54710fc338849f08ad3dce06e80d71ee5029e079813e8147028c00580a6a3c3106c8f0529ba53618ba950c1c10812052c0f5529f8382103405881eca50b1004942529d87da1ba43d0529b88524a6645088a310ad07de0e281f6a52f3574677c7b11ac910f621e8cf119d61ec4677443d887a35843da8d5e887b1ee43df8d66828f06fc317852f039d05060a0800d028d10ee21e83bb08751f5602084628fa7001c3ea87d2890b0154242529591ba2272401c8c91005121622485890d5e1212949c68108c14a46103836d045d4a3e2bf8482a51b19fc361528b86160f62944c30306f54a1e0208142a50b0f8c2145283803605fa940c42d1656020c573527f81e6060a8eac7b923a949f622382050086009293dc68708c149e62599272a4ef1a1c2344de384ca0a623fdc8cd0ff537866f18de10bdd49d6347804308c9218e44d8862a4e71a94937527181ea0f6203bc1c900ed490e03980c29023490c408447f889211fa937c449090149b635586b3059549ae103926aa4cb1124932526b845e1a9c35984bca4bb497440852698dfe0b3a933c6cf0e2949963598480a4c71ac41174231840e08c2930c0f302f92036304880ca4bf0fec0ee525d91be227292dc137024a009292cc1210262009292bc265059d077630581dca4ab1abc929c4490909494622486b30909493e10386b3046149361fa84388fe3231c3f85241838649023fec8bb0ff922de46388b6a4971d3c3b45249919a217a923c6b3045d491644e888591be2212439c807113d1f863f088729043234c410524391be233a445c8a311151f7e3ef8888a4830fd40ef523f87e6486291ec167037148ee42f88cd116548e60e281c9018548de36786f4a46b20e446488d4a4671aa438a523184ca0b2a364c64f0f191b1e363864f0d9148be32d86610e2948b632786510e2948ae3f188d8a45301e436e9218a44f1aa43c6522580b63bda903c3eb240d488e46e88cea4431e5430f87010f4d487e1f98432a43b0e848ed42d3879a0b4a90dc20904160f6290cc265053d485e0b681b2a3ab1e5438091d4a3ef1e4c8fb5215809a030a909d1ff084d4846429880791a6201a907d1ff08492f7e1f183df17bd07e605f81f8a41b03ec0fb483791a620da905c44b089a17ba2bac5150ae9482608087590ab1481e30286e50f414816181920384ca0fdc1ec5201837e18140e751ffa3ce214a8fec3f9025610aa8fdc1df03b60fe40a151f9844641da8fbc6050f3d47d609981baa3c307140b281f68e371a2c23347198e32196438d40c9815a4782063c0c70026032242cc8e9084a1f963f28858a3e71eac8f8c8e5105722f441551ef882a1f22413c8df104d47b60798024a3d707140fc51e98a3215628f3c8d311a147863ca91e0a3cb21448f1c8df1021478631081c10e0210443d581ed23bf239c40cc8a31031237646f88dca3bb01e414f51db87e210ca8ecc26523af0fdc14d51d5880a187c3d591d38852474646e88df10a120361fd81de8fc71f8c40647f5900e234c3fa442d885a2f940408a34885b01fc0448a6a83bb070c09681dc8857070c0ee43af885a0ebc21551cf837e17e41f081cea39b070430b840303d5472e27e84f11a5d) (ReplayFast.packedGroup 6 0x70c0eb85eea3db01348f653eb81ea0c3a81bc04f206d4ce60269339030d4fa631481f6a7cf01449a846778a6619da45dc04f11754f9601c9309028a486c87d53e387ea10ca9f0c03b04354f7e42884288af71a3c2bd53cb807e4f2a9eec62923d54f6e004821ca7b31d44187530980724c229d0c68f00864e829ebc22d240a08ba948c05325212b462788ad0a7ab00f423153d38d1e010c23453d1882648729e7c6d704e115ee02184668aef15ec2bb85eea79b15343ea53a380864e8a38dc0410e354f2e34193c9866e08729e3c05724f14f1602a9272a78719ec22b52bf8cf64afa9e0c30306f94efe352834aa77b1a0425b86c4a7771a0c36253b98d4a12d436253b780a64e8a9dac6b304594ece346821ca7630c0c20c837ca75f174c2c753ad8c9e49ba9d5c3f724314ea60b080fea74f1a0c10d53a58bba18da360c6a10d814e8e3538683274308bc116821d240a086a9cfc68f04394e761f9843327370f1c14f53998d1e086a9cbca7714f216645385037858a1ab411842a381e60a8c96a48bb858a22ea818d0310ace40da2a0c5490a8148ee338923b16f94e561cf8432a7270a4c3699122a723104c21a483385162094419538f8c5e211c44f538d8e6a1c9c888538b8d6208b2961c30b25854e26136866aa70f154c23453858cb21bca9c1c39314994e0636b912380da09c2817d123205d48ee91d86baa6ff105c21c537da45a4aa2988c6a126214a8e26992a2a6f719f43615379877e077a9bbc66f0e5a1aea9bac36503054a763559252993b181c2ab4127824e03fa5bec033253919de33b845896d32da45be814b19392da60a7814d16d14dce1dd8382a6e31a8c362536f87ea10aa893c41703e540de2b79126a06340c42b29036a6db0c1407f46c18e761b029b5ca5702aa29d29b4c30901fd43d687a823f220d4d9e2ef8636a247159c2b4912290ef21dc430533b85de4752976c62703e91c6e2a9871aa5c71a042324e499c8e39242f752df96e20e245b152bf89aa115a94ec4d52545499e3438464a40f10641bd51fb91a61b1a87dc08f0049237e917934a91a71f1421d48cd91c2479c42d48cb8c4e47aa464c6a124cd231e30481da917b443411d90fa91771ab411647fd8ffa001a457c6b3090522b63528482828f17e40a348ab83864b7a454c1c323f5228e1f692e291431c9499d438188820e0244dc41f25d9226607a92be912f1e4c94e41cf837e073a0f3c1c103cd07b60e081ec8f471e4c3d141d1837e07420e9c1bf03a5114e21f845288ab10fc22a41ef838207ba0f5c1c103d507a60e081e888e7110423941f9883a07e23d6c7950f591ea63ca87a88f4f1e543d3485b8f26481a3cfc7930f3d1e863c987a08f571e543d5481b90b6206a407c85b101d21264518848909f228c45047db909e1f6a3f6c84f0fd9211644d88448fb3226c3ec486f917a21ba40ec8bd10391fde45e87f69073232441c484791a6211a418c8d3106121e646f8878907b237c41e47d791761f5a43bc8c710ed1fbe46687ee8a2f232c28b430191960c023e8c8cb0fa11936457864c912b22b4326489391561932448c8a90c99174644c85d090f722542e8487991221742424c8970ba1211e44985d08a2f21e428b484590f6145a1dcc847077120ce42483b8906321141dc430190620c023ebc8330601001e3eb80068fa31f4400347d98fb2001a3edc7db000d4d9633086f4a663070c99853638d5611f29b0c609258d4d7e2d792f4869711241a552c38f2e4b0a94fc621253d1f5622387d4a6bb105490f527b888e49ea93bc44724ed4a4e2239292901b070c40640ff838e03fa3abc7970ead09c61048270845b081c116422b840e08aa265c44b099507660e181d883b7070c0ed41e18386078210fc205043d0876102821c8433081410c421b840a086a114c2070451118e223846288d3111c23446db8f321b6a241c44909050c3e105830e8a4b11342924217840a085a0fac1c503e907ee0e281fa83e707140f951f787de47da232c44708c91186223846086ef014c1bb533f8d5e4cfa983c053260d493e02b924ea4eb111c93a535b879a0f1c1bd535987520fc41d553578a32162a9aac15d00490a8e0598024853b0a741df82a2909717441dc884b112d4d4e14b83d8a6a31aac93753278d0e4c9a902c4192409212e451884aa69f17542c5534d86c60f629a5c6a90f15498e03980c486ef081c1bb9262a693081c1b786b104554c5e1039316918b1abc462487f91a621fa928d2110845154602b92508a8715442a14459887e1162923c207248d4d1e932837e9113174444488c91129491e1b69246a68b014492953178d624c5a9a1c79b1ad14d0636786f2a5f7015497d45418a8217ba99fc44900aa1624241533d8b4a2b3245ac8cd11694cee13f867509b24c9299cc01b01954c16340854d2609210e46f884307714cde1fb8348a66b1d3c3c5488f8cfa1b3c39b86f68b5b223c2d6455f840e491a2adc55b0baa157a999c3f30531119e2238466a663182c0ed532f8d461b0a996c3cd05914cae1df82c8a653104c1bc83bd08651ffe46587fea64f111c01e846486530ccc19483d8a64b1b3437653238d0212e297dc6a5089212d497d528f88921a8c25a928ea64305b40dc48a7919a229c326531f8e0a35aa117c207045d230e46588c2a63b1a94259931b8d02)) (q (ReplayFast.packedGroup 6 0x37046d08eaf01be022c02484950052071c0e181c904923934102927d09763a9c58c8bdb1326009401f82131bda317c084811500c6217c22a408b838e072426a8ea724fa01a61248e4c80cf0114078818b00c61fa43f387eb24921fbc3ff882f08ae1154045808d02b6056417d86430c8a14c4294811500d2019c0e6861d08060c04425462daa663894a8d93112a3619f453385e30bd249e4316924727724c5c2c794f1115918b693c8e132a3649cc25a8c2b1afa1cf431682531b7918b612985db0bc618d47498ea11d2e13543164d7d94ce1acc9bd951a985749e4a8d8e131aea369c6ca872909aa34bc6c883c107921cf46d884350842335a0dbc16d036d299e5338d891aea4be4a8d867d1c260f4c0e383c90bb617a40e4823b2a0e364493e93cb277236546be85571b3a135429693110596369c1558c2a94cf546c97c867d1c26071c2ed85e90392037c11e82532a0e36dc72d927d27964ee472e85571bce399426a852d01da299a97cd5331c26368411e8e669bff4be46ff55398cb21b0aa9bc24904a6390aa9ac6a70d8554ce70982571b0154c633086fa88e70124239552f838e070c01f813eaa5b1b3c95a552b84260a62a94c56f13a118b63168d2899f719f42ed85e919f6157497e95278cb21beaa92cc892a471ed4645551b9c26546c714552180ca033c045551baa363602a8fce1f091a3892a8dd51b1b6954760e481c501960b1411e8db68e5f1cbc712551b89ae036413f83c107a60a7c0768a2e917322e44318456aa331384723551789c2366297cc36d25f1545630b925caa273614a838257045a1a9c726551181963782a87c6a7045954360e381c90436081432a8024aa170f84a84c403084d541ea83823304923622a83ce3b047a3612a82c14d03d1540e19c8218aa0302240e854ff8f8217dca7ed2130f4153ee1048207059153e60b88177004953de28c85b10aad53d613582ce85b3098405782d8a9e7106c314817903ed1dbe32d864f0edd53c626084b90d4a494aa77c41b02ca07caa76c62902ce07d2a75c62902ce07da16cc2d929d3103c38791f2a9cf106c0ba81f2a9cb17e4a7094e390e618ba92ec1ed051b49743174287851a0ec414354c78b66531aa70c3eb00fe07425bcc6150c2e2de2a6fc48909423d12a6ec64f0cb2536e37d8740a9af17f43b087a32556535aa6cc6d10995535e28a859d0a7149a62089268a99f0f7c16b94cea9ab3c54894824521f90c9691a83248ee319843b842d180a21652166c2d1078e0b32a69c12d266152ae1fc94aaa9a30b54a67c2610511039603c80e4a99b130c42454cb8a2a21e28bfc6fd22fd532605481eea98f04b42ab535ba6b60b2aa62c60923f9530e8e887a8a9831d8468154bf8c4a16dc31b54bda06e03aa191c761064552ee3d7843aa9730474a5bc52101fd52d61fa9394a93b188c208877f293952ce0278228a963098411182b4a90b521446a54af8822188c3d554ad90720c82a55c12b03b152a6344821a9fab1dfc7ea544182025102a53c4152439505e1f594170ec2203c46d948ca94b18043d054a3844a0ea213ac275063d52863a993eaa93f0fc4a11549d82aa1eb4934d1df03dd20b60549268903f210c40f8284856f20b415b549b80a608a2411c3e505fe0e24107831f10460a32a4cc689043120b640c882ca92f088c15943138626074aa4ad23506415036303940ca9271f8c0e954918e324712a47c2ff041e0c82a46c6e90c021e8aa45c8dd28a5225e3008896904720e4411542b8ec250aaa44c1010a6d521e312863aa90b220429c5483844a4b5aa40c6f128ff1bbc335547d8eb247daa3dc4050f5151e61c992a6a8ef1a1437954538c3e514a9cac413272951d61f487610f3d51be04b946ea8e718842089452a8e31c0c3d5546f81220092a36c3030689212642488d8a8d747fc3d054678c12519aa34c101029206caa33c80d085600e4049811d004950ae1f4942b0f3d51964208814a8c716dc31e54618d161192a2fc6ad04555176304842aa8b7013c167545187f65142a2cc8dd0f55515e28e80fea8ab089405c82c89107203c44154538e021eaaa28c6092805513e04c81d9053e0a640949448a89b188405881eea8970a64a24c6890439511e1f786050dba1e82a22c3f32845510e28c858ca8831d641a2435b84460d6a41dc605107550fe0808346a87b013c01242a7854e0d6aa1dc33b0df950e631391e0909b1e543bf82ff1099504e20e9412a86f10443d49435a3be07b2a19c6af08f920ee17f83e90ec20454191883b10721f8c46a81d30f4601e436e829ea8631c3c3d5542f91ba1ea282dc77f1aa53f5638780b120b64ce47ea542d8212073aa15d235064550a622781010aad509e09c842aa84b2124473484d909a1eb2a11c4150871508620a82ce8a7f14fc2f7541f8c124dbaa0ec77f0f51506e2ee8554a8330bfc4214315862a0a2aa06c6252819505e1f285fb0112505608a81d2a82702ec46554118b7a503e3038638a81b16bc31c540b81760b3aa04c6a70455222e44588e6a80f1a3410c5405899617baa01c09903bd50064038800a7ff1a143b586610de54ff6209839b23b5153e2a786fca7f700fc10b53f9882207bc3d493f782921dd41be53f58d0608629f9c60924814fc630481dea7df015423f443788260e7c21b53ed8fee205a0ebc039028a) (q (ReplayFast.packedGroup 6 0xf3a0adc15b1cf10f3e6ea82531ba10f261e4867d0cf21ffc0148009043a3604988932f26e21e0c3f785ed07361e3c23b882e87930f2433c87ff1b0200a40298055009a4c443f783cf09d639e411e8e60879f374411e8dcc879319e43ff802907a60f240e283cf0d4a1a9c350805905961c5a1e7c6790ffe00a400493a70cfa087400c8205079e17a44c8886b0c590e0632083811cad190611e82411ce518b61e483cf06fa178c2f4858f0cf21ffc0148009274e19f410e80191b020bec10283d30782176c0e286c326221b1439e86ef0c6a10d433587570ece4f4c25c805700a203ac16587fd0c5a19024c8c6790ffe00a400493a70cfa087400c8d8107920f3c4c8837d13264c4436287ef096a20ba4c9c3d30792013c1159311059d2646102867d079e17a4435c3390eae51fc36147ff8076264233cc67d133e1a9c33c8d8d1b0a091c6c89307020636c49888da70f061ffc9dc95168fff36b46bf85e30bd2163c4c98d9c8cf3267c33c8e3f2a6e1a9c0818e55260e37dc33e85e30bd24c443c18e511ca61ffc9dc858f1326392a3ffd5191ca1040e33e81028cf31a9c33e824d049239cc9888783020619e23c1c3d307924d24a2d93168cf3178c9888e911d0a4c1c6fc81ff0d4e081c33e83cf0bd23a3443587ff0d361e9473c85951d121d5c220856f0e9219e43c189d50d9619aa3ffce8d260e37e4353867d0bc617a436192fd0e6e3a143ff84b51cfa163c4c9c5691325267ea838e571c7e08dc6c649938f4a3562294c0410a5126463448295043507360e381c90399223e1e983c10386072404f80a300760a6a435d3070d4e178c2f48057262e49bc92984b50b1d21a6029836d0451219e6e884e31cf1218631181ec90bf002406547ff8ffe3a1242ec87708ad1f4e02780ca8c5b2a0c3dd8a5e8bdb17b431687d2909718141f787a0905f1ffc11e84e11cc11ffe2708e788ffb3a4411e8e708fe305543bf8e068fdf3a1411e8e6c8fd7479421347d387a60f24014804f0596071438bc0ed018d191602b93b48c87214c211442d885a284a2f6c62d0dba0e141e981c30792071417d82cf01ce190c2f68a391416286452283e1080628ec52186030f6a53f22f6c5ed0bc6176c2f481c505ba287453080b10e1e3782321cdd109ca3a12320ca21147e295c53a8a7b26d63f52316c7370a63360470982571c4914a60e381c3260511ce2398e5704ae399a239c23d048a39fa1c0c2531cb50c063fe811885f7384c6da80d91b01073632a8657004906f6a8f8e1a82b3376c2718eae82071cf4361408d8cfa1b12045c10f29ad011e3679312805305640148e132a6618b4045951b020606f426a8dbf008e02320decea309c2138c7558dd70d9e1cdc3508717058a08f472e410382b2384ca99862d0116546c2f683d3038e0f042f185db0bd2072493e8299111e040c27082491ca102360468dbe82b300a470995330c5a022ca8d83d3038e0f040e48d751b3213546ca927d0532223c0ac4029aa36384ca99862d011600a49888d9902b313846d340678cfa019a014ce130c5a17b40e385e30bb617a40e48029092a1284751927d0207092472440678e6e4a92014c62d0052019c6df408d89c2370a033ce1309c2370c023c4e32a3a36ca014ce130492384ca99862d0116546c2f683d30782178c2ed85e900520a6472484e1039900a60238e1301be546ca99862d011619f404681c9038e49f47518d71005206f411e82531cc23a54353822d045e4c1c9e59535054a0d346fe8deb0e3e019a046c1c9038e49f402380291c26037ca99862d01160124081886910d649243f787ed2a420234031823d04a6062427082fb08aa149c085952f02b10bee75582fb1bad05660ac8de71176371a081c0471c26037ca99862d0116546c129810285f722ec72e410382060bec27084e3262217b41e985e30792176c2f481c9038a0b2ca8842fb8392071c93e80290cfa06f4353822d045e4c1ca9a82a5069a1c7c39b82fb09c205647018d7300cd0bee2708eaa82070124014823d1cb60bec3f48063060221843f88102860306240e481c724fa3a4c0e2845708aa190429384732a5e15846f4817f031637ea17dc7ef020754846ea88bb09c23a72023c0291c26546ca99862d011619f4139827b008e1fa43f3924910ce040c17d888f0392071c93e950d007e0c042708e951d4637aca8186771d650c0675581591d3a19dca818ebe85f717b42f185db0bd2392472180492a0e4c1c98b8df70702394a0e6c88f1ca1040e1298e12808f384ca99862d0116040c0248047008a39846fe930702b7094c74a41039c2609ec01480df2a6618b40458063047a094c0818e611c8e3a5498393cb1bfa062c6f541038882384c17582e705aa094c11e827b038e072427084e3020649f471d8e512a260b146e541039c2609ec13995330c5a022ca8d888f1d56040c0acce511d3a4f2c6f7410384e600a41e983c103860f240c581590972040c5778b1116521cf439b843505964c1c70141038312071c0e2807b0216040c22a885d0fa2267c4d385b10e6e05fc70141598202070c58c810b19f5022e0e381c3039207146e08da11d5e00a406f849508820124045815904f63934102927d09763a9c58c8991132601ec012803f1bda056c3f48063047a094c0c4818b1cce37fc74c415ba4921f4c083845482b3) (ReplayFast.packedGroup 6 0x10cc676551daa3a3cbaaaec6b1009e08b2aa2c40d0f6255127d6c14d1f59556e29285ee8feb26443fa80e0aab318742088c2b02aa51d2aabd557049a090483055579dea08d47795555aaaa090c1208f00aaab41fc12c8ef4aaa7194c36142b98efe0ae28f8d1471e5e093488242b98e1e187c15c91f10f5955461fb8213026a0d02aa7d54119d941568ca905503223da2aa6c265059248c405486ff2a862182aa5c00d0305551e6f387110e26551c6eb5549845252cc02981f2aa8f1e5c1a955458e0639fcaa1d1df295d550620f94e0aa7f186c6e5553d866e0a62a9dc41d2405379e3788de68aeb16742ba42b98e1e0ae2a9bc14b06b954ce68585a91a8139363058e4caa5f05241c155218c464a82a8fc60109ae1e82a8ecf1b04723dba15cc0af0571546e1ff838f084d546690091f71d670404759551782ee07d2a89c30501e60d02a88c7cb213554361f1879eaa0f0e6456955058f9638e22e7c39d036d079e8f180ab03ce173c0f65503a57e0ecaa80d30b076553fe852906505023dea73cd4b31cf15386a708d62a9fb0f841d954e19aca1f2c3da82f3213550c630f9430a9af00f42ab54cf809a06caa63c1ad03ed52a68f194a588063972a46ce4911d151fe0b584770b2151d68ef81eaa7ef33ec9fb81eaa8e3201c176946790a610a2a2dc20b1d7d51061139230a84f1014a13482da95e20b4430543da4562642a1bd1e7100e18144c887a100f21b749d5542d8be247f2413c79904d20f620f3c1c123c6209c0f388429cff188c73f5427919e236c58c8e48a6ab058c9aa481190221e8aa0ec15d28ad500e0638fb0a7b316cc28c92eea78718143d053b9881a07b29dad1e70f414e660e3830524054e1e30283ef270e073a9c4c5b9037148e605f92389f973f2ca5991349f673ecca599078a70f48ac8fb5375904a202a9b5c38d197d4d2658583b3194d399e10992c4854347ac0358e66842b0fdc378821505414c66029822ca627353c2ce8d40a61b1da41a25309824604d401253038ed20d1a95fd21108514aee8f28428a54b0d1c6ca855aa52b47940f6527d8d9e0a6a93cc3cd077e0f4c7515251879a0efc1a15239817a00927eac11f00493f260fb920d03050c1e18387569f8f0d0c1a28f73807e086a764c6e517c53b1e3008605164d3afe182802486a70fdc901921b060e19aa15bd29f081a0ada0f3c2b306a6079a759c75906913abe0049253097d3aae1658e99059d3a9e01e84c09d2f10ac74b81de9d47486c9c483d89d4300ec9d34e9d9d22311a74cc04f045d3a5e01c80a09d2b077c21580390f213a4e90883ae91470bb44514c95983e0b7c7d88c1f192a52cc748c22305be41da746cf731ef203447d84e8981b63de2742c30707b139fe05581ec9cfb05540f34ded9bda0d2272ac3f71ca939e67d88e73815e02b45ab4e7180b62b4a736c7eb2541399e0fb91eb009a0312732c03d08d1398600d81829cbb02b431081ec9cb7084c14e4e579c6e481272ac29b1ca70c9c1ec4e518eca23044494e4d82720782725c2e3250935ce3058d729c931f942134e478c3a07b2721c40303d938fe0a581e691470f8c44b88a311b60ed43f284289c0f106c1ec4e0387f20d141a18135295137fe41294ce836b05240da4dfd84d21b6a6d6c3f91b5937ee0aa861d03d537e637194a49bef1814a704def87320eba6f6c3cd054137ae3ad88a69bd30fe42154de787ee08546f0c2650535375e38887130cd537561f194fe9b9b1a2c2304dcb881e51c24fac61113e9022e1f4808a9b8f1464a6342d98c3e0b626e1c61d2a09370631194369b7f0f9ca16403180624afa6dec0f926e9211622288448a2f111428b47d784061f5a6c4c3eb1b1133ee3118cfa9857102c615499187de26426dbc037278536d62fe94748cef00d433b4db387da52326d8c3fb280536b630594269b4f1a0c10e48c5889223126ccc417119507e60e281f890cf0fd40ee432f865e219a417c68b105d36560219398915f015c4574d8d8822478c46e8d8c9b23105ca754d8d8c4633ec0f587750292163a6c4c6032a01361630192512a0135fe31385bd0c7135f63018427242254026bad275264e0a626b9c42b03be01ac92d4d71826e078267dc4110f51317e1f78605100e479c0e7944123ed30ae30d941c965317fca704b198c46478c46e81eb06a21ea21d9c603076529ee3dd86150c5d29d61fd946694cf0264a554a578c2217e43174a3f878e0eec14d430187f20772017c065005e0c0251dc61d029a07aa510c6270f8a18ea4fdc62f252a1ea24fac5990ae9275626185fb0ba1269e0b2841b06f1264e16582cf00d650f24c8c60503a10ece04081d086c31dfc683435f86c20ecc1af486b8072075498c930890cf03d49ec482f80824e1a3fecec904663b1a3f7cfc71f9208dc7654783829a053c5b843cf838e07241e746798d0a4c32320c03d014918b6004926e8bdb013406544eb80324aea239c47313f6042c5064473822a043c4fa43cf840a00ec01243c9801248e20adc295007602920acce2900d3056c6c0847300d21ffc014805702b6360403487ff005211cc02783c904ae05621e4c15b1b0211cc03487ff0052013c433406980d239fc1288e3e80d3095c0344381890e49d20add3111b020f240ad8e8504a63a720adc6790ffe36041e480290702015c0ad804f09d6)))) (q (q (ReplayFast.packedGroup 6 0x480418d91f68647045419155f18d4e3a62af7c3e70bfe04540e755ed8c0a0454a1555eb87fe109a914c3ef0c0a201c8f39228905b10444164dfb881237eaaf4c64f0ed548a64c892290f41579e2059452abcb357467691d51ac9578e9628298abc309448cd55df80864e7aaeec80910720c7aaedc1550c3a0d74a3281eaabb319fc3b54435882a10d2aaec60507de55744c855d7853e0a6caeac03b2765574e00e800f013d574601d8039068115e62bc908eab9f32fc6b295cd8efe353aae5c0d51ded564eac98850ab8b1014a29554ba44a552c050428987be0a22ad8c009027d56761a2803f068555f616782cb009e4b02912c013001202825cdd59f10092c662058b1910092186311841103d50856208886081c3358cabe80e12b3a1f2cae2909a81c3085407083a12449085610a95b081c355f4ae582ed01c22e6aae5c0e12b9313d46694db7890e36daae3c12b27c252aaa99d53315a548969128ad2ab8b0bb467655c3884e4794a9040e181c257061f892bcab7f090c79755bda3c605240f44d278dd2349aaddc475097d56e605081e0a87f1d64a1f55b78d0619fc1a355b58f6a2ffaad9c6ff01520b32ad8c2e917f556be02982cca91b52343d555ad8412081c16555aba8ca0d62ad4d4af286b10443119434a9f7030ca7d55a78682565410d52e1a5c20a2aad2c77f0f594ace3cc92b2ab470af496b559f91ba567cad0c6ff295d567e3ca84090382478c46e886106aa02a4421825f059d05d60ba816f004955ce78f805305910d56205862319f60d540f54e858f2e3a12a70c03900760d1a9e7c2e905ee2fe278fc2cf05921ab411740e1842a3c7cab980e107362e6a738cf011dea08e47794c9580120312070c2152ae603845cd407180e24f3a070c0e1042a3c7c1d08bfb192a39c47614c95810634a2070c2152ae603845cdd511057356746b140e180f2038420b82152ae6033462382a10c52359465f82230571038607094e11929038610a8f1f2ae60e846238bfb15a609845cd83ed01c22e62acecd650f6a33b2acdc3df0851566640a81a190060682acbc6510ed14f86aca93e106813c7e10a8f1f0f5e311c5fd82d91ac94fde311841123c623749fb559586821a341a24f1f8876538478f53ed88360dea78fc43b19d9381e1818e068fe70d0c3448fc683cf239c3d640e181563c7c0f387f300b603825cdcf1f1736359c73f80ab00b64fb4070559391ba33ea9bad375051156460bc8e72ab1f10143da8428ab1b01340be558b807a4b720fdc62903f556268ff8428ab0f47fc8fb558589a636daac1c41723d55606314817903f5476e20b91daaaff1abc3c641e7a3c6079c73f8cc085074dd4141557d842a2feaabcc4172439557640795788feb01fc3fa4f27aaba0df278fc40d081e2e72786cf1f1e1a093c793557b900a103c8f18e7eaaab555477c9079048a428aab9c2df05d22eb2ab4d211084d5006a0081a6aa9317fcaa4555385e60bdc6754c95983e02bc64a55518d7a1d02aa7c5ff07c2552608581ceaa8f05a4a415507aa0e33b2aa0c6a90b2951d67a09143046e4452148c3f7064e0a42a1bc46927a600f414c53498cba198c38a4fab8022008c09f4ecb8d46554c3c6453185be0bdc6224215aa8214c410a841519d93a762ef809300ed3a461f783b29cf3094c12b823d2289360eabd88148fef0fbc9004215aa8233b42988413082e311c16f8e790a62104c10a83a11d22311a10ac5310826085420b8eca842b2d5c298841708260ff41e28d6307ee3a7460a8b6d19820b7c0558e7f1026205c40387f71b06554410a812b03b2422483b80790482038210ac3c707ee2ac402d80e100f208547268469194e13547994d8396160fbc9a44b578f8e10ea549c4110c4651d4a574531aa9e2a4c7d59549040e2d5c13283f72ae614c432e86ad2afa264c14c833703b12a4eab48fab074255245ab8d6307ee10e43d785310d5a1a9c96880a91526016c6c08d8295272a4ca1b8ad48a630fdc5ab8fab08720e6caa4820704ca08bc75580190f8e551c39d8530aafb048c9cc85d91bd155a65ab95491f5607141cd83a12ad21a9c7388d839dee360c780920304960c9c7795569a5223a640f95437882221844099437167d559e205948aaa930fdc21c954916ae0994164923107ee03343e387390e764eac14d92c1040a006497c9546aa9b1044aa6555f9e5e3d0411f8f6ea86f0fbca1b55499f562d5c0e2923107ee10e43e382650e72559c72a4faba6ba2d5a739c30306f12d5eaa0955f2ad233b41d0839b045252cc029954916ae0b7c65f8ad31ce62e640a58faa8573103c65f82b91a9d472638791c8aaf7200c0d25569aa8255a4676551987de5462abcc8db0f450a4614883d89e773cfc7a0879b1e7555a6aaf839b074255a47489579153d55a61fb839b07420c9c7488a9f2ad2016c6c04b57982a2a7c5ab805b02963b9aabcc05b1dea3bdc1198ef29d233a4416f9225156155de04f8298aaeb07dc02691eaaae70fdc09a809b03b155c646788dd185555be83b8ef72adb08dc831556ba0ee3ec41589094aad32a7c02d8d831dee0f6414780dd1d85559e70b80df1b0555967e68d9304aa368a7e6cd8f1cea09647404ecb844208aca5986a7188e0b7c7398eca9f971da41a14ecb9d963f2c12c8fccaac7201c4c85561879a0a62aafd54107ee) (ReplayFast.packedGroup 6 0x1e7ab5ac01b027d5ace1f581d0ad630eec1be56afa84e225a9dac3e327695ab6009800901490d861b08ca0ad5755a40e853a9823e4ea25cbc6150c2e18445cb56a9a456225ab53c40314755a9602992d4a3bb317c4c883cd23b94ee605593b8ad471acc33556878c2e20148f180d703d93c361bb858a8db73c34b4380df1d8909be13786daad4337b423151a389363d4c8d18f64a8b3516444e569f878a0eec1a1569d80360034050569b81ee04fab4ac2052d29399e1fb829b1cce0a7a7e6c5bf097d27f64fe83311d02363c1228e589d373a6c7e65565a9c24b12726c3cd06063aaa28ec3f91c99049e28e8126a1233bdc848824520ed381e0e28e069afb0fac6be4e9baaca094c12b8e9aad334c24215569787c2074224dc49b2352123c8d7569584120a6a8d1c48d1eb9126e24d84a72345563e1f1958ead271a2437d53a98a424ea2b48d27508c21f5434583468b271a142c986faad1f19fc3418342ad1b1a04233568b8efe339ab44d1e52b3559fe20295889bdb010c6f65531972216645ca513987d60b9c6c2510b9ab216646a549fb8c2a27ea744d67f1d1143e68859139046e3cda792c6532a613c4e87c8f2504663c4a87cc249047a43e24a8cf492a1123ce0a4828c91e3254447982d711e1254617682e312a1049e1828126a7530c149d455278c9e549ab43c0d71e1956562fb85f90bea2cb22a3d5950b4216ac683453f8a8e14fab42c347068a0fdc10d47678ece156259bc5f70bf217cc59b566b87c20f8c5a24fd580723f52ae5c8071b1139963438e64a28b0f141dd8348a22f0c141a450f5acd62dda7a4c3e107be0f8c5744f0dab963ec2146c617051a07aa729c40325290cc61988e52917b06cc19b81b8848722f412190f5047209447864243917a09641218f0c917b22f47a48235049a3c327a4d145046e3d2245ec8bd222d5a0e34587689bdb0fdc01e80411bd95a06b318acf0b322b32b3fc0dd01be3b0ab3ec3cd077e0d22744ce891ded599eb338ce6acf30c14b3c567b8b4e16ac6815679823e03fab3bd3d3069159d6026804f1ce559ce11a9062a72f17dc2fa8b8e945b17dc2fa8d34945728ac5164ebfa4363afc1ec4ba9855a0aa48414a398c564e5a516ca2d17520ba451c4a2b85e628aab38c65b0c9e1da27e5c20504163f2ab37c6bf08d156261f195892a192d56b3782f316a959be50c82dd14392d5616f8b549f9719a432b8fcaacdb479c44b4f939f260a04885566b871a2dc21adc40706b559a62fb85f50be6347ab33c59919bd59962ea80fea4bb185c201925cab2b2b3c2cf8ac0a61b565498656638b42169c69d4a2b85ba0b9c51556618c2215c2730c0131cc128b616f82d5145920b646e91e304ca1064416565f8c1636c2b2ec01500120512b13cd892422566a5cec40508062e7215ac2d50569512614f803f289152c6175870329610ad613082b4a7870fbc40391e713224f0c03c9626acb7372c9118df8acb3488c3d0565785fe54dab2ad2e927f607621b1c3d906c60b22b29c12d03c15946346876a9b8f182c6e3564f8c16077a060d629018219aab26c04d02fd087e344821eab73006c00695b8ac93026c09481d886eb0dd4b244c9580163252b25c00b0012030a060c4eb003e0302b24c0f90ea60c3aaedc4092bb55696205877f2b4a4b341ad541587ce17fca0a5647837e070456f564590b230aab21c3e3070e36d48ff92a6ac1b0e7c21d55f582aa1f6aa32c2ff0712188c207877f02aa0d6ca3281ee8a6314c46b255e587e61054afa453181c214c463f5553872633b2298c5312aa633b41ee95e4a79f09148a15297875a457a6b8c60b07f6026c6b84531a79e511494b85312c19590620595a49cff103c73f4b3182122cc29e7d3cf252e426aafbc4192bed58fe0858ff6ac7b083c831563b9ef64ba4832560d8e3258348be562f8f7258bab1cc3e30f4158de01e8790ac6b193cb07563388121044660553784c20f94418537f85fe0e2ca9b4ec987d21e8a6afc00b0036050a693c3f526fd2fe65fc8d2b17fa1b9c6af4bf997f21b8c7644bf99a4e2fe2b18c3951d2636faa80d5011cb953ee00e801729f558be17c909aac5b0c6c409562b8d121bca390d093212a1c848485629803a005c060435d87160d72b13c6dd0539506620394188ea31d443b5562587ce0424aee8dbeac471d54290830eac0f33b4b038cbeab871044ae1562186160dea190c2ff0641587e20c9230a91b1014a4655cdab9a32fa186c797061a0f62b0ec01b001a027ab0dc01b013d58668f188dd1059585e3e39444a52f4a5c6b155a58c365692a81c3e12a052cc60878b30ac2b0fa46fc5613abde48ac6da4e4987de3922b08c3952ad236fa724c8e111d20c6c724560f8ca21c72b01d60d2c06312ab06c70f0e023112900c14f0fb50c5e467880507ce480418b91f6ac17105cb04c3f30871581e1c38c7ea95b0ffc2028cc0877352b41dc56058d4a19aab01c7051ac156061de837ca653106cac041a18342202218dc3ef0635146e28e851b061d01c61608070a59f00e496e4f2782ca4ca23edc40b0efe4b3c6154111820a04443ed49a7a9de059479389a6ac03089416455ff84ca4864afec29b2bf700ec6d355f9a3c60852afbd1e311ba4fdc1e6882cabeb099491488e1102620b23fac2e90fe957ce33f86c30cb61daa18dc80723ce)) (q (ReplayFast.packedGroup 6 0x24566bd88b5122a27742dd89c4922b35ec45a8d9f0b2e0fbc30289dd13a2170428a89152a92042c40488810a6d367e2da89dc9b2f0fc421c4d8b916626c26bdc449088e12e26bbc405084d30be45a89dc96fb135c85a49fdaa3e264245ac4f1136122ce26a84d30fd922c6915884a90cb01e43f6d43d10951d8e8b6856f20790da61b4934c8e5749ac20c950e8dd70fd4a1146bb8c4e18e235cc3ed0dca17dc3d0469987ea35ca338c6712196124c85f46958d2a407c2b490c68d2b159c2b2902a8a571a547f3852b1fe51a56297852d21711a4e2718fc08d1b155ca3085588ce312a424890c08cdf181c31b464d9c4e092c70b44a7909e18ba22ccd5d0d72342a01bc03708b10f5e3959342854b0fbc909884a8067000401982a507ae5b9400096d71d621a9c73d823d1cc50f5e152803307ae095c73d43d78002577c15282050d1e22d435a83d6854b0004019868f040a366cb2882a4806700043478799088e1e5c25392b52dae1a9c713803304ae1e6400084470f2e1a3c33784a780025b5c33884a71d021a8401944a780025b5c338864d0d1a1a84253468d847a1a32326cda30d421932346c4e11cdd19c635a80012bbe0f5cb6f42a59b1e368c45a82a48cdf4ad4326c4e11b51192627f8a6a87af0f541eb83cb1d36095c4fe43818b764f4a019c4e11d0d00066bd96511c4e08146bd8649116a19b42af80332ca200041c0872d1c3a37ac92488b304ae3a6c1b78e8f0d2a1aea324c0011af65944b7182451c1d129e11e8e68806700cc6bd9651000208147408e83048a1a24b7040339af6594422480010f2e081412b823d1d7239a4b1588650d665202000c64d000259446cd40019af600040198da2854b08fc6c54033854a38ac22487990f2e081434488b50cd61aac01942a5840a0a947548689116a1d8a152c3810d261c9c33886bb116649245be82051c561ffc34488b51b7100ce737823f1d0d0006019844907021e643cb82051b4636a46cb866f0e5a1aac21f84d30cd61a346d582a526ee22cc458924911864a8cb6a84530002367c37586492dbe1aac2af8057069a494c2b0857f0f0a36ba152cda30d321a546c58daf00ae4c5c74d40339b1e365c269843f1b461a4c33787230dfe1b74224838107aa0f2c1e885e7054a00cc3a08c2f1aee34c43f682cb00763a6c0289247262e264cb0280ff1b5e36ac19b84a70ec231b23f6c6ff07aa0f2c1678645185e0ab43f642a5854a0aac3228d8a9af7193471048bf847e383a432c7992d251a5e37186e517c9193645f87990f2e081434b864d0d061a8433588651af6134c4d84d7b9d0635ec45d8e6b047a36926bdc4e31bbd21963cc87370de5193634b864d1d02138c432464d8d2e19342718dd304ae35ea326c8bb0c9a396412b8d8a8c9b09143264db99b7608fc6dc486590ca377445d8e6890cb08f46d147ed9bba374c11f8dce8d2f22fc1c08799040a13846ec871f0fda3af43ff86890df6371426a88651d761a5c91d48658f2e26c4a4086bd19fd1fb627088bf070219d42698da9009200b422b886524921fb44598e5f1d0e037c129823d00c63a7c73793cb260e37c40c58e049cbf3aec34b93769bb3138445f962b1d7a134c74387331a5d22fe45f84e11d5922fe45f88bb1cbe39dc11e8d96917f138c6ec47639cbe08fc73b46df8f2e1ac41b7878c894f19c43a486bb1166492445f84a708b2114c3b186df1b4958ae3cc962aa79300fc9e441a39006068a689c7050e1e344a1c0c48724ea0e04b51c4950912365a1c0c48724ea0e046cd84a11d490e06b5183811c395b96b2882050d1e22d4b71ce69047a3a02b70c8b51cb15a8e24f96a2adbf362c326c23f1b1d0446088864cad47389cb28c2050d0630a26f5c02d254522d63cc879708925a8a375c8b51bd61baa36fc6df0002229aabfc7970d621e2a98ac7972afd129e33884a7262958163cb83392ca149a631192688b07160c3c54c298f321e5c2249604984b30a43808c24911317ec44454c38f6a530ab6ec58d0f1d5b6e2c093eeadb3193c3c556d78f321e5c10284470d1e19aab6ac6730a56134c229485d89a619d442e85109f1b09f47c64a7f8f7651ea534d6d514fe1ba453456d58dce1b9453653eb87ea0762196c32d27d55b4e35286c483cf1c3c40c81e6abab042c0d09548a3e3214c42b900d900e479c4278147828e47da772c627082e07da45cc3ad06f9228619c95d489b313647b4819b1dc913660ce8197201908d68f88241046a3c6a019c4d9006622e445056d1a0ca41e411b8ef8a987101430d94c32b1d5b3e080855aa20f083c1cb9106ad9b0fd4b2756cb8c4a510aad8c0152b6147a630385af23d15b263fb930b03d55b1e6df930b1475480617f9200ad8b0fcc9ca56c387c60bbc372946b2b355b06352847ca90b36d43b09484ad7f0f9c0e756bd809e543ab5dc41103dd4f6e11582290c9e4f6a793c39f1e4d39f62048e7ca83b0484a0e4ec78bee3b1aa18c40f286135fe3038d7eab5b0f4c0ac86dd07820a7a9fcc62327f1264ead68992909b102c426544f87f6513a151c04d054536161f58d84ad5711740938024981f102c60750f987c25aaa186c1c706193c4e78990f8a8b31854a2c862ead735ad40524f65880a10041ff8c189ea73d4c24f8f64a67b2a6c2d08bf68b5716ac99e471b86861c6c1a056b787da) (q (ReplayFast.packedGroup 6 0x1bca70ec38f2b851bd633e86f496f7584c5bd46f58e7a1bd26cdd53710a507fe0ff8e1697b759b442948638c0a43e236fc24b1c4d19b612582331cd107fe0ff8e27049600cc70541ff800238e4019879907aa1e5c1e1920b040e1a9c36f866b0d8e040c97e866d0d021cec14d81ff10c6387471580331c1609f42698bda90c7218cb5192651d49218e24484a124ca366a0ffc0331c823a1c7418e771d163a3c0ff86cd087e1a6c3a4889510c656142508d8ea423134c5f24d138066396472082371b1d30fe6898c3f0e02310a689c70f0e0a3552612cd131849483e39e86f2a41700cc7058e0f0466385a2c1c79707960f441bd83790d46160a8efc40307c217e40e888072d0e519a8b6c5190b5e155273fce4b23ca39fa87dc00108320994181920527320724ad695d1004a59d4b0050e9808636549d5939e850f083c14350bf8002025487d5091a0363be40c58fe4879f00041e7802889030034240507f9a6e1eec66b474f8e9e588281ed091047e3c0411e907e847f095c11f8ef49f570e4c17383ae9e3750c48ef929e9d770e749d84e9b870a57da6ddc2f3075d36e62b790be9b570bb4acd4d7b817653ba6bbc4050c2a17dc74d4c2f8bf229ec94c88fe975302ec20e925693e30f741ca842693d71394a2c49e3883a502a4eed25d25ce0ab4a2c49d18c52008a47fc3e11aed00462ec85e10c7500060008dab00221f2a000c001002223fa4e2c3ef03a5198e0548662936315bc846499b87364a224ccc6151b95245620a92308cc72ea4ab5465d81320a6232ac3eb2a9111262088a3a888f547411b825122a50d5e12c824f1e35000600084491af64322062d581272900460088c2e803f1f743d040119b56004200cc3d51d75004600c801f00220314a22960b2349031622386550002182433183568023111c304801f0022027c32e8019003e511406289148cbb0004331865506af1bec3a1865d06ad263e86384e121d122d61cf88d2888f111c4c7800108923edc27290c4888f000445a8a210cc6195400c801f01965114223498f8002138c2708fbc916b274432ec9e3138a27aa223c6fb0e850006331865d269222d44ee844700021f1481e493fa446225a000c8b513ba27ac49f80009313106c0fb493f927e27c44c7493f8f6a262247fc9f11311111e9a488b513ba111c3e286630cba23fca22871c91ff004400f80a501da3a2447f49159d1a23fa223c989088e45b2246c0330531111e4cc88b513ba12344cd8db90b763eac4f89349090e22d4066871f0892111c85e90c91fee00d442e90e70e6e426c86f84e31f8622ec11f9086891b22d44ee8db90b8212343d78dba891b22d44ee89151b72170431d89f10892123449f90c8922b36e42e089f1091a24524ccc9b109de26628d2c0cb01d545b647f84f51361459e1328f1ea2cb1cec21c5109873e4d7270dc3f11c3543c688a912d047e441281ec6eb0e393f7605495a8804702ec0114fc1acb252ba7d1c3bf06da0b227c8c4d509a63e02397c1590e5e384a75ec40108513aee019829a9d630fac13f81d09d5b00cc1ea83c305353a7e0cb8fdc9d370f8c94d4e7b87c25752737c3032b4d39aeaa4810b2801398e3e0950c9cbf4a6421348838802108a29cd5ef110614e20d3c061034d38d62288fe6856f098405882b69c3f14ac7f54e1b87364e421a2c3f1068938168899101047a3c626fac3a1087537c61f4920f1b6937ae90881ce868b0c0c1cd83449bbf0f8ca8d4ddd86060e6c20983789bb3103ca2c41e9a3c607a26e9d5572da1373e8f38db493e327c43da89ea9b7318f46d5c7af13a300044f5499b8f5e0d5e1ab89ea924b18942c549158c12266c48a8924938b1ec44f8499d8d2a40823b1c76322c92656312858c92ef105c9ee4935a2ce44241408f90925f1054956442188424232494d09d0842422a333c6270c1218e2326c41d29d5128e2e9842a893709ec7d144978936126425784a52349123e24584971ea911362518f5e889742c485f848f1dfd0d5e48a8934804710748f54001922a19340008609125213cc4974001922a36ac3268dcf0896197432a8023003200443338447089a27142dd85c10b6a0f441e180010ed21e2c3e48e35126a10ac0a18343073608bc93f89771c1e0d5c6fa444d8c9a24546d589d1089712344928609089626744ca86630cba112438a87012189112e246899d132a112c226893f1b7217ba49fc627127d373e22490c90cc6197438a8d7b89c243aa326c9150c9a182449a464d9af618f422490c90c9a24542468dab0cba008c00c844b0cce11342f786250c4e24fc2e0878b02fe43c4a94902c927f267449f8dc589c61384ad44d7b891a266448a8dab0c9a27146bd4dbb891a2662326c449088e000471c8e211c1619342708e2e8c9b1cec3264db98cc6197438a87011c5d36ae0e18934891b11246dd848d1b56122470f448d889238842468db91c4d36ae6d5844b089a371431886330bdd37162248db90ce136ee22484471c3a42f48578e1b092227148584db9890e197432a86c4922b2454243865d0caa1b1422484471b5f36bc8578493216536be244849f218136ae2248447217a122486448b191621fda6d4d6a91b11369610082031061368e05682149b3f10740fb4d8b86060e6c62f49d18cba195422386c3098124564cc8d8b1229271631986312415) (ReplayFast.packedGroup 6 0x1db423248f1aad227b2475c9e711d624c410288f113d923ae03290f3077653ac1fb88eb21e60fdc007801d014a03b24e6c209041638b471783d890530984382882910b526d67028905270d25d61058205266d256e3df96c291e31ed4302967f2b1e1d644299391068d23aea7d88f082a710140a941fd92b644e44da415387c2082c10286050f6a3964759939e8223189c0fb406592620f8432f81fd0cd21e2c4ba89ed080a55a447589e7139a186c95380651222272c70588ff054a3964428867311ba1eaca3d86cd0ef61ddc72840658c36279c30288eb2ad210141f081fd28722524a8487eb054a39649cf90f910a205240a9867323c623749f681ed19f652bc4b480650ef61ddc3668110a54f279c103820b070a0dfc1bd8149254e0eec20d90f3129225a4b1681eaa1e7082c10290f292eb24c44f6956912ea23fc42888dd2b0d25d61c68974ab0f27346158974aad31ed44f355378c0e16bc963541b90a2478c46e89d8a7db081c1058205073a39cc1dd90f3868204cc7e54f818b6a18f27bcc66f0c0e506a7bbd5d11f02570c7bc8f769cc717dc7314f1d85ae108a72cd587084d272e1f095692a9d246648c954f1395276610a95b3295d25c6312858e92cb185c2fc842721f2214403c91e303da02a407343ff88060ffc49e495d820247a2495d50910a2214c8f188072a9e25c431092a0923f081c104841d2b09243e2d392ac920b247c482890e923f247c4958964917f22fc2098e5912ba105420b801700423c741d0817d13b2081c4a4895f1222088c0a590389e3b22fc72c841527da081c102895f044643cc89a824d1e394fb645f841513b3257c16a8958935b279c4d689d89cb322fc209897492c71ec46e5495d917e257420b894892bb22fc20a84131cb225b44ae897912c6081c10282d50446083c8794e59917e396420a895e9cb34fb445f841312ea22fc1fe8969038239629f6c8bf07fa188c40981ed082a199432f82070e3a198a8b2c70f0162527272cc79505fe54dc4ac4e4f8e3a1d0a720c6ff0e8526b63d989ec917f22fc32f86570d8626b410389591a260f0c103820905aa257c8b282ca917f26b4336c207040a19b47408e4104723962336c207040a22fc3368e4ea27f18bc43996b28ec71a543b149ad935a2562836c7230f5526b683689e70dd226b279fc9e71c0b4fb44b4490b9c0a242c89f82371e7d561605d82c8a0db056490d83f112d2197c32b8205040e280c361820912b2083c83690630e6e0b54165895ea7db1d844e040698412082c1f9969500d20f62485c24904663cb2482c90b022a2412495c10912554a9e10380170042082c0bf93ed03050a2646b88db104a1f9414483b50849122ea1891d1254d112e245844a8fb705243ed52078de65a528ffc2070416481a8eac77f2bb50d763bf835ca23f100c202894ea00f10143da8db523fe27c248fc10b021e247a76fcedf092a12848034edf9dbe122476e503185ea4752817d031205e447a321c8310c853de613e8f78927702bc056893aab035604ac24e539ca60ebaaf5c1951dfd5746ae1906d04f6424aae1c28104fe418aad3cf052b33138477e5585840e0814b685581840e0814b39907686bb0bfc1ae4a698d4a4d12519ca69145e28cc3718a3695a318ac27e8ac595a22b12531c0e114c555ae7e684689ea3123c7a8401980660f5400c82990e72264a04fc0130012027a3f5c7eb03d5520e1819482a8df004c004946eaaaf1e4c2fe8846aa5b100c17192bb277154a620e88ca819f100c1f088e111ce23a440388190fca074410a80cf085154760a685a10519546e20e80bb03e553e62fa84030f82521637493e4a90310749ab5471a3ca4a7aa37c62724b202dc0fa546b8cfe492aa2dc5a10c5d50f61fa860927e25004215540b8c224ab226ec79509ba138442388e10f4d500677293491b314f961f1946b085101fe1f0807f28e25aca9eec7bb13e14d363dd934ca73f0f846f588fea72304049c5c8070fed07e631381f89cff1ed473f537785da563a715d1e32399382e20283dd0c0a1ed4b0846df8066385c00c8e0b1c561b7a9abc627119600040fb5355ab3207aa904c80723ce1fdc904879ea69b10144fd45398bfe045429c534980d600e40005343a3d64c5e1dd81de8cf70eb484440378cf614b401b531580a211fa984c6cf0d5619aa95ac4110f62514a956c5f30c5d00be3fb802f13214a8e3129356a5331b448f6c06f0995000600091ec8d33000434c528780025aaa93cc0012d3149ae000945a9d7f000475f4fd580023f5292dc001261105d60008174a4b300049aa5239800248e21a9c00106a53a8e0008ea2a48f000493c4d73800235ca4c9c001132548ee000952c94eb000453a5213800252026ebc0011bad482e00094f89d4b000492c4e8f8002496a745c00127c93a1e000946e854700041514e8380024ad2335c0010cd5009600080249cef1284ac244a5a4de1964265448b894a3bf42458efa894b129424c90ae8a9b1534943401f8bee185400f4e698a2a39162fe94849b274e2c1be82289b0f233c46e9430990f488c67d4c6d870e57aa5dfc5e10bce4c54b6e4bbb977e31b45db86e3177531b637486e518d92efe6388bbf0dce321a0ffc1ff1b0e00cc73a8e41049a363a6c3c0331c8a364c1238d869c8b00cc12482531c8938ae3cc8e278cfa))))) (q (q (q (ReplayFast.packedGroup 6 0x270684c82491e1126e630084c30ba1266e004847e93330e7c3c7497983ea07cc2e9931692e70ce49d9496d801a00240c14969838e3a1cad6495f87c24a6a4acc3e110a2214c8f18807239a063c0e7494fa002062c7a3494d94ce513a4a4c1c52a75123e24c848e928b0e2c900494180664e8a49ec033276d24de3db8998926316bc951443587e610d248fc4131335246e303916c922f1ee4ae2467f8cfe4b6a488c6232d75082e1e3820a8d731ef435c490daaea3f221b1c41906c52426730954a909b186c4264903a4f65a82480c3f924f123b61e28e4c90af1ed4b3f4663880e52c2191c3ef06450a46019829087ab5b5c9d0433180660cc2154c40926fd082e1ea924683fb100c6d541539cbe18ba032c95900ca07f41f996950412081414c820b0132199432b86f312be081c0a984172c520aa439c866313810aa684382a91f85082e4f38209040a0fcc14c80792d2a1b743f6893083fb01944c282dd12bd054e36e81592436081c7078e3905561ce44e6406580ca26144ac8207122a250c75683f310ae27b2032c95902a601940fe890112620fec10588ed09ea2432105c385072a082c10289691f9604e41a0490183fa01940078209040a00740e5890107ee55da480c969072a24420fec1fd039601940078209040a007448083bb2aed24060fe81cb00ca081c10482cb0cca195c10295d3053a1bcc39b873911df437c125907483fb199432f8657040e0824334820b1262070c1fd96950de607f41658ea310af1ce471c41fd92620fecb4a86dd0832107442b81fd07c6279a42bc909129a250449e8ddf0c024ed442940658412081432e8931040a082432e83e111de2404a84885110a6215c8f188072786213c48b80650bf2185c8e691cf031e18ba480c3e1040a247c4a693c310a6447c21348ef923e24dc1cc890882a7054c4ac41fd840e54247178853137227cc8f386012c71054e1038209040a0bcc0a9890112060f8c202897311de107416586ff0c3e1eac47487e51292109a0a9c209040a19740a983e11261054e10282090cba247c49b891b129a07f488f894f2786251447088530c2a29fc0a984270eea24f41c291fe926f0814104865d12e608144b689372a12214c9e189f28cbb0fec32e496d840e08141c6823b048e0e4c4bc8e3d1c7648144b6497385ea081c1028e2d1c5e0eec20c8385071a08ec1239695048625cc39e91049c5f506ca844e2d840e082416582c90dfe3f72702c215055a52ba4f6c6650cae481a4efc5c1258d271e17f95f49257198c49549c19f7a0aac7d749b58c0643e24d0c5c10c79254e84390750466426a4a4c24704764182034c069117d03461f084030c2e10a4068929492871054034492b9f5e3ef41558fb092330f9c1d9490588320e0a475c3e10c06073a032c06513bd0ffeb4a81030cd90cce1f98207122a1054b4a8069262219b20a9c3ef0f820e342134065801e008403281fd02a616bc09f8333120a16bc79f86570cd21da47f9433392620ccc47881fd00ca054c2d786570cd21da4010800f027e25d44d0891111e207f403281530b5e23ac1c28931136a272a199c8f103fa01940a985af11d60e14199893082a707f4032815307fe4d7c475c657001e00843348205027e4c0a2e5c41b2b210ffe4f381fd00ca24c432b800f004219a43b5813d23d23cfc48288f1270d054e1c281fd00ca24c432b800f004219a4478815312910cce199891682a707f40a989108667172c4e589c682a723ac498806503fa23c41c283e1223e109c429880702a627cc48c8e5912ba1fda0a9c93100ca0ffc1f088f1070a109c42888eb0eea189449585191b1a25340a98333066a47a2495c93107c2109c42891e3139607f432b8207001e0084334820b040a04fc3b48943069221841dd952f125523ae498806503fa23c41c2891111d653cc4e895371eca272c4e048eb926201940fe88f1122227b41c2840511fe272c429880713ce23ec1c281531bee0fdc199833523d2254a1ffc93100ca07f41ff88f111d626d620289ec91d70e141f084271cb2214c3ac88070fee04048f483e1084e214c403885111ba38b448c43ff91d607f4032893111e20ffc2e5c40513e50ffe48b83850c4a0f8421389cb10a6271c40385190b1e05244da8179129a1fac2e583ff039e25763ac895c936b18941c289171396271c28c858f002e0084a9b817c934326846d4895291d723c41c289310cbe19a43c689b511d60cd470289f311fe214446e8e2d8c3e51ea475c38511e226d4032893111d647a408083331c0a27cc20288ff273e21442e5942e9c0b054c4f648eb936a07f40328931001e008447549b583fa01944988657001e008433489498ed604f48f489b5120a271c4f985ff273d23ae09f897511d6214442988dd100e246467d94f3129123ae49888ff075e0b9c60341fd80ca38140fe43ff87c239644f341fd9382195c334876900ca23ac4988e2d073a0ffc1c283e10bfe23c42138853100e073c080897503fa195c3348769126201944758e2d07c217fc1c288f1073a0ffc2138853100e073c080897521f216dc1028e59054a14bc4ac828120d10ffe1fe94eb07fd38b670288f11c5a279a702c5b725e923ae32b866911d61dac032893113ce23c47029387020247a4716c9c12c2625a2702c06511d6195c334876b0c4a003c79f860722da) (ReplayFast.packedGroup 6 0x111422188f70c42241c2e9886d12fa260c48e898c90db1e4c0e08445088621b4490860507de244a436d24128a201e44d78793087e1114221860110f221b446784db112e1b8c4aa49218f2607042228443124e24b449c891d8c022792483c9b70c421e4c44681c1088a110c31b876d0be2182443c884711f2233c47089a913160fa41f78921125a241c49c94a71b9624724c5c98b1bf226f24d4c9831ed6248a47cc9a3124e0fbc4c548f791f226a428088f691f313d427988f8936f22347c345fb911a18f431085fa93171e4c22284430bfa244e43c88cf131517ee3d789e90f2617ec0e08445088627bc4898f0d1e7e2384409887919f62014467950d136e270c6da852f12d653143fb8932936f4d7c4e7856910c1262e4f08df9135d17ee75289bb13a618943b689bb111a17ec4db898a93cb1044a129452936f18f43e28881936e13cc4f245fb937627244898621080622342fd81c1087e11142218e230ba221ec40d888103d651a429b49bb92263a9472e8f91126653144dd86211f5d26ee7be89ba9f5f1e4c0e0843f088a110c2fe887b110214d43b0896a9cbb3a9472e8f91a6be273a72ec6050f26070422284431f22100c3108f0d0ba2204c40781ed1cba264405480e511f93e46446863d0f5e070422284431386261c3e2862113c227bcaab88e128e53e1e3d7863c9efb18243494f6b8dc6212a752c61d038211142208443122627a43c98f0d110e15cc0a48f3f0ba221ec4078881111a3dac75289329ed710fc22294c512d63dac4e187610a693dae09681b29e7f3acc4f44f0d93d21e4c0e08f09909e3ace30089ae9d4b1fdc08081b28bf717ec4db488d8b82244c2da8597139e27bc30e8e77111a206c2244e8fa83e24ca73bc445088205342b942b9857239dc3e087bb1add39de15c8e7719ed3a1e14783309cef1ecc67c4643880a1e5413083df0c8509068cd8f6f0482454a702c265077a0c2414d921900760092487d1e311ba3812159c40704460b7c159484f8886111442345cd8b4e36d472288d90b9a213c4874e5f9cbe0e2c1c78c5c9cbf2ab41c38aba9ca301444564dab92024de403b4b7d96fa36aa726c11d120138f663f8d410ec2358a71dc0392c3604fa717c6271baf05d40fb4d7382ca53bc0d880b3016e0cca13cc3b504f209dc95f81d09a4f3d04120914298c308f412491028acb15a42b2904694c7298c631413d804a04f40a180932c9d2c6e01f8da695f317f41c48abd85fe50aa169c3c505a527ce42888dd080a1ee430a906d13e52aa6823904d0aca4122544caa915f22a2408a8abc95f304240878b1a95532be4554810b18c125a60d683710751003e00789689a27003c9a44c29801e51ba53ac00f261127b60079480935b003c9ab4985801e50024bac00f2879250e00790fa9203003c85f4001801e000234cc00f0d3123ee0078c2891e3003c94348bf801e24023fec00f1fa919b6007925a82eb003c0ba466b801e4962334c00f247119960078d728cbf003c9094657801e375a1ffc00f24150cce0078ea4856f003c74742a3801e3a1a103c00f14e9081600782a280d3003c3354025801e0092032c4e12119003e15b800f0f5e01a4032958080d3081c10282b70486003c332865700d2261445f920f2d2901a61dd83c300d2261215bc33311e20ada199c00f0cbe22fc1f983ff001e10bc03442b7840e0814ab7420983b2076c1dd80c18ba607da032c2e700c9008638782b6802f1b14501400f8cae081c33482051c7638f4007843b074226b43b5890b1e7e16f431e400f9c7a26b400b8e3b117e0824332865f0cae081c33482050666003c04c8d27018223ec00ec7fd047a09247e2400f9c7622fc1f9801d066627b4332865f0cae18f421c84130752003c2dd86c51c5d003e32b800f004219a44ba401d887638ea00bce3b117e0fcc332865f002e19b44a18e2f13d9005e32f86570d8638ec45f83f32d2a199432f8657040e19a41028737122a344c0348417002e030447d87ee802f38ec1038d1300d2105c45f83f32d2a1cdc48a8017003a469271ece3b117e09cc103820500ca51d271dce3b11e323c403282e7130938ee4788207040a51d249dc40f23e523ee49d88fa9c671824a5f4975827e25d2717c71d0e8908261048205266622fa716d4d51c5a453c11b8f6a9c5b094411c8f289c1f51c49424dab9f223df25becf9116f908d611a9147223a08dc7a74447888e43c2478c8f1130929fe30385bb0c6925d63b4897493e717dc3e093e493cf14642d7858e939b06540c88efe9383365401f855a931f157c78648a18e8a1b3c3a34859880a514c17a88588d2716d49794677842649aa251c05524a51156078804b0fa10cae25181f6808b0cac3a840319e1200c44e090dc806f0c24a5b40319e12279c7848037006227ca01bcf0901be4262018cf09260e40ac02286932176128453f89cd1fea00d435380630fd2492433b90ed25fa00c47c388a120e639dc01b90e521a64c4425a898e80631a4c85d84d500621154839852706721bf253fcf09139a3fd40cb818b21564c1c81549cd9e1229fc9e589cd20e529fe78489f3a156094c84c49cd849242624e0c25721311a4e84c8f090d26095c86e4693a1321a4c8638f09278e2732349c6931382013c78489e7a10a08f484c49c1a13227048398f091c6625044e6c23d2109)) (q (ReplayFast.packedGroup 6 0x173608785cca34b577c9d98554a2db12942f740778bae01da8a7d26527ce48c28a1c01b0a42501289cc09302d544d60b68ebaa1bb142c5c64c6d87ba31b20b5c16b21b9447eafc88cea133024c84c51059a2a11446a451038996198432c878c8cd318a420e91eb03ee05c43344b858be617d45c250fb8b7251fa879c76117090d661118358a1e3197c75650ed97221d845b150dd82c20092869c477097129be2788a6e9b0f361c6da50c78ec22b3285fc051004942ee2099608a15700540048142920b089c4824e53815a394a84cc09b00492bf61f083dd15f942161c790f8964b17e42fa8b24a0e7237c165506da45e0c3a6aacd5520b632da823c6050f6a033c67d4e9d818e3efa499c3e306365422195c41d04ca0fec7e2832b126619a43358e9d23d50cae0ae811d065540ae1f381d0a003194c9b24ff5a7fe575a7eed22325693f56a188d589f9716f43374fc987760a827becf7d18f92c662028b189f8b0fecb244b3d967a4c927d7c7c724993e469118db49efb1d8469d4f3f8fb22252786c80723b93c2620b93e29dc3558c409425984b256fa759ce3d0dfa425a752d57b1d212f8637186e517c127be094809b27d5230620183e3085227bc4284893871e187ca4647658eca23044494e8f8f2e4a2a446c60911191bb63768b3d916e224222ad4311679000e0018454805f000c01740078006001a3e8c0030fa122460018890912b000c44a48a78006229a449c00311251f6600187d89cef1ed46ac4e6d87f6274a72ecb95253e3102717c5fd0ec23b22711c4090296377e08596c8947728ec53b4dcb87f2274a621c6051b7d2c662008c42947713d469149fd9d0a1e2a4f9c7b31ab103761c78e6c81a3477c06e80d093e336a469149efa3c6368a4f6c4ff14ed27a63d98d5693cf0c0c4d349e5877a269a4f0d4b30452014c89349db883a54a40fb815d0cd1274e30493f1085600e44e7c41b1c5e01ac46549c98cbe38124e1c223071a0b7489a49b78b8643521b9c37301f226da4e0c70f291926f61d6837e937710141ef943105ae474a4dbc053030526d620182d72d124a7a1aac4110f2a07048f188dd06aa210a4d7c217280e27024d4c26508324814aa68e851d5a089c32f49a58c0a20144678eb11095268e3e286ea933727ccac749978c0610444da8b192d2d263640288cf13f9262e3f084ec930f0e6cae04983927247aa4c0c3e102aa18743f5497f880643e2183c51f060d21b6200886c92c3105c314896112ed25f630d948c92f707741dd94ea92f34aac29d496f83ba534c1de83bb012a023c4aa496b82564ea4a55890102d606ca104c20929da04a408e89388007000c27889ae8413059ca7594ed04120f141dd80b70856599448049619a2607da4aec52102e2048c9b6416982be05a44804955a83a24e433581f2929725e449cc0b701660092499c41d0cd207ca496c9270836182c0f991eb02de177c4808dab1245249e05b94e692470adc9984921882e03049b740038006276a1afc22306bd1fde8f388070fee25748fb49138c4a279a001c003135d15a62b48cfa920f066c9c548fd88fa11fc327800908c923e6232891a91eb53b40b392ff0a32230e2c686af069522361fd880d012610ac04d89ec9103118c23080092759000e00184ef132d213e32884ca8c970d34440444591c2110e4098441a95e139410a443f801611921a2c99b08c5000e42783450c4e008c3b68441000610fc222844313d227bc4b089c30f6a187ca1885fd11c221fc8f395571b6a06fc4b5864b12660fe42cb8609291210aa443c60907f62034689842a91031e3c3bf8030909f23f427a89ae8c97252c9b08932888327bc30f864b130e0d1431389ef0882165c31e87af0f8a22041f7876d109e221a220c9ef068a261c77281490c9611047c087c51102192c4c383451dca05244f784410c3e192c1f789871f021f143d783450c4e1db442789ef110f1e540e581bf088a110c43c88f9119e262a427c6050bfe2722220c795037e111422089e9139e181430f884f110e15ca325c64b130d1e163e296088c97000c4a58975126517ee31386090c750d164a580038006223431e411b9026201caa7400393d218844f780030f8a1e4c3d781c113c251cc78488e0800717ec1a280031266261c1f187930382111422186090236555c4278601134604e4325814d0d262692325c4030f5e1fac1ca896a8237100c3d7888d1026214c0f589cd1239000e2fd83450f261ebc44681c1088a110c0018923131a104408d884711c2204c67d81ed03d628ec3ba80a9029226042c8862508ee163c6d1852111ea191e48080e8823718044be40038bf61ebc001888d1d66100c3c981c1088a110c43c884710a2204c48e81eb000b06540c88ee080070d143c987af0382192c0028003088a191c22189071242244c409881523c62064aab884f0fbe2144473860112fa0f8c2018ddf0fd627c40cd811b1cee1fe4461878528f627ba490c101068a3a3a483c88d120d24761f19508868b1e4c3d7888d03821114221860507de21e4423880510a2233c40987f72a9236fc3cf92a102021d641a28913029a0634a84897f23d22602489c86103d6100c4c643458202241c430896f068a25ea483c18f03163bfa47bc6090c6d21b617195028bf722342fd886d0c7a1f144c3486d93d217ec4db87930382) (q (ReplayFast.packedGroup 6 0x48a2a37d1cf07c21fbc0cd9508a8d320b44c6546187565182072c0a901c9518687a90aca89f4814972544b875a42b4972c39725c9511e20a83a927c5506e1329447283551261078b50a5970fd4b6692cb1201511e04c91f0a7bb10549ee93e2931b0fbc4c652598296102492c42b5880e088c15a543d815224429bac7c72c1535b63748d6c954b20148f18aa4920f13c44838d36901736240449374862b0fb437487931b120224402880b2aba210c4128314a85f0524b64542b8f5e501aa0ed24d01320f1c21d953d27d5241e2789349120d421e8438746a8370fd404c865d28924faa1afc39106bd47e616a91f8a817103c3ca9656a80f0ea421d54018bf22caa5dbcdbf176d241e955890727ff13c469a490789e230c4a029401120e13c4207861504c217dc9ff84170c5207dc4bb8171015250c4387893911c22374a2c893b23ce165c4d296b70eb203b44b08095007a14ac2ad8b22a80313c469a84f118625004a02c4f11a6d50064839401082e18a40fb897702e224e4a1888e1100e03b403c8095012e2644573540189e24ffe78d8b8ca10f549c83642ab8556421a9f6d431174d4f766d683a88db31b6426553c79fc6062c80c4b538dc61b9c5a953c38d7a1d12552caa5253e2a5a36cc6d907b12d763808b5c8b5759ec2d58ac0a6774a7c5504be787be0f8c5f3520f8f62596a264c4ff099126e6004920e930310244c049598f2626e242cc7b910b11fbe2fc8958803b00743f7451f87f6147a984c599281530be1ef933a8c971584325435d88160d723e1c7bb185d10f63e1843c85f7033417d51f1a6ba099420a95ad07e64c22414c2db1051137630f84dc80330f2c00c428987be0a2272cc3e11cb11fae20187ea9cab0fbc8f847b39d5a39521aec14f06b9007e3d9801e9aef1f046bb494387ee250a9dbc0a912754ed61c78caaa5e71004202840316b9291620084051489300e2fb8c02920f4bcc27889071a6e3c6c618490789e2241c5c64c0387c6054a483c4f10c9213c48f589070f8234d2483c4f123d618ac3e58c03276a56549d98613158e30c45958d351a6e1c3ca189459291a241c47053b587c60f845964a6f89fe29ba9d9c401080a30ca9d7c5f907c2054a664c4f109ee332292cc1092d9147ae2788cd699ab13f42788cd49bdf0bd46f74f0d87c2473c0c6950884cf099c13484ca9787326444b8bc2958717d42f98ac298b30fdc7864c0988020b5cacd4c0380ee49624aed43119f1252e0858c5880ef18a44ae8077012a023c49c83ff03e901de314895d1806252c1ff893900ed300e1fc813503b1296e60186e3181113262788a5a80ef47ac1e38077268509be264826ea75b228c5e053a381b23be24e4c26513914e86329865b262f099498b8eaaa7230cc4ae0488f82b2223cad6527da4fa1c72786d1e71e19457e512914781622902797d29f1481349e693915f228e08f47a74d279a4e094c797511584a24452786d4471e1935d693a8d750535454e12b823d22a54e2e2af86a709754e1656c87b315b54dfe626870f1ad54de669b8d6f1d222d1a0b9c1730b214db605780ad16b54d9623a86c2a6c30d5c7b7457da44e1aa42be53579a6e4d263d98d348b4f169c68e527d84d249f2999c4131d1d035606a80df01ae3b424e4c22513920f3c1ec5317843a1ce414d520f801a483a14fc26507e60a7a17dc15905f6223e36e888e93930c2c11389c8a6130cc414c530385ee0b7c626447588ea1a8c2c852ffac6a0872959c4bf09721a04954526b80e653628cac4171b2253cc802c3a908651b2632986c88f1b0e84afd451fa59642620b9c51f0f1900de0b9803681a73efc84b80d31e0d0a7e91f926b05350966afe829e8483090412c8f4f048a451a26cc4d91e9e40148ca50d184ca0fcca25923e830b061476a8ef903363bfa2f4c64f2709179e2f485e6828f204c8f1880723ce22740a34e1f9c3e434429990b0a4e3071c938500583324012738c05b1ce12b262fb85f5159141b63a288a10e393a0e20a83f325a224bc836922f245a4acc741506d882a099478f92d1002a41b2797c23b1e5d4bd614f86890531179e2f3962307b14bce31582b89d93525476447c3a5e61f0c3dd8d6aa5e733e43db8cf2a01b0fbc470900d11cd4bc616e8a44a57f0e3452c52ab89fe482a953c38d29194a8e35786a3097d240e230868b12054a6e04f8e8ca52b19dc14c4e4ba3a2392a945cb1f0b4a2cd275ec2e31d794a1e6da8b44a1db43b45d25285822a4e7a923c7cb21dd3f3e64592471a95230e0b3862911864bc206acfcf01aa3d02040ccd701022c5293cd6131a2949ae01d92c4a4b757bc5095259a9e60e9c1ca90aca48f57bc5a34d0588ba12f2633c3330ab12c86b098a8094973194a608d14942301040d94a0198ce2c8408a8d0488e711cc5088a010212292a920c4bf09721a04234523989e229b2911c04d24c11b5636a807309950e561ca8e5f9cbe325a1cace5f0729486e0bd817300490e56559839518a9173669a8c6f158e173468e521398ba33dc3b08cdea41f0c3c32d822e94873c6c52149ff89e227fa8f9d1f31b8d482e2788a6aa40f17549d75201949a36d453851ff94e22a043b08a4ca3e751849ec51df86060e0a275c7890f0e13aa8eec40527b9096612c8240a3a70164a0484ba981f10142078c0ea09f465482781931e9d) (ReplayFast.packedGroup 6 0x11ac4c54c8fa3c621441c68c8e80430b5c0104d25a5a255f4b2590d08507083c04482831b1132b61ef87b52d5d20f6300883c995310041c382ff1b36323a321c2d7070e0bfc3214c7187c2424c21484d710a6201c60c4c6986060d224c0c387130130663019696982313d45024bc595762a34a818a04976f0d2c0754bab875a4ae41d54b6b95b62b3c596c64b15652ade98a8b06954f468c24b8f50950f2a1c55b8115154d2c1e355926505992bee26086a50971269644d8aba9337462426a8f9e927b1bf48714937958e13cc56b402f81e200ba41ec2d7080252123f7d09910191c9646788dd122d1b860a489128c93559c46745cd9fba58520d0c14d034236fa2d0c14f029a2daa238d69d244a05fa237c46f15f6043c591446f8212042c63441fb88de11c479f40dda80a13c406e85f703f613f469840dd89e207ec01b8d2301ba13c437093dd114a1f9469785a11bde33622d0c4f10dc24f742d0889f23ce34bc32491ea81bb00dc27881fb1a461b849ee889d11ba30ac44f91e70c5603746618cad126e1ae460896171789037606e81fb1f5d037601b84f103f6037469186e127ba227446e8c2b113e479c2d085cd1a6a1c94648864919511c968f38807038a1b8469789370d72192458887ef18362f44181920507ee00cc60c45cd806e13c40fd8d230dc24f7444e88dd1856227c8f388070b9a2c1c6568ca91322216c425893700f22f1436e923f1821173627881fb006e037469186e127ba227c40385cd165a36fc9fe8c708b9b1b849ee889f23ce201c44e88dd0c561f1cb058d2f126e1ae45d5949f176d037627881fb0dc200dc2e685f7272e34c4692814d01b9173627881fb0dc21732324c405133658e439294588b9b13c4a2d93ea83f728b40fd435d907a0d720fdd35709e234dc2e681fb09e200dc2028615083e070c31587cb1a4616844d293dd269a516444f88a50eea1dfc37f91e70fca2e3469a8cab23ba0f8c7319639083631bc0a987590dba0fe418183850e7e0d0cace893d278117362788d3703f6173427880371a464f7444e88dd19ae30ac9fe8caa8b9b00dc2788d2327ba227446e8c2b195613c401b8d23134a2e342e689230c9107ee01b84f103f62cac6918d370b420e643e141fb89e250049ab84f127d607ec66b8b2b27ba227c44e88dd1a6e30ac1f88d351b1632aa3f7c7ef162107ee0fd93dca6af13c49ab545b934a2e329f5c0371e3b13c46914d5b80725ae2647c3df08023c72057c0af1f4d068608481a08cdb19b40f0492d88da323a2bac14f0efe15d2491c927125a02cc3328923056e0ef404a890102ea515a4f9c37b061205fa4f4c9f313d2356a9eec61128b5286e0a7814d14354a2632c8eaa86b3101c1ac4c19a3ce201ca8c4bcf84d64ae2575cbcf181230624a4c41d15d512361fb8265091a25226ddc3991b7524f649e9288a76b49c40a14a5383ee106c529435987220d629a4cc2b14b14bd644b8a14a2cf105c04c8db127d6174c9f1957524fe07da323c0bb0c8d3ebe31584131f5d41fe27e8d529c6f5a2c64b46478836191c0f94aeb817655cca8d49eb985650c45754647924e05bc32349a5882254723b2c77b0ec9257646e895d1841241e6158b708b4f1c3c5ad4037806e1eda13cc40502ee0f8ca13835504f2212a0bbc851134a566a01bc5a709e241fc01b40dd8e022a4a01bd2ab120e274427889eb006e34dc30a84051a6a0f8c5c680dd195500de8e5817709e2241c97a8d3717ca27ac20281770b4e13c44838b8d006e2c3e4288b0585ce566a4f5c5a723d505de0bb92aa8fdf36fc62b41778b4e13c483f84f102ee13f469741fb913e201ca404177a80a241c27885a702ee07ec05d93290c2a18ac3e58be51656335c69a83eb276a10145878dd483f713c4a0085a709e22e343f789ea82ef241c582841d01764ca40fd817722cd2c16aca861509e2169c582862f171a1fbe59587ef19ad2c162d389070c561f2c71b9505289648145829460a5ef083c17586e5221d1ede2788ac68dc31edc697465585d658f22d3c4f1158e501448386e109e2192432a8907082a13c492687af25ee4f74b3485a713d62e3297bc655120e105492687af27c64ff427b84f1120e173467f92cb017211dca51817b00b127ae20889eb2a2919562788d37120e1954370c9d12555195627893490dc2241c27886548dc313c49a486e11c3613c4a6a8b8c8dc3241c27886e113a21922370c7af120e13c4a738655ab2a10545c694fb298252241888be51a6a0fb44d58b2b19561954acf814b119e4bdc42596b70efa1de433986e10ec953ee59595e51a69539e9fe8b8d0f5e5356aca948129832014a58d1e311ba1102a4ac4e5295d5226aca9480850b083c1425481965636fc6374bb7976e2b9267ac6e719e951fe2898878a8eb0bac107910ea8e3201ca37ca9b1b122a325d0ce9b10092d3e5a786e917414ae620c92b8a883089c1d453c38e264f0a97ac41903860fec132809924324bd4747865f0cae5102786c405174d390609b8125193302d405c8024939300cc4e44b0fa91a1b7472049d99912225c5de403791ba52bc37f91e3042a02a44ec84192bee0894a7a83ad0cda00dc32347ef87c251bc3f79509100a06547154b058c2e227444f88a523c6201c3f292a1160a47347868b0f07322472582c2651936326458296190776)))) (q (q (ReplayFast.packedGroup 6 0xe841f895c6a90313c461854718f5e37d2a33c02f03d951962dc81ba805f012c01781cea8c313a49c7545b83360654b644f27873e05946c9d3951e4e0ef46c9544d91c61dfc3ef84dca84b196caf447c38f862a82a00c4f118ad4f766459431277323848f389d993b231ba49fc93f286127964f29394a76f1e3c01893658efe31523aac755061d4b361f68bbc8f871f0c96693652af233e412d93b70f1e38dc01853b79e3216e466444dd8bf206fc28a859909b94d9696687c326c9137626e8570a6e71664a725365aaf21322648c59916692f0e5e18c90a6b31dfc586533b87da2b9a996c77f14b14bfe06e8abaa59b03743db49ff89fe27fa919c0dd27091bb633986ec8f871f0c550c4f118dd1f0e91992ab0f864b3455052e1982e192c62847c380ee1f0c01b52cd84b649de6288c410c96305a3e1d08702ce3c64097859718a22bcc0d883850f8548ce20f862b0572107c31587cb05ba426a8eac4f1165511564f5845498e317e463851d3a3fa52ac04a808f0ff944ae2788be49e33421c097816703652a8606e8aa08f771eec56d4a3185ae28c24facc950f21171e31595108a8f18ac2a385c721a9222e3bf8c2b111627d24afc5f912bd2cf63668b3c9087375c37c910e862718143c983e501123c6444b88cf11b2210c3f18312a2031034a264f198dd2022497088969baf0fd4b2a473f843258d4a4c93f50e7d0c966da8761022a0c924adc4030c0a256a122c41b1bad08e611c8f19225609148804f539eaa3d4a8a8c4bb1f9a49da7b6c3bd26e53cb6ada8bfc84733db411c82511e593db68a882371ed938267128d8104a238227aac49d095212ac7aa517fa19a3c0c0cc8feea26b013494185ec9fd73fac7ec81931da92d860208464969b2d341078b6090bf002c42f47718d0a1dc437d4e5b81e64ada6b0c57511165902675c0971cb5311617a8d6085c30b8417a82dd18890b8660f82e119d5434e2dc90d286b70bfc3d692cd06b5431e327922d1d55421ea7693a912711ff633585d50ba607dc0fa83c5016e24e43fe80fe8aeb186c2ba47d787ca09843eb4dffad5a37fa583cb0724dd37fe052833329ad366e05a94f49a630c240909456921f564c47f4837921e57ba13ac3e5106e09d44184c19a5d2038a55ad40b11c11f9e3f38d64955f09b49194aa384c21c224f3c7752269269e20f894880c7121c0314949aaa631fa1c7c38f04b923ae996838284b70e7412d48c3918653b242ac8e12861213697f8740903b08b41c147e78f1e573401842af89861c3c15747d9898624da3ebc70f10991d3619981b28e1b106c4d34709a3c253bc30793b68d6f1804551435584ca2522158c12903b50abe3ca8515284a590212ec4052c89096e20d89e684230bfc1c395f4810f19ac0dc407d85ce589a003d3650d8d000e16e83e10c4610143ca8429121e21444298855183223ac8f188dd103a01f4043886103da52bc67d80f10096000c3868709055e0ac43ec80070fce20c41aa874d112a1f5c108839304ba096c35b80628edf1dbc946425f84be0b2a552c3931be125266bd8948840738f48bf411f823e04bc01242018402080c4214aa38e023f0254dc77f15652a5e32886c495232a44076456b8ad613b2548d6ad00d6032a547c26105ae53a2503cd3115b124ee374893b112d0ec613082d70c460ec24fcd571112d24ee6ff88d6926f1864a65489b8e063f021d8c70f016224ea159c2ff28ca0ab4ad24283926e2b4c44d828305661f14a2242b3958e366c1d987c515360ec454a841105662a341f78a072a0227e2503cea514090ec61d983b1152d0ece3e2960a87631f1415983b115210aee1db82ba876328140f18aa51d210ace3108a07151e2a8c9dc80ab1026205c403882b076624641d88aaf1c360acc55a4d9b95361f14b058a9515b22a349878991100a478c99d4c118ada2b3a54dd45118210a0e563889b15a624dc6088ac70506504c54a828313462a6c402946e95372b6c208862323c607b4410c0a901d50a0e5638c110f8a234c141882126b210e420b8a9490432b6c3118411104203ac05481ed28e2204a410c28311a60ea456d84110c46078c3e2863d0c124fcca0f8dad1b16421c31d8079260a18940c085c5096a474c56c8aa1153602a41f686e903da204c41094d0953b098418a42838f8a386c209924d08720f6c141863d153a16ec843808d0e861a84b0786c4811b549c0464a9d8dfa05045468aad218e3fcc08a8acc85072a8c54e8aaf151e098416a828291372b4c49b8d9b23aa2aec44d8ac6a72f181c2ac4bc585460a7244dc89b15b22b6c20287b5272e281454a888d05e62f129cbc7b5272d226ea098a9528a22b6456d87b507c6180444d8a8d1566509c4cb84d72c71226e3da8419105a55344288225123a003c44d89a987ee26a29cbd3971409475656391d5157514e63b08538a4130fbc90451d5a3aa30429cbc2f311814d361c68ab2a3ab2b4c8ea8d9aa3bb206c4ac51d5a8a22b6c2028ad90c021ed45508a8d05ba31c69f286dd18e1243e2028805100e243ca334faf877e09ac74b4d9b9b362b1a74dce9b119d366e6cd8aba956f2adc23e4d9b9b362a6a7cfd27b25261d1a6becd89100a101474d8d7c9ea30bfc8ea4def8d4e0b326cdcad90c021ba456d84050f6a0b9c9f24d8b87f237a4091890103bd34c63da8ada9317) (ReplayFast.packedGroup 6 0xc4401b81470602149c0c485b3005e255c025c5f90806185c0c48b0510a2214c8f18807239a07b48e796971b12012c078808500f604643fc89b30fa100be1888037028e16cc4f383e10bf2100c18086170a4e06244c691cd03da30143dd802e931b478c602898d17c9279e01b81470602529c58a8037294e2f644b589e692af1eec4a843afa7d63d242018617062200dc09985270312255c3178597254a1d64602879f0f760ebc4674957a7d63d242018617113a227c8f18807239a07b4602802f92ae00ba4b5cda919ad25462fb84030c2e05dc1d7c3af1c551eee01b8133100e203c42988db12a2398c1c29232875f478c3c981c103da0804017414792d6051c3dd803717be107c5c2923911da43d45f49531172e18bc45287e5075e0b9c5a84be9806e051c91c94ab275224045f3c0b901d52f7e4b5936091e706ec0d8859711e525ae01b8147247223b430b8be9080625ac5ef8cb917ce4c246584be7914a1f945828bcc97bf100c30b8bdf02aa0e348964bdf9e3a25ae01b91fd0be225aca9b85970b720e140a98be709de2f7a5f4c037028e48e447691fd0be2529c30b8c112cce339c317889d113e478c8f38be89823185c01b8147247247f42f8896b0b2e18bc44f91e7294e2f6467b889719ad07f68f281fc97d337ec5e14a5b94b62fa2476c39d2995171e47687f289cf1eeca74427989e232aa0a3c279270a09e4573827917de09e427394590806185c806814703da525460344e7980a09e63dd84e715c2139c13c8b370f76171c6088b91185e227c30992ac985f0fac40391e72d661e8413f8d77174d304601b94a709ce1eec5bb45c789ce1eec5d244e784f22cdc01b84e7168a529c58a83ed25cd139e13c803709ce529c59b83eb0c2e18bc44f880723ce1e8475885c689cf2cdc13c89e707d64b9a0f2c1e509ce15ca4f3c037294e33da13cc7bb04f22b8413c87bb174a09e43dd89979b522e3213cc2790c2e2cdc01b862b168a529c3e58997162a100c1f68b4713ce2c34173839d2bee4f7a4f3d4270f421b743a186ff254d265e27e8b4284f300dc13c94a719ee35bc69a80891afa265c662427984f2185c31589e718221f2c6178cdf080605dc8f188dd03da02a407380790fda1b743a195a11a9530be9e78a7093cf36a430b8e551822335c2018b0484f32cdc608827919ee35a46178d6e84f3304413c94612ccd09e6608803719aa100c4ad81771ad6237413c8cfb13ce330aa30c95b1a8e16646a953cf819a48e2648cc9116754e3e9e78bf6a473518491c938ea8c348e4608850b19ad51666088bd8a7d717dc2fc8ae8a79f16645f7538f9822297a9c2c7bb16a13046a53803686870d0c0198c10a6c31eec01b94a716ed48e63dd84ff144a28d41738a6b29f248e299ec42925ff52a442852338eb24a92896c6170fd60f8c9e7511d82aa1faa72bc55f045e1a9c25f4357a21654c42cc95591961093612693611e9d093612695e12239093612683572259304618195471592047a5e7c04d2b5d2b260e48bce958f3a24561cb7d14d52a362dc934509751eee3dd8987817603aa3ddc0370f760c0c0b2839d2a8e53bc05e811f03611eee20e803729d628ec2a3c54709fe29622a3c64b14dd00de06e9385006e0c443dd862b28de261c3e589872a0a395a01bd233006e2b0c06e8547267a2b1c56c8da91b5a2a322a3c0370a8e2e5c56180dd159218bc44f88071b5a037497f4ac381ba151c01b9681158527ee0e0862f113a478c208945913f60854430856d28c12b0e5618a95172e070456d8795082251644fd828d2a2a13a4608938ea79f0f7c60251af883208948ef51a3844e477a8a9c101039d2a9e957964c93ef0bdc1748c00892f28940a689f6891f0c0c95c8033068511368d18aa7092e123c2265115a4da4d12851c495235d3f0e129825721452cb620e957303e523be4779175222a3d02568d55f22a64f3c8ba49ffad1e3f1a2a3d23315a24fac2b083110f7652142a380dd165a27fc05d892727863f0c92984e3219153567fb81971e152a6e54d8adaa90b51bc3159471a7fa1f2aa37c0dd27d62cb65968adaa5ff51bc56341cf87d617e40e751dd8aa247741664ad181ba2b420b9c1730b194776164922f245a1aac1054eeb84ca0fdca954ab3a3ba44023ddc0dd270a1eea405c3eb10151eee3dd93fd0f8627a406e8a951566556456d4e9f9d3e3baa647c8c500b1317e4838ba68f77037497f87bb01ba52043e18a951e362b6a533cc8f1bf527a6a38950d07e21f0ca4294d50742299c5928b9713d210cc6ab83c507fa2e5459d8c5f1026227c0f5862f029253ee2cb81b8a90b51c4a8694d51bea1ebc6ab8bf7290a27c459d54d5a9aa51c627880372a1a51c4a7d5537825652ac04780952a5f05ac0d8551da412204a5d1c70f0e0a2e8aa33cd1303714fb6309862f113a23749f647c18f820f8430b8401181205dc4298e5523c6201ca3391ccaa1b18ac15c84f129f753eca869480aa3334742d28cfeaa1b3c6c69b487387de185ca8a828d0c5e21cc0174a6794ce4aaaa7dc7c329d313c45c6414787de051aa4bc26105aa525aa73c06b0049539678d8cf8a9af1c743508746836b06d48e6489b8dca0fb444d54d581ba2b3aa68c0b12a2950be0dd8101285e06e2a65c12b295605a40d8548987c617dc2cc92e785ce4b9aa42d21d078a)) (q (ReplayFast.packedGroup 6 0xc04321896f162a19344f547a78f4e0c4e189804b0c2a3c72189c1530f26012c4b789870f860bfc1f48313081630ac47091e70a8e06fc41884f1186209845f2431382a6261c3e18c5109ba34dc603840704c206fc18947c184c20c4a321c8e123ce151e595889715cd054e02586150a8e190c0a98cbb0f7719344a84153809625bc30a8643164a151c0178afd197253bc6bd892702ca184c0598b19066635cc0d983850b2e054a321c5470096190c66294ef124e059432680b3066606cc2df8cc88c87190c2a387a709e205565f28c3104c20b5c0aa47a79af609e2180c04b12de1e9c5738af306022c323d3cd7b1619190e2a3804b0c86331c326c39f1ae5190e67c84dd0c22151c0258cc729de35ec493816501660ccc6b981b3070a165c9d78a5708024ecc44f95cb1765151e2a3804b1aae1856a7680b701660ccc0b385df8b6606ca2a3cd6f0a8e261c61588e122561f0c0df940b189d151e025896f16891376025896f168d11561ee896a8563225c5f7415d89ea3472025c04b255503165208d87150101ee3b090ee8097012c03d80c502ba30e468e8bef127e35220aecd4b018b501402580c500f61f0c278943111c2479c6da8d3482ab055465540c5a90201ee011951b0176174c2ef816302ba24046d582b10049012e27f807b009629c203dc04b08aa190c03d95ef100e227c98489ed1b22132203dc5470c2a1f0c20e87a70c9a01ec0b280c50eea28ec30a9309248a13723d3c02f1b2213fc524407b805e13fc03d8a768c9b00bc51d8a4926e62ed22a3c5471b2213fc5304547805e151c403889f261227b2321c4550be6012c5378643022a0e4c9cf4643880a17cc017864300fe2ef2321c02f1499151eaf78a5116522f0222ac54708aa1f0c2f9804b0c26190c3268d91192218bc44f91e71b6a1eec4cb8ae88c9b26cc58b46438be6285c5078a0b0e1e36446488dd88a8f115402584ff142e28244dd8a0a88ab012c3268a3b0be619340258c91005e151c22a8b150be61934309841d192218bc0b28515113a221446e8643018a1dd43d384e12cc103161cf80c48c8717cc3268613192218bc44f88071f9d1156573802f00961f04309862f114a1f947d5404b930e012c20d8455073e279222ac04b0fa2261c22a86430ff213c466747f98f860f9c61c91e10c1e1c3c1c9948c8c87012c8f0860f29e61f444c3845518762fc467182d708021fe2025c7d1037e261c3e18455009636446a58643195e2fac4ab8c348c8711546a5864b1961012e0df87c30c8621cc671804b183921ce3e1887311e60e1c4af48f38c2a53ac1fe81670bf24e7c9d781010b2e06ca439c1bf18762fc465a82d71c2a32a2321c7c3037e190c6718c1d17a633743eb8c928c8706fc4398d3f195e2fac3218c3490e721cc479895f978e26ec60948f39856474463648739eca184c61d8bf105ae1fe6885895e8fa311542788b2288ab261c3e184552bde0f9cb09880710a6227c98487d123d636446ab47d1a6121f0c2f987d116320e4c21347d1a9d60ff40b394f30f8631b42138aeb070a53ec53d4455930e1f0c3e888f308a91f464c389bf168e1f4443987f8937f261c5a38c0f137e13c458849bf930e1f0c1ee802f136a109c4298ae7100e3f3c4dd8af2936b0e1c58649b395c60b645764997942a0b6457a498d85ae25ae1c3825c92a353cc4a84957956a50c24a8c4f119a123ce0b2839f124e105c6c944559b2211543fc488ba6b22d1a439c2610e1e13c438482d716211fe62788aee8fa313c4572407b8c22294403d8a468f8313fc50647bb89fe285a285cd871aad139e8858d59022a14547228d6e88ab2d1c22a88e123ce4a1a1d7c5991cd1012e02588548603098416b81558e1e1c2203dd44d1855012e5e9940b192500de0aa888a805f01ec01b8301062200bc3e1804b174a265c570404b8622012c180c3af00f600de1808036875f00bc1d794812256142c273896b1629142e4da8cf689cf0b5c70743af805e5204206803700f604cc43383a12b2a23ca146c4ff1425051e5408da914d5021651a850b17c901ee188802f0f8627a4308808500f62b845c285612a6218bc44e88dd006e051c4768c5e828f0c4401787c300f603c686e8a2480f70214188802f13d21584a40803701e201ec1d7814719224e3c2cc966711da299c658414780f603c4188802f2902103404289e90c2200dc317828d113e22940aa91e70fca051c59a8b4515ce522458a414791da2f0c6048bcc81e30214188802f13d2158401b83a101e2165c648812b037503c61888037075e00bca40840d010a27a4146814902aa051c09593d1161901ee1888037075e00bc4f480f100f50ebea168b3681e3158451c85990a163472042c311005e27a42b087c3010a54c42fc93ed290102162fc8311005e27a43088561290200dc0c4840d01e202142cb85991a9226fc3e09667074250ba03dc02f00f652020a3c3a1036103c6188802f13d215849c78085805e520420685f929a101ee20694d0809700bc3e18b50805f139c025802f13ce00dc0a38301168a0b9ca7c8b2a809700bc01b814706022b9a017c02f13ce0f842fc8403062200dc0a383010382149c0c4804b0f2605dc4a882010f76165c439404b8a4e0c440258036805f279c01b8147060200bc1ce83ae805f00bc5e68bf72ab2301a017c9e707c2) (q (ReplayFast.packedGroup 6 0x52d45f28c07179a140c01b8bdd0ba22fda1f5c02f177a3014b098ae687cb007c600801f0a122f92025c04b16a2007e27f801f14e213fc068842d005e007c52683eb0ec236d446a883907ca031454143e587ca0fd495e94b5070a523c52c442d89fe00bc00f842d149a36d446c87e324b510b65278b2114290fae00f8a80875f2e8c5ae431b86363e4c13f8f8c8637449424d916a820b4fec0dd401f81a200bc00f8597063652d408283af01d6375c28b83ea820b0344082831b296a007c2cb802f0b320ebc07585d118fa375c28b8356875f007c27895188637034400f8597005e0c6c1d780eb01da0c941cf851725d20fae1ab8c76875f007c945831b1a9236a4a8c431b81a2007c2cb802f0b4a0c6c07580ed064a0e7c28b92e906ae2c046448da918dd0d5e1078ef320c208f48314325a8ce06ea18dc35718c908d654880ea820b03440179669046a0e141cf81051986351c6978c851ad20f9417f87610dd2083c7644105820a00bc068832506361b942cf4325805e14246374235803e165c06881b9020a0fd495e802f0c561f1c21b8dd7293608d2082c4dd07d60c942b1801f01a200bc2f985a506ae0414b0984fd1ad1041630b8b4516861ae446791e3075e0e7c08243afa71251940a4816102da05145868039081253240714357a4f22c7a192c325003e03440258c91075e34ec2cb910b06ae10b41cf880522a606ea1d7c59920fd0c9600f804b2a610c6e69a86e70b3d007e2b4831b09be0c942e883af07ca177c00f84f719fd007e374801e8bbf34dc2818d168ba316e407580ed00d602540b581b31c9a434c23b84690d7e12fa2b4c32506360344a5a8d35005e375c2818d150b7203ac7898517809e395a1d7c02f15410c9659b80d10636012c192839f02da104c9ca9389077a0f6c1be87750a2e0ebc2b486170ba218bcb09889d27ee352a2e8c773168e321c3cf43af80960344192831b02da0e7c9c483af0a2f00bc5b184f70a2d0c96068804b064a17442b48b370bbe185c0e081050c5e584c44f8cb11872502c6a545df882a0f9430b81050c5e584c44e8cb12b3e352a082c3e50ee62c3408292350f3d17460258325075f00bc58083af18dd137e068802f09be375c2b1862b0f8e083c83a45638c561f1c37c802f1776439a26fc02f0c561f1c1f585630dfa43bc26f87730ad1158e59b856287d7034431587c700965834192c02f15c22d8c1f58ba5041e4b7c1928b90863713c418d45ad974e241c5ca459f841e0bac42143af8c2e17d4044913e86370c6c02580d1171a52d46918d1d1a6e00dc655431b81a2012c0178b37075e185c2cf83e50ad22cac3179613113a227c69d91e3100e479c18d8dfb0f4232c4758839f2111167e0178c6e8ad3185c59b8b451a92538caf745638c2e322464287dd0d710ebe5b18b91172a2b841d78ba48a2f2b745bd8b82875f04541d744df8c2e2cdc317889f100e57bc26ec4fd1a8d034627880d089931a143b540d181a2335a253d1510e81073e3748cf4820b0f94107810481a3034489541b5825a371c0da933108ba023c0b540d189e203420dac12d0bbd03460da80d100962e3420181cf094e4f643ac8d350bee56241768a6a839f06d406881cf094f00bc31586fd18de347492382b18ec234d20e7c12d0b66371c998803d011e05ac0d941b5836a012c0fe90dc836b012c5cb802f036a28ec32681cf150629ac2fa862f085a29344288faa836b0ac478e804b01a253a45cb8a2d080604b426e84c9112e06d446c8597094d13260969331012a07741df83bb1ade192c2648cc5189e057c4808c992c01137609693311a6e192c2b48cab19fe05a42df81b2836b225c37488cf1baa478c1c281b486431b9469c42b1805e18ac15887cb0dfa43bc7be8d56856300bc02583212cd213748858599085a34746a488cf05611376410925c86432e5c5c29531064218ba264c40307be30244ee842d10a10c8644f91e7174a225c73190f316bd073e1ef889d114a1f9460488dd2a120e1454193492bee2902082c389064103c62d9921681a3012c07884c90b3e073c2938b790bf206fc06880a9031200bc3098795082208546e095151026206440d8cc9100e239c2439401295e5afc26f81050ba2158c3a585170b59073e07884c901a202a401784dd039e20148f182150c251eee67b961319bd1e9e208840d1845132658a80f181e203440b286170152100c0f691e310a244ac20183e105ce10a20b2c04b29d1057e0af8d3081e303440b280a915ce185c20181ed23c62c3a068c0eb0992012c075828d01e20344905464d80962892321d47f241107f60fe94a48c2713c466d459f89e22dca2b4c7950b3e27ea26ec04b16ed10b68f188dd062715a44304301870e44720e7c1cf17a657bc5da41cf9b12073c667811518ad05960258ae082ab4a04216415383ee01f617f83870fb5012e27f920b009618544b78153062601f40aa81650f861eec6528cbd17922c2462081bf081e1f020b2cd7b1971055603e831302a6012c30a896f02aa53bc6bd892702ca184c0598b19066635cc0d983850b2e300a0aacca5179236a4584407d89e2012c18987a700fa0554655864d18362f4438782d515450556663864d19f101f618087a70626054c26e840502aa01f463882dd175d13766288d37107a301a180c1530f4e0c4c025896f09ba) (ReplayFast.packedGroup 6 0x81c92f8fc50856004c0b181f5009e014416c884314e22274171887e913b1ed46a5487f996211546a5484390860b8c0624843818a169c3d785fa8b4f590c1a7c4f51955031654187b501890b662b0878f0dfa484c26f915720ba46dc2b391bd0b8206bc496834f233d080e00f8c470156158416c841f05721f2c3ed82e304061e3c29d9180840753bc101925f13ea534a101c01f05c6107c3e582b90622080a16cc01f0fb6158443f801f2b9102ae42187f9015622745d38b5b0f6a169c5c8925f05b22d422d3c0ab174e186c3fc88430f6a4bcc6da88cf11ba169c3d5489d944a02ae44e88430ff20fa430e889f015616f492f88a518a22ebc3da88a3186122967c3952c815702ac6288c390f6a220e6da94a9119d02ae18886fd015639fc4418d4a913f210c3fc8a8314821ed444f925f076228d244fc7f910862a0c3da80c514e1227600f8b99003e1fe4421841f05720fa430e8a792a5a311a441c7611d39210e44d886710862e443fc889b10ce210c44f8a249087220c44d83f510861f1421b8867113a30e46a59165196122763fc889b10ce220c42183f50f8a10dc44e889f86221bf4063876126da3efa44ec5610f1e0c4437e862b113a29cc51e916514a922760638761228e3f5a44dca5f110b13d466b48838fa2007c2b0887fa96a1f9a40fc01f103d21ce00f8c468a77007cae744cf8bfa1d8426784d112f238ba266c5fd0ec221fc8f395570a761334717484390e6210c27a8c3090e721cc5cf87f907d22e9c30d920f171921ce42188830ff221cc27a8d2e90e721ccaa288671a9521ce30e88730a1a34da441c843110633ca371c6e50dc62f42441c50d19ad210e3fc8843143a28645118867143e28a430d887392c61ec47c8484394821fe430e83e914fa2a0c9078a6a8ac723a43f28562903f083c5e547f9950213d469a47dd803e35023edc01f14f11f4600f8cec8f87007c67847c1803e358a3dec01f1ac91eee0548a8e87130e244e347b7877607da246c26507ee4a5424647a784ca106474786570f03099420c8e8f2462089c4e4865f05351dce112954c8eab49cc3a0401fa6ae007c95541578f02055c79f40f781ee050a3a6c2651a491d2e9b6915e8dbf0704559467f8d4e0dfa326c4f51a6d18be4458b3a8c574cb454145ab8c16594a106c3e706220834aef96cf0b55108e1ee839305e6108a30bc3dd0726220a0edd2e927f6076a2fcc41727d117de3ca87931add17ce830823d1de5177e0b594b9004916aeaee96be880f0fa420341e587de1e4c0a681bf0a2a042caa496c9100a478c442893703ca370a203c2d5041e09843c9840705fe0e2440f879b0771167e1de96b08b33512483182d516a114e654383af1295137e26f8cf889ef08f487b44a788fe4fbc02881f283eb19ac0fa43af8212043c589438d8a2a14e213cd33901d5037605b80ea803f037400f87b682cb479c40383ef1096074c36e80792739039e5d183af16b100be6078c23080e326a00fd1cb005e13dc00f84a70be6185c2d5801f005e167c2fb91eb02ca09e455083f70bbe07b405480e700f20e342cc45df902648a49ff427982ca0e1c13c459f8c561f2c2f985ab003e00bc27b859f09e2177c6378c8b28d232222efc7bb08060e4c0b245998bf2325c2ef8cc689e31064132815f09e21662308c44f0aad17ce00f802f06aa53a22cfc39d1c72250a2ccc0e70592089415144f1817202d42df833302be326422e94f10ab613040b694f70cfe481a273d6131a8d021e78d8c8a805f5014a408f1b003e00bca40801f010e03ac07680970122184ca7484f70b56364405b859f09ce50c427888e11a6a373c68e44e789ce352a043c01f010e0c44017c02f29d1021e00f85f323d6021c2d5948109ee17e400f94e9080203ac07680b300f2025cb4b90f90cd620141c2938911ba3f52043c611003e18bc2cb859929d203ac076864d0166025c1c280868c5f16ac2fc862f113e201c987902a8d7303ac07680a900f207b4985902a8c9b13dc00f85ab0bf203b40758079012e0244a7490f90c2602dc20084050b3e30ea309c66b0bd917de2048403192d17d67b58b8c8be700bc5b145dfa9825a5a27bc4f709e233fa2d5c01f23aa169604c80ec894f529c07580b9001e03b404b8c9904ca0fccb629423082a129c389873b0e723ab414d83d924e2577c07c8a8d0365129e20a8265122a3aac2af86bd094d167e2df874c8ad30e744a1456387ba0b74a3c4509a49a0f1c4a645038f62226a27fc41926b513f62fe8abc89bf158471b40858c52021226ec7bd19dd126e2039496885b598c9894213842626e21f5c5ab2a650f9620187a686af025c775425b9af6096a146d481181503f607e875481bb062406e416587c225920a3c7b5118103460e39142810b16cc47a404b87861b7a00cc3c3003100be1aa87c2803f13c45f284ff005e051c0b2802f0bf2007c02585bf0c2e034443380eb01da02a403580792d5a5acc19988052b7a06ca017c0d1003e00bc433828c805f007c02585bf02ca185c0688867005e03ac07680a900d60c941cf89af014a04c401e95950ab606cc042875902925adc0f488ce810b03ac28b83571605012e02584f7010a36a467f408589ee3452025c0d1003e219c58f80d1003e219c2818b2a806f1b9ca3a401f803e2fbc00f808501a20f9400f804b07d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c343fc8b44899b1ebc3da89a110fd11560df861b2872220c96385f111360a9c60b8cab196250c408a8515099a2382153c1bf07ba10143ca838705fe1dfc22a8c2b2bda23844718c3910622104153489b8c3634d46628c4f055e3522441c5c110fe220c65584ef1941220e1c382ff2bda340c2778d1c90ff34d42778d14862710143e48d6901062d0c6a9860510fe2e7cb098e491a8e16f4a08860721aa1774a8e831290ff50e41aa878f1986313438c905b2391215e58689b5138d210e15180ec904717fc942450d80f6143451d47d7803e2ee45fe8db517d91efe00f8f2c8ee71884721450da9da210ca7542ed85da14323a6c4032679193600f8eb28a1b193403d8a3b0e4a25ec15c850c8e4b007c3e587248c9b1f2c03d8a3b0c9a16cc00f87259c7a1bf415c90ee8c9b007c03d8a3b037206ec0b6812d2c0e1bf471e90a88a1b1f441c287db05e61432308c01f17722ff46f88bec8bbf4dc42c8450d803e14345cc45ab9ea63d5425684a12351158600f8bd5041e316a289c01f169914363108e52865b007c4a440d781ae037c766432b803e342a187c2d913de01ec51d8d9107f6070c2868265082a52d4a2290d1012605ac187874d0a264e8439c92271d5a0a6c195832d07b1144e20a85e7245e1f1c9138970861f0b6428694450f5e52d41fd841504ca27bc03d8a3b1b22070c2db85b903fe1f1c1ec93a10fae0c3a286c07b147638cc16c807b14763644063838888471cf412c43898db61f6a1a7cf9119f50cae7e283fb0856076489c9206860337f403442d985b20bb6304807b297e28ea16cc01f00f628ec15c87cb05b24f6471e90ee85b30fec37e8d710b56371c8f9809325b21a2c87d87510bbd081e30f89c082a7007c65f40ab8f6a30aa03dc07b298a058a03dc0ab0512054c4d1807b149a1404642415380f60a2410381532a4a0b64645861b16c650e49b293b928f50b66526952519120b643088bbc85b34eb4639420781560a2403d888d18ba2d8c52695250ac20b6410393b685b313d4639428780a24902108c08321cd054e03d8c5c828f189c4ed407b815601ec3d786eb00f61ebc1448147134217ec10881530f6a2e943268cc48423297c0fec4fb1999051e03d87af051250e40a389a111361ed40a9ca8309f6345a0a3cba5150235bc67b8411019352948f188510845020e04180c90f7e1ed46b540c999e61ec467c40839ad235bc3dc8cf680fb09947d7407b851201ec4ba8867283e040404180c900fa4b7c5b884fd172101f603d886701560a2404189750192507c08081470dfa4fcc03c89a30c1210440a981db00fa07f46a38cb114e20bc4372882283fb083c1f485610f1e1d842fe8db52266080c46b862b1986209417486e5050d054e055935d070a271c6618a590a1a32aa0a3ccc715f2352a064cba5198a0e246b74083a96a01ea03ecc0117de36d4a4588ce80f70a24055807b0192051c0fe815301060844313841d03ee01f41a742118ac216b45b888e108aa479c1768db516a2497c5c84083998e2e9c1c3832b180e020c69b415394b22a0c0a98a2483fb35bc5d28cc502a7189c20e8152828f0f7430e82110602331c66281471962497c3088bcc828f1d842fe82f310ad032603d80ab192e33e40648b7706562f6466b89f919ed032667c8c971856239c40c872514bd01ee055828900f650e444d81fd028e2e9c512861b019236d45c8925f16a2225c5c640c9974e10141ee88cf11b623743f287ab0dfe03245a882ed072610920a3c28903fa0b640a385128c234bfc9bb414785e6051a289c61d03820a240fe85f70c121dcc09685bd24be534c51a807914d6225c30086e90986233c46b887910de144c30884da8ee70a240fe861d038217dc53892010a2a17f44678879098629aa16cca831106352c92f8c07114634da0fed43901562e945408d6f040e07f4602420788321dcc10340c983860fec40680930f0101ee144807b05b21f2445285fb10fe0fa430e82110602330c0648cc6914b0b643e4807b0512325c52f8cf91856238447391e7103236d466f8d7f0e4a2dda16cc07b19ee33145408d6905b235ba43fcba716e2289416c8b9e842329641088a828e4b02b473e407b851202aca1c88a510fe1f2437e88c100f62e7c5d38b910e4a36d203dc8f300f6351a479c8f300f6032453848f380f6352a460ccf30a02297a452c4192872182409685bd03ba534c3e483bf0c7217742ab92ef0d161dac917957c90ff35a443f87c9150258bc6b7487f851233cc52f8cf9287203245bb47f98ec217f410147d7802a4abc78f4289803e1f6c27a8d2881070bb437480830512225a333c01f17f519361c38f5085b30be422a41f5803e2e62055c1f501560b64a6285a789ea31ba16cc1f5298a02ac5264203aae21e7a0fac0ab018a058e00f80e114f1031600f8c7e8157031410180ab28724b82062c0c505b2058c05587f9040650e42d381f5025a21fc1718a308b4f1ebc6bf889c818b0b6405587f9040650e406287b50c9a2a0a062c0c505c6169a16cc5610156080ca1c897502c60c443c784df05b207d409686fd2426338c6498bd31d821f5a16cc0ab040625d43fc81630c12189c0fa82d90f5e199c0d5889fa5da07dc421c3bb1d290b666da895d119d07d63048627118e3f24215416381561fe4101860912ea50e4313831107f6) (ReplayFast.packedGroup 6 0x2a3c00782b913521ef2547c66705ce0ae4a884a8d949243ba545c7d102c6269a53dc07b025628ec0b681b094cf1a04343874693871f440a989c310e519de1fb83d91d7e19dc04b8a6694f3010423442b3870a14ec0fa8873136a054c06287bd04460acc8a04a73ace24bf2537c7330e521cd48e04a67877a5582531c4a110b9295e84a8a5721b2095c7824a579e0a1a9c84a8249277641ba52ac4190f12468a3b2c97509e1187630e814d1bbd1b3636687490ce61d9200fc01f1661269e00f89a694a3007cb0142e1803e0b82527c01f18890a0e00f82829493007c71e4a47803e298a22cc01f08b1217600f885c8a63007c2984a3d803e2e7251cc01f2c8d28c600f9632945b007c5fc4a29803e52b2511c01f2c0d287e00f9506943b007c9b54a19803e2a6250bc01f1759283600f8a9e9417007c62449d7803e275a504c01f1a5527ee00f8d288a23007c28849f5803e30524f8c01f161527b600f8c5293d7007c65349e9803e327a4f3c01f1981279600f8d0093bb007c68d49db803e2b2a4e4c01f186d271e00f8d429383007c6a249bf803e2fca4ddc01f167126e600f8ce4936b007c6a749b3803e35424cbc01f16fd263600f8ade9303007c5c4497b803e2db24bcc01f16e925c600f8ab892d7007c6694965803e332a4b1c01f1771257e00f8c6a92bb007c5554959803e31d24abc01f18f5254600f8c5a929b007c640494b803e320a4a4c01f156124fe00f8ad4925b007c5454929803e2b4a483c01f157d23d600f8bca91e7007c5fe48c1803e2f8a45bc01f17a9229600f8bec9147007c5a0489b803e2c72448c01f164d220e00f8afe90ff007c6164879803e2bc2437c01f1879218e00f8c1e90af007c6ae4837803e343241ac01f1a59208e00f8d669037007c62547f9803e2ffa3f3c01f1a111f8600f8d0e8f73007c67e4773803e318a0b4d4d3025a16f40b481b28dc3104431187f711c2204c67d81eb0eea1b82360c6cd112222dca8093248d73015425d4695897e0e0425d459ba9aa42b22b6cb450f6a2d1a2b5c18b1fed158e7fb902d03163c2a29bc7c9283e1f1a29ac4050f6a218a285c6dd0de205643d344f18c1247f417644e980d6029226dc537287e14d2267c7970f3201a2266d08927463dea22ac3bb2735038600f80e0888b186428a859b08da15ca221c01f0fcd108600f8b3e870f18246f4432382ee1f42153c0a90ee5080e30087930c3a0704261943111c2239447388470fc220641534177803e080c0108b3f0572007c6b18da91a51008610180211676355c73b89f080430084a09943904060f7c2fb844302ee06fc2108c8b1ade31446638d4b04c20e1c17f94190645108610180210842504c22a4421a87254946448c5513f231ba0bbc3df168e2c045a28b0d15e61ed44c640218406111401084cd0bee0f7c0bb8ba5174e186c3da84cf0b7a181c7e585dd171a0e363028089112e1ba426188d711b221bc3f184db2852074a0bbc1770f5e268431e8ab70b2e16f41c68d491a2a04542368fe9084206bc84f417789d205dc6b7850b1a92208c5d095ee82ef100cb0981772962352a274c5bd0c0e3f2c2ee84e91ade142c6be8d34804313342788021174a2e9c5c885478f6a584a010c5470f5e18f42cb8021071b0e3444e45478a8e1fe46b74547906e584c6a544f18b7a181c7e5863d0bba1ebc27888a3174d13c627480219ade008462744e98c0a48244298faa899b06fc2fb8b632a4a322464584030c3a18140bb91e311ba391c4308cfb295e15b42748878888b17dc1018b4715c22d143da81c10c3609cc59585470986180446791e311ba21e467d856d287a03aa221c6271f950c4e028929c8407080c6ac801f040635941898203168e110c6b786050f26189ca1c81bf198e0e1c17f8fcb1a6e352c2618937064720d419144439ade18145d384030c3a1ae2220cd3709de345a1eec6951b7200c2189c20319150abe33e86c08407080c38f87c90f720bd484d4203803e080c15c80c5167e358c5fd82af17320d542b18c46855f101400f86051a9e186c35c4203840654945808c7d191206fc30d860518de0c4c5b194390c4e504c62a8fcb181a0abc63b43138c0a06fc63e831318ee145463e861b0f2a130c4ac88471036238422043138c0a16f43038fcb0bba482422242a78c36440438780b10ad5080e202820317ee2b9c60286050f6a0a9c5a896131c922fbc2de86071f9617749048442854f1ed4a1c862728262f347e582a68407101418984cd04062e5459d8d230c46220a101c4cd10fe16f43038fcb0c7a17743d7820315c22cac1ee8af310ae13c42778b1e87bb3c6c57042038c36101444d86050d72226c4528b8d040613c42778b80840718141ee85ad16e22384101880723ce1d642ac81012a3e074a452c6051146482442983931239228e5ad85638ac650c244dc61b080a2e9469a88838c061ae243fc4cd10fe1ebc3da89a10c7a3e7c5a28d351a92441408a8fe7035e24a243fc61b0f2a21fc59a8ae116562d142fe85151b6a0704a66487f8c3610143ca887f0c0a1ae4267487f9a920e4c41144cf8c0a06fc5c88b8d022a14546da88cf11b221e43f184cf282920deb098f1b18711fe61ee8ba5189e20dc6a4450b974a260466244cd86aa189c7e584551a76355c6208e770a1511563138fcb099a50e41ee8455166a)) (q (ReplayFast.packedGroup 6 0x43c59a43d79fee3fbc7f683d71fe5224648d804123d1221e6428109119521e6391909490b334543da8d168e4f2b743918727238520de30488871d2d208e9a7863890371bf40a0847323fe400a3e6c39914bd1f0e2d7893106ea510a3b9c77310c6103c3e14773880a100440d46638ee625944f287e1200e20da21ec2b903fd0f7e085895887271e543c9882285b70f7c3da8bdb084d038e1f08deb1d7902ee3da87e080470b6c38f802314a21f32011c6630cce21e416d871f087a107405d87c1038a2ea41aa802304ca1bfc916922f2b0a48ec75680e3240a2244449885907262572449c6050e3e224c4a58a4f2c61224e1f1903091230f8c81888a281c70f8c38f843d01c6228c496889313e1038e132860501c6279c4a48e0b122e27b447087b318b1038e51480e300f24214141487985b613cc4b5466384e60b6c38f843d15210b6e3e0871f05b61c6452884dd0cc61f1c175917c85b70b6c20b871f10f10b6e44884dd05b5224633180c113a213744fa88a3137627c44fc889093eb1374331885b119e237427989eb2bce20d243cc0bb157e546a331c71f26ea199a16dc71f0f8e0304b0582db11462b9c43c89f128622394415866285b7582c1f782db0ff2285c30f920f11810b6e38f871914a2216c46788dd13ea0b6c8be49f593ea579c40d4b1d8212074a142c2eb05092c663e8945116292bee3618afb0d8d2c5e5bb94e518412c4e82b8f6f0316403a587cb0f233a1cb48cc4b0f8e461c9c8cb4ac5958a12a42488f5e958b12b425590a2956b020c0ff44eb80aa0e0c275943292e3042c45847e7956a1f9a3e6c7190f992166562897110b224fa08dc11b253d1c163828d2e9617433c7828193204d2c262ea93a4960b0eb49729090937b477c4de4aff87ee31a257ed35f0d26119a2b2c565231d2be68128f0303163fba57ad02703163fc253cc68714f10e461cc8391192d13568c384d51f390e061c0927495e316840a58b8695df3464651877f1a412bb6363843d08b2437a575c19d20412ba67f58ae9031606648104ae99dfe063c7734ae5a63a0154a78440d881a188405881ef0e1e550a571c70118a11c16380870518652b7e528949095bb471c39691c495ab175c9b34ad3a40e52fa321c6050f2606fc428864310a5039646788d923c61f8c72180e52d2d2516a6282828f77215c3dd8a7d168651445cf96a723c621446b48c011ad60b9cac748cb990a043c59947bb94fa1eec20f8b431a8e248c6d68cc3190a35ac04189448f7735ac30d8b4310ae504c3dd8cc326fe35823ddc85728263134a288c01083e106c46580830f75050e28c852102852b2e3d796131ad10bd617a8a1985d622da47ac9630ff228644df894511e92afe3e38b571f4610e23e6c7cd087a43aa55ec03d25c51c0e381931e957338dc26f8ce8956b2ad419584f919992ad61958aa105ca504c38f8719184a4252011c0230ba636c2324c64910b52ace61486270c1239340948939268521661f188589563365ca0345878b0e440c2f744f99b3202dc7728aa109f205c438f80ed05461be441482db21261b9c3728d34905313cc5f244f99b3202a455084f91546030420b88292c161ebc5588703156654fc27988e11a6a34748f38db518de48749fe82831ac232aa559c4f31a4520a64148ab189e634da414c40f09e634d45958be50f6220a227cc4f9155713cc67f4aa38c4e1db2550c4f3282630c254fc4032576391a54cc10b05052a4637c87cd145b28b487346cd8f6a0f8c202861b07320bcc4e582a5291a396436694c2834f0e5c0d3434386060d0ca364a8f82c20484a5b41eb8c4610446c181ea9517199c52dc20f018926a60fa899f81821082490d0911dce065c7ec419b92423a7c0ce819b1da52486774904903323f6a190ca5b12421b9c19049219ada34ca40ecb5316961b945c741c9969e2e2a0e3c14d029e2dba014c1bd038e0f040e284150392326405c8029086600e414183cf2b1a0e6c1b683c8879f37946c0818b1be507260e481c50186013c6c08e13047a38321e4c99f103a00241e741bd92420e7c1e98415037a0b2c755804f0d4e0f3c70441bd882a0f0421c81bd12420e7c1e4903713521cec97c49a98d8e116471241bd92420e7c1e483c112ea1b1c0de903725f106f61e083c912ea1b1c39783d3082a0b2c688892107920f044ba86c7073e071c0e4804f0abe0094014803d037925d63e29422924310541e0843287930f0420a8433038e0e7c1e48c99017200a41e7803d133e4e2c11743c98742071c0e483c9004a013c40ec99f1b4e4be21a0c3d100660d02060c975103a1f6c06083f500ee465240ec0c107ea25d407091948a673b642998f328d3310b449440c1818225d4144464789ea27ea0bad0a51e06065c7f740c182ea191c34c9127124202dc72680c08d33191c04780950cd603ac060d16701763c2405b8699050625d42e1842d0181191e20b83f503b2077c2e9958303ee02cc000812912d905d607689270c8e105c04a89010132023c0ba89a9061209c433086590f162072060c41712ea0fd429d878f01820254480808f135209c49c086592376494c27091b0818307640ef927f018126a620b83f5038626a4ac181f701f200041ec85d926dd26a620b83f50ba61784938936e92f725ec05889f4934f269c50f8a8b1af607d41c283032a8e) (q (ReplayFast.packedGroup 6 0x144c9fe808b03d60e34993841503423de41f982650f0a3fd21c6c6dd0b7618f43d7886501d907ae9fe81ef073e022c28982830c0e0fbc0e5941303d61db42dd85dd0c7a2f9c3d787c50862117c90c8949076e30041c68d2e88bf16ec31e84310eda18949fe94f101d6577c01e806b1bc202921dbc60507de0a2c18f84111f821b8435b96c717c107ae9fe81ef073e022c2898283082a2f9c0d381ff034248fc1f98265001e20920d0d3fd03de0e7c04585130506069c9af8ab7282625241db81eb03421f1436380eb158a02a468b95a9170107ae289935f156e4ff40f7839f01160a0ca0981ea876f2adca0993fd0c7a07ae2cb81a0834f1ebca22940d282618f44a485970b762adc0d0c605070a0d940d08b6318fa31940a6806103d506861c281a128922e545c0806108da3c420d0c1090c0a310c0d088091a0e200c0d34365974e322c0d08d5883d307bc1cf8929130e4ff40f480c509ba022c621880523c607d43de841110c208540a480a9123623ac42b81ef070a022c30293fd018a06fc1b2866715160c56b1283b7062a27ea1b2c227083209941f9800f1d1e43c41b441e9883203ac22f836508720ef405481ef011614dc1cf93fd03d20e0c16288b110961b743a141e9930e0e7c9fe81e888bf02a40f7808b130e0e7c9fe8419079a0af41c181e982920a0c0628c4303ea201431081e886cb07bc21880eb0052022c2898537073e4ff420c8e8f08be0db41b282cb07b21ce439d8657006607fc22d88ca88bf07bc21880eb00521064747808b0a6e18141f7839f27fa117c165822706d207fc26786bf0e821b7445887a088bf07bc04585130a6e03ac01480b9016a10c43c0839f27fa106416287390e76195c1c189490612326422f88cb916251f4348478188321e0428582c51c0a0e0a458c2830c0a23643f18dbf018914de9fe87c72c2e14da41ccad127ea254a29bc537151641d229bd4991459144e04581ef0a6e144c3ee93fd14921bf40e5839f0282042c7f945138a6e4ff40f786fd0116072c1cf81410a2620e40848ff290731bf47f9810b18ed144e28994450a6e022c0e581ef073e4ff40a083ef070a18f44a48597107231dc0858e6b1fc609247ef48398ec204244658fde8a6f07bc1cf82828a27022c28987af27fa14da412c3d906120a8a2e6c02901d514de06296130fb9144e0f7808b0f8a1ebc0e5839f27fa050428985cd18ee2b3408485368b9b504c0e581410b9a2a5456d8aad1fba36d22e6c10b0a6f3f8c39988b08a2732145658d468117144c04587c50f5e504c0f7838527fa1734a0d93f31bae14dc37c8079020225ac12a828b12be0c7a190d61525ee2f9218fc6f919160c84a3a8c0685172d8c5a8881d28e909564b58c851a5e3004374889704aa235446b8839104a0c7c1db828a92d70fa4966495fa7fa144c04587af0f8a1734a0d85370d6e03ac0548e41223e257a35bcbbb0d6e31ba4afd6151b6a34722e6d413168e2c045708b430b9a2caa045c6eb27fa2c040f78513288a18f4375839f05062b9c59586e909de022c58f4949a5d203b2045c5b50b762cec0458b348faf509497e45138a261bac2104513a7fa144c0a4891b0842506c6eb92cb14921bf433380c5041e41c2289c99f104207bc21893fd0fae246c210941b1bae4b2c3de8a490a25246e0f7839f27fa528c05c88ea8a27246c3338513041e257a48dcfa9206a02e433286fc8a271ba46d988cf23c6244428990331f5240d405c86650ee11f5e21087bd28361ebc9fe89a91222204c40c91e711ce52bc37f8bcf259629243eb96b7049f225c2fe89dc83df10649f1824f08764af41de83bf06fa278ca108149015207bc21087af0f8a2d0c5a3894915c107be21d81ef12361f043e28d68923707bc21d891b0f7a1f146b5491b83de093c95e83bf284202a420c83bd06fa05244f1843b0f5e4d7448d87c518022e7c488881323ce256644b8d2e923710ec12792bd077e278c20c83bd06fa0524a1087af26ba02a40fa86671222204c1edd1e7050b225c4fd41ef9236093c95e83bf284202a420c83bd06fa05244f183db08761ebc9ae895912d62524127935d257a0f6c20c83bd06fa0efc4f19421123610ec0a480a912b225ac3d78621180e1b9442d88cf11ae478c412828503dd25ae5d38b5108761ebc372885b119e235c46e882528a60a161da828492b31ebc6b789491749246e12792bd077e50840548419077a0df40a489e308761ebc9fe88f90f8a321448d8b65191a2526934947292374ff412792bd077e278c5b193fd087623e43e28c85049e4af41df9421015210641de837d02924d7448d8bc124d24ad248dd3fd087623e43e28c85049e4af41df9421015210641de87af10b6233c8f188dd27f2322a47cd3fd0189093e127843a84ab32141078c00849f4ff420c92bd077a0dec16283f3183223e44a487c504aa4df412742558dfe1ebc95e83bd07e610644a487c528260df40a4832104aa2a4c0e442558d2e30143738d34849f246c127910f04aa44a2127c24f048e45c24a4d3fd08324af41de837b058a0fcc60c89490cce031432a885692934af41f993fd08320ef41bd82c518321cec835491ba2ba465c1259118922f1064a2a48f98e721be2475c41911d5232e5f7820f18ed1b3e36795270e39224635294dc8a73224447c43af8a720ebc57b48938212) (ReplayFast.packedGroup 6 0xc6420a9413002e060412a812728ae0ef48024321838e355218ecd6b20b6330a12ac5cd00ce1f1400b8415218e09549c8821884ab019c3e28255063a1be47bb431596fa3ddc5f24255a6be005ca0981810506105403387c506320c5478f911519322ba401e85bb0d8e36bc12a8b6a86330c6420a80670f8a1be400b90c71ee63ddc18ec829180109565b482548633105400b8039062a4b2c05280b51e3d0c5620a80b92d5a0b246d683f527c60774a5140678876062c03381af0c79019e21d8415031618f42e085bd01da4f5407580a90b6e2adc6cb86fd288a25249269413002e26640338e99206e549c35387451b5e0f5c01888ef14ae1e945004067956e10546cb8439077e0b2c37f8a0300ce0c5476f86fd1072242c8768319063a1e6c87284ef15dd0c7669e8d4d293a32ca18cc31909de31ba18cc761022a2d1218ac6fd1496242a145d26d24dd095680c90150496408a0d3c8931779062e20a80171561022e80f818b1fd100de57885a11949009e5d387b11749005e20a93fd0116069c1b280370f5e58349269445087610e41b78371077e0f041e182cb122e1aa4013862526960a2c18f88df043218f412a81410b76005a12ac2190f5e0954141889325d63f8411b8fde84ab16ec3628f250e8d009e165802729321be439b8a02804f1ebc16582c90daa09541418ae9016a1aa406683150e3e1d1c31d80ed277a4a3c30380a5004e224c57c8edf10ba3f9a18ac2cb05921b5412a907326fa48b4a0685b50afe4b6c2308daf15120f5a12ac1410a82503a01bc1a72826022c3ba831d006e2e946ab8d6f19f6239c40c844915b258349ca87c5063235a201bc08b034e0c7418f803728261dd4190825506290c7e32996d884ab0c74190871f27fa1054045831908660dbc839826504321dd412a80a90e3e370418f43198e3e4ff4045841505160d941df83f320e6089c1b7878b0ca64004361821911be29bc587834f063245cc3969178869f4e348864321834e504c04587750642233c46e834f1ad633ec5cf4321834e00dc302831d06ca504c1908d531ad62e7c20896c715ae44244ac8c0086430d3c0d34037806e069c1908b43069f0d9c4694321834e00dc1b28b4501161dd4a0983db15c10c7601b836501161dd418e8321069e2d141edcb4707d233ec47091e71bf22caa1a7c31d069e13cc69a434f86420c740d3836501161dd41a788e119f60f6c46c87e318862b6c1cf845f8b6e4c821edcf6b1a6d0d3e1b2880723ce310c42d8f6b050644245f24321863a00dc0d3941301161dd45708315974e0c540d394130bea2e9218ec1a7006e0d9420a941301161dd49fe935f0dfa0c841cf8141069e1e143e2894906390d3e6b484e716850c864698d691ad62e7c1a78d468517509499a425585922abc1664037834e4fcc03c941f020210549f183852836268c9fe803704aa35a201bd41b034e268c37c83f527fa59541b2941301161dd401b828b063e321c1904365834e504c045877527fa0d941ed845f190a2c045b183f5283659544ec8c87063d117e1b281a727fa268c58043db86ca10549fe87af249a2c021b2c1a728264ff41b28b62876f133c751436781160dbc0d393fd082a1e143e2883886cb022c3ba83b727fa069c20a836506de0d9c6458cfb11c2479c6e080a905920efc4ba8c8510b632221dbc08b06ca0dbc20a87750f5e10e41df82cb05921bfc05483b70c461044a1a87ac876f4ff46454367a7fa0d9c3d7944517790d9e9fe836704ca2ef21b3c1a7082a4ff41b3878517790d9e045836506de1054164802901520b2c35483670eea4ff46e08bc10e2a0fcc4134365834e504c045877527fa4d7421d88d30f5e32141b28bbd191632143ba8cfb119a32221c6c5c106d303b419280ea86cb2d945a48b6710b60c5646788dd2441069e4c38369034e1f049fe83652c1a23e4a2284211472181433387bd03ea2a2c494841106290d964fd83690f821ebc4c3838d06ca10843de95e503e90e3646788dd0f5e022c3ba8415071a0efc1db87bd19f607d21dbd51b06ee56121c6c8cf11ba0da43e0808b0eea4ff49ca89871162228c67d898c86d31f040458775082a4934a0d87bd039626a43d78cfb11c2479c4fd8365912e199a0f7c3e903d71e8430089fa83d3137442b41a7834e35ec0fa838508764d743e0808b0eea199c3d787bd19f60f6c47041a7a7fa068606283971251022e04581e90f81022e04581a1034e35a44d18b44834f4ff40f78385073e504c20a808b0342072c5d28d6919122b646b787850f8a042431184111292301431e820f0b2e3f7c9aa8141029a4d7c6ab41a18116504c0f78be70e3e4ff420a8ba51ade0684a2283f30f5e553400782650097012c1b441a19912252432a8c04806f322438f83f52836595469a86f9006e3012045d3fd03de0e7c0458513050618141f7941303421bfc076807903d62e9c5b1810903a6203c46d81a70e021e845cf86dd0f8a1d0a0f5c0ed00f210540d086ff1b364ff40f7839f0116144c141860507de072c0e88805101e478c46d81eb059e0b349688c19077e09b4a20822512ea069c3f6879f0dba1d6422f92c30d8e01a4320869083d702a46e1821526be35620d0c0ed03d61b749fe81ef073e022c28982830c0a0fbca09838500f206842cb85af06ca069c3d08fc111b22d8c3f18b1c8343)))) (q (q (ReplayFast.packedGroup 6 0x5743b080e5168a0f9caa4880523c6033a072c1890f8a078c0668609283e4fcc37580c726da00e49698fa7029a13ec6ab86931a29021e04380e51599021e0108761010e2b62064c0212426100c06441b78766028c0aa8f7481cb29243e289a109f6340a043ca490f8a26840108761010e3452067cda31add021e27782b080430084a92921305ae2ab4043814118ee021c580810b037e3224010879d0f361ebc21485fd0f26292431e80cf21da0ecc6378bbd098602240e98805126e3df427785b518c9033e31e859718ee042c2fe862103ca3fbc7be85b524f6319471a8c6e810f00843d78c771912292430480c10dd618eca4390ed181a183c7be8515029a1b7c63740218852322452480210f8a021c87682d7155a033ca0f93f30c121bac8558d5f0072521c60680cb25a63df40588fac819f2c04524842900421f1463b83651559021e0108429191231dc2fe8a4901ca0ecc0608aad18de2ef44b589d9160223640858089292500860db8a492426008406780e5282630340438b0128a24f72010d213085243b40108b01088a2924a288bbd1916116c1d88c0c88b72924a2889d9119e31bc64586090382322463b85fd0f26116c55694bf0fb23df222dd451177a100c64483e31c3a315463789d91d360b6a222d0ed1912484c1f18a4d05e61d321b2c1412c7d0b5e16b8b01036e292464483651efa16dc31e87c5085331bc2798c8486cb03948768c8914920d9464542d781ca43b45248c890c120fd4a5f8c8b18de3df416b8c0d09e625d4224436585ae30341b280b500ce31545de87af0f8a192464242d7991231dc2fe8a4922ca3154b628bbd0a0622d422440e594920394a0981b78b4e2932072cc0d18de03940608b01037e29247728149191236447be8c770a2a32242fe87931492130c30c887b0fbe13cc222844918ca046e3e289a081cb29240728b010c12277c63784ef18c9039690995250396484c524862718de21b48ff81770b6e53b40b38c8b161202a438794310c3e130c2c6898b11c9021e0e58c772426050455689cb072a021c08d40cf880a322a010d21308061c7c6448c770eba1d6c2fe83e312ce0084526807f177a0b5c62a8c8b284e033c82394af10961a6c3604021a426100c0e58c77191229240108141155a553c4e58805070a0e54043811b2bee322a010c1cb0bfa0f8c01086250b6e2c246458c6f0c4636340728805036d021e6448c770bfa484c1f18a49010e504c8769523191620b440288cf18de06de0e884d71095021e9098c0d080231dc52481b70852021c8764429a8722ab497289ca810f021c60642d7a42632241f18a4905ae50e48768429181a06dc171874c8853099420c840307c6548c645961910a20bcc21442d7a42631dc6448aad2a9e201c42995231b7506dea92921282373034644921314922ef408d8b01118e01e463795251275046e6069213177a0b5c63b8c891492072c22d90ed02362ab4010816d0b6e06dc56983852a46322c3ba890e88b731dc5249439155a042c7f1411b82363032224cc851ad21d846a34433a8a22b82216d2730b190f6e2db81b2801f003c33b43d7831e1faa05dc0bb12c90dd60b180771b5a0a0c21685c30f9614ec3c782b9237d0dc61f183ed116d0d9e40f89ec86af09947338b2c86770b7c439407580ea0f62197c629016e545a186c7cf15d90abe039854083bb0f34ad14187873a29ea093d43110e502d613280670f8a105400b90c7016a049c3cc86f31d5902d605a8415002e099403387c5218e0fcc02294a70b8203b404b80eb286e326410e851709720c3414d8a75059502d603387af03fe049ca538415002e09943e290c726ba0fcc022941301d600a405c914f07b203f405a81dd036603e41ba8925030d077693893c91d160a6205ac0b504ca18c431985ef0daa4a242654127882a005c13280670f8a431c9ae9451008a0ea49cc835723e204fc64c89932ae60a0c9a083cf0f65011603387af002e1054093935d008a121c0ff81dd0b7a0ea49cc8357193203aa0eec045090e049c9ae826507e6181c03387c503ba14646ba85570aaa0cec7fa41dd80ce049c13287c5082a095403387c5008a121c1b34045824e09941f980670f8a105400b8045294e16f486381dd04aa0abc7e692b3064354d448a42af882a019c3e2812704ca01141f994a7002e431c0ee878f0b7a181c3d781ff0d8e00c418e872f07b23a0c28d8751016a02e463341dd8c4a1db47fa8538808b049c9ae945104ca0fcc03387c5082a005c022935f03b9011630385bb0eda2c242f085e307b201142ab832f1ef1011622d845d113201142ac4255a22a47720eed41303022dac5b48d1120321ccc39a8729204a408c1579026824f019c3e29413002e049c136935f03ba060412a85bb06422dac5b490191a221ccc39a90250dea408a1a7c78315350c8612a85bb002e504c0ee812700ce03ac160935f156e06043e28b6b0f1e00c41a7832106e21ca484684951ded0dc686284951e090d3e7738495203d09560ee935f024e0efc13580670f8a504c00b80eb01da02e433282c104aa2adc1a783678d8e19c21a7c18116d62c2c5b4831989c2407a12ad35f29e2117405241dd824e181c2de8b09077e07741358dff01d9049e18c860700ce1f1420a8017024e529c2de8b090ab2155ca12868b0ed648bc7554127a6be) (ReplayFast.packedGroup 6 0x32a22dc5ab098205421dac3b519cd11462828150831b39cc1b24005831a0012226c8792125111634b8c04886f15449a282c8886311b40a8442f821210240a586212d9107a60f487c08853201446e94310f790ebe0c483ae881f352c3b08c8a88174d443aa4397872e11fa1f3c0eb0b8203b405c83c929e2399401e966f0e810f7e533846883171f140c543c98e764a741ad43b58b3a337a1d8c62b14ed0e5e94e955124a50e4e49a83931f1609f47d0439384f609fc890439182a624a41c580c487132a0454187b514bd0d961c8934d15750d86a6f8f43092a460a030c06102a10d6e25f867102a10d56533846686a3015494e432b89aa134c7cd432189760bf66d7815085b711340a842d988a2054216bc073217d0ace1fc866c8563038404882b114b6258a158c3110342024454542a18d924dc2149cfb1106e4062110cd85076a202a10ec9d307463be20a8cd1504422f741508b811a2e05446668cff080a087416d422182a233341508b811a2e216478d8c271a2a345c0a88ccd10b2088453282a117020caca288b1f0562099491483bb07ee586414942b191c2204c42994af19f6085443088ff0dfe02a41a8925708323282150c22114ca345c0a88ccd10b210141959413184e33fc68a83e3107a2f74a288b1f0c3e1c3ca18948d11c239241c28c5918c90a4e428893318c905460a8822189ea33fa0a8ca6515560cac68b8d110f8a18f41108b810c460a4c2098ca102a216dca0694871582340c3048d151c462c7a149c2211702070468b832b1a221f140338c27081e4934b048d97163e2f7468a8c65153a33fa110cd1106561f1420b80c1076628846cb8b1f1a2a33fc5ee860718ca505c681421d8f6a0e1444b883d195a233c65095f7184d084e574828283cb0e641cb8950803f007c496895d022a276a00fc01f07be220a0dec57b0e3505f63da8e4b28610586a2894c505b104ae30c89d480ef4c1c0de807701da04ac0b0805301d601ac0128ea7007a16ac1b6903705464a440be87b92a4e13cc3a08856837b04ac03b816102ce4c1c1b68053044205241c281bd004a05f43ed8e891d4e00f42d58997148e1f844f48a3110c20bfcad541bd837a1f6c744806b02b906f6095836d02fb1894584898e80ef0db40298077045d02ee20282da80ef04ac983836d00a60e14add86b30d621ab4338817d0c5205c42c585d50a3201dc05d958316121f6c49c80ed0fce025ca6e40bb8baa18a405d86350e8a14c205dc0cd082e18a4ac1843116123a2415082bd02c6179a03bc6290c6e241c4b289e50fc201dc52390070f8101de4f487e1081625944f287c10cc602ec03b89cb113505f60be80fb0b161894195415d81d60e22095c551260e12fc095836d02a31e3c01883611a2d04ae9838670821f1e4c26188491b6503f63338091821e04acb6281bd02a202443ed80fd082a05720dec151021e1ebc3de81f5036f3c6c439416587e657fc988867d064105466c8815082bb1ebc3de8153018a07d421089fb07ce2e6c48c40fd82c6024608787c701fa02441d095552d8a03f4a5394b301d5024609580fd243a1f04abc94a70742043c39e845501d602442f681b102021ef476387af10e610840b2885481fb5b1408783f301fa487c95e83c7036e057421193db2aa906de08787c701fa487c1e383f305364af4b62810f0e7a03aca59955481fb03f40aec7c7021d03f6087842f2d8a1ebc1f980fd04ca108c0db82990536025c378931724da05740ff956b09750576087842f01fa09941f981b70532025cb62829b01d602a439c86dd02b2264c211835502561f041c287af24e20f640de80f902b906de01980fd021e10bcb6281b7297a00cc13283f328423aac014864f07b2084c10e41bd85fa0f640de8d791ba2095c6ed41b781fa09941aa812b2d8a1f04087842f070a1ebc1f9892f079202e41ec884305fa03e4938815d836607d421081530f7a0314afa883b136a16cc3ee40fd81da024404b80792d8a1f040958ec7021e1ebc21083ef085e0fcc07594b30c2605740db86dd0de20a4c0ac884b119e236446e87e303a604040d982630b6616fc29d81ff1aea0f6407e87510aba1ef42e98cfb03ee07d20dbc0ed012e057404880eb0c265b1403c87c102563b1c08787af08420fbc21783f305360f340f281b30202074c402880f11ba236c3cf8a490f7a255419981f500a233ec3ba81b683cb03aca5982630b661e3c0f242638dfa292448541e592aa16cc15941b787de06cc2c881010a76074c402880f11ba236c67d879f03ea2554524415d852a369c4264151ad8a110a095c5a513de0c3c03d812b29560e8451d80932a5d043e08781510a121f6a0a8c10f0fb60fcca11887307e610dc0a983f308720ff41e3843b07420e14b058a39072610dc21087bd13ae07d406287c107de181441d861f0e1e459405882ff04461f744da85b313f6130c0ae86dd06b61dd43bc877d02a256ac488415185fe02c40a481510b2211ac276887123ce20c442387a304c621143af889482bb14642d983c708aa0a6c04b8091234a08740b586c9240d043e087944510e5043eb05810f0f821ef40fa8ea513f5043e08787db0a121082087c0cd01c20c3c21040e59b22110a067d5ef245638ba043c0c921da008452480c1010e06240a0815d0182033408781b68193008452480c9010e)) (q (ReplayFast.packedGroup 6 0xbb414c40c98e9a105490e81ab05ae06cc06489af01b25094948935f0e9a48742ab811b0a21036630391e9272e155c2ee87c50c71032616b8415243a1bf406481ab01fa033478380d301b2533c9608f8485af0d0c20a921d019a06a435d81210dfa3c1c06980d9259e3e12090c1a90e9a105490e81ab019a048409882f70aae189448986c9177e4b6c71882d701a51aee3a684150356033406482f726be155e3c7855700610bde20a87c512ea50341df8a3b0f1e10dc1c540c9a43a03f487682f7019211221a1c74d082a48740668867283e4fcc4d18129061e1bf41a184a785ee11221a1c0cd0f22034a16fc7cb057242b20d5c1ab0b821d320d5c74d03560b7c46985b723f6129c01883430aaf0bdc18e4343819a01ec9ca8413077a0fcc1bd88af0685129e0d582df11a616dc3c7939507e627da1a1c0cd1d121b6cac5832085bf06ac2de83a101fa0bdc02f86fd1e0e0b7c224407b80f628ea19ed60907e60f1c12c433b89123d82176c03d2589038607082ec83570cec3a685b7067a0cec066874d0b6e13c40d580fd1d121b6ca7092dd07ee1d541a180c6867b0e743aa433b8e9a16f40d5833b00be3c1a0d5c1ab0e9908ae9b18320835716dc2de80fd04561d5437e839d2ce24bf425381ab0aae0cf48354557860603349f08e6f2c963a32115c5bd0dfa16dc2de85572ce24bf4115839d07ee0c0c0de92fd08fa0c82115d671045640f22abc5b70b7a59c42ab81ad03560d042b487548aaf16dc3aa85691d761e5c3c544a7819a28ac3aa93351d750cee179921285e309ac132809c85c71d4c3c542df819243b20a3c2f305be308207ec2f10676051ca1c862701fa16dca63841705c50bc619d82f1028e50e42ab80fd019a129c3e28a2b074a0b8c1fb94eb02ce53b41e388bd192a578a253c14705e250e407e80cd1afe268435d85d511860b8cabc83b31b32278437e8c95042e021c485433b828e0bc4469875f05f316dc91e42e38f1e49dc01882e315710b5e303851928860b5c2f742f181fa4c0a12ac2df24ed051e19d80fd8ec2051c42b82f105f203f20a3c41d29d650e43aa841d243a051ca7594390aae1d8406684a70b82095425dc0a31d11095613283f302ca095486384bb1a0a50da253c41d29d6189c3b084a70d8e27dc132935d07e6531c6ba82da8ec310743a6876102361f1490e8d7f0dfa017c0438f068ec31d3420e94eb0ebf50e43aac78f00620bcc55c4751807a0c823a6c2f305d203f607e87d08e6b1a04b69472f8956126c799472189563d0238dc7dd05b227ea38ad0b30936432a381d31501d51c068538f050322409a2b2caa90aca462c2b791928acb159c2b246e79df242840c9901a8dbf299c91646d989de29aa360d1ff08e61bf47f946b78302120496a8e6e8d5b1f1402d805f13420a0a02ec05d1d851a5e5358a350dd22a02348ca8114d6284c538941714691a3624d8f468d170f740308e6a8ccb199442b46778dd227ea338ce932a9d19b637486668ccb199c3e0842112b607d2331c3ef2675192e3fc8da910691926a1889c88c83374ca04906a8c7f28743e8445588aa495a314c3dd19bd14ae2958e1e8c3f1d2ca014617893e12a485845f58c0e1a32140d11122ee0a047ca45d1acf24da41d245cd89f61f6a288c7d71405121e545906288af121c2884453890e114a0a8c48708ad017e02f81508a0f141c0a844fb89f60542277c4ef02a1143e2878150894312840a8449f893e0542255c4ab02a1168e2d18150893312640a84495892a0542249c49302a112462488150891312240a844af895e0542256c4ad02a112a62548150886f49b421b45ab8b6e2b4a2d4c3af150d0d3625b834c8b4f18943e1418791da061a016c02d14c516860c492e486870e741a1411d823a2aca2bac41f02ed157616e86168aaf03343b244f1819a13c2176c0cd05d900be7b2802e86830f0c1a044f989f2008a2aacaa10045000e0df8002836b06d42e8453b8c0a482229cc189289514de1f48ec886a7133c1a945319a6e1ed469a44c3ad82116a1ebc6230c0a516c1eb939e893b1a045b0449b893a0542222c2e705ba285a206c85f08da04fa1eec5a902a10b4602682d087b310840fa87bd0c46054c92c80c487170f744ce434d850616f494942eb84ca0fcc20a83d885531b642f742758c4a208a0f3c1e70c9628ea0f3c609283e36c417587af00ce0d343c786230f2a03040c481810812052c0e08101081a079c8b28c31175e130c13a8139187215d428a888884eb10240a581c1181a0bfc154838b107e09d482241e78c4631040f39100881b1dfc5fb8c41220202c440b882b09350bae1a6878f018206240c0814b05d6019c82f877f081a3102175c6091b620d3406081890302052c3e284450f8a18246d882ea888b35a46008d2f13f2354a175c6f9069a1e3c222877f17ee348c17586e7207d111637c90e5208a0bac222405d80ba05420e4c81d0391146e53787208a2718fc57e40d781ae4222284cd130309141619093e70e89140e1a78ee886c3054497283ad06c1063e0dd8185050500160c780051241084e0d9821280e74a6403984ca89db2bd478240e9a89e0d92039c07301d1066e9bf870315c5063e0cd894f031e064c76d44e795f6116a26ec4b90897112c0a844c18d661a9c19044bf86c20542073c0e7029a30fa236c01b002a) (q (ReplayFast.packedGroup 6 0x182431380db018248945159529083a01f4b1b83671df60a2c2a440db81b60794463880d01da0cb407986090506030496382af0a9e04dc1d685a123fe42a206dc283018206ac77b83ad0b42036c7bd41e581820a0c0f280ed0fb606ac33d43678c12091c0ed8283075a1db437e85a123fe446c1248f4a865f03042d0432d8c12189c44f42afa7e20f0c1dd86270c124d0c46381c5135a0abc454428d85721f2c196929684c30e3c4c38773088a09844b188a511e61efc5524261930e083c146894d0e1e098424287b50e12288a12ec987088a0304493832f0ee61f041b8837512de474cb2a8a2320c60d9c1c787b504ba18441078956871f1fe4107894a86eb03041b8828306ea59541d1838f0ff2441c4a5438fa0c60d9c14187b5071e23d488389568d3b03043e8469b8b4a0a22345d2f114c1146e06083aa8a1f1d0428d885685eb0bd442b45078a1e141a344c43b0105199634f869b0d3a452a32fc4a11e05191653e85078a0e34ba0f3c88708924042094cd2309e6354c09486090c8a339c6ac87c514420fd421c8b950826079c65c464582520e643048db117ee35646ab80bb1a45120e3a28313064104a65678d530252355a096c5c114d212e2094c9450c1236c43228129025a3df437e80ed1c9a03ac24180510b824902322d41f0c8a05a40754645928a3df437e88c7011e18246d880eb0906277c2e089a1299e0f9c065448381d6144419580510626224424141699b5a16f40b494d3074a0c9231cc3ad2c7518a627284e11f6d150e5b085430c2f193c427801324dd18362568eb48c1736a467b45318a623d3c24a84ad23224c748cd44d589aa3bec2f3c49f1e01135625684d48bbb3fb42568ed48ad33be4250909c8a633d3c250918889ab1284859448b8c12362a242c3e30f6a122a1f5c4850aa20dea1eec6250abe263c4ca407580ea17ba19dd5b7068e59c4362432b8656469c24a8f588657128419d42d988b6396c0c742d19cc225b4052429189aa135c19541cf99ee1b8c5eb86e5039e34ba0fecc7902162c0a0bdc4ad2371036606c91ab09423da206cc49b09563d6a02ec29105a20364303805d0c6605ec2ee856882f7107c2988507071101761f58291086a0a0c168860702f649ec48187d527aa45fc34b815500b905ee148860705a2036420f863d07d610d4141830d02f62ba471d8e890f921cf4561417b8522181c16880d9083e0fac21a830d02f607f4939836283fb18f414181851c76029c744803f11a21cf47bb8b7d053a28ba06cc2d1052210d4141860707d60b649fe81fd0c660f7493d87d527aa5a448bf83850c52036426b8f7e87bb42c41ee8a5d0a0e333a0fed3fd05b20b4414886070ad207f41c442d9a7fa335c148860705a20b642838a5c87af333c6908b2307ae347a2eec4a11e15175e2988cd68ad342f494990df095a3c2a168c2d10522181c28885690b1f42bc24a8efa8ad30b442abc4a10a93122477e442da17a122486442d1885a16042bf94f30ba6175407680eb05a201ac5db853f94aa032a216c2910c0e14441868291086a0a0c30383eb0ba617542a481850a7e03ccad8842c8a930d8c2a2c6a5176d14fe14884350506181c1f58185027e00e40764511a7aa03b21ebc40507c20f5a253c72f22c2128479b4435852216dc0b6839d03710c3630b87148523058c148816d073a0c34932837f0afe06e2186c29102da0fac2e985d50b1a16cc3064291861a0a4421a80170f962edc35586a50e8910d61488645094e1f2c21a44a79bba4cfc48f44359c360ae41488645061a2b4435286c50ca219f472743638ba617541b14291a8e20a441868e1b0e8e228415c8435094e1e243c3836f00d21a2422344a78ba617542c585c90a8a0bf2148c4a71c360ae421a82910d8a1a0c288836f12a5144621a8e1b0572174c2ea859506da254a148c4a7086a0c342ed85d90bae174c2ea87890d42162c2ca87430b9214fc2a4836b2a4e0a4457f44a78f960e6c3c486a7123d0e6e18187cb0d8a0fc41cd968e886b386c50f82de861b0fac42b80230bb207a49fe87ce83d3386c18681e910ae1b1c22c919b22ea287c17085690cca2862186c39b06190fae305860927fa061c1f585c9060610d438d87cb057246aa21ac3f91b9a1f54b3b4363a592162a1a1c44510c60b5445b401f8dfa007c0a0900a860347dc4258df70dd90bde1328419240a4ed2176c3bb26550bae27084e31fa50ba632f8300853f0fcc756843504ca0a7c1b140df81be1ccc01642d78cc2448c7424255940e2aea123c2f305d22f620d5c2f3110905961fb8de70f4d020604083ab1d12059436d81ab0649059606f812186ca3be206ccccf19b22c441f7868a8193427c24a8ef881030bcc07e80c916ee1d3406484f1162a1d3406484f109ea336c6d1881319b2201c040899081a702b45bb40c981924c0c3a680c901fa033446987c50742031c069940d04a9034e37e808701a503263a680c911a6036430394bf0aad0416957814481b31d3420a921d0dfa03249ae88d30356041425390a9048e41c2064c3430e9a105490e81ab01920fcc132878502ca155c31285e701b204840d9898f207904861f98265082a179c0d4965d0b1e3c7ca508bbf00520baa06cc0c907e609943a68415243a1e142ab85e7068606ac06680d903521aec09040d984ca06cc64e95732bbe) (ReplayFast.packedGroup 6 0x1f420d0c1a30c8e1f6c4c3801f0342493c1ad41a38c8e1f6c4c3801f2812068632387db01ca476c00f89871385039632387db130e03940d181d3034221cc16e87d083a7039403786470fb6024419186150e49068e072806f0c8e1f6c0d180910646185432641a381ca0a340d0c01f082e0ea490f40e580de191c3ed898701ca0d0c0d083230c2a252483182610ac1039600f80e50343191c3ed8949003e261c06e822903420ea4b6841578c3207ec2b981570ae1009e0138b9e83233b9caf586e6830f1b9c0c88aea82c728d45358d8925e90576228864481e312ac24d8f0f04663c8202ec15d28c6058c0ae805d02da0ae42e680ed01d601ac0d1885703a616cc0788333030e02e417041d381da03ac035801f03a610b45db80510a7e2a320e9d327007a5a3423386df0e4d068e0ae81630572173407580ed034606c401e8354836310b49df8504834703b4075806b02da16cc078833301b2014453385df06b5061e390916e82c758340aec15d0b6e058c1cf87ca82c705742db87cb030e05742d9816d02c6068c93283212602119a0b1c15d0b6e061c2d9805d03464994190857b0d0e143c45d86510c9e1c7400b81630fb629243a680d70562444a0d1c5b302da0dfc2bf83210af6090a0c3c15d0b6616dc02e816d0f960e7c0c381a30c9e0e6c524832b118a4d1a0d1c6c526e219fa0c3d305036105760b6815d03720e7c1b194bf0f9505760b6926502ba0dfc1cf85ab0f9505763c4926f030e0d2c0ae418782da38cca5f935f036610d4b2e4115822a12ac2548da0822b18346ce405d822a18947e586fd00ba045608a81870dfa4f443e5418782da16cc3e5839f037104560b68115030e0e7c0d187db04ba1d342d981b30aa6129a0d1c187073e0e7408a86fd0fae50942d981a30e8a074c83688a106b64d44329830b0832499427541a3857211648dc91751ede2b7c17a849904ca46d448b926e830f045400f81a32c1a1bf421e818703d2068c08a86fd0606583415c816d03c60dfc2cf9265037a10b20f1d24b28d61a143a341d3abb213243a341a382da16cc0dc4115a81a117c1ce86fc80bb0174a5f40cf8fb60d9c53e87c5019e068c46983a10c7a16dc2de81af07621e3c8ff86fd2026293408a8a708347033c1b38a7d07de29ac14181a30fb61f1453586030396289452c84170766365c0aa8a4d02121a440e9940d100a0d7453b41a38fb61f140f1862314b2388c92c9521029629c45268813102a5034403884114ee06041d8878f1b1226443f88a3500f20b541af8a40819f0d9c53e81a3144a10443ed88b505061f1470d8a6b0c06072c5268c432d8e201453b91e3281a29c434880cf111e1b7414f8f2e83471f6c1b38a7d0f8a386c1f78a6b0c06072c3138ee5076653cca1c843b029228d453b8283070a02245268691021229fc0e985a300c2068c404436789e629aa197c03d01d90cb62048e3e811f1e3c047430f94da28540448a36856b0ad44f5801f1e36260215ad43111ca20ac38782b511810b561f982652b8210541988de2855f3c6caf2887285534a7c0fa4289946228f44bc425ba98a0c3a103d1ef0e7a28fa00fc28929e6096c15c87bd003e248c1548a1f0842261c10388730fa20f84387897c840f10844dc886f07c2081a12dc9870836249c12d8f270505096e4c393fd10e6007c4918421055e1f04062810904b61ef41f7943111c2479ca8f89fa855f261c439802310ae1ebcb05873f0cce0b54243425b8c0a10a44e2401f855e01bc12d94f3003d0abe12d93fd29e60ae43e58699136d096e20d94eb04b601bc157425b84b655e412e42af855e4e541cf83bd0512261c38642af86460972154c25b06450a4e208861c851717041414287884e214446e8287139624fca188a0c850f19244e0425d82c61c92129cda90ccd007e52485c30d32007a10ec31311224d12104c0ed012a03ac0d982871c9907960758e65090505860768e6508b504de33689fa82571d44076411d88ae21dc0a840e18b3a29c206dca330df24392047c3b1006101d603a82a880df0304037808102c2189c304850d023a231c2158095011e19ac3db408180de030434d80e1010208743ed408180de030407087db130e1a744b791d30412384470a8081212604ac33b88c1114a258c50b80db137d04ae504894d138e282c4d980db8a2a15743f2812a81031dc4524909680df0a0c06d806f02c6169434e821d01020e64844408181b601bc0b183f90b4a1a7412e8d8b0ba608744c3808110d226241144081a0ee3bdc11b903d20c63a84076406f81b60e1c091813500de24e4075406f81b60e1c0918dcb07f24fc414180c1026e01bc44690990126079497680a9296602048448ef703220a4a0f2c0c100a60794040c0810f9a41e411e8ef883cb03041b2908880df04dc06d8387026a372c1fc93f10c120a0c06081c305160cb405089092112385c77b806f033a15e209bc0db1b96146a06dc2830182036c0d5813681b7036c14180c1026f0eb4197908881b7036c09b81e504a61f6a145ca2b0f2254a2129c07901820924129828b013618e2145c2530492273c1d18fc31b4e41920f2c98701b602640f2421d930e087209bc0db026e02644c381e583ca0876222869c83cb02649748095130e03044e783a30c8104de14180c10fb604dc1fd8e6d043a0e6472f41378fb6))))) (q (q (q (ReplayFast.packedGroup 6 0x24c1fd82650002106493887ee8003024c0008265045e007c32783fb0c12077c28f94370981012e00f945104b6012c1d6888d00a6024c96a800107a20f2cabf837d072a3862049c01f28a2096c0a990ab0096000411283950746015c00a8053111a0a0c09e854d0b760d82029c01f07f61824215801f0002514412d80930012015c02990ab028616bc4ca4093803e1fbc00f80010096514412d83fb0386003400a852101ea04940798195045e106445c836f02ba16d40494195803e189435886b30b290576132822f08323a3c17b83b7156a1bc47564093803e514412d80930505000600f945104b60a0c00f945104b6000402583a702ba065400295551636374a0cac01f032a1ebc0ae800128a2096c44686090302189431a4195803e514412d800100960e9c0ae888d033a13640ca926103025034855419d803e514412d800100960e9c1fd8265033a108caaa419d80961f220cad055209e06740ca8ef08347517400f4191a3fe0e248d0415d803e0fec304842b003e514412d800100960e9c1ca888d02ba16d42dd8a3b2156064426692c101ad064637e818123fe125c825415d803e514412d800100960e9c1ca83fb04ca35d42b44153803e0feca2e413d947606043c78564827718ac50d904c8003007c1fd8609000210aa09bc50702ba29aa093c4bd05b5026e16583130591024e0c381908003007c000809b1019000600f945104b6012c1d6801f07f618240ef80930386099420c8e8f28a2096c16582c900020dfc1bc83d106120bdc09e80510b4e4d2a025c01f07f60994a0f89a326ba049c025961f245a4d049e4829a8097007c4d183fb04ca049c9ae81c30095049e00f935d28a2096c1d440b18aa20c8200fc01f10ae13cc4fd409987e20d22048c6d3059502062f4937a803f191c3ed80990f5e049c04080910276068c2108153003e07d43e08df51252052c51881370dfe18849508813102e2054403882b1082264403c95ad05aa21cc058822305760d620d1c3f1283904ee04c81270cce1ebc040809102a604dca4f887328be47e2062c7ff1d421d1a048c1270132007c0fa8a310382054c04081370dfe1ebc3e086470fb6031417f81a3084218142178929087602441c28667129203ac0768407041e40dc035887320c6508c05c83bd04c60ccc0d287590f7a04ec4da85b3151e156c01e8c98836b3c5411e90fc834b0fa43c983b904ee14da0d1c099018a049c00f81f50382054c04087af0f821bac43981a30122101c33341a3824e0204a158098826f049c04c87c1026e02043d787450e86068c0d2949f10e6502449587af01022ac41e389290346054c00f81f50dba02a40db81b50eb20ce40e9842107de1814408832c83a7191c3ed8dad0cba164a0dbc1531252068c3d78081293e21cc111801f03ea052c9119016836b191c3ed91450ffe03b20d2c127010252ec04c41a3a856020209bc1270132007c0fa8a310382054c04086470fb61ebc3a186dd0e8a1f043c98df50122031433380eb01da0fa417f95f100f2101c10788731066105412f40998f7a007c0fa812701021f0404c81370842068c04881531e3621cc20a83ef2b3e199c46782848347007c1ec8928826f026409380810f8204dc0d180c503de479ca2381b4826f02640d181270c8e1f6c04c87c107220694b2f8136834b049c52486fd075242a204cc7c10c8e1f6c0d284211b5a06dc04c86670cee0fb40e9824f0f41074ea5888ce836f191c07687da834b049c0d287c0836b204c10a81b52a4224a20dac01f12f506c6a6b8742834b0204157825313f5068e09386470fb602042218867036a144452486fd0e3642e2093c12727fa049c20986470fb6005c43981a30f5e0314926960d08421f044948c43100a478c00f82a88347007c323812703ea1f6c00b88731e361ef2093c7d1024e1ef20d0c7470e8a03ac076831309060d6c73285bf264d049e00f81f5083e0ae40408127134e06da093c623083e1f041f182b90f961014213948d10a61bfc8f387430dba07aa040c2b90c7e049c32387db0f821f441f18081084e214407591e3054d04ee410949c824f007c0fa40e5915a00249714081803e0a22011d137046e3cca00fc1270b2e039432387db0046215c00f87c1130e02046d68421034604ec0d0841723b6365c22183850f5e1cf42d885f912ee05240b88939065e33ac141864b00c206944008807132201e45be82b510fd06860d1801f143e0eac16f413b8346068409d41a38102007c32387db0c2a110a0d0c081024e191c3ed801f088616c42fc897702e2160449c832f05f904ee50f87cb03450206093859701ca007c3e08081088610841f7813b0b7206848ed85f9070a05243ee95d50505068632387db0f82020421083ef130e1dcc15c8a1f050e1f4209dc01f0886049c07286470fb6008c42b85c91b2253b484387cb05720cbc0d841278276049c32387db03a6068400f844312ee02cc06e85f902e2009419780ed12c214ac3ee413b824e074c0d080e5082e365c3d780c108421f043ac938715321f72093c6470fb6074c0d0801f01ca110c4bb80b301ba17e40b88025065e105c6cb87af018210843e089870276156c3ac91f7119e237409387bc83a7039400f86470fb63c6422141a18342007c1d541a38102108432382b90fb6261c3b9802310ae1f043a386dd054a) (ReplayFast.packedGroup 6 0x7ea1e0cce71cee355a186c30d095612447b1430d9ed212548d9429b861a0cbc07683c105364b8c1ad43c1849e4f52186c3c106190346205935101a21d121e0c54508950a6e0f782770e05078e44e8d48839b070c1e083d3039a0a6cb56402783c60ac40fd825f00ce09742148027025239746ab8b3b1026201c9878990804f0ac40fd825f04ba10a40f1843d0e0610c40138283029a407a013c1fb04ba10c4158825f0852078c21e82830e062e9c2208027083e1e3c3c18b710efe414a20fc1e300ce07ec12e82b104be10a45ad8e1b08262d8c1a489490b31078e0fd82b104ba107c0f14441856207ec12e870321921254785441f883e07ec12f84290e0643242188d591b8a2e5220fc441083e11441978443010511463da87031aae10c4857844589423bf2221ca6708c910f6033913501d510a611181fb03ea093c2e243d1895a2c4a146c3d101a310a439e80d1051a098493d832087db106c0b78982851b1cf406882fd08520a342e286dd02b2098c0f587af03fe0fb493340d181a25b6c21444219116137c152815281a30f440688283051b0a34210409f813e11fa210c1030e7a0c84457903c81a303441e887af085207ac39e828d08420bf436e815903fe01cc2bb442187a21cf414680d107031c0c17e40d1851a0f4439c873d0852098c0f587af05fa0e0406888af12560b3436d8a4081a307fc36e815905fa09842bb81890dba07fc93280d112560b3421e43818f5e07fc21481eb04c60f4439e86dd02b20a341c082fd00a21084921857688430f4439e828d262a0bf21c0c2a705f9034636894d92532034400588a8851b1b741e881590e7a10a413181eb0f5e07fc9e6838124f61a1c9938443051a097c130854b0a7a3a2414185ef0da21bec2ee808f15fe284c0848a4c87a30f4409b43ed8a7a002c21043d187da110c1e882fc87db0fb409b42a7838a0a9c0fb8051262a1074931857688530f441ad845b085249ea221c32f24cd10f65798c4f12e230e21e8c73d0d8d045639a843511fa0ac43d781ff0a3209dc12781150bde185c2328b6100120f4221ad29308c2118c327862d06b510ce27d86d8885f39440754429851223f426143fba3ea59c219fd03b0ace4532137ca6b0a0234ba078c5910d4609dc0b9401d84b60074157406d9df641ec11b9066803b096c0fd80f107f612cc23b93a902061cec036811f004a173c0d9855f02ce09bc01d801d178a06d6ab780c3036a17ca183c45710ee36da0dac249046609f49088f20818706d412482331e51007606182cd0e960072137c0ed158d01b612d81fb0e7603c435f83fb09661a9408183b707e209bc034833f025e06cc2c48307067201b219fc3fb0d4a03c435f810304b607ec39d826f00d20fc425983b7037606e42c48307067e01b6036831481e30fec35280f10d890c5614e831481e30fec02e825b0d02157c34184a701e23c4a1fdc2890206096c13b837d0b1651ac21493d308560cbc01e8ded1d120fea214c27704b60df42c584290d9209dc12d837d0b161a8c25c86c488571a041c7442984b605b41be83d88847290c54243d1849e0f4408a800b22d91086a6c85ee88131024250868c88133d0c2559184880f452411e8f5a835311d4add410384b607ec0818289035229e40d7c25b08b506a612d81b3037601dc81e81a905121a1c93d825b03f60df413b84b30e7a4cbc2c541a984b607ec22d81038e7a17a4081412f873a06bc1be81a904ee163423b811f066e04bc1d992a3076e1b241c7845b02060fc40368e89053a0fee7bb8a3480db028c03691d687e303b403580ea87db17a45db401f916a007a0b4c169003d0f761ee801e825304a400f43e98916007a1edc3db003d04b6096801e85170a2c00f43e7ad96007a08dc11b003d0f86356801e87b3265400f43d18bea007a1decc9d003d0be617c801e87730f9c00f434d869a007a0c5c18b003d09d613a801e816b02d400f43b79c66007a022c045003d0e361c6801e80cf019c00f43b38b56007a1c0c381003d0e6ea43801e872323dc00f438f8a26007a1c3cf81003d0df6584801e86eb2b5400f43719546007a088c111003d0dbe7e5801e86cf277c00f4363870e007a1b0c6e1003d0d7e4d0801e86bb1a5400f435989e2007a1aac3b3003d0d263c2801e8687268c00f43338bf6007a196c7f7003d0cae349801e864729fc00f430b9ef2007a184cc29003d0bfe498801e85ef261400f41f983f2007a17ad529003d0046008801e85c319bc00f42dfa83e007a16dcee5003d0b566cc801e8577288400f42b9a98a007a15ad4bf003d0ac6a06801e855f234400f42a9a872007a153d2ed003d0a7e469801e851b231c00f4289a6be007a143d2c7003d0a163b6801e84ef189400f42638c62007a130c5af003d097e2de801e84bb16ec00f425b8b6e007a129c5b5003d093e303801e8453170400f42238c4e007a107c7c5003d07ee31e801e83eb18ec00f41ef8c6e007a0f5c633003d07a6304801e83c713bc66b41d3803e10cc5a840738da201ca0dbc31301d506969a2855105990676352926506960b320cac01f0c0e46920aec925003d054e6b7877f198902261238a6b146a0b9c0448a0e828747fc49e40f79ff2092477140db8762036a049c5ef0a8203da029c01f03fe1ebc008404b8b422692000c01f0c120fec215801f0096)) (q (ReplayFast.packedGroup 6 0x194434084cb035a12e2003c029018e05ac42f806b0bda1f4c065805102b21694236865b0c9e196435186a10996026475681a10d8e06a40d6821309ce001c234813305062c2c1c58c3e835b014c13181eb0516094c11495b1079e556a0d4c1a127fa07ec013835f070e12dc14595b115f213b438280e70e46134c18e90508343083c3a140998b4a0fcc14a85e907a60a7c10784390d7a014c1d083c514e656c404c415987e6369c0ac81a104b217a41e9829f041e10e42098035075106860ac86a307e606841e683c727260e0c1a486c7005606a40d681c9039630fc81787631e2608cc19f41cba26245ec119915483930c7439187331e7a55b489e41ad8186066c8bb415982b20f1c9c983490d8e1b0c015932282b306b41f982590dba19f40ac86f300d20f4c14f9333075208a436241ad87e609a412c86ef26f50686350927c805305ac1f980b5082a00a4132957d03424c44aff41a184ca1054ae093110f6505ae1f98717016a0994b25829923e2369a02fc05f0342160408e405f8342096c0b5805e834f592c23141a1832e06b402981170af641aa0cbc0530b8903261b280c882eb53fc51a416b822e04660298510822f5b6c17e40cf9426033c540405380a6097c12e805f022d01c61d68070822f097408c8efb0bce0974029826114765b0408b405f80c2017c502411d9e02124c77e411984be0974029826114760a0c03088fd022f10c477e40f7881603dc24a8f6e81ef124c20540ef844607d2029c25d004e0a34029841f049e03b4077853d24ea0cbc2328651039a47b42f740ef84ba0984381825d0127155c2c7408d8e8a02343a1406d8da21bea031c2dd05ce2ec201ac03504be08a4288825b0d8e0e0201ac25f0452144401a825b00c603ac19081a127ce0a343a04063885e163a01ac2290912096c3818444805708a401a82830056094c12e80ed01d601b40318141007208140f481290b4a01bc0ed80930e66418c0e48237029a40e445d87232081024e114825d028201bc2a784490392053482182492069018e0368229006a0a0c015825304ba03340778063110e024c01680f681270a0c12486fd01261124aef907081ef3fec25b95df1ffa094483140ef845200ac07783ad00961ccc84440ef80da03b4075806b04520a0c015825309f21ccc9e38181002e17b2036c229006a0a0c015825304ba01b407b811705be1ccc226937d01dd045e1d6804b0e663cc2036c0eb01da08a401a82830056094c12e8141007208140e181e902521694037806d0a9e11240e4814d1dd901b639987310e46363c7a0806d1e7903de03188871da903be76c8f390e5a221a049c8870dfa112406f900880db098c36a809280c703340e5812905be16943dd81ce806b08a401a806301d601b425b87470e82083c45d83ad1cf101b6031871f005608a4066802d00da0a7c025909c80db03ac07683ad041e1d0c3a388bb2bf601b2031c71f0056097411480cd01da03ac14580630316083c14f86fd0e8e0ea4afd96bd096e0cf42098439249a21ac07b80ef1eb103de06689530f3603bc76e889303f903be269830708de3b5a04ac6fd009601bc7748f4b029a43b2031c063045201c60258ef880c708a41d640359dee00d4114825d028242ac6af80eb01da07544808071041e1c7c01580cd00c612dc1d6804b005a4562031c035045209740a090ab1abe03ac07681d5120201c4131803904a607a40e1874106261b541ae809320c6094474040358e3e00ac06680351db200b47fd84b1096e3ff4128835d20c500d638f802b019a018c3a384b7006a00b48454035819a3ccc2698675006a0472031cef70516083c11481970cf500ae849825d045200ac0a090ab1abe03ac04a80630666032c033821080c700ac04a80630f910256114825d21560504076890103aa03ac6af8071041e045a038c5a500221d0c19980cb00e20b1c938402b851603b401580ef012a1f2410840ef812a094c12e822900c603bc16f80eb15f201ac0c090bb0149025604a820f05be1d1c075833d09d1025611480f6805708a401d8095005603de1d681748057094c066820f0e861d1c0758313005603da04ac097012a094c12e8229023203bc0b5411984ba1bf4129822902324044224921305ca15540b5c48115f104662d4888705de069a08bc3ad00964292031c25d0dfa08a4141825301da3c0c07790e3089243b408b81752126018c12b90d6822f03ac0768e2903d6098c01c814125a604a40a68e01207e024c39486d520b103be37e82f7018213e40f340639e0603ac07682292bf60ea400b96bd018655b489d402b9e060404015828321262be40ba9307009308f4840402ba186012401581010852062411480ed07e206cc03184b901d601343f48681007a00943fd846902d619ac077815f0a4e1e3c99c8119022e43940228311039615d455c44298852125478144298852430a22cc29d072628d2228c49d031d10a632f842888871d0c363444181d629aa214c429088238a485a843d887a23f2220ceb91d521a0447d442988523d5c35a927524ca38b2214d0b5088223f42148581279a2be2220d0b5095e10a447e82771d6e38a48bf85430fa910a647e84af08523adc714843d84ee220412785190bde185c232800b00121292214c283068b097c12d8344883f098c013440ba36a12b47b143d3841e) (q (ReplayFast.packedGroup 6 0x7c08d80ab00060d649bc407f81c6007400f811b0156000c1ac871f174e186c2028ae1128e2e9403f86052b1e0814a61827327ca562442895030ef61ddc33988dd167a1eaa03fcae1174a2d44302820500fd038e05582f3000501e62018f0c803b01e400f835f0f5e0d9c2f8801d05521e3c08d80ab00060d6411481bb020203f419282f5006218bc55c80e324ed03f60558e89000501e600f835f0f5e007415480ab000603f408d83850f1e0d64744803100f218bc0a98ab91d262642055c01f0236007451d838d01560aa41b38169074902ae00f801d023628ec1c6812901560e742ba8ce68157007c00e811b147603b403c838d070a04a45ca80ab1a762cec1e085ff12fe339a055c01d003e046c51d822906fa03ac28b838d074a03b41f881fb0252093c6ff8133012e06cc2ac933912e6476439e8a028007007c114811b003a000c0fd80eb071a03b43d780a9070a01e4082815f05720e7408f836703de183c0e8880510a2233c05588e111c61f7c0bb8b910a2a2b844a38b71174a06fc30291f7138a555c3ae875b0a5e044c08384c5098e055a0bbc01d003e046c11481fb0f5e0e341c2810502be0ae41ce80eb0152074442880ab11ce20640bb40ab8b5a02ac55c8cfb19f102ae0e7950b168e02ac58641d1a3c623742d681779cfa08547218c9a823f007c114800301d60e34082815f057207ec1be80ed07e2046c00e83b902d208d404b924100a2009408f81770ba1073e3c78153006105de001810502be007c114838d073a07ec00e83b904f205a6076822907e20c243fe8163865e53c20afc01f02360e341d282a9045203ac0fd801d077208a41f8885f0196184c23694cf04120512082c01f045207ec3d7837506fa03b41f8838d01d6046c00e824f06e205a46ff8097020a1afc35e873b05d2058c1d2817702be33dc64c8cf90313335c5bb82031841058e12781330ecd041600f80eb01da00747e6855100a20e5c3ff8a0280072a040e783e315061ed45358601020a08bc8f387a10dba1e7c3ac801d00f6201c0b18793080a07046d29559003e08a40c48a1314b2000c0e88a4100f2106413293ab053a58648ff9383149a0c5c106422f8f6a5564202861b07c6238440988530f521eac10a88612b1e109c52c8775055a05249c18ebb148108462688642820b2a0c0e7801f0236007408282a9144904163da84050c360f8c535860100f60ec4082947b11c223a48f387e50f3e1e8444b84250dba28d416e8a2504460a148ff83571481073e00f811b14bd021614e808483530a749d58da682cf4d8c3a2405d94d628d4374830f142a289c67b860312fd007e00f829b0865007e01a801d00ba023c02e801d00f6284c12f8a710bfe29dc28a81670b2e007c1548a5f144a06a43d78a811506151c526839d01260c0c227857b037a136c1dd93f710f906a612f81671f3e024a02ec05d1d1105ce0d4803082cf00740e7409f841e1d1202ec05d013e06241a68093013e0074b60409f813e01741a284d4813f0bf402e825f27a9017602e844b157a0d6a02ec01d053601ec14d809e803b096c00e829b03920172042c31b14690176108801d00ba096c14d8167142605cc11b87af15022a0c0428361144905ce93a92931b9a118c230927b085200243278697120647fc117823882cf007410882370486118432784630012002c9ea805d04b60a6c13b926f02e6059c90a8e8c848700743d781ff0422017412d8277049e0bec21e83e705fe1b2421f8586846f0ac400e821108c2193c231800924de007402e821108c21b2412d827484572e945a28d352a022a02108c01d04b606bc22593c5003a017415083b2840b1ed45d341d787de02b42fe8793038210446d195a92a02204c3858707100e479c6d2879f0eb60c020a1cd27025f175c27a8388820b4afc52f401d845209dc144837d025e06e40b6801d08b64f4c081c98f04850076114812f037606e4079837d05f20ad42ec83750512040c1db82770236007437e81d7020904be144822904220ecc09782a9040a1b2422d8a1108d104be114828904220f6ca1d81fb025e0df413b858d07661dd41c282b50be217643d7837502060edc08d871f020a01e40eb961d019a03ac0548143242643b44bf8dc1081e2d120a1cf0721c6425c01690b909664f4c86d824b20e1041607681431d1a592c0824143a3fe29ac0a184d71f090846144822902da081422d93d300ee280a102c11b003a0e920fec22b0e89079e3c786a90f161d4c1bc41db8452096c0e7c3452d8213520e6c1e90655072e0f4820f0735071e0e3826e83930edc03d41c789e613d453e411d823a125425690c0835b3d6c25691ac835326c480c414b838e32dc0a58b92825304a451d416b88360fb40fb4159882e0602067d5f3251a0e841fd4099819e2a0a014c0eb000f05ac03580290196014406385a50fa617b442f807907e605649fe800701321b7433e829526f61b141e9820f0872046c1298053081a1e3c8a28759006218bcaae81531aad02660038029018e05ac42f806b0bda1f4c065805102b24ff42d2846d00f202a41f98ead01320f4c14f820f0872068402983a103620ff451f857d081a0a0c328833915f21b1412981ad006206a45ca41ad806218bc0d486211aae3b840f641a9869e054c814879b205902669fe937d0d8e1b0c76581a90ca6) (ReplayFast.packedGroup 6 0xdc411181c50082044416d83bb07960eac2f7969b0a464c32040c11901ca0cac087898701d603b405b808112720a8c01d83970256543c0da411981ca0cac09687c901dd043e08c810e825b010416d93fd01ba060a08cc0eb016e210a087c0ef01ca0cac37c873d2a4e03ac9a2812b127104266ca84dc820b010414140ff82020d6a07bc327066e03fa072c0f701ca024a07bc54509aa039608c829a810b0bac042918c81ab01041d683a9082610e41f986f8806b00d406a84ad093e3d6c35a80f701ca15ec932844681cb0ac423e40d5806a12b435a80f70d66127c7ad9275088d00d606c80351ede0354352842d00a64a4a06ac0351ede1b1c0828f63069600d47b786c701aa1cdc7b884e51da1035601a8f6f0d8e04147b180e51eb610a4269810927ce03542204109806a110c7b7410588d602ec082842c806b042401a842d094249942039162806b036401a8283205a0364982856a8213128406c8035035a0a0c9e683d081b30c3406c80e5021212a42558f6e82130c3406c80e502f63da2082c2b1252500860108282813b00e4b5a809c81cb4a4c15880e4818b160415340298f5e009c096810502120e143d7843b04aa0f041b2804b07320c0c66f8cf719f200a409886bd021e2ddc4c38127124e08b40068dd310860314076410f8c3617f428a843b03820a4c58c8b1517b20fe44ff8759021d04c621d8cdf19ee33e418187450e8e04c45bb829316322c542c98e028263049c0db812a825b0e143d78688820b1ebc08283850d110416082825309de00a205dc0bb086228ea071c2c50fa502ee00180e3021101e60828079174a074c1e98b77025a2e9c05d8b8c80f32e941e98b7700062a5403c812d13962e441278ba711fe214c1be853a825b0f4c5bb800307322a52038c04b00e2016c40d411f823e092427b4127844605aa08fcf1104663c8a08bc2470711040e8f7923081e70e6458b40338066577c9cc8d9481c7014c14d40db859a106416583cd04d6485448240d1910e2b5a060c36b02b20eaa04fc5031e99023601a819680f708741ad406981460294033803d098208b201bc07b0053175c3d78029006e027c535808d00d1027e01380e2811b027c45d874700420a0c73887ff1d1101a6075808c806f00a42eb80370f5e105c6cb80210182088c1918141050611bc76a80290f5e00dc11183230bae105c6cb86fd08760b6c983835527ea242c35f86bd057617540fd8969070e0084aba8dbd0eae01a436580c102820a0c23792fb0e3e0f845358457005621d498880d10e92199469a89ab1a3a1d7445340d198c23ffa01bc0290bae008414187af01a229ac1e9818b01d6094cb5e80ed01b649342d2812908263a8489a878f006e057c8228c611ddd036e2eb802907a6094c3d780270042036c14140d18bae033406886da81b734d45958d1d1a6e2e341498d2281a33a24035964b000e0282046c6db14d500a63d7808d00523e7c15880e502cd00a604685d70f5e00a453580d10d4a5b04939834b03964a6a068c09f03fa072c06d402980420f4c01380290b8a2edc23d80d0811b175c01087af08660f4c0c580270b8a3e7c1cd82770baa00a4836809f022e5502014c0f326220234b05802881e700840c581a103621a8454b40dba7ce4a6c9a8407b9a5e34dc3d88d34808740640c9908e8083010401ac00304521b1c114803480830084099403583b60472010c021006a00841148003026d008603d804300820084067d5df14050206197893880430084020855106b501ee1d0811e8087116c020c00300820e7c1b481c68083033c00186c7008201ec0fd8021010203cc0f4824f2482139c197803d00860a7406d40f38082000c36380cf03de088c27380f302a603b4014832f014a219c92040f380060fc40e340cf8006010499186c680f71a8c0108003063e1b0a020c0410966033c010807b025a03aa067c6a50042033c25181b8819f01040108ae5008212cc00180cf06161a941d080210366597492940db8976036a020c0030d8d008602080030d8e0a24020800304b636440a981fb071a03b407587af070a0e841cf878d0a2e1dbc014890b1e261124010865517de30145e6852f09f901060798041074206bcaef839f04b609dc1b7837d0dfa0f7408191ff0471040e12d835b076e06bc6c8829b07e203b4075832f08ee029405a80ca81e703340a9404182ae04c412d81b902da06ec1b481c901e609dc0a28041007e049c2c281028263096c0dc816d037604c428c8277131e06546e941578742096c08fd5c1023d054e00181c6823f0e841b48153023e055a0afccab0efe34da0abc0030e320b543a58fbc82a7000c0cd413380060aba08fd579018d046e68c8b2f116634f206dc20f01b5045692b82cf29ea0efc05081d88227116c08a835a8213171414d4107aa4a04242b641058f5e07ea080ce6504ba4c9a07ec0a52d5a4a0a071c20f070e1d1c0f280ec81a7000c14140abaa4e3c943c5408589ca3f4203fc2530aa1007e74693d301c2021200ec3290281000e03f801d003e046c055800306b22ddc67c8b15082233dc0698e9119ad034e00f811b003a2ddc0558003100a478c0698e46815b13d45c6407f803e046c055800306b203f4b3580ad0f6a01fc201801d019a08aa056c07f0156000c07180ad153d03f6055800300fe03f4a54880481fb)))) (q (q (ReplayFast.packedGroup 6 0x1cf439b923103f60b2c14581dd00520eb401c83e9014900b600a80eb004a00ac00680ed00d6032c0038a6900460394020802d051600bc01d873706ca1c04270909e80770054015867d2a7200ac7138014805f005401580eb004a0034076806b019600bc003c67d001a0104033818b000e105491b80910de900b6075800d01da01ac06580e5008253c47328283008a23c41d18186805740f4012c0ed002a0394012802b04a60404058402b81da03941ad845b1d4e1544343838e804b009400a867d2a69009635380150cfa133c07680eb00d600343e982c3057a038c027802301ca1cf40fd828b096a00a401c802524e2075414b80a4805313b4270808a804703b4075806b002a003407280411a26005c129828b0202060401184c101c60db42a8832126f61cf42cd8029213e13848534023802a03b400b810101ca094c075806b001a17b46898023036e4c441904023801a01040c0841909020b2c91883bf034603f200bc0eb01da01ac00685ed1a2607ec00b8289031e399403b845b0e7a4c4408186f8802f07ec07580ed00d600342f6804d1a2601040c080170832063c03b87c9079248c439e807a802b0054011802b1dfe433406f90b1065e03b4075806b001a010412490690d1e0e3c016804d0bda06040bf8419006500b60118213002a008c0158eff219a037c858868f00820a0c9e48186802b00ac0118105002a2ba40168193030e00ec1ad93cb0492405201dc015020a00b40c9802b204a037c80e80e50966095c811402d81da0414011801515d200e4075806b005600340208f031dce1ccc4e68ef9005a0144065802501ea00ec13b8289072202940a0833723b100ee028800d072e4d1492a8905029500b60828023002a3b9c4e68ef900563c0c39980ed15d203ac035837d03f600341ad8efd07b24f2c2b38ef309c209f4585873b11be038c38c814b17ea3db46f04015820a03ac01181fb00e601340168199002a0cbc01d835b1dfa13842158f0507924df200ac105004601cc07680eb1a2645fc016819900561ccc02681fb0f5e0df400680e529e2005477d83bd04ee34bc2968391041e0f5c03c403b820a008c039807701ca12cc81e402d81d603b401180771a2600ac76a823d1fc100ae011908f01d603b477b8105008606646898fe2804703b40728023001a00b419780eb00d600ac81e87d3009e0b0c15e8c9907d200cc8eb80a4805b008c07282530642154481e402381ca12d425b80232b4e00ec01690e109c2430a01dd0af09c242da016c0cd01be21e4016402381ca03ac076806b096e0a2c00680cd01c600ec0118f031df63bd477b86750e66115c18388751de649240a88453021a3b549e5823b1df1008e07280eb01da01ac00680e3096e012401180eb01da01ac00680e3019a037c016956f0e3e1a0c954403b81ca12dc00a803b00930124849403b89a6008e845823d20f5005678184d31df5003e785909b217a037c873400d930e003c20b800d0e3203941e9820f2c121b3c6cb802a801b003c16a80b301ba005403780e5007603b40118075001a025c041825303d604b421d80690056035404084e100c5020e007898707a6066a03ac00f01da0b54059841700de261c0528349033500ee00780dd05b6261c84a8023010621a4a87906a804703b416a80b301ba105c16d806f01ca0dc40e2803b27a61ffc1ff80a529e200ac743921e801f00544c3807503d603ac07680ef001e049c01d809700461be4a9380810d9e4c6403184e1212a020e041823d049243fa041cf1704663caa031c11f2119008e00a807503d603b40078127012e00ec19780ef01ca261c015808329c20db401180c32125008e48589530f3600dc67b806309a6008c831408380ea0394015800f002a17640e28371130e07ac07680eb016603bc0f88d13024e00ec04b80b71c0e0cbc1298041050659c419a9345064256dc3b486610362020c2cd40b7877e09c4b3e82d72b2d003e00a807503d603ac07680ef1a2607c405b80b301ca094c2ec804100de261c1b881c505a2060c07c80fb00560fdc007810f051e1c6404191172ce203da087c7430dae06c207dd39326a503be020811108360eac07740f7846249dc84d82ab21d503be088841b01d602a44c3804106ca04847d9823d211102060728253096212d4241407580820a0c040807501a300bc1b286e680eb01d4040c0e5124e049ca79816280eb0104141802f00e703ac28480ec805f01041d54015850e0394039802b021e0a1c072807300561b74020806f06e2050407787af06560a0c4c3800d002a049c03a820f005e0e9c1ca80810de211a43c78031213a3f9431784210216046a040c0ef050e0394015873d024e261ca93821f0462280a03ac28701ca0cac006812700e600ac037837101de19e43c7804101ca0dc40a087c909f20344224831d202501ce077806f04460714040801b001a0c1407680a507ee01cc03a87c9082e476c17b920d104e3a1c99b94771d5901d60398081001a006c03780ed014a0fdc09380ef0082083c03a815b0756544c08c407580de088c0e28ead0bde03ec08c40738102003400d806f01da02941fb80eb024e0c14072832b00820a0c1b88223038a17942f5807309961b54133807523ae194432c9437082e07c407b934506ca1c0485284e11e8a456c06f918282330034093830501ca) (ReplayFast.packedGroup 6 0x1401081cd27860b8c3c5831f005a00ac00f80030506070c000804b043202ac3a1806925ae0b1415f8e8f00ea07548484075800e01d203cc0072d3a01d6746817480d3001c03781e90042000c553817f25aa0ddc17695b880b327cc4de403d82fe4b54adc402b80421064016402980060a0c037902d029a02b4015401f800a07ec0038021039a00b4112801f000a4f0c0f481c30006014c01489bd03ce0eb403e83f913f900a6003800500120f7c01081cd005a0894009806f0386000c55386b905da1afc3d39225274e3a341c48952803f001c0108005278600240e68a3b00060a0c037807b003e0eac1b2878f02763aac03484cd04ca1e4200fc00703d2089403e82ca800b001c0e68a3b00060a0c037802100f2013426e835b08321cf439d807b003e4904002822500b2587cb1b8028803f001cb25803d08ba007a002c007004201bc0e68079009a10641ad873b00f61cf426e8003050649040408115000a4abc00a80748103000c1418021056e04e4092826b0002264c014407b800e000c5538481179e4b5408a4079800e073403781e90042000c029802d00f601e424088ab010200042384081800e07a403e81c307f20d8c24792b925aa5a9441785830d7101ee003802103d201f40e18003075a0fe41b1813502462eac0ef80191c421e442718dc880f3001c010802d083207a403e81c3000601e402583f9276239ccabf92b880f3000c141806f00ef001c51d901b1df2053402d802a805b001c51d8003050601bc016404d800e000c02640758a3a0eb2039d17d09c245a2038c007048e01ae51a82e714bd01a600183ab06ca0212033c08d0042000c1d583ad2436323c8d74065800e28ec001802c80c7001c001828314d601141c4899a80c3001c00183ad00a6025402fc05b0711013e0038190809b0eac1b2813c806b3cd42708f3c8043001c026803500420e22026c02100060a0c02d81471ded008600380350f5e008403783550576105c051824f1b2e1bf404c81550083021c9588f96806b0084037803506aa0aec1078417049e365c00386fd0146083c04c8155010e4ac47cc403580060a0c01a80410042051c0378885000e17dc0df8dbb073259ac42888530ce2201ca7e8c310802080468e8d371a6a382c19686cd14750106010803500de2c545798b4502fa2d1a01ac007004201bc0208035008a013c0298253009a28ec0a4814f00be284c0038a45139629c202fc0070446294a027c041008a0084037800714be284c5418a81148a272c47f82a50a6a29c4429824f065a28ec535861b0421013602985970042010403780488087014c2cb806f00860524024c045008f001c52f8a131cf629c2022c0070f99010e003822303ee106c0474035800e0084020806f0446000c0ff803500860114029808d03d607dca7980c5078a0eec1d58365097e06f440d4045800e010c0228047147602ec2d180612d823d72023c0030042012499483ab06ca011c204404980060084b5e8049009a0d94078931d081101361bf85cb0f12168498d84088093000c1d583ad0836477c3c4931b06961372022c04300420114a79800301a10116003835b1476168c0309363262a3d9c2728ece8087001c0108043008a28ec05d85a300c24fbc7ae40458042010c001806f044605e41d58365008a1022023c73b263a0212022c00305c2114416c4043800e000c0378053011a160402f94f302e20eac1b284bf10364adc2bd833a806b000c06c8035011a05e41d583650a6101060038003140900ee003812e8063075c68e4021800e00c401d80210082083c21d80c7000628ec02183f50872104c060808f24ee1e0c0574043841e014c00186db000e023c70d81410d8100ee003804104a610ca018c031000e2d543108041018e000c141803b0866094c1f28a3b03da478c42886db000e2d541c4842301e61a2c48e81888083001c06381fb00821cec39e803900763ef47dd84330c5212cc76280df1f6901060188007018e1d2c7dc82571d8900ee003874a80733ec427290948063001c30f402f800e01c2016c00707560d943c78181013e016c09d402b800e2892014c00700a6000c28e83ad135e1684012d4ff099a28d200ac03d29cd003620c925324aa10dc1e68904800f0054012800d000e03ac7828f0114d2566200ac025000e00549888f00804b005435a802501da03fc19040278c5243142718fbc804b00342a8823f000e3bda011c0652129003600a80e504a60e1c144800d0e7a058200bd69f24a20b2a006c0e504a609dc1c88289002a0034020802301d6005c20682128047039412980150df202d41574007802a0034072804101d603b40358023004a00ac33e800704ee094c1c382890722084c0ad873d1ab610349a082072461001e015802301d6005400680e5008229a400380b9008e00b439e81fb004e0a2c014840d0b4a04a40558031005e43142b79026805f00ac0758a69004603940168041002a1cf401380070172011c0fd828b0052003420685a5015604a40b9802509c208f483e402d805603ac00380b9004629a4016802b01d6005400380b9008e009484a823d210500b60208283001a039c18c4007805603ac5348015004a00b400380eb001a03b403580cb1192106433e961f059609b437b400781d60034076806b0196106400a80250056001c01180e50082)) (q (ReplayFast.packedGroup 6 0x240108015002e00141ad832100a60a2c00c8225044e006c9d8831f2496007429483d520d500761e783d5068d006e00b8021003208940078013001600141908419000605fc019906a8033003c009800b002e00141ad8053002a0c0c01084190002000c96b837b0902029c18f924b2d09005e001801300ca2daa00ac00b0026003c00a835b08b600142af80ce802b002c00080030012014c017828a8017001c00583850002004c3d7801514d628d402e8017142608843054017800e01aa005c00700060eb41d58021111e0074902800b00360062009c0070012000401080030446367c06982850292004c0228017075653cc51d80e1008d005e0038001004207e417a800904460a14009800301a6011401180a314d6367c00b82911cb6063c1298042802f007c01283c3077e00840fc82f50012088c142801301a6011401180bd1b3e10740e2800f0e72549c0368f2505963aac00b824502de3abc29281eb0bdd007e0038025077e00040048223050a000c0698013008a206c01081f905ea008c0518a6b1b3e107400786530c9e009c148873905963aac00b801f0641009600380010012088c142800301a6004c022881b004207e417a8023014629ac6cf80250ca6193c01382910e72164c2e340279b2a396cb418346804b001c000800904460a1400180d30026011440d802103f20bd40118d9f001e0084012826d0582536a012c021083a071400780031d0a195c3b4874105961fcc00b83728047001c01080bd083a0714000800304ca007440d8de707ee123474287692ac9007601080030039004e01082f5017a07140018015002600761d581650759004e01080150356034c0e2800300263ab401140138042005413281ab05ea02f411180d31b3e10740e280030e7249ac9188017086e004c0f5801d0a160f0c011c0e92111007611183651cea243200bc00904a605e42af8012802b001c00084ba80270d6c007c0150042005c20e873b001e00742af9231000600241b283ab002629a425a866901a6061401f8024802f001c00a873d001e004c028800909661afc010964b258206a410d8016803b003c00994f314d10056007801314d20e1c0044013800e002400784b3096a000401081fb0e761cf416686db14d6015c3958b7d24ae028a007c0070012005425b8013004e1cdc39d86db0712003a009c0070012004c001801500020a2c1298065096e014c35f86bd099e0084b2592af154e04fc58283cf240a086c96e80170076158a00bc73d0629005600380010026002435f802103f61cec00a80272c964abc26e838f05e2264c20c804c802b001c000801303f61cf439d8021002a18a401c845501123e0a00ac00703f61cf439d80212c96137474481a921d200b2009c0090d7e1af426780010042000c0e28013003a1cec39e801507560eb490280170212008c01684f517ca00ac1c9402d800e28d422c802b89c20a040158fa504fa3e3a015c27f04f644ba011c0072b16137200bc009003a1cec00b4015803a1cec0048015002f094c14580430356008a00ac0010026008405f801500060a0c00b801d0e7a071426e8941053a00947448044802b001cb0e801509b9005e00e873b0042107400486bf0d7a48c416581090416005c012c0070e7a00040518024802f0084001804b06ca1d3c00b401d8026008401582c5003a001c0a1401d800e00b400486bf004200ac39b801305820b141118323083a071435e84cf0002000c1d6801d06622eac3d98335022e0e2412a805b03f612dc4858f3b0a66078c670402d804200ac00982c1058a10740e28003005a0eb41988952805b0084009802b058a349a015c1fb0012165c015822306460084000828b1b3e052403981ab009100ae0038003071209540d5805b006900a61c2818d0095004e17a8020801b000c1d686fd009d00260048113001207ec1be80210e76067426e931b0d461a9c0ae800d04460b8421a400d800e008406d804c8013001c010808d0012004c0068093023a592c98d87131bdd004e004808d000653cc1d580c88013023413b80210b02367c001808d0b0223149328053004200a4009800900a2019c47583652aaa4c742b44029800e49cc58381a709a9003608e842b0125000600380010865001600380210832000c2a88005154e0d4416983ea800b15440108419000626f496b86af05c500060f48001065600b2000c02103d2000400680050656007e2a89255253a13fa006c00500020084001805508f2015c23b81a5005a10640f389bc800b001c00081e90042000c1d58419000a015c23b807d0135001600183ab075a0fe4010800100de07a4195841900520032000c02100060734002802b003e00b400083ad00b20fe49e181e9056614740058ac907be00f42674059800e000c00083ad07f2001401081cd005600b40f4801f00de4b0445f93c329ea2b2426786df007b1afc1904029800e07a4553848102fe4b541b682c90036078413280a08003001c010800527860734016802b003e01bc001806900b201d4000804b0052167c553848100f605fc10b87112d3a01e406b86fb0d0e018a014c0070042000c015802d00de016403a8001147607a401e800300960a0c2b28061005101d603781c307f24f0496a86b706824f5a034c021000a4f0c0e6802d063e4cd417184cf00d20fe44a18fc680d3) (q (ReplayFast.packedGroup 4 0xd0c38f84f5015a34dc69a80311655000e000820f0005001600380988007014c0fd4001802600240018005075a0eac01084190016003c00081f50bb6004400680070146045c0448f888027000c00283ad07560c0c01084190bc2178c90180710016003601d909a800b001c0098003000a01145024005800600840008009000a107400582230646003c0e2800d0022004c1b280d30732016c67b8b1517b2337c33187f52a92042c054880903e64ca44018149076a067a009c0070006004c00a805f04a900560108009001e002c00281c5083a0034008824d0482365422d807f0641004e0058013000e0e247a7401383563cc2008cde7278622841a9400d800e034c00180090096002c00282230646000400684730356016c798400d80060024025800b000a088c191800102823b6c069805b0019001600580090002000c0fd805305160014025853902823f9408383ae800b001c00080030012002c0fd828b00a60e1c0028aa70902029c2cd86db0711001600880030012002c0fd828b070e003c01080652122106400293b1290600a419086b1266a0072008c0070002000c004800b03f60a2c0298011070e003c0108065000a0c8429492b7240a4abc03b809d1d1a0112005c00f0012002c00982530512116c9e9906a8027002c0018013001e) (ReplayFast.packedGroup 1 0x8007038d0006001802100020d0c0024003800e00840008343041e000c0048355293e028c0aa86fd0081002600484f5006d002600180010042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34237 : (runProg 6 (evenMask 217) (s34237,get4 s34237 0) p34237).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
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
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h40 h60 h68 h80 h84 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34237 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,Z7241,(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4744,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2337 45),Z6276,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z262,Z3710,(R (R Z7418 u16 16) u80 80),Z262⟩,⟨Z1114,(R (R (R Z4901 u60 60) u124 124) u126 126),Z1114,Z1114⟩,⟨(R Z1814 u103 103),(R Z5645 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2551 113),(R Z6472 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z459,(R Z4042 u126 126),Z7498,Z459⟩,⟨Z1278,(R (R Z5124 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u40 (R u39 Z2040 39) 40),Z5769,(R u40 (R u39 Z2040 39) 40),(R u40 (R u39 Z2040 39) 40)⟩,⟨(R u39 Z2795 39),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u39 Z2795 39),(R u39 Z2795 39)⟩⟩,⟨⟨Z561,Z4531,(R Z7687 u88 88),Z561⟩,⟨Z1411,(R (R Z5274 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2224,(R (R (R Z5970 u16 16) u68 68) u80 80),Z2224,Z2224⟩,⟨Z3019,(R (R Z6941 u16 16) u80 80),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3528,(R (R Z7300 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z936,Z4779,Z936,Z936⟩,⟨Z1624,(R (R Z5539 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R (R Z7437 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1146,(R (R Z4976 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u40 Z1831 40),(R (R Z5669 u60 60) u124 124),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2602 113),Z6530,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z489,Z4139,Z7534,Z489⟩,⟨Z1329,(R Z5156 u127 127),Z1329,Z1329⟩,⟨(R u109 Z2122 109),(R (R Z5801 u102 102) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2841,(R Z6808 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R Z588 u16 16),(R Z4594 u102 102),Z7731,(R Z588 u16 16)⟩,⟨Z1451,(R Z5308 u126 126),Z1451,Z1451⟩,⟨Z2249,(R Z6006 u68 68),Z2249,Z2249⟩,⟨Z3182,Z7004,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,(R Z7339 u88 88),(R u65 Z70 65)⟩,⟨(R u20 Z997 20),(R (R Z4823 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5574 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),(R Z6356 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z347,Z3847,(R (R Z7455 u16 16) u80 80),Z347⟩,⟨Z1190,(R (R Z5018 u60 60) u124 124),Z1190,Z1190⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5701 u127 127),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2675 u124 124),Z6701,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z508,(R Z4218 u102 102),(R Z7576 u88 88),Z508⟩,⟨Z1354,(R Z5186 u127 127),Z1354,Z1354⟩,⟨Z2166,(R (R Z5844 u60 60) u124 124),Z2166,Z2166⟩,⟨(R (R Z2889 u88 88) u104 104),(R (R Z6828 u68 68) u88 88),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4662 u60 60) u124 124),Z7833,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R Z5442 u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2286,Z6078,Z2286,Z2286⟩,⟨Z3280,(R (R Z7080 u16 16) u80 80),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3635,(R (R Z7398 u16 16) u80 80),(R u20 Z161 20)⟩,⟨(R u29 Z1044 29),(R Z4858 u127 127),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1759 u102 102),Z5610,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2515 113),Z6414,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3882,(R (R Z7479 u16 16) u80 80),(R Z374 u16 16)⟩,⟨(R u20 Z1208 20),(R (R Z5070 u60 60) u124 124),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R u39 Z1983 39) 40),(R Z5736 u126 126),(R u40 (R u39 Z1983 39) 40),(R u40 (R u39 Z1983 39) 40)⟩,⟨Z2743,(R Z6757 u68 68),Z2743,Z2743⟩⟩,⟨⟨Z542,(R (R Z4411 u60 60) u124 124),(R Z7645 u88 88),Z542⟩,⟨Z1385,Z5242,Z1385,Z1385⟩,⟨Z2189,(R Z5865 u127 127),Z2189,Z2189⟩,⟨Z2965,(R Z6853 u68 68),Z2965,Z2965⟩⟩,⟨⟨Z722,(R (R Z4711 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1503 29),(R Z5475 u102 102),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2320 109),Z6154,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R (R Z7189 u16 16) u80 80),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3454,Z7254,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4753,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1565 29),(R (R Z5508 u126 126) u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z267,Z3719,(R (R (R Z7423 u16 16) u80 80) u88 88),Z267⟩,⟨Z1119,Z4911,Z1119,Z1119⟩,⟨(R u40 Z1819 40),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2555 113),(R Z6482 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z471,Z4054,(R Z7503 u88 88),Z471⟩,⟨(R u93 Z1292 93),Z5132,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u40 Z2044 40),Z5779,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2802,(R (R (R Z6791 u16 16) u68 68) u80 80),Z2802,Z2802⟩⟩,⟨⟨Z565,(R (R Z4544 u60 60) u124 124),Z7696,Z565⟩,⟨(R u20 Z1415 20),(R Z5280 u102 102),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2235,(R Z5978 u68 68),Z2235,Z2235⟩,⟨Z3045,(R (R Z6945 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R (R Z7304 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z983 u84 84),(R Z4783 u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1630 u16 16),(R Z5550 u127 127),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u109 Z2421 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z300,Z3769,(R (R Z7441 u16 16) u80 80),Z300⟩,⟨Z1154,Z4981,Z1154,Z1154⟩,⟨(R u40 Z1835 40),(R Z5676 u102 102),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z496,(R Z4156 u102 102),Z7552,Z496⟩,⟨Z1336,(R Z5161 u102 102),Z1336,Z1336⟩,⟨Z2145,(R (R (R Z5808 u60 60) u102 102) u124 124),Z2145,Z2145⟩,⟨(R u40 Z2850 40),(R Z6813 u68 68),(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨Z594,(R Z4607 u102 102),Z7748,Z594⟩,⟨(R (R Z1463 u84 84) u124 124),Z5420,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2257,(R Z6016 u68 68),Z2257,Z2257⟩,⟨Z3234,Z7054,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3594,Z7346,(R u1 Z92 1)⟩,⟨(R u20 Z1001 20),Z4827,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5579 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2499 49),Z6368,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z351 u103 103),Z3861,(R (R Z7460 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R Z1195 u88 88),(R (R Z5027 u102 102) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1917 109),(R Z5708 u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6735 u68 68),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z512,(R (R Z4242 u60 60) u124 124),Z7596,Z512⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨Z2175,(R (R (R Z5850 u60 60) u124 124) u126 126),Z2175,Z2175⟩,⟨(R u49 Z2895 49),(R Z6833 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4667 u126 126),Z7851,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),Z5448,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2294 u124 124),(R (R Z6112 u16 16) u80 80),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7095 u88 88),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3644,(R (R Z7404 u16 16) u80 80),(R u1 Z201 1)⟩,⟨(R u93 Z1077 93),(R Z4872 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1763 u102 102),(R Z5618 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2519 113),Z6428,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3886,(R (R Z7484 u16 16) u80 80),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1213 20),(R Z5100 u126 126),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1993 39),(R Z5742 u127 127),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2754,(R Z6768 u68 68),Z2754,Z2754⟩⟩,⟨⟨Z546,(R (R Z4458 u60 60) u124 124),(R Z7659 u88 88),Z546⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨Z2199,(R (R (R Z5869 u60 60) u124 124) u126 126),Z2199,Z2199⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z6868 u68 68),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4723 u60 60) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R (R Z5480 u102 102) u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2324 109),Z6190,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R (R Z7193 u16 16) u80 80),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7284,(R u65 Z23 65)⟩,⟨(R u20 Z898 20),Z4761,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u29 Z1569 29),(R Z5523 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2383 45),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z276,Z3733,(R (R (R Z7428 u16 16) u80 80) u88 88),Z276⟩,⟨Z1128,(R Z4920 u127 127),Z1128,Z1128⟩,⟨(R u40 Z1823 40),(R Z5654 u102 102),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2574,(R Z6490 u88 88),Z2574,Z2574⟩⟩,⟨⟨Z476,(R (R Z4110 u60 60) u124 124),(R Z7508 u88 88),Z476⟩,⟨Z1307,(R Z5139 u102 102),Z1307,Z1307⟩,⟨(R u40 Z2056 40),(R (R Z5783 u60 60) u124 124),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2817,(R Z6797 u68 68),Z2817,Z2817⟩⟩,⟨⟨Z573,(R Z4553 u102 102),Z7704,Z573⟩,⟨(R u20 Z1421 20),(R (R Z5295 u60 60) u124 124),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2239,(R Z5986 u68 68),Z2239,Z2239⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6973 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,Z7313,(R u1 Z41 1)⟩,⟨Z988,Z4806,Z988,Z988⟩,⟨Z1645,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1645,Z1645⟩,⟨Z2467,(R (R Z6338 u16 16) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R u39 Z320 39),Z3793,(R (R Z7446 u16 16) u80 80),(R u39 Z320 39)⟩,⟨Z1167,Z4997,Z1167,Z1167⟩,⟨Z1846,(R (R Z5690 u60 60) u124 124),Z1846,Z1846⟩,⟨(R u113 Z2616 113),Z6580,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z500,(R (R Z4178 u60 60) u124 124),Z7562,Z500⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨Z2154,(R (R Z5812 u102 102) u126 126),Z2154,Z2154⟩,⟨(R u40 Z2854 40),(R (R Z6818 u68 68) u88 88),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R (R Z4612 u60 60) u102 102) u124 124),Z7780,(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1470 29),(R Z5429 u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2270,(R Z6026 u68 68),Z2270,Z2270⟩,⟨Z3266,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3614,Z7360,(R u65 Z127 65)⟩,⟨(R u20 Z1005 20),(R Z4837 u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1723,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1723,Z1723⟩,⟨(R u113 Z2507 113),Z6386,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3874,(R (R Z7471 u16 16) u80 80),(R u40 Z357 40)⟩,⟨(R Z1199 u88 88),Z5047,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1934,(R Z5719 u102 102),Z1934,Z1934⟩,⟨(R u113 Z2713 113),(R Z6747 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z524,Z4314,Z7620,Z524⟩,⟨Z1370,(R (R Z5219 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2180,(R Z5855 u126 126),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R Z6839 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4684 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5455 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2312 45),(R Z6122 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3317,Z7119,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3682,(R (R Z7408 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z4886 u60 60) u124 124),Z1091,Z1091⟩,⟨(R u39 Z1783 39),(R (R Z5623 u102 102) u126 126),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2525 49),Z6446,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3990,(R (R Z7488 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1217,Z5110,Z1217,Z1217⟩,⟨(R u40 (R u39 Z2032 39) 40),(R Z5746 u127 127),(R u40 (R u39 Z2032 39) 40),(R u40 (R u39 Z2032 39) 40)⟩,⟨Z2773,(R Z6778 u68 68),Z2773,Z2773⟩⟩,⟨⟨Z551,Z4486,(R Z7673 u88 88),Z551⟩,⟨Z1396,(R (R Z5255 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2210,Z5919,Z2210,Z2210⟩,⟨(R Z2997 u126 126),(R Z6880 u68 68),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z767,(R (R (R Z4728 u60 60) u124 124) u127 127),Z767,Z767⟩,⟨(R u93 Z1527 93),(R Z5493 u127 127),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3375,(R (R Z7198 u16 16) u80 80),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z27 65)⟩,⟨(R Z931 u84 84),Z4770,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1590 93),(R Z5531 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z6308 u16 16) u80 80),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z287,Z3741,(R (R (R Z7432 u16 16) u80 80) u88 88),Z287⟩,⟨(R Z1142 u88 88),Z4961,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1827,(R Z5661 u126 126),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6510,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z483,(R Z4118 u127 127),Z7517,Z483⟩,⟨Z1322,(R Z5148 u102 102),Z1322,Z1322⟩,⟨(R u109 Z2110 109),(R Z5796 u102 102),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z6803 u68 68),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z580,(R (R Z4580 u60 60) u124 124),Z7719,Z580⟩,⟨(R u20 Z1430 20),(R (R Z5304 u60 60) u124 124),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2243,(R Z5994 u68 68),Z2243,Z2243⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6981 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R Z7320 u88 88),(R u65 Z66 65)⟩,⟨(R u20 Z993 20),Z4815,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5569 u60 60) u124 124),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R Z2484 u80 80),(R (R Z6348 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z332,Z3816,(R (R Z7450 u16 16) u80 80),Z332⟩,⟨Z1173,Z5007,Z1173,Z1173⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5695 u60 60) u124 124),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u20 Z2647 20),Z6656,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨Z504,(R Z4187 u127 127),(R Z7571 u88 88),Z504⟩,⟨Z1348,Z5178,Z1348,Z1348⟩,⟨Z2159,(R (R (R Z5816 u102 102) u126 126) u127 127),Z2159,Z2159⟩,⟨Z2868,(R (R Z6823 u68 68) u88 88),Z2868,Z2868⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),(R (R Z4618 u102 102) u127 127),Z7822,(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1483 29),Z5438,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2277,Z6052,Z2277,Z2277⟩,⟨Z3273,(R (R Z7076 u16 16) u80 80),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3619,Z7388,(R Z139 u68 68)⟩,⟨(R u20 Z1009 20),(R (R Z4846 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1736,Z5601,Z1736,Z1736⟩,⟨(R u113 Z2511 113),(R Z6404 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z365,Z3878,(R (R Z7475 u16 16) u80 80),Z365⟩,⟨Z1204,(R (R (R Z5054 u60 60) u124 124) u126 126),Z1204,Z1204⟩,⟨Z1943,(R (R Z5723 u102 102) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2726 113),(R (R Z6752 u68 68) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z533,(R (R Z4358 u60 60) u124 124),(R Z7633 u88 88),Z533⟩,⟨Z1381,Z5231,Z1381,Z1381⟩,⟨Z2185,(R (R (R Z5861 u60 60) u124 124) u127 127),Z2185,Z2185⟩,⟨Z2946,(R Z6845 u68 68),Z2946,Z2946⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4698 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R (R Z5461 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2316 109),Z6132,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,(R (R Z7173 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z247,Z3697,(R (R Z7412 u16 16) u80 80),Z247⟩,⟨Z1105,(R (R Z4895 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1801,(R Z5636 u126 126),Z1801,Z1801⟩,⟨(R u49 Z2531 49),(R Z6458 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4035,Z7494,(R u65 Z446 65)⟩,⟨Z1221,Z5117,Z1221,Z1221⟩,⟨(R u40 (R u39 Z2036 39) 40),(R (R (R Z5751 u60 60) u124 124) u127 127),(R u40 (R u39 Z2036 39) 40),(R u40 (R u39 Z2036 39) 40)⟩,⟨(R (R Z2784 u102 102) u126 126),(R (R (R Z6782 u16 16) u68 68) u80 80),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z557,(R Z4510 u127 127),(R Z7679 u88 88),Z557⟩,⟨Z1407,(R Z5267 u127 127),Z1407,Z1407⟩,⟨Z2219,(R Z5958 u68 68),Z2219,Z2219⟩,⟨Z3012,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3012,Z3012⟩⟩,⟨⟨(R Z774 u80 80),Z4737,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1532 93),Z5499,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2333 45),(R Z6246 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3412,Z7210,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,Z7245,(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4745,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5505 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2338 45),Z6278,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z263,Z3715,(R (R Z7419 u16 16) u80 80),Z263⟩,⟨Z1116,(R (R (R Z4902 u60 60) u124 124) u127 127),Z1116,Z1116⟩,⟨Z1815,(R Z5646 u127 127),Z1815,Z1815⟩,⟨(R u113 Z2552 113),(R Z6476 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z460,(R Z4046 u127 127),Z7499,Z460⟩,⟨(R u93 Z1281 93),(R Z5125 u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z2041 40),(R (R Z5771 u60 60) u124 124),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2796,(R (R (R Z6788 u16 16) u68 68) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z562,Z4539,Z7688,Z562⟩,⟨Z1412,(R Z5275 u126 126),Z1412,Z1412⟩,⟨Z2225,(R (R (R Z5972 u16 16) u68 68) u80 80),Z2225,Z2225⟩,⟨(R Z3020 u60 60),(R (R Z6942 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3530,(R (R Z7301 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z941 20),Z4780,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1627 u16 16),(R Z5541 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u45 Z2398 45),(R (R Z6323 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R Z297 u102 102),Z3763,(R (R Z7438 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R Z1147 u88 88),(R Z4977 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1832,(R Z5673 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2603 113),Z6534,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z491,Z4147,Z7537,Z491⟩,⟨Z1330,(R Z5158 u102 102),Z1330,Z1330⟩,⟨(R u109 Z2128 109),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2843 40),(R Z6809 u68 68),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z589,(R Z4595 u102 102),Z7734,Z589⟩,⟨(R Z1460 u84 84),(R Z5309 u127 127),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2251,(R Z6008 u68 68),Z2251,Z2251⟩,⟨Z3183,Z7017,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R Z7340 u88 88),(R u65 Z71 65)⟩,⟨(R u20 Z998 20),(R Z4824 u126 126),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5576 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6358,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3850,(R (R Z7456 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1191,(R Z5022 u102 102),Z1191,Z1191⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z5702 u60 60) u124 124),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2676 u84 84) u124 124),(R (R (R Z6716 u16 16) u68 68) u80 80),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z509,Z4226,(R Z7577 u88 88),Z509⟩,⟨Z1355,(R (R Z5187 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2171,(R Z5845 u126 126),Z2171,Z2171⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z6829 u68 68),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4663 u60 60) u124 124),Z7836,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2291 u124 124),Z6086,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3284,(R (R Z7081 u16 16) u80 80),Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z163,Z3639,(R (R (R Z7399 u16 16) u80 80) u88 88),Z163⟩,⟨(R u29 Z1057 29),Z4863,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1760 u102 102),Z5612,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2516 113),Z6416,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3883,(R (R Z7480 u16 16) u80 80),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1209,Z5091,Z1209,Z1209⟩,⟨(R u40 (R u39 Z1984 39) 40),(R Z5737 u127 127),(R u40 (R u39 Z1984 39) 40),(R u40 (R u39 Z1984 39) 40)⟩,⟨Z2748,(R Z6759 u68 68),Z2748,Z2748⟩⟩,⟨⟨Z543,(R Z4418 u127 127),(R Z7651 u88 88),Z543⟩,⟨Z1388,(R (R Z5244 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2192,(R (R (R Z5866 u60 60) u124 124) u126 126),Z2192,Z2192⟩,⟨(R Z2967 u60 60),(R Z6855 u68 68),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z724,(R (R Z4712 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1504 29),(R Z5476 u102 102),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2321 109),Z6156,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,(R (R (R Z7190 u16 16) u80 80) u88 88),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3455,Z7275,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4754,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1566 29),Z5516,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z270,Z3722,(R (R (R Z7424 u16 16) u80 80) u88 88),Z270⟩,⟨Z1120,Z4916,Z1120,Z1120⟩,⟨Z1820,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1820,Z1820⟩,⟨(R u113 Z2556 113),(R Z6484 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z472,Z4070,(R Z7505 u88 88),Z472⟩,⟨(R u93 Z1293 93),Z5133,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u40 Z2045 40),(R (R Z5780 u60 60) u124 124),(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R u39 Z2804 39),(R (R (R Z6792 u16 16) u68 68) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z567,(R Z4547 u126 126),Z7698,Z567⟩,⟨Z1416,(R Z5281 u102 102),Z1416,Z1416⟩,⟨Z2236,(R Z5980 u68 68),Z2236,Z2236⟩,⟨(R (R Z3046 u124 124) u127 127),Z6950,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R (R Z7305 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z984 u84 84),Z4799,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1631 u16 16),(R Z5552 u102 102),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨Z2435,(R (R Z6332 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z308,Z3771,(R (R Z7442 u16 16) u80 80),Z308⟩,⟨Z1155,Z4986,Z1155,Z1155⟩,⟨(R u40 Z1836 40),(R (R (R Z5677 u60 60) u102 102) u124 124),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2613 113),Z6554,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z497,Z4162,Z7554,Z497⟩,⟨Z1337,(R (R (R Z5162 u60 60) u102 102) u124 124),Z1337,Z1337⟩,⟨Z2150,(R (R Z5809 u102 102) u126 126),Z2150,Z2150⟩,⟨Z2851,(R Z6814 u68 68),Z2851,Z2851⟩⟩,⟨⟨Z595,(R (R (R Z4609 u60 60) u102 102) u124 124),Z7753,Z595⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5422 u102 102),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2260,(R Z6020 u68 68),Z2260,Z2260⟩,⟨Z3235,(R Z7056 u88 88),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3595,Z7350,(R u1 Z99 1)⟩,⟨(R u20 Z1002 20),Z4831,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5580 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6374,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3866,(R (R Z7468 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R Z1196 u88 88),Z5037,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1920 u102 102) u103 103),Z5712,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2681,(R (R Z6736 u68 68) u88 88),Z2681,Z2681⟩⟩,⟨⟨Z518,(R (R Z4243 u60 60) u124 124),Z7601,Z518⟩,⟨Z1359,(R Z5213 u102 102),Z1359,Z1359⟩,⟨Z2176,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2176,Z2176⟩,⟨(R u49 Z2907 49),(R Z6836 u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z671,(R Z4670 u127 127),Z671,Z671⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2297 45),Z6114,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R Z7107 u88 88),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3651,(R (R Z7405 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R (R Z4873 u60 60) u102 102) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1765,(R Z5620 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2521 113),Z6432,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),(R (R Z3963 u60 60) u124 124),(R (R Z7485 u16 16) u80 80),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨(R u20 Z1214 20),Z5103,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u39 Z1996 39),Z5743,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2755,(R Z6772 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z547,(R (R Z4459 u60 60) u124 124),(R Z7668 u88 88),Z547⟩,⟨Z1392,(R Z5249 u102 102),Z1392,Z1392⟩,⟨Z2204,(R (R (R Z5870 u60 60) u124 124) u127 127),Z2204,Z2204⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z6869 u68 68),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4724 u60 60) u124 124) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),Z5488,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2325 109),Z6198,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3353,(R (R Z7195 u16 16) u80 80),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3462,Z7290,(R u65 Z24 65)⟩,⟨Z926,(R (R Z4765 u60 60) u124 124),Z926,Z926⟩,⟨(R u93 Z1580 93),Z5525,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z281,Z3735,(R (R (R Z7429 u16 16) u80 80) u88 88),Z281⟩,⟨Z1131,Z4932,Z1131,Z1131⟩,⟨(R u40 Z1824 40),Z5656,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z477,(R (R Z4111 u60 60) u124 124),(R Z7509 u88 88),Z477⟩,⟨Z1315,Z5141,Z1315,Z1315⟩,⟨Z2083,(R Z5785 u127 127),Z2083,Z2083⟩,⟨Z2820,(R Z6799 u68 68),Z2820,Z2820⟩⟩,⟨⟨Z574,(R Z4556 u102 102),Z7716,Z574⟩,⟨(R u20 Z1424 20),Z5299,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2240,(R Z5988 u68 68),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6975 u88 88),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3559,Z7315,(R u1 Z42 1)⟩,⟨(R u20 Z990 20),Z4809,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5558 u102 102) u127 127),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2473,(R (R Z6342 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨Z328,Z3794,(R (R Z7447 u16 16) u80 80),Z328⟩,⟨Z1169,(R (R Z4999 u60 60) u124 124),Z1169,Z1169⟩,⟨Z1847,(R Z5691 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2617 113),Z6590,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z501,(R (R Z4179 u60 60) u124 124),Z7564,Z501⟩,⟨Z1345,Z5174,Z1345,Z1345⟩,⟨Z2156,(R (R Z5813 u102 102) u127 127),Z2156,Z2156⟩,⟨(R u40 Z2856 40),(R (R Z6819 u68 68) u88 88),(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),(R (R Z4613 u102 102) u126 126),Z7781,(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1473 29),(R Z5430 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2272,Z6030,Z2272,Z2272⟩,⟨Z3267,(R (R Z7071 u16 16) u80 80),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3615,Z7368,(R u65 Z128 65)⟩,⟨(R u20 Z1006 20),Z4838,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1733,Z5593,Z1733,Z1733⟩,⟨(R u113 Z2508 113),Z6394,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z359,Z3875,(R (R Z7472 u16 16) u80 80),Z359⟩,⟨Z1200,(R (R Z5048 u60 60) u124 124),Z1200,Z1200⟩,⟨(R u40 Z1936 40),(R Z5720 u102 102),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2714 113),(R Z6748 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z530,Z4342,Z7622,Z530⟩,⟨Z1374,(R Z5220 u126 126),Z1374,Z1374⟩,⟨Z2182,(R (R Z5857 u60 60) u124 124),Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R Z6841 u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z696,(R Z4687 u126 126),Z696,Z696⟩,⟨(R u93 Z1496 93),Z5457,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2313 109),(R Z6124 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3684,(R (R Z7409 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1095,(R Z4888 u127 127),Z1095,Z1095⟩,⟨Z1789,(R (R Z5624 u102 102) u127 127),Z1789,Z1789⟩,⟨(R u49 Z2527 49),(R Z6450 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3994,(R Z7489 u88 88),(R u65 Z434 65)⟩,⟨(R u20 Z1218 20),(R (R Z5112 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u40 (R u39 Z2033 39) 40),(R (R Z5747 u60 60) u124 124),(R u40 (R u39 Z2033 39) 40),(R u40 (R u39 Z2033 39) 40)⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R (R Z6779 u16 16) u68 68) u80 80),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z554,Z4498,(R Z7675 u88 88),Z554⟩,⟨Z1400,(R Z5259 u102 102),Z1400,Z1400⟩,⟨Z2211,Z5939,Z2211,Z2211⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z6886 u16 16) u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4730 u126 126) u127 127),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z5494,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2330 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,(R (R Z7199 u16 16) u80 80),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3467,(R (R Z7296 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z932 u84 84),Z4772,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u93 Z1591 93),(R Z5533 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2394 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z290,Z3756,(R (R (R Z7433 u16 16) u80 80) u88 88),Z290⟩,⟨(R Z1143 u88 88),(R (R Z4963 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1828,(R Z5662 u127 127),Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6512,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z484,Z4122,Z7519,Z484⟩,⟨Z1323,Z5150,Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z5797 u102 102),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6805 u68 68),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z581,(R Z4584 u126 126),Z7722,Z581⟩,⟨Z1440,(R Z5305 u126 126),Z1440,Z1440⟩,⟨Z2244,(R Z5996 u68 68),Z2244,Z2244⟩,⟨Z3169,Z6982,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3569,Z7330,(R u65 Z67 65)⟩,⟨(R u20 Z994 20),(R Z4817 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5571 u127 127),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6350,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z334,Z3823,(R (R Z7451 u16 16) u80 80),Z334⟩,⟨Z1174,(R (R Z5009 u60 60) u124 124),Z1174,Z1174⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5696 u126 126),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R Z2649 u60 60),Z6660,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z505,Z4198,(R Z7573 u88 88),Z505⟩,⟨Z1349,(R (R Z5180 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2161,(R (R Z5840 u60 60) u124 124),Z2161,Z2161⟩,⟨Z2871,(R (R Z6824 u68 68) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z4651,Z7828,(R (R Z617 u68 68) u80 80)⟩,⟨(R u93 Z1484 93),Z5439,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2279,(R Z6056 u88 88),Z2279,Z2279⟩,⟨Z3274,(R (R Z7077 u16 16) u80 80),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3620,Z7393,(R u20 Z158 20)⟩,⟨(R u20 Z1010 20),(R Z4850 u102 102),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1752,Z5603,Z1752,Z1752⟩,⟨(R u113 Z2512 113),Z6406,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3879,(R (R Z7476 u16 16) u80 80),(R u40 Z366 40)⟩,⟨Z1205,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1205,Z1205⟩,⟨Z1949,(R (R Z5724 u102 102) u127 127),Z1949,Z1949⟩,⟨Z2731,(R Z6753 u68 68),Z2731,Z2731⟩⟩,⟨⟨Z536,(R Z4362 u126 126),(R Z7634 u88 88),Z536⟩,⟨Z1382,(R (R Z5232 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2186,(R (R Z5862 u126 126) u127 127),Z2186,Z2186⟩,⟨Z2952,(R Z6847 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4699 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,(R Z5464 u102 102),Z1500,Z1500⟩,⟨(R u109 Z2317 109),Z6146,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3327,Z7177,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z255,Z3704,(R (R Z7413 u16 16) u80 80),Z255⟩,⟨Z1107,(R Z4897 u127 127),Z1107,Z1107⟩,⟨Z1811,Z5638,Z1811,Z1811⟩,⟨(R u49 Z2532 49),(R Z6460 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4038 u60 60) u124 124),Z7495,(R u65 Z447 65)⟩,⟨Z1225,(R Z5118 u102 102),Z1225,Z1225⟩,⟨(R u40 (R u39 Z2037 39) 40),(R Z5754 u102 102),(R u40 (R u39 Z2037 39) 40),(R u40 (R u39 Z2037 39) 40)⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R (R Z6783 u16 16) u68 68) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z558,(R Z4511 u127 127),(R Z7683 u88 88),Z558⟩,⟨Z1408,Z5270,Z1408,Z1408⟩,⟨Z2220,(R Z5960 u68 68),Z2220,Z2220⟩,⟨Z3016,(R (R Z6935 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z776,Z4738,Z776,Z776⟩,⟨(R u93 Z1534 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2334 45),Z6250,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3413,(R Z7228 u88 88),Z3413,Z3413⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3451,Z7247,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4748 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1557 29),(R (R (R Z5506 u60 60) u124 124) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2339 45),Z6280,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z264,Z3716,(R (R Z7421 u16 16) u80 80),Z264⟩,⟨Z1117,(R (R Z4903 u126 126) u127 127),Z1117,Z1117⟩,⟨(R Z1817 u103 103),(R (R Z5647 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2553 113),(R Z6478 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z465,Z4050,Z7500,Z465⟩,⟨(R u93 Z1286 93),Z5127,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z2042 40),(R Z5773 u127 127),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u39 Z2797 39),(R (R (R Z6789 u16 16) u68 68) u80 80),(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z563,(R (R Z4542 u60 60) u124 124),Z7690,Z563⟩,⟨Z1413,(R Z5278 u102 102),Z1413,Z1413⟩,⟨Z2230,(R Z5974 u68 68),Z2230,Z2230⟩,⟨(R Z3023 u60 60),(R (R Z6943 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R (R Z7302 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z979,(R (R Z4781 u60 60) u124 124),Z979,Z979⟩,⟨Z1628,Z5547,Z1628,Z1628⟩,⟨(R u109 Z2409 109),(R (R Z6326 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R Z298 u102 102),Z3764,(R (R Z7439 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1148,(R Z4978 u127 127),Z1148,Z1148⟩,⟨Z1833,(R Z5674 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2604 113),Z6536,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z492,Z4152,Z7547,Z492⟩,⟨Z1333,(R Z5159 u102 102),Z1333,Z1333⟩,⟨Z2133,(R (R Z5805 u102 102) u126 126),Z2133,Z2133⟩,⟨Z2844,(R Z6811 u68 68),Z2844,Z2844⟩⟩,⟨⟨(R Z590 u16 16),(R Z4599 u102 102),Z7735,(R Z590 u16 16)⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5310 u60 60) u124 124) u126 126),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2253,(R Z6012 u68 68),Z2253,Z2253⟩,⟨Z3216,Z7027,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3591,(R Z7341 u88 88),(R u1 Z90 1)⟩,⟨(R u20 Z999 20),(R Z4825 u127 127),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5577,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2494 49),Z6360,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z349 u103 103),Z3852,(R (R Z7457 u16 16) u80 80),(R Z349 u103 103)⟩,⟨Z1193,(R Z5025 u102 102),Z1193,Z1193⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R (R Z5705 u60 60) u124 124) u126 126),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R (R Z6733 u16 16) u68 68) u80 80),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z510,Z4234,Z7582,Z510⟩,⟨Z1356,(R (R (R Z5190 u60 60) u124 124) u126 126),Z1356,Z1356⟩,⟨Z2173,(R Z5846 u127 127),Z2173,Z2173⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z6830 u68 68),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4664 u60 60) u124 124),Z7839,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R Z5445 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2292 u124 124),Z6088,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3310,Z7082,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3641,(R (R Z7400 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4865 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1761 u102 102),(R (R Z5614 u60 60) u124 124),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2517 113),Z6422,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3884,(R (R Z7481 u16 16) u80 80),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1210,(R Z5093 u102 102),Z1210,Z1210⟩,⟨(R u40 (R u39 Z1987 39) 40),Z5738,(R u40 (R u39 Z1987 39) 40),(R u40 (R u39 Z1987 39) 40)⟩,⟨Z2749,(R Z6763 u68 68),Z2749,Z2749⟩⟩,⟨⟨Z544,Z4442,(R Z7653 u88 88),Z544⟩,⟨Z1389,(R Z5245 u126 126),Z1389,Z1389⟩,⟨Z2197,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2197,Z2197⟩,⟨(R Z2970 u60 60),(R Z6863 u68 68),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z741,(R Z4715 u126 126),Z741,Z741⟩,⟨(R u29 Z1505 29),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R (R Z7191 u16 16) u80 80),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7277,(R u65 Z21 65)⟩,⟨Z883,Z4755,Z883,Z883⟩,⟨(R u29 Z1567 29),(R (R Z5518 u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6298 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨Z273,Z3724,(R (R (R Z7425 u16 16) u80 80) u88 88),Z273⟩,⟨Z1121,(R (R Z4918 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1821,(R (R Z5652 u126 126) u127 127),Z1821,Z1821⟩,⟨(R u113 Z2557 113),(R Z6486 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z474,(R Z4086 u102 102),(R Z7506 u88 88),Z474⟩,⟨(R u93 Z1299 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2046 40),(R Z5781 u126 126),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2805,(R Z6793 u68 68),Z2805,Z2805⟩⟩,⟨⟨Z568,(R Z4551 u127 127),Z7701,Z568⟩,⟨(R u20 Z1418 20),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2237,(R (R Z5982 u68 68) u88 88),Z2237,Z2237⟩,⟨(R (R Z3047 u124 124) u127 127),Z6952,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R (R Z7306 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z985 u84 84),Z4802,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1632 u16 16),(R Z5554 u102 102),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u40 Z2452 40),(R (R Z6334 u16 16) u80 80),(R u40 Z2452 40),(R u40 Z2452 40)⟩⟩,⟨⟨(R u39 Z309 39),Z3773,(R (R Z7443 u16 16) u80 80),(R u39 Z309 39)⟩,⟨Z1158,(R (R Z4988 u60 60) u124 124),Z1158,Z1158⟩,⟨(R u40 Z1837 40),(R (R Z5678 u102 102) u126 126),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u113 Z2614 113),Z6556,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z498,Z4175,Z7556,Z498⟩,⟨Z1341,(R (R Z5163 u102 102) u126 126),Z1341,Z1341⟩,⟨Z2151,(R (R Z5810 u102 102) u127 127),Z2151,Z2151⟩,⟨(R u40 Z2852 40),(R Z6815 u68 68),(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z601,(R (R (R Z4610 u60 60) u102 102) u124 124),Z7758,Z601⟩,⟨(R (R Z1465 u84 84) u124 124),Z5426,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2266 u60 60),(R Z6022 u68 68),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3237,Z7067,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3596,Z7351,(R u65 Z125 65)⟩,⟨(R u20 Z1003 20),(R (R Z4835 u60 60) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5581 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),Z6378,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,Z3868,(R (R Z7469 u16 16) u80 80),Z353⟩,⟨(R Z1197 u88 88),(R (R Z5039 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1930,(R (R Z5714 u60 60) u124 124),Z1930,Z1930⟩,⟨(R u49 Z2682 49),(R Z6737 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z519,(R Z4246 u126 126),Z7603,Z519⟩,⟨Z1360,Z5217,Z1360,Z1360⟩,⟨Z2177,(R (R Z5852 u126 126) u127 127),Z2177,Z2177⟩,⟨(R u49 Z2908 49),(R Z6837 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z688,(R (R Z4682 u60 60) u124 124),Z688,Z688⟩,⟨(R u93 Z1493 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2302 45),Z6118,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3314 u126 126) u127 127),(R Z7112 u88 88),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3671,(R (R Z7406 u16 16) u80 80),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z4874 u102 102) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u39 Z1770 39),(R Z5621 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2522,Z6434,Z2522,Z2522⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z3974,(R (R Z7486 u16 16) u80 80),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1215,Z5104,Z1215,Z1215⟩,⟨(R u39 Z2003 39),(R (R Z5744 u60 60) u124 124),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2757,(R Z6776 u68 68),Z2757,Z2757⟩⟩,⟨⟨Z548,(R Z4466 u127 127),(R Z7671 u88 88),Z548⟩,⟨Z1394,Z5253,Z1394,Z1394⟩,⟨Z2205,(R (R Z5871 u126 126) u127 127),Z2205,Z2205⟩,⟨(R (R Z2995 u124 124) u126 126),(R Z6871 u68 68),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4726 u60 60) u124 124) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5489,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2326 109),Z6210,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3359,(R (R Z7196 u16 16) u80 80),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3463,(R (R Z7293 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z927,(R Z4766 u126 126),Z927,Z927⟩,⟨(R u93 Z1581 93),Z5527,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2385 45),(R (R (R Z6303 u16 16) u80 80) u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z284,Z3737,(R (R (R Z7430 u16 16) u80 80) u88 88),Z284⟩,⟨Z1140,(R (R Z4934 u60 60) u124 124),Z1140,Z1140⟩,⟨(R u40 Z1825 40),Z5658,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2577 49),Z6498,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z478,(R (R Z4112 u60 60) u124 124),(R Z7511 u88 88),Z478⟩,⟨Z1316,(R (R Z5145 u60 60) u124 124),Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R (R (R Z5786 u60 60) u124 124) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6801 u68 68),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z575,Z4576,Z7717,Z575⟩,⟨Z1425,(R (R Z5300 u60 60) u124 124),Z1425,Z1425⟩,⟨Z2241,(R Z5990 u68 68),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6978 u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z7317,(R u1 Z44 1)⟩,⟨(R u20 Z991 20),(R (R Z4810 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1654 u88 88),Z5566,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2482 u104 104),(R (R Z6344 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z329,Z3811,(R (R Z7448 u16 16) u80 80),Z329⟩,⟨Z1170,(R Z5000 u126 126),Z1170,Z1170⟩,⟨Z1852,(R Z5692 u127 127),Z1852,Z1852⟩,⟨Z2628,Z6630,Z2628,Z2628⟩⟩,⟨⟨Z502,(R (R Z4180 u60 60) u124 124),(R Z7567 u88 88),Z502⟩,⟨Z1346,(R (R Z5175 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2157,(R (R (R (R Z5814 u60 60) u102 102) u124 124) u126 126),Z2157,Z2157⟩,⟨(R u40 Z2859 40),(R (R Z6820 u68 68) u88 88),(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4614 u102 102) u126 126),Z7786,(R Z614 u80 80)⟩,⟨(R u29 Z1474 29),Z5432,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2273,(R (R Z6042 u16 16) u80 80),Z2273,Z2273⟩,⟨Z3268,(R (R Z7072 u16 16) u80 80),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3617,Z7382,(R u65 Z129 65)⟩,⟨(R u20 Z1007 20),Z4842,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1734,(R (R Z5595 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2509 113),Z6398,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3876,(R (R Z7473 u16 16) u80 80),(R u40 Z360 40)⟩,⟨(R u20 Z1202 20),(R Z5050 u127 127),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 Z1937 40),(R Z5721 u102 102),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2719 113),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z4355,Z7628,Z531⟩,⟨Z1376,Z5224,Z1376,Z1376⟩,⟨Z2183,(R Z5859 u127 127),Z2183,Z2183⟩,⟨(R u113 Z2939 113),(R Z6842 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z714,(R Z4692 u127 127),Z714,Z714⟩,⟨(R u93 Z1497 93),Z5459,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z6126,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3320,Z7168,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3690,(R (R Z7410 u16 16) u80 80),(R u65 Z239 65)⟩,⟨Z1096,Z4889,Z1096,Z1096⟩,⟨Z1799,Z5633,Z1799,Z1799⟩,⟨(R u49 Z2528 49),(R Z6452 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z440 65),Z4007,Z7490,(R u65 Z440 65)⟩,⟨(R u20 Z1219 20),(R Z5113 u126 126),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u40 (R u39 Z2034 39) 40),(R Z5748 u126 126),(R u40 (R u39 Z2034 39) 40),(R u40 (R u39 Z2034 39) 40)⟩,⟨(R Z2782 u126 126),(R (R (R Z6780 u16 16) u68 68) u80 80),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z555,(R (R Z4502 u60 60) u124 124),(R Z7677 u88 88),Z555⟩,⟨Z1402,Z5263,Z1402,Z1402⟩,⟨Z2212,(R Z5954 u68 68),Z2212,Z2212⟩,⟨Z2999,(R (R Z6902 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z772 u80 80),Z4733,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),Z5495,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2331 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3393,(R (R Z7200 u16 16) u80 80),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3512,(R (R Z7297 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z933 u84 84),Z4773,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u93 Z1593 93),Z5535,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z294,Z3758,(R (R Z7434 u16 16) u80 80),Z294⟩,⟨(R Z1144 u88 88),(R Z4964 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1829 40),Z5666,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2589 49),Z6518,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z486,Z4135,Z7521,Z486⟩,⟨Z1327,Z5152,Z1327,Z1327⟩,⟨(R u109 Z2116 109),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z6806 u68 68) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z585,(R Z4588 u127 127),Z7723,Z585⟩,⟨Z1442,(R Z5306 u127 127),Z1442,Z1442⟩,⟨Z2246,(R Z6002 u68 68),Z2246,Z2246⟩,⟨Z3171,Z6987,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R Z7336 u88 88),(R u65 Z68 65)⟩,⟨(R u20 Z995 20),Z4819,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5572,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6352,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z340,Z3830,(R (R Z7452 u16 16) u80 80),Z340⟩,⟨Z1186,Z5014,Z1186,Z1186⟩,⟨(R Z1868 u68 68),(R Z5697 u127 127),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2660,Z6676,Z2660,Z2660⟩⟩,⟨⟨Z506,Z4206,(R Z7574 u88 88),Z506⟩,⟨Z1351,(R Z5182 u127 127),Z1351,Z1351⟩,⟨Z2164,(R Z5841 u126 126),Z2164,Z2164⟩,⟨Z2877,(R (R Z6825 u68 68) u88 88),Z2877,Z2877⟩⟩,⟨⟨Z618,Z4659,Z7830,Z618⟩,⟨(R u93 Z1485 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2281,Z6058,Z2281,Z2281⟩,⟨Z3278,(R (R Z7078 u16 16) u80 80),Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z159,Z3632,Z7395,Z159⟩,⟨(R u20 Z1011 20),Z4852,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1753,(R (R Z5605 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u113 Z2513 113),Z6410,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u40 Z369 40),Z3880,(R (R Z7477 u16 16) u80 80),(R u40 Z369 40)⟩,⟨(R u20 Z1206 20),Z5063,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 (R u39 Z1978 39) 40),Z5732,(R u40 (R u39 Z1978 39) 40),(R u40 (R u39 Z1978 39) 40)⟩,⟨Z2734,(R Z6754 u68 68),Z2734,Z2734⟩⟩,⟨⟨Z539,(R Z4366 u127 127),(R Z7638 u88 88),Z539⟩,⟨Z1383,(R Z5234 u127 127),Z1383,Z1383⟩,⟨Z2187,(R (R Z5863 u60 60) u124 124),Z2187,Z2187⟩,⟨Z2963,(R Z6849 u68 68),Z2963,Z2963⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4700 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z6148,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7181,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z256,Z3707,(R (R Z7414 u16 16) u80 80),Z256⟩,⟨Z1108,(R (R Z4898 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1812 u103 103),(R (R Z5640 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2549 113),(R Z6466 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4039 u60 60) u124 124),Z7496,(R u65 Z452 65)⟩,⟨Z1254,Z5121,Z1254,Z1254⟩,⟨(R u40 (R u39 Z2038 39) 40),(R Z5756 u102 102),(R u40 (R u39 Z2038 39) 40),(R u40 (R u39 Z2038 39) 40)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R (R Z6784 u16 16) u68 68) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z559,(R Z4519 u102 102),(R Z7684 u88 88),Z559⟩,⟨Z1409,Z5271,Z1409,Z1409⟩,⟨Z2222,(R Z5962 u68 68),Z2222,Z2222⟩,⟨Z3017,(R (R Z6936 u16 16) u80 80),Z3017,Z3017⟩⟩,⟨⟨Z830,Z4739,Z830,Z830⟩,⟨Z1553,(R Z5501 u126 126),Z1553,Z1553⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3417,(R Z7232 u88 88),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3452,Z7248,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4749 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1564 29),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2356 109),Z6286,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z265,Z3718,(R (R Z7422 u16 16) u80 80),Z265⟩,⟨Z1118,Z4910,Z1118,Z1118⟩,⟨Z1818,(R Z5648 u126 126),Z1818,Z1818⟩,⟨(R u113 Z2554 113),(R Z6480 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z466,Z4051,(R Z7501 u88 88),Z466⟩,⟨(R u93 Z1287 93),(R Z5129 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u40 Z2043 40),(R (R Z5776 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u39 Z2801 39),(R (R (R Z6790 u16 16) u68 68) u80 80),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z564,(R (R Z4543 u60 60) u124 124),Z7692,Z564⟩,⟨Z1414,(R Z5279 u102 102),Z1414,Z1414⟩,⟨Z2231,(R Z5976 u68 68),Z2231,Z2231⟩,⟨Z3041,(R (R Z6944 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨Z35,Z3536,(R (R Z7303 u16 16) u80 80),Z35⟩,⟨Z980,(R Z4782 u126 126),Z980,Z980⟩,⟨(R Z1629 u16 16),(R (R Z5548 u60 60) u124 124),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u109 Z2412 109),(R (R Z6328 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R Z299 u102 102),Z3767,(R (R Z7440 u16 16) u80 80),(R Z299 u102 102)⟩,⟨Z1149,Z4980,Z1149,Z1149⟩,⟨Z1834,(R Z5675 u102 102),Z1834,Z1834⟩,⟨(R u113 Z2605 113),Z6546,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z495,(R Z4155 u102 102),Z7550,Z495⟩,⟨Z1335,(R Z5160 u102 102),Z1335,Z1335⟩,⟨Z2136,(R Z5807 u102 102),Z2136,Z2136⟩,⟨(R u40 Z2846 40),(R Z6812 u68 68),(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4605 u102 102),Z7738,(R Z591 u16 16)⟩,⟨(R Z1462 u124 124),(R (R (R Z5311 u60 60) u124 124) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2255,(R Z6014 u68 68),Z2255,Z2255⟩,⟨Z3232,(R (R Z7053 u16 16) u80 80),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3593,Z7344,(R u1 Z91 1)⟩,⟨(R u20 Z1000 20),Z4826,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5578 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2497 49),Z6366,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z350 u103 103),Z3854,(R (R Z7459 u16 16) u80 80),(R Z350 u103 103)⟩,⟨Z1194,(R (R (R Z5026 u60 60) u102 102) u124 124),Z1194,Z1194⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R (R Z5706 u60 60) u124 124) u127 127),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6734 u68 68),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z511,(R (R Z4241 u60 60) u124 124),Z7587,Z511⟩,⟨Z1357,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1357,Z1357⟩,⟨Z2174,(R (R Z5847 u60 60) u124 124),Z2174,Z2174⟩,⟨(R (R Z2892 u88 88) u104 104),(R Z6832 u68 68),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4666 u126 126),Z7845,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5447,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2293 u124 124),Z6102,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R Z7083 u88 88),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3642,(R (R Z7401 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),(R Z4869 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1762,(R Z5616 u127 127),Z1762,Z1762⟩,⟨(R u113 Z2518 113),Z6426,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3885,(R (R Z7482 u16 16) u80 80),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨(R u20 Z1212 20),(R (R Z5099 u60 60) u124 124),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1990 39),(R (R Z5740 u60 60) u124 124),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2750,(R (R (R Z6764 u16 16) u68 68) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z545,(R (R Z4457 u60 60) u124 124),(R Z7655 u88 88),Z545⟩,⟨Z1390,(R Z5246 u127 127),Z1390,Z1390⟩,⟨Z2198,(R (R Z5868 u126 126) u127 127),Z2198,Z2198⟩,⟨Z2982,(R Z6865 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4722 u60 60) u124 124) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R (R Z5479 u102 102) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2323 109),Z6182,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3351,(R (R Z7192 u16 16) u80 80),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,Z7282,(R u65 Z22 65)⟩,⟨(R u20 Z894 20),Z4757,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1568 29),Z5521,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2382,(R (R Z6300 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z275,Z3725,(R (R (R Z7427 u16 16) u80 80) u88 88),Z275⟩,⟨Z1127,(R Z4919 u126 126),Z1127,Z1127⟩,⟨Z1822,Z5653,Z1822,Z1822⟩,⟨(R u113 Z2558 113),(R Z6488 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z475,Z4094,(R Z7507 u88 88),Z475⟩,⟨Z1304,(R Z5136 u126 126),Z1304,Z1304⟩,⟨(R u40 Z2049 40),(R Z5782 u127 127),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u39 Z2807 39),(R Z6796 u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z569,(R Z4552 u127 127),Z7703,Z569⟩,⟨Z1419,(R (R Z5283 u102 102) u126 126),Z1419,Z1419⟩,⟨Z2238,(R (R Z5984 u68 68) u88 88),Z2238,Z2238⟩,⟨(R (R Z3048 u124 124) u127 127),Z6955,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3547,Z7311,(R u1 Z40 1)⟩,⟨(R Z986 u84 84),(R Z4804 u102 102),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1639,(R Z5555 u102 102),Z1639,Z1639⟩,⟨(R Z2458 u16 16),(R (R Z6336 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩⟩,⟨⟨(R u39 Z310 39),Z3774,(R (R Z7444 u16 16) u80 80),(R u39 Z310 39)⟩,⟨Z1164,(R Z4989 u126 126),Z1164,Z1164⟩,⟨Z1838,Z5687,Z1838,Z1838⟩,⟨(R u113 Z2615 113),Z6578,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z499,Z4176,Z7557,Z499⟩,⟨Z1343,Z5172,Z1343,Z1343⟩,⟨Z2152,(R (R (R Z5811 u60 60) u102 102) u124 124),Z2152,Z2152⟩,⟨Z2853,(R Z6817 u68 68),Z2853,Z2853⟩⟩,⟨⟨Z607,(R (R (R Z4611 u60 60) u102 102) u124 124),Z7776,Z607⟩,⟨(R u29 Z1468 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2269,(R Z6024 u68 68),Z2269,Z2269⟩,⟨Z3264,(R (R Z7069 u16 16) u80 80),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3613,Z7352,(R u65 Z126 65)⟩,⟨(R u20 Z1004 20),(R Z4836 u126 126),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1712,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1712,Z1712⟩,⟨(R u113 Z2506 113),Z6380,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z356,Z3873,(R (R Z7470 u16 16) u80 80),Z356⟩,⟨(R Z1198 u88 88),(R (R Z5044 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1931,(R Z5718 u102 102),Z1931,Z1931⟩,⟨(R u113 Z2708 113),(R Z6741 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z522,(R Z4250 u127 127),Z7618,Z522⟩,⟨Z1368,Z5218,Z1368,Z1368⟩,⟨Z2178,(R (R Z5854 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u113 Z2921 113),(R Z6838 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4683 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),(R Z5453 u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2304 45),Z6120,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7117 u88 88),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3675,(R (R Z7407 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),(R (R Z4875 u102 102) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u39 Z1782 39),(R (R (R Z5622 u60 60) u102 102) u124 124),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),Z6436,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z406,Z3982,(R (R Z7487 u16 16) u80 80),Z406⟩,⟨Z1216,(R Z5106 u102 102),Z1216,Z1216⟩,⟨(R u40 (R u39 Z2031 39) 40),(R Z5745 u126 126),(R u40 (R u39 Z2031 39) 40),(R u40 (R u39 Z2031 39) 40)⟩,⟨Z2764,(R Z6777 u68 68),Z2764,Z2764⟩⟩,⟨⟨Z550,(R Z4467 u127 127),(R Z7672 u88 88),Z550⟩,⟨Z1395,Z5254,Z1395,Z1395⟩,⟨Z2209,(R (R (R (R Z5872 u60 60) u124 124) u126 126) u127 127),Z2209,Z2209⟩,⟨(R Z2996 u124 124),(R Z6873 u68 68),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z750,(R (R (R Z4727 u60 60) u124 124) u127 127),Z750,Z750⟩,⟨(R u29 Z1510 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2328 109),Z6218,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3373,(R (R Z7197 u16 16) u80 80),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3464,(R (R Z7294 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R Z930 u84 84),(R Z4767 u127 127),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1582 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2386 45),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z285,Z3739,(R (R (R Z7431 u16 16) u80 80) u88 88),Z285⟩,⟨Z1141,(R Z4936 u127 127),Z1141,Z1141⟩,⟨Z1826,(R (R Z5660 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6506,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z481,(R Z4114 u126 126),Z7516,Z481⟩,⟨Z1317,(R Z5147 u127 127),Z1317,Z1317⟩,⟨Z2107,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2107,Z2107⟩,⟨(R Z2836 u103 103),(R Z6802 u68 68),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z579,(R (R Z4579 u60 60) u124 124),Z7718,Z579⟩,⟨(R u20 Z1427 20),(R Z5302 u127 127),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2242,(R Z5992 u68 68),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6979 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z7318,(R u1 Z45 1)⟩,⟨(R u20 Z992 20),(R Z4811 u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1655 u80 80),Z5567,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6346 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z331,Z3813,(R (R Z7449 u16 16) u80 80),Z331⟩,⟨Z1172,Z5005,Z1172,Z1172⟩,⟨Z1858,Z5694,Z1858,Z1858⟩,⟨(R u20 Z2644 20),Z6636,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z503,(R Z4186 u127 127),(R Z7568 u88 88),Z503⟩,⟨Z1347,(R Z5176 u126 126),Z1347,Z1347⟩,⟨Z2158,(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),Z2158,Z2158⟩,⟨Z2867,(R (R Z6822 u68 68) u88 88),Z2867,Z2867⟩⟩,⟨⟨(R Z615 u68 68),(R (R Z4615 u102 102) u126 126),Z7794,(R Z615 u68 68)⟩,⟨(R u29 Z1477 29),(R Z5434 u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2275,Z6050,Z2275,Z2275⟩,⟨Z3272,(R (R Z7073 u16 16) u80 80),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3618,Z7387,(R u65 Z130 65)⟩,⟨(R u20 Z1008 20),Z4844,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1735,(R Z5599 u102 102),Z1735,Z1735⟩,⟨(R u113 Z2510 113),(R Z6402 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u40 Z363 40),Z3877,(R (R Z7474 u16 16) u80 80),(R u40 Z363 40)⟩,⟨Z1203,(R (R Z5051 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u40 Z1940 40),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u113 Z2720 113),(R Z6750 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z532,(R (R Z4357 u60 60) u124 124),Z7630,Z532⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨Z2184,(R (R (R Z5860 u60 60) u124 124) u126 126),Z2184,Z2184⟩,⟨Z2942,(R Z6843 u68 68),Z2942,Z2942⟩⟩,⟨⟨Z715,(R (R Z4697 u60 60) u124 124),Z715,Z715⟩,⟨(R u93 Z1498 93),Z5460,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2315 109),Z6130,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3323,Z7170,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z244,Z3691,(R (R (R Z7411 u16 16) u80 80) u88 88),Z244⟩,⟨Z1099,(R (R Z4891 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1800,(R (R Z5635 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R Z6456 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4015 u102 102),Z7492,(R u65 Z441 65)⟩,⟨(R u20 Z1220 20),Z5116,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨(R u40 (R u39 Z2035 39) 40),(R (R (R Z5750 u60 60) u124 124) u126 126),(R u40 (R u39 Z2035 39) 40),(R u40 (R u39 Z2035 39) 40)⟩,⟨(R Z2783 u102 102),(R (R (R (R Z6781 u16 16) u68 68) u80 80) u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z556,(R (R Z4504 u60 60) u124 124),(R Z7678 u88 88),Z556⟩,⟨Z1406,(R (R Z5265 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2217,(R Z5956 u68 68),Z2217,Z2217⟩,⟨Z3011,(R (R Z6932 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨(R Z773 u80 80),Z4734,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z6238,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,(R (R Z7201 u16 16) u80 80),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3527,(R (R Z7298 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z934,Z4777,Z934,Z934⟩,⟨Z1606,Z5537,Z1606,Z1606⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6314 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R Z295 u102 102),Z3759,(R (R Z7435 u16 16) u80 80),(R Z295 u102 102)⟩,⟨(R Z1145 u88 88),Z4974,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1830 40),Z5667,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u49 Z2590 49),Z6520,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z488,Z4138,Z7532,Z488⟩,⟨Z1328,(R (R Z5154 u60 60) u124 124),Z1328,Z1328⟩,⟨(R u109 Z2121 109),(R (R Z5800 u102 102) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2840,(R Z6807 u68 68),Z2840,Z2840⟩⟩,⟨⟨(R Z587 u16 16),(R Z4593 u102 102),Z7730,(R Z587 u16 16)⟩,⟨Z1445,(R (R Z5307 u60 60) u124 124),Z1445,Z1445⟩,⟨Z2247,(R Z6004 u68 68),Z2247,Z2247⟩,⟨Z3181,Z6991,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z7338 u88 88),(R u65 Z69 65)⟩,⟨(R u20 Z996 20),Z4821,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5573,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6354 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z343,Z3843,(R (R Z7454 u16 16) u80 80),Z343⟩,⟨Z1187,Z5016,Z1187,Z1187⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5699 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2666,Z6690,Z2666,Z2666⟩⟩,⟨⟨Z507,Z4216,(R Z7575 u88 88),Z507⟩,⟨Z1353,(R (R Z5184 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2165,(R Z5842 u127 127),Z2165,Z2165⟩,⟨(R Z2888 u88 88),(R (R Z6826 u68 68) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4661 u60 60) u124 124),Z7832,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),(R Z5441 u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2283,Z6066,Z2283,Z2283⟩,⟨Z3279,(R (R Z7079 u16 16) u80 80),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3633,Z7397,(R u20 Z160 20)⟩,⟨Z1042,(R (R Z4856 u60 60) u124 124),Z1042,Z1042⟩,⟨Z1758,(R Z5608 u102 102),Z1758,Z1758⟩,⟨(R u113 Z2514 113),Z6412,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u40 Z372 40),Z3881,(R (R Z7478 u16 16) u80 80),(R u40 Z372 40)⟩,⟨(R u20 Z1207 20),Z5068,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 (R u39 Z1980 39) 40),(R (R Z5735 u60 60) u124 124),(R u40 (R u39 Z1980 39) 40),(R u40 (R u39 Z1980 39) 40)⟩,⟨Z2742,(R Z6755 u68 68),Z2742,Z2742⟩⟩,⟨⟨Z541,(R (R Z4410 u60 60) u124 124),(R Z7642 u88 88),Z541⟩,⟨Z1384,(R Z5238 u102 102),Z1384,Z1384⟩,⟨Z2188,(R Z5864 u126 126),Z2188,Z2188⟩,⟨Z2964,(R Z6850 u68 68),Z2964,Z2964⟩⟩,⟨⟨(R Z721 u80 80),(R Z4702 u126 126),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),(R Z5471 u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z6152,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R (R Z7188 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R (R Z7417 u16 16) u80 80),Z261⟩,⟨Z1111,(R Z4899 u126 126),Z1111,Z1111⟩,⟨(R Z1813 u103 103),(R (R Z5644 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2550 113),(R Z6470 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z455,(R (R Z4040 u60 60) u124 124),Z7497,Z455⟩,⟨(R u29 Z1255 29),Z5122,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u40 (R u39 Z2039 39) 40),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u40 (R u39 Z2039 39) 40),(R u40 (R u39 Z2039 39) 40)⟩,⟨Z2787,(R (R (R Z6786 u16 16) u68 68) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z560,Z4527,(R Z7686 u88 88),Z560⟩,⟨Z1410,Z5272,Z1410,Z1410⟩,⟨Z2223,(R Z5966 u68 68),Z2223,Z2223⟩,⟨Z3018,(R (R Z6939 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4742 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R Z5502 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),Z6270,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3422,(R Z7236 u88 88),Z3422,Z3422⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34237 ok34237)
