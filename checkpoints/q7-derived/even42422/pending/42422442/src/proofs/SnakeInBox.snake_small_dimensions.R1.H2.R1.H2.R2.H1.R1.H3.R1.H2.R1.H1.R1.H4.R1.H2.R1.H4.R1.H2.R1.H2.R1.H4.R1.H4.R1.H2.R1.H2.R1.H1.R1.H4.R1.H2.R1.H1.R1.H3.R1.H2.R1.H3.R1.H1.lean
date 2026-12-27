import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s38293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 6051198665889813790732) (lf 57349)) (node (lf 1279055281468375052) (lf 1008913530458210348) (lf 9076870049835984470086) (lf 1279055281468375052)) (node (lf 12684992669) (lf 1143997876692156440) (lf 12684992669) (lf 12684992669)) (node (lf 123709958095056) (lf 9371954905720602493000) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11208417415) (lf 3424599) (lf 135249863294996) (lf 11208417415)) (node (lf 128104447402149) (lf 1008911876090257472) (lf 128104447402149) (lf 128104447402149)) (node (lf 1646665) (lf 9371900838335818137628) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 936826796073680910) (lf 16040911047) (lf 16040911047))) (node (node (lf 774704907479523466) (lf 864770297789153296) (lf 129754720993336) (lf 774704907479523466)) (node (lf 532525) (lf 9371648630159615164432) (lf 532525) (lf 532525)) (node (lf 1504262754050555918) (lf 7822230229749414133804) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 2007283) (lf 1098968479434702884) (lf 2007283) (lf 2007283))) (node (node (lf 99516071190661) (lf 878300893853155356) (lf 882796792335859750) (lf 99516071190661)) (node (lf 7010591510958326464662) (lf 756690509505986584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104419557713788998) (lf 7379517383576880857140) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1720444884832141422) (lf 140753461534830) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1335431) (lf 3424565) (lf 1153035863212032012) (lf 1335431)) (node (lf 319523) (lf 954858789453594670) (lf 140753461166168) (lf 319523)) (node (lf 12819292335) (lf 6641602571436743295004) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 698134917183275016) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3440993) (lf 10067050518) (lf 110512261111943)) (node (lf 90068884478223274941366282) (lf 116561319460940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 954858789789138990) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 85222083985428) (lf 15906726091) (lf 15906726091))) (node (node (lf 95667176464522) (lf 1008913528579162128) (lf 127556637229126) (lf 95667176464522)) (node (lf 64324987412517) (lf 7379472327789397770256) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510223433) (lf 9371810775139363586092) (lf 6510223433) (lf 6510223433)) (node (lf 69826975162455) (lf 891813891691561016) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3691192343) (lf 1008892084880957468) (lf 882806687940509752) (lf 3691192343)) (node (lf 12416639157) (lf 900812294651969560) (lf 12416639157) (lf 12416639157)) (node (lf 48934106505241) (lf 963869282075770932) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067201) (lf 675614716802023432) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 129751902421006) (lf 2483200005)) (node (lf 99517145063557) (lf 963877534721294388) (lf 99517145063557) (lf 99517145063557)) (node (lf 614467) (lf 9371729701549977747484) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1098963530357309448) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399556) (lf 3195253) (lf 8560181045397803286550) (lf 7379454317793767399556)) (node (lf 130303739125901) (lf 1008923970718318659) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044949476249747652) (lf 954868685393788992) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8523735087) (lf 1098963531296833558) (lf 8523735087) (lf 8523735087))) (node (node (lf 114908697059465) (lf 878300893584719896) (lf 16375513176) (lf 114908697059465)) (node (lf 103915996881045) (lf 810727102864588816) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430134419) (lf 7084360467899201519662) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323415) (lf 1107993270875504708) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 963853893275631750) (lf 11275624524) (lf 9002902928456405270596) (lf 963853893275631750)) (node (lf 12416524441) (lf 6715398552731947221016) (lf 12416524441) (lf 12416524441)) (node (lf 1827027) (lf 7896107283534492270646) (lf 1827027) (lf 1827027)) (node (lf 3482023) (lf 7674674271766769500168) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3391821) (lf 1153049057485979662) (lf 1543577607)) (node (lf 10847144912192639614982) (lf 1008913531129298998) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954873085387358340) (lf 864776895462899740) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15369543845) (lf 1044920335097200652) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3506559) (lf 134151425392676) (lf 42333143965709)) (node (lf 131403384971431) (lf 684626313297985552) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132458639373) (lf 1008923975550238806) (lf 51132458639373) (lf 51132458639373)) (node (lf 893033) (lf 15838961772) (lf 893033) (lf 893033))) (node (node (lf 1220629) (lf 963853888912908312) (lf 828752497295687716) (lf 1220629)) (node (lf 65424633159703) (lf 8265006115321614434320) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470204565) (lf 7896071250339426730030) (lf 134704470204565) (lf 134704470204565)) (node (lf 135256306679992) (lf 1107999867945271376) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10330573028832560988180) (lf 810742501865848876) (lf 9076870048736472842308) (lf 10330573028832560988180)) (node (lf 1400987) (lf 819738700165857304) (lf 1400987) (lf 1400987)) (node (lf 15101304989) (lf 9371846814931498893376) (lf 15101304989) (lf 15101304989)) (node (lf 3162391) (lf 8560226073697495678984) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155655) (lf 3260709) (lf 114358605185036) (lf 155655)) (node (lf 10478164998020038557708) (lf 810743601377476654) (lf 1098992666073038928) (lf 10478164998020038557708)) (node (lf 4362592311) (lf 8265105198911463276568) (lf 4362592311) (lf 4362592311)) (node (lf 843877) (lf 1008923970718318668) (lf 843877) (lf 843877))) (node (node (lf 1122313) (lf 3211609) (lf 8560172037099036901396) (lf 1122313)) (node (lf 101716168319113) (lf 1144021520621748288) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 810742502201393196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 1071941932995690510) (lf 15503777959) (lf 15503777959))) (node (node (lf 3154255887) (lf 79169937760272) (lf 17181376568) (lf 3154255887)) (node (lf 3691421747) (lf 819747500822282256) (lf 3691421747) (lf 3691421747)) (node (lf 663629) (lf 7084369473998944649260) (lf 663629) (lf 663629)) (node (lf 2007269) (lf 882796796832153638) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670533) (lf 864776894858919964) (lf 8781541983078813581350) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 6715317487938654404632) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116066455) (lf 9371765743541136310324) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304358953199) (lf 76974940848136) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1597579) (lf 3424567) (lf 81373390077966) (lf 1597579)) (node (lf 1368227) (lf 1144021519413788718) (lf 1153052362329145452) (lf 1368227)) (node (lf 1581121) (lf 774704902915325980) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 10402988040) (lf 1990887) (lf 1990887))) (node (node (lf 92919001325701) (lf 3539297) (lf 7305649325995941199894) (lf 92919001325701)) (node (lf 11745452171) (lf 139648916504652) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 819754099502661684) (lf 57730333745161) (lf 57730333745161)) (node (lf 1071986469458493610) (lf 1107970730417373204) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 135253218738246) (lf 9346855575561)) (node (lf 64324987297813) (lf 9371720687753653223440) (lf 64324987297813) (lf 64324987297813)) (node (lf 123159329702032) (lf 9371846803936382615596) (lf 123159329702032) (lf 123159329702032)) (node (lf 13798700558169410289718) (lf 1107986673805738040) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 5838659603) (lf 1144021518205829148) (lf 1153030368606601272) (lf 5838659603)) (node (lf 101717107875993) (lf 1008898685709058072) (lf 101717107875993) (lf 101717107875993)) (node (lf 53332287234073) (lf 8265096207105371308084) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 107761266884616) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 17181032462) (lf 10000343173)) (node (lf 125906229502117) (lf 1144013272338382900) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663171) (lf 7822230220953321111580) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 698136016963354636) (lf 7852564549) (lf 7852564549))) (node (node (lf 9814001136676590682123) (lf 3277175) (lf 1153035863883120662) (lf 9814001136676590682123)) (node (lf 1062944631225090188) (lf 1144031966183538774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044949476249747592) (lf 109962437689416) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1144045712696983726) (lf 11006861348) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 114358941237388) (lf 878301993096364056) (lf 130857453863016) (lf 114358941237388)) (node (lf 9002857885867424759972) (lf 9371756716550672252944) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 7896017207143898185774) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577896681) (lf 108862053744710) (lf 16577896681) (lf 16577896681))) (node (node (lf 963870385950048390) (lf 116559507521603) (lf 8560226106682844512324) (lf 963870385950048390)) (node (lf 1007677) (lf 7895990173451506008088) (lf 1007677) (lf 1007677)) (node (lf 1728667) (lf 963870381587398710) (lf 1728667) (lf 1728667)) (node (lf 3211529) (lf 882780299661443080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3539277) (lf 675621313871790100) (lf 2617368583)) (node (lf 100616656707719) (lf 900825483422752832) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 9371810766343270563868) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1107970729880502284) (lf 7047274567) (lf 7047274567))) (node (node (lf 80999653353768227677749252) (lf 878285499884830736) (lf 107763280150566) (lf 80999653353768227677749252)) (node (lf 1071961176664260774) (lf 9371630615761105649680) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827885064449117683724) (lf 6715398563727063498796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7986913395) (lf 16510050422) (lf 7986913395) (lf 7986913395))) (node (node (lf 46731190542357) (lf 1143997876692082712) (lf 1153029267752779812) (lf 46731190542357)) (node (lf 135802102669491) (lf 7896107262643771342864) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098995421161226388) (lf 9371846805035894243374) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007731) (lf 134150821412952) (lf 1007731) (lf 1007731))) (node (node (lf 101715094462601) (lf 878307491996762156) (lf 8560226107782356140102) (lf 101715094462601)) (node (lf 4362575917) (lf 9371765728147973521432) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 1144019866924712000) (lf 15101321431) (lf 15101321431)) (node (lf 3522841) (lf 1071931485487562760) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211559) (lf 130851279847436) (lf 77978150488493595035746308)) (node (lf 990895282651873428) (lf 878307492130979886) (lf 1153051260938453072) (lf 990895282651873428)) (node (lf 516151) (lf 783718704608559132) (lf 516151) (lf 516151)) (node (lf 942183) (lf 9371954912317672259668) (lf 942183) (lf 942183))) (node (node (lf 9740205143286557491204) (lf 3391835) (lf 1153030366190682132) (lf 9740205143286557491204)) (node (lf 828755251310133384) (lf 954873085252239432) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 57730333745223) (lf 954857690277511212) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257865) (lf 698140415546802196) (lf 15638257865) (lf 15638257865))) (node (node (lf 122891) (lf 954852740864573456) (lf 127556503011396) (lf 122891)) (node (lf 12148170899) (lf 954855489643642896) (lf 12148170899) (lf 12148170899)) (node (lf 794705) (lf 7896026213243641315372) (lf 794705) (lf 794705)) (node (lf 16443547829) (lf 1044926383417786406) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822122132367603810436) (lf 107212853313564) (lf 1062940778773020710) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 7895909108658213191704) (lf 31339772813337) (lf 31339772813337)) (node (lf 1108003719927611542) (lf 7896071253637961613364) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061708850118846) (lf 81372987424776) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 1089541) (lf 3277113) (lf 1153003977508569102) (lf 1089541)) (node (lf 10773132750418740527108) (lf 864790088998453300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1153027620231151800) (lf 9371720694350722990108) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925315) (lf 828747552714588168) (lf 1925315) (lf 1925315))) (node (node (lf 110511187435657) (lf 3178857) (lf 7305739397988488773654) (lf 110511187435657)) (node (lf 3020251173) (lf 963886874261880899) (lf 3020251173) (lf 3020251173)) (node (lf 110514274869385) (lf 1144013272673927220) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726061) (lf 747682760361295894) (lf 15906726061) (lf 15906726061))) (node (node (lf 44531361898505) (lf 92369177829400) (lf 129756331606096) (lf 44531361898505)) (node (lf 101716973740181) (lf 7379481334988652527632) (lf 101716973740181) (lf 101716973740181)) (node (lf 123159329702032) (lf 1144008871808434220) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880247) (lf 936856485035114564) (lf 16577880247) (lf 16577880247))) (node (node (lf 100615582834835) (lf 107214062026798) (lf 1107986671322464312) (lf 100615582834835)) (node (lf 106115288703129) (lf 6715389545532692463640) (lf 106115288703129) (lf 106115288703129)) (node (lf 761939) (lf 9371954894725486215220) (lf 761939) (lf 761939)) (node (lf 3195139) (lf 127552476479496) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 1153029266276384782) (lf 11074117765)) (node (lf 8412526040113757855906) (lf 878307492667850806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 7084369465202851627036) (lf 55531042086981) (lf 55531042086981)) (node (lf 16443580645) (lf 10403020812) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 3187075) (lf 91270471270436) (lf 13624270987)) (node (lf 1433647) (lf 5756068777307456864272) (lf 1433647) (lf 1433647)) (node (lf 5167996939) (lf 1144024267790205000) (lf 5167996939) (lf 5167996939)) (node (lf 1144045712696983726) (lf 13154607172) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1543675923) (lf 900809545872900120) (lf 130857722298476) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 7822239221555506102288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 7379517380278345973806) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577798329) (lf 1098987171132375110) (lf 16577798329) (lf 16577798329))) (node (node (lf 48929945346069) (lf 123156577935456) (lf 1071964470836396100) (lf 48929945346069)) (node (lf 1548467) (lf 7084360455804573614104) (lf 1548467) (lf 1548467)) (node (lf 6510321749) (lf 9371900852629469298742) (lf 6510321749) (lf 6510321749)) (node (lf 3457291) (lf 1153029265873731592) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3539279) (lf 107762072190996) (lf 4765048839)) (node (lf 127005875364007) (lf 107215269232704) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 8265042150715703230492) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 10403037198) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049483) (lf 774708755769425936) (lf 134151559610406) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 6641530507245635469328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449747527) (lf 7822203208151649861676) (lf 7449747527) (lf 7449747527)) (node (lf 1108019665060905138) (lf 747687708499165220) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 86321931657363) (lf 774708756574732316) (lf 1062939679261392932) (lf 86321931657363)) (node (lf 135802102669463) (lf 963849490866470928) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 1144009971320061998) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443613405) (lf 1062977065811017832) (lf 16443613405) (lf 16443613405))) (node (node (lf 101165338640532) (lf 94563100811308) (lf 1062958370959065158) (lf 101165338640532)) (node (lf 4094009373) (lf 7896071238244798824472) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 8265105220901695832128) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473693) (lf 8707908112678497615880) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1153011673955860492) (lf 1335429)) (node (lf 19193643030) (lf 900827139535339566) (lf 140753058463832) (lf 19193643030)) (node (lf 1040447) (lf 963862689703706652) (lf 1040447) (lf 1040447)) (node (lf 942147) (lf 90170356359204) (lf 942147) (lf 942147))) (node (node (lf 92918464454791) (lf 3539291) (lf 1153055654958497812) (lf 92918464454791)) (node (lf 1044936279962468488) (lf 1144024264971190339) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57729796874309) (lf 810743601713020974) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638012073) (lf 828747553519894548) (lf 15638012073) (lf 15638012073))) (node (node (lf 96216999387271) (lf 963849490866397200) (lf 135253084520516) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 6420241635954756255760) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448841) (lf 864785691555921964) (lf 5436448841) (lf 5436448841)) (node (lf 16443416757) (lf 1107976778201088038) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309060) (lf 963859940924637212) (lf 140748629147686) (lf 7822230220957885309060)) (node (lf 1405158271937314840) (lf 783718704340123672) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106603593) (lf 7822320306140008218676) (lf 48934106603593) (lf 48934106603593)) (node (lf 2105599) (lf 82472499068936) (lf 2105599) (lf 2105599)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 107761669537806) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 107214463926324) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140750441906360) (lf 783712102170083356) (lf 140750441906360) (lf 140750441906360)) (node (lf 8929278100447367282850) (lf 85221278679048) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 882787996242837526) (lf 7379382255801213173892)) (node (lf 7315234853) (lf 1008922877850550356) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035269) (lf 1008906383364194358) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 936833944711200790) (lf 909419) (lf 909419))) (node (node (lf 5435957261) (lf 783709901133471768) (lf 17181573200) (lf 5435957261)) (node (lf 103916265447573) (lf 8264925050528321617936) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 8265105209906579554348) (lf 14430150867) (lf 14430150867)) (node (lf 16577781975) (lf 1044942876092203076) (lf 16577781975) (lf 16577781975))) (node (node (lf 118209782161559) (lf 105564391891008) (lf 891820484265033796) (lf 118209782161559)) (node (lf 12416622745) (lf 7895981166252251250712) (lf 12416622745) (lf 12416622745)) (node (lf 1827037) (lf 7896071254737473241142) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 17180983304) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3293511) (lf 8781587005880947834894) (lf 13221798021)) (node (lf 1368103) (lf 954863187500105782) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 7896026204447548293148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906676933) (lf 882790748511567884) (lf 15906676933) (lf 15906676933))) (node (node (lf 24740957888523) (lf 3383707) (lf 11006574628) (lf 24740957888523)) (node (lf 7449468943) (lf 6641512492847125954576) (lf 7449468943) (lf 7449468943)) (node (lf 42336231399437) (lf 139649252048972) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449944145) (lf 13959913552) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161191059) (lf 954852741401444376) (lf 135256305746036) (lf 14161191059)) (node (lf 65424767508519) (lf 7379562399781945344016) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 9371765740242601426990) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17248886969) (lf 1044949473161969744) (lf 17248886969) (lf 17248886969))) (node (node (lf 31337759285257) (lf 139651064332414) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 1564843) (lf 8264952076524132401176) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 900825483691229248) (lf 6241820701) (lf 6241820701)) (node (lf 3244301) (lf 8707754990291166740488) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355786375) (lf 3473749) (lf 127553281785876) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 963875884313002048) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 963880284776317062) (lf 1008892084881031196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577798375) (lf 828747553117241358) (lf 16577798375) (lf 16577798375))) (node (node (lf 95118293049477) (lf 878297594512916496) (lf 108863999754296) (lf 95118293049477)) (node (lf 4362461201) (lf 702640711807500304) (lf 4362461201) (lf 4362461201)) (node (lf 7449665551) (lf 6715425585324827770924) (lf 7449665551) (lf 7449665551)) (node (lf 1675403390463148084) (lf 90170356072484) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 117108525670547) (lf 783712101566103580) (lf 140748494929956) (lf 117108525670547)) (node (lf 105015642742935) (lf 9371900831738748370960) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426781003847) (lf 8265105211006091182126) (lf 65426781003847) (lf 65426781003847)) (node (lf 140753864720572) (lf 1071986464089030764) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1286299) (lf 954870334929666092) (lf 8781695123058330501190) (lf 1286299)) (node (lf 1581245) (lf 9371846792941266337816) (lf 1581245) (lf 1581245)) (node (lf 193520556769360) (lf 1144024264971223112) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408159) (lf 5460875833932270125068) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 90169349013516) (lf 155653)) (node (lf 1279072873654419468) (lf 1144008874291871788) (lf 1153052359779008582) (lf 1279072873654419468)) (node (lf 1548461) (lf 7896161310237346398232) (lf 1548461) (lf 1548461)) (node (lf 140752589668572) (lf 963886874261880908) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 13355901063) (lf 3473751) (lf 17181081620) (lf 13355901063)) (node (lf 101716168335497) (lf 1008913531800387648) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120453701) (lf 9371909845535072895004) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911015) (lf 85221681332238) (lf 16040911015) (lf 16040911015))) (node (node (lf 774704907278172292) (lf 878307490117713936) (lf 130854232637496) (lf 774704907278172292)) (node (lf 368657) (lf 774711504548495376) (lf 368657) (lf 368657)) (node (lf 1712209) (lf 7896017206044386557996) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 1098968477287219236) (lf 16443662517) (lf 16443662517))) (node (node (lf 117108257235077) (lf 819744752848519196) (lf 8781532975879558823974) (lf 117108257235077)) (node (lf 9076653869361651925158) (lf 6346382606463792283672) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12617969311018801217558) (lf 819754093328646196) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1720444884832141374) (lf 1108019659154571380) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 1597575) (lf 3506485) (lf 140746884317196) (lf 1597575)) (node (lf 352291) (lf 1008901984982138926) (lf 140753863868504) (lf 352291)) (node (lf 17114325175) (lf 6715389547731715719196) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 698136016694919176) (lf 1876163) (lf 1876163))) (node (node (lf 84122371432581) (lf 3473761) (lf 130851950936086) (lf 84122371432581)) (node (lf 11745468587) (lf 117653516156995) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 963865989043896366) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 1044920335634071572) (lf 15906726059) (lf 15906726059))) (node (node (lf 95667176464518) (lf 1143993478645309456) (lf 129755660517446) (lf 95667176464518)) (node (lf 31339638464533) (lf 774698305845559312) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510223377) (lf 900814488574951468) (lf 6510223377) (lf 6510223377)) (node (lf 69826975031351) (lf 936849887965347896) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838675991) (lf 1008913529384468508) (lf 8781532985775163473976) (lf 5838675991)) (node (lf 106115288719529) (lf 92369177903128) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287332425) (lf 1008905279020564532) (lf 53332287332425) (lf 53332287332425)) (node (lf 141304358772929) (lf 1153003977105915912) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 130851414065166) (lf 4630683653)) (node (lf 125906229469349) (lf 1008905283517022260) (lf 125906229469349) (lf 125906229469349)) (node (lf 680003) (lf 7084360458003596869660) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1107970729612066824) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3277173) (lf 1153030366324899862) (lf 1138699)) (node (lf 130303739076749) (lf 1008923977362178134) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 963875884648546368) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 140203773485231) (lf 1107970730551590934) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 114908697043081) (lf 819738698689306648) (lf 16509747288) (lf 114908697043081)) (node (lf 134702859460757) (lf 7822230214356251344912) (lf 134702859460757) (lf 134702859460757)) (node (lf 8929188018558074372242) (lf 7379508373079091216430) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204310192311) (lf 140750642962500) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963870386017198226) (lf 11274911811) (lf 9076689904751377694788) (lf 963870386017198226)) (node (lf 7084382990303170461848) (lf 7084333434206809341976) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827019) (lf 8265042165009354391606) (lf 1827019) (lf 1827019)) (node (lf 3514795) (lf 1153022668803866632) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3440973) (lf 82473304375316) (lf 2617319431)) (node (lf 100617059377319) (lf 1144014371850010678) (lf 100617059377319) (lf 100617059377319)) (node (lf 1026930679425286276) (lf 7822284264148849655836) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 1062934733606715404) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3539327) (lf 135250937036836) (lf 42334217707533)) (node (lf 131404458746023) (lf 7822104113566684741648) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 1144031964371599446) (lf 59928551661581) (lf 59928551661581)) (node (lf 893009) (lf 15973179502) (lf 893009) (lf 893009))) (node (node (lf 15944596496403) (lf 963877532842246168) (lf 7305793448880598712356) (lf 15944596496403)) (node (lf 93694038668630720082395158) (lf 9371810759746200797200) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269653364932) (lf 8265006131814288850990) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140753999036600) (lf 140751448268880) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 10330573028832560988168) (lf 878300894926897196) (lf 1153052359644790852) (lf 10330573028832560988168)) (node (lf 855787295240175770) (lf 7822239225953552613400) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 954868679756578880) (lf 1810645) (lf 1810645)) (node (lf 3277079) (lf 1153035862943596552) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 548871) (lf 3309861) (lf 9395961868) (lf 548871)) (node (lf 103914386137229) (lf 819750800632234030) (lf 1107999865461997648) (lf 103914386137229)) (node (lf 4362592303) (lf 9371909843336049639448) (lf 4362592303) (lf 4362592303)) (node (lf 942181) (lf 1144031961552699468) (lf 942181) (lf 942181))) (node (node (lf 9739988966106397196292) (lf 3277145) (lf 8781532965983954173972) (lf 9739988966106397196292)) (node (lf 128105521160357) (lf 109956263641123) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852103) (lf 864785697729937452) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266164902) (lf 1071934784895041550) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 139279) (lf 89619861962768) (lf 108864805060676) (lf 139279)) (node (lf 3691405331) (lf 864783497096069136) (lf 3691405331) (lf 3691405331)) (node (lf 5436448785) (lf 7379517379178834346028) (lf 5436448785) (lf 5436448785)) (node (lf 2007253) (lf 891803996086911014) (lf 2007253) (lf 2007253))) (node (node (lf 117110136348821) (lf 900805692213452828) (lf 1153030367398641702) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 7084252369413516525592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568553951430) (lf 7379562419573154644020) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304358887615) (lf 1152998479547695112) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335443) (lf 3506487) (lf 7305586271203111387150) (lf 1335443)) (node (lf 1400995) (lf 819754091852234787) (lf 1153055660864077932) (lf 1400995)) (node (lf 4362575929) (lf 7822194192156302082076) (lf 4362575929) (lf 4362575929)) (node (lf 1892547) (lf 9127813128) (lf 1892547) (lf 1892547))) (node (node (lf 110511187370117) (lf 3162467) (lf 738672808166719510) (lf 110511187370117)) (node (lf 15772016811) (lf 139646433067075) (lf 15772016811) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 864790095776448564) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1941613) (lf 10403102742) (lf 1941613) (lf 1941613))) (node (node (lf 1140973581) (lf 734172511369134104) (lf 17181491270) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 6641611572038928285712) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027391120) (lf 954857684640301100) (lf 14027391120) (lf 14027391120)) (node (lf 113039213249465437307715638) (lf 140749837656120) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 47832446984211) (lf 94569275613228) (lf 936849883469054008) (lf 47832446984211)) (node (lf 12416639145) (lf 1144006674530418712) (lf 12416639145) (lf 12416639145)) (node (lf 103971162662587912732344344) (lf 9371900851529957670964) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17248821441) (lf 108860778528776) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 738668410120208398) (lf 11074084997)) (node (lf 125905692565637) (lf 1144021519816441908) (lf 125905692565637) (lf 125905692565637)) (node (lf 1728707) (lf 7896017197248293535772) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 698139315498287116) (lf 7852564517) (lf 7852564517))) (node (node (lf 9597722763) (lf 3309943) (lf 1071939182068957206) (lf 9597722763)) (node (lf 1062952877763674252) (lf 1144037461594194016) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044949476249731208) (lf 954873083440300104) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407344877742) (lf 11141341222) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114358941237384) (lf 864780748853870616) (lf 134155988795496) (lf 114358941237384)) (node (lf 9002857885867424759956) (lf 7084369458605781860368) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 8264952088618760306734) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896633) (lf 1044943975603830854) (lf 16577896633) (lf 16577896633))) (node (node (lf 1253401) (lf 116561320149076) (lf 1153035866970128452) (lf 1253401)) (node (lf 1007679) (lf 8264925054926368129048) (lf 1007679) (lf 1007679)) (node (lf 1663131) (lf 1008906378532192310) (lf 1663131) (lf 1663131)) (node (lf 3260681) (lf 8560172030501967134728) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 90169885884436) (lf 4764852231)) (node (lf 127005875314855) (lf 900827140743299136) (lf 127005875314855) (lf 127005875314855)) (node (lf 5839069255) (lf 900805692481929244) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 140747891376140) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 734172510832263184) (lf 114360350015526) (lf 81000834017446539126980612)) (node (lf 1071952929991475342) (lf 756690508969115664) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100344827939109294114947084) (lf 7084333445201925619756) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577896691) (lf 16509788278) (lf 16577896691) (lf 16577896691))) (node (node (lf 46732801155093) (lf 1144021517937393688) (lf 891802892078989348) (lf 46732801155093)) (node (lf 135802505339063) (lf 8265042144118633463824) (lf 135802505339063) (lf 135802505339063)) (node (lf 9003002017000365523092) (lf 954858784151928878) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007723) (lf 135250333057112) (lf 1007723) (lf 1007723))) (node (node (lf 101715094446217) (lf 900814494413422636) (lf 9076734941847163109446) (lf 101715094446217)) (node (lf 4362575901) (lf 7379562404179991855128) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 7896161332227578953792) (lf 17114603743) (lf 17114603743)) (node (lf 3375389) (lf 1098953083654438920) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 134149814779916) (lf 1106053)) (node (lf 990895282651873420) (lf 900815587817930787) (lf 1153052360450097232) (lf 990895282651873420)) (node (lf 8523341879) (lf 864783497901375516) (lf 8523341879) (lf 8523341879)) (node (lf 843843) (lf 9371954913417183887446) (lf 843843) (lf 843843))) (node (node (lf 9740205143287027277830) (lf 3440987) (lf 936830092259754004) (lf 9740205143287027277830)) (node (lf 1044936279962468516) (lf 963880282359513160) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 48933166964745) (lf 963864889532268588) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257833) (lf 10403086356) (lf 15638257833) (lf 15638257833))) (node (node (lf 3154239499) (lf 954842291477438480) (lf 129755526299716) (lf 3154239499)) (node (lf 16308936883) (lf 963862688898400272) (lf 16308936883) (lf 16308936883)) (node (lf 6510223377) (lf 8264961094718503436332) (lf 6510223377) (lf 6510223377)) (node (lf 16443416757) (lf 1062940781927301158) (lf 16443416757) (lf 16443416757))) (node (node (lf 7822230220957885309074) (lf 954852741669879836) (lf 1071947978161979430) (lf 7822230220957885309074)) (node (lf 35737953558553) (lf 8264843990133075312664) (lf 35737953558553) (lf 35737953558553)) (node (lf 1108007568553853078) (lf 8265006135112823734324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153061708849987774) (lf 7674512142180183867400) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 872488965) (lf 3359035) (lf 90169483231246) (lf 872488965)) (node (lf 10773348927599370608674) (lf 900818886352986164) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231151800) (lf 6641611578635998052380) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925283) (lf 882790748243132424) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3211625) (lf 7674674279463350894614) (lf 110512261177481)) (node (lf 24741897609229) (lf 963886881576763476) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 864791195288076342) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 882790749182656534) (lf 15906676909) (lf 15906676909))) (node (node (lf 5435957263) (lf 107213659242520) (lf 130855843250256) (lf 5435957263)) (node (lf 99517816152213) (lf 783705505100316688) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 7896161321232462676012) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 936856482887630916) (lf 17114783975) (lf 17114783975))) (node (node (lf 118207768879251) (lf 98967322124340) (lf 140749837107256) (lf 118207768879251)) (node (lf 12953526453) (lf 7084324427007554584600) (lf 12953526453) (lf 12953526453)) (node (lf 761931) (lf 7379562420672666271798) (lf 761931) (lf 761931)) (node (lf 3219847) (lf 130851011411976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 891790797451083790) (lf 13221601413)) (node (lf 8412490009117514285188) (lf 900819985864613942) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 7379517370382741323804) (lf 46734412128261) (lf 46734412128261)) (node (lf 15638241477) (lf 738675560435449868) (lf 15638241477) (lf 15638241477))) (node (node (lf 13624500363) (lf 3219847) (lf 101166076067876) (lf 13624500363)) (node (lf 7449468971) (lf 756688309945827344) (lf 7449468971) (lf 7449468971)) (node (lf 614411) (lf 116559507521612) (lf 614411) (lf 614411)) (node (lf 7449976937) (lf 13154345028) (lf 7449976937) (lf 7449976937))) (node (node (lf 10109185075051545919507) (lf 900803493190197272) (lf 135255768875116) (lf 10109185075051545919507)) (node (lf 1499191) (lf 7896026197850478526480) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 819750794793762862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248985321) (lf 1107994370387132486) (lf 17248985321) (lf 17248985321))) (node (node (lf 31337759301641) (lf 123156577386563) (lf 1098986069003272260) (lf 31337759301641)) (node (lf 1548459) (lf 7379508360984463310872) (lf 1548459) (lf 1548459)) (node (lf 6510321741) (lf 8265105215404137693238) (lf 6510321741) (lf 6510321741)) (node (lf 3522827) (lf 7674737322161552801800) (lf 3522827) (lf 3522827)))) (node (node (node (lf 9597689991) (lf 3375445) (lf 108861583835156) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 954868685058244672) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127007083520135) (lf 9371846795140289593372) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 9530466318) (lf 7986798631) (lf 7986798631))) (node (node (lf 86321394720901) (lf 774698305241579536) (lf 135251071254566) (lf 86321394720901)) (node (lf 4362461229) (lf 6715317483540607893520) (lf 4362461229) (lf 4362461229)) (node (lf 5436399631) (lf 7895990184446622285868) (lf 5436399631) (lf 5436399631)) (node (lf 2007157) (lf 828752501791981604) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190675) (lf 774704902311346204) (lf 1071946878650351652) (lf 99516071190675)) (node (lf 100617327796375) (lf 1008885487811264528) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 7896161322331974303790) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443613373) (lf 1071984265065775208) (lf 16443613373) (lf 16443613373))) (node (node (lf 828746454143238280) (lf 107213927055404) (lf 1071965570348023878) (lf 828746454143238280)) (node (lf 12953559221) (lf 8265006119719660945432) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401323098192) (lf 9371909865326282195008) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490077) (lf 8781695088973470040072) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3244337) (lf 1153012773467504652) (lf 1597573)) (node (lf 19193643022) (lf 95668450983982) (lf 1099008059235991640) (lf 19193643022)) (node (lf 12953575607) (lf 1008898685977493532) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 114359612170320) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499207) (lf 3318163) (lf 101165136543766) (lf 110510650499207)) (node (lf 1044936279962452104) (lf 1144024269602144328) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 44535120437257) (lf 864786797241565230) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 882790749048438804) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 17181474884) (lf 783705509597364358)) (node (lf 1482805) (lf 6641602564839673528336) (lf 1482805) (lf 1482805)) (node (lf 6510223437) (lf 7822284272944942678060) (lf 6510223437) (lf 6510223437)) (node (lf 134705544077493) (lf 140748629696550) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1237015) (lf 963856087936163868) (lf 9076870032243798425638) (lf 1237015)) (node (lf 106115288719541) (lf 810740302104395800) (lf 106115288719541) (lf 106115288719541)) (node (lf 48934106603545) (lf 7896107282434980642868) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067233) (lf 6789077433839769534472) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 108861181181966) (lf 1409392645)) (node (lf 99517413531813) (lf 954862087988478004) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 7822203199355556839452) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1044920334828765192) (lf 1876069) (lf 1876069))) (node (node (lf 7379454313395251101828) (lf 3375473) (lf 1153029266813255702) (lf 7379454313395251101828)) (node (lf 7315234829) (lf 1144030864524427348) (lf 7315234829) (lf 7315234829)) (node (lf 114912455598217) (lf 1144014372185554998) (lf 114912455598217) (lf 114912455598217)) (node (lf 1040495) (lf 85222218203158) (lf 1040495) (lf 1040495))) (node (node (lf 5435957257) (lf 783715955561054232) (lf 15570108504) (lf 5435957257)) (node (lf 101716973625493) (lf 9371729694952907980816) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 9371909854331165917228) (lf 16309199059) (lf 16309199059)) (node (lf 16577781943) (lf 1062957274601717828) (lf 16577781943) (lf 16577781943))) (node (node (lf 118209782145171) (lf 105564391104576) (lf 8560181070686570725444) (lf 118209782145171)) (node (lf 106115288604825) (lf 8264916047727113371672) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810643) (lf 8265006136212335362102) (lf 1810643) (lf 1810643)) (node (lf 3326211) (lf 1153011673687425032) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7231862348606289805445) (lf 3342663) (lf 1062927584633487374) (lf 7231862348606289805445)) (node (lf 10846928735012479320070) (lf 954870335600754742) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 8264961085922410414108) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 891797947766325260) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3408255) (lf 127554355527716) (lf 42333143932939)) (node (lf 61026049810471) (lf 6715299469142098378768) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928820162629) (lf 963886879764824148) (lf 59928820162629) (lf 59928820162629)) (node (lf 909417) (lf 1269848) (lf 909417) (lf 909417))) (node (node (lf 12013723795) (lf 954846689523949592) (lf 17181868148) (lf 12013723795)) (node (lf 65424767508503) (lf 864770298393133072) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726246480931749908) (lf 7379562416274619760686) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140753999134952) (lf 1062963871671484496) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 48929945329673) (lf 783720904101576748) (lf 1153049061109858372) (lf 48929945329673)) (node (lf 1564827) (lf 9371756720948718764056) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 7822320312737077985344) (lf 6241755165) (lf 6241755165)) (node (lf 3522835) (lf 8781541966586139164680) (lf 3522835) (lf 3522835)))) (node (node (node (lf 10134610055) (lf 3539285) (lf 129752305074196) (lf 10134610055)) (node (lf 8486322024707295297670) (lf 963875879145463872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035937878814244998) (lf 1144000075715411996) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257863) (lf 882790748645785614) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 810737552788455440) (lf 114361557975096) (lf 6346382602072256233604)) (node (lf 532527) (lf 7822122127965194256400) (lf 532527) (lf 532527)) (node (lf 1504262754050588742) (lf 7084360466799689891884) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 13724904574675183108148) (lf 1044925283906158628) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 86321931657349) (lf 878297595318222876) (lf 8781695104366632828964) (lf 86321931657349)) (node (lf 135802505322663) (lf 8265105194513416765456) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 9371909855430677545006) (lf 47834326425623) (lf 47834326425623)) (node (lf 140753327849660) (lf 1099008061853302892) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1269907) (lf 963864889196724268) (lf 9076843028238220197958) (lf 1269907)) (node (lf 12685058221) (lf 954846689524023320) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 7896161336625625464904) (lf 141302345490641) (lf 141302345490641)) (node (lf 3440927) (lf 78074720927756) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 101164465455116) (lf 548869)) (node (lf 1279072875734867988) (lf 1144008871808360492) (lf 1153055658313941062) (lf 1279072875734867988)) (node (lf 1548445) (lf 8265096191712208519192) (lf 1548445) (lf 1548445)) (node (lf 140752589668560) (lf 1008922871206674508) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 13356032135) (lf 3490135) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 128105521160359) (lf 1144019869408149568) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964805) (lf 9371954881531346681884) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 1044920335231418382) (lf 16577781959) (lf 16577781959))) (node (node (lf 774704907479523460) (lf 900809545336029200) (lf 134152767569976) (lf 774704907479523460)) (node (lf 532497) (lf 783718703803252752) (lf 532497) (lf 532497)) (node (lf 5436448841) (lf 8264952087519248678956) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 1107975678689460260) (lf 16443662549) (lf 16443662549))) (node (node (lf 117110136316053) (lf 819740898585133084) (lf 9076680881059448520742) (lf 117110136316053)) (node (lf 9076653869361651925142) (lf 6420169582758764707864) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104419557713788950) (lf 7896026217641687826484) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1720444884832075838) (lf 140753864188020) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1204363) (lf 3359031) (lf 1153051256375050252) (lf 1204363)) (node (lf 417827) (lf 1008901980485607470) (lf 1153051262549065832) (lf 417827)) (node (lf 17114325167) (lf 7084324429206577840156) (lf 17114325167) (lf 17114325167)) (node (lf 1876131) (lf 698139315229851656) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3490145) (lf 135249997512726) (lf 92918464454789)) (node (lf 11611234443) (lf 123151745384515) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 1008901985317683246) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 1062934734143586324) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 1144003925214478352) (lf 130855172161606) (lf 95667109314694)) (node (lf 64325255864357) (lf 7895981161854204739600) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085524113) (lf 7822320301741961707564) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386390102) (lf 101165472350264) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 47832447000599) (lf 1144003926019784732) (lf 1153029269094957112) (lf 47832447000599)) (node (lf 106115288719513) (lf 954855490180513816) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332377) (lf 1144013269854945332) (lf 53332287332377) (lf 53332287332377)) (node (lf 2105569) (lf 90169080578056) (lf 2105569) (lf 2105569)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 134149948997646) (lf 4630814725)) (node (lf 125905424130181) (lf 1008905279020490804) (lf 125905424130181) (lf 125905424130181)) (node (lf 1614019) (lf 7379508363183486566428) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 140747891343368) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 3211639) (lf 936831191771381782) (lf 1006739467)) (node (lf 846771849111306380) (lf 1144031964036055126) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560226109437932765320) (lf 1008911880922333248) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452463) (lf 140747891458070) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 79724123619464) (lf 819744752580083736) (lf 2097240) (lf 79724123619464)) (node (lf 134702322458773) (lf 7896017190651223769104) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 810743595539005486) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 140750642700356) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026202252887867526) (lf 13087604812) (lf 1153030369411907652) (lf 7896026202252887867526)) (node (lf 516157) (lf 783709903146827800) (lf 516157) (lf 516157)) (node (lf 1826971) (lf 9371846809433940754486) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 7305793433487435923464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 6789077440436839301140) (lf 4764803079)) (node (lf 96218610196615) (lf 1144014369366499382) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670170696942895236) (lf 7896071240443822080028) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449944167) (lf 1071941932861472780) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 139651063988259) (lf 17181212708) (lf 42333143932933)) (node (lf 131403384938639) (lf 7895891089861657165840) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 1144037461929738336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860241) (lf 16375832692) (lf 860241) (lf 860241))) (node (node (lf 46731190509587) (lf 1008889885857701912) (lf 882795692824231972) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 900799095412162576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990909030104334484) (lf 9371810776238875213870) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140753864818872) (lf 127553751547992) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 84122774184073) (lf 819749701120606252) (lf 1153055658179723332) (lf 84122774184073)) (node (lf 1548349) (lf 7896026202248525037592) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 963875879145537600) (lf 14832803997) (lf 14832803997)) (node (lf 3326231) (lf 1044909887320686600) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 127552744914956) (lf 155659)) (node (lf 846763051944411276) (lf 864786796906020910) (lf 140751447720016) (lf 846763051944411276)) (node (lf 532543) (lf 9371954879332323426328) (lf 532543) (lf 532543)) (node (lf 827459) (lf 1144037459110920268) (lf 827459) (lf 827459))) (node (node (lf 79791760533807327459983364) (lf 3293529) (lf 891794095985967124) (lf 79791760533807327459983364)) (node (lf 128104447385737) (lf 109964249628744) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874311) (lf 900814494748966956) (lf 57729796874311) (lf 57729796874311)) (node (lf 1908841) (lf 1098963530759962638) (lf 1908841) (lf 1908841))) (node (node (lf 3154255887) (lf 79169938022416) (lf 114362363281476) (lf 3154255887)) (node (lf 7717969971) (lf 900812294115098640) (lf 7717969971) (lf 7717969971)) (node (lf 6510223433) (lf 819749695282135084) (lf 6510223433) (lf 6510223433)) (node (lf 2007221) (lf 936839992360697894) (lf 2007221) (lf 2007221))) (node (node (lf 117110136283269) (lf 900827138327379996) (lf 936839987864404006) (lf 117110136283269)) (node (lf 1515577) (lf 7379400274593406222360) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 864790089602433076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310388927) (lf 78074452492296) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3178809) (lf 675618015336906766) (lf 1597587)) (node (lf 1466531) (lf 819754099167117364) (lf 1153056760509939822) (lf 1466531)) (node (lf 1441187619047702584) (lf 7895981168451274506268) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 738675560167014408) (lf 1892515) (lf 1892515))) (node (node (lf 110512261111941) (lf 3195235) (lf 9076536757075279380502) (lf 110512261111941)) (node (lf 8633859947400709554314) (lf 139651063988300) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614661) (lf 98967321411636) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693645) (lf 10067337238) (lf 7315693645) (lf 7315693645))) (node (node (lf 44531361898509) (lf 702645109250031640) (lf 13959364688) (lf 44531361898509)) (node (lf 93091568025198314593337364) (lf 6715398548333900709904) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15034097808) (lf 963864884029259820) (lf 15034097808) (lf 15034097808)) (node (lf 17114783987) (lf 891820488761327684) (lf 17114783987) (lf 17114783987))) (node (node (lf 5838921751) (lf 107213927809068) (lf 1062950674377670712) (lf 5838921751)) (node (lf 12416639129) (lf 6420241640352802766872) (lf 12416639129) (lf 12416639129)) (node (lf 12691760790363645214744) (lf 8265105214304626065460) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3162371) (lf 114358336749576) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 8781388847497343172622) (lf 13221568645)) (node (lf 125906229436549) (lf 864791194952532022) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 8264952078723155656732) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 666609718919331852) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476770955) (lf 3342711) (lf 140747555405846) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 1144037459110920259) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 963880282695057480) (lf 630859) (lf 630859)) (node (lf 139654017663150) (lf 12349300792) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 114358941221000) (lf 864774695835664408) (lf 135255500439656) (lf 114358941221000)) (node (lf 9002839869819446395028) (lf 7379517363785671557136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 9371756733043346669614) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249001705) (lf 1062958374113345606) (lf 17249001705) (lf 17249001705))) (node (node (lf 13745439023113) (lf 117659019796566) (lf 1044942872669519940) (lf 13745439023113)) (node (lf 11585104751533025017898) (lf 9371729699350954491928) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 999920077649821850) (lf 1144014369366573110) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3293449) (lf 8707745983091911983112) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 91269397528596) (lf 2617434119)) (node (lf 127004935774343) (lf 105564055633984) (lf 127004935774343) (lf 127004935774343)) (node (lf 98531217821732469624815622) (lf 7822320292945868685340) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 698139315632504846) (lf 7449927751) (lf 7449927751))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 11140792358) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 6346382602065745772560) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 100344827939107644646129676) (lf 7379481350381815316524) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662515) (lf 2097307) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801187861) (lf 92369916755996) (lf 9076689887159191650340) (lf 46732801187861)) (node (lf 101717107859607) (lf 9371846788543219826704) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653250196) (lf 963865983540887598) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 17248985325) (lf 17181139032) (lf 17248985325) (lf 17248985325))) (node (node (lf 828746454143238280) (lf 900827139401121836) (lf 1153035867104346182) (lf 828746454143238280)) (node (lf 4094074925) (lf 864774696439644184) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 8265096213702441074752) (lf 17114587351) (lf 17114587351)) (node (lf 3391773) (lf 1107960283043397640) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 135249326424076) (lf 1138821)) (node (lf 8117414155484147122316) (lf 900815593925050414) (lf 1153055658985029712) (lf 8117414155484147122316)) (node (lf 516143) (lf 900812294920405020) (lf 516143) (lf 516143)) (node (lf 843811) (lf 85221278965768) (lf 843811) (lf 843811))) (node (node (lf 9740205143287027277828) (lf 3473755) (lf 1044916484390453268) (lf 9740205143287027277828)) (node (lf 1044928033423917192) (lf 963880284506996808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259986953) (lf 1008900885806055468) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241481) (lf 738675560972320788) (lf 15638241481) (lf 15638241481))) (node (node (lf 385039) (lf 954870333050617872) (lf 130855037943876) (lf 385039)) (node (lf 12282388627) (lf 1008898685172187152) (lf 12282388627) (lf 12282388627)) (node (lf 663569) (lf 9371765739143089799212) (lf 663569) (lf 663569)) (node (lf 16443547861) (lf 1071947981182058534) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230218758660702340) (lf 954848888547205148) (lf 1098969576328855590) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 9371648634557661675544) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798001593970114710) (lf 9371810779537410097204) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153061708313116862) (lf 666607517547266056) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 91268994875406) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 98966985867316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140750441922748) (lf 6715398554930970476572) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990851) (lf 891797947497889800) (lf 1990851) (lf 1990851))) (node (node (lf 110512261243017) (lf 3260777) (lf 828744800714293270) (lf 110512261243017)) (node (lf 4094009381) (lf 1008922875703066708) (lf 4094009381) (lf 4094009381)) (node (lf 114912455614601) (lf 900819992307105846) (lf 114912455614601) (lf 114912455614601)) (node (lf 130307833233580) (lf 882787998591647766) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1140957193) (lf 774708756306296856) (lf 134154378182736) (lf 1140957193)) (node (lf 134702322573461) (lf 7822203192758487072784) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 8265096202707324796972) (lf 5839167571) (lf 5839167571)) (node (lf 17114783959) (lf 107762542116932) (lf 17114783959) (lf 17114783959))) (node (node (lf 100615582834823) (lf 100066832859171) (lf 1153052358839484472) (lf 100615582834823)) (node (lf 101716973658265) (lf 774702703892070424) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 864791189114060854) (lf 680011) (lf 680011)) (node (lf 3260675) (lf 134149546344456) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3211591) (lf 9076689875064563744782) (lf 11074183301)) (node (lf 8412526037914533249156) (lf 100066497495094) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926090784102505085681668) (lf 819740899189112860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241445) (lf 747682759690207244) (lf 15638241445) (lf 15638241445))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 3154436111) (lf 6346364587667236257808) (lf 3154436111) (lf 3154436111)) (node (lf 15772246155) (lf 117659019165772) (lf 15772246155) (lf 15772246155)) (node (lf 7449976913) (lf 13288824902) (lf 7449976913) (lf 7449976913))) (node (node (lf 10134659219) (lf 83567984533528) (lf 135255903092846) (lf 10134659219)) (node (lf 31339772796967) (lf 8264961079325340647440) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 7822239238048180518958) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17248985273) (lf 140750777180230) (lf 17248985273) (lf 17248985273))) (node (node (lf 48929945346057) (lf 123158389915744) (lf 1107993268392230980) (lf 48929945346057)) (node (lf 1548443) (lf 810731500911099928) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 9371909859828724056118) (lf 6510321693) (lf 6510321693)) (node (lf 3178765) (lf 891787498916200456) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 114359142055956) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 954868679756505152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023044231) (lf 954848888547278876) (lf 127008023044231) (lf 127008023044231)) (node (lf 6912794663) (lf 738675560569667598) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743109) (lf 878296495001272336) (lf 17181229094) (lf 95117487743109)) (node (lf 3154485265) (lf 7084252365015470014480) (lf 3154485265) (lf 3154485265)) (node (lf 7449747471) (lf 8264925065921484406828) (lf 7449747471) (lf 7449747471)) (node (lf 1675403390463279188) (lf 882795697320525860) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 117108257235091) (lf 878296495806578716) (lf 1098968476817227812) (lf 117108257235091)) (node (lf 135801968418983) (lf 1143993478645645328) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 8265096203806836424750) (lf 48934106488855) (lf 48934106488855)) (node (lf 140753864851676) (lf 1099005862830047336) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 101165338640520) (lf 954857684640038947) (lf 140750776631366) (lf 101165338640520)) (node (lf 12953559213) (lf 9371810764144247308312) (lf 12953559213) (lf 12953559213)) (node (lf 193520556802136) (lf 9371954901322555981888) (lf 193520556802136) (lf 193520556802136)) (node (lf 3522845) (lf 1153049057083326472) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 8781532961585907662860) (lf 1138823)) (node (lf 157234323701774) (lf 95662612439086) (lf 140753326932056) (lf 157234323701774)) (node (lf 12953575599) (lf 1144006674798854172) (lf 12953575599) (lf 12953575599)) (node (lf 1892581) (lf 129752774959212) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325703) (lf 3375457) (lf 108861718052886) (lf 92919001325703)) (node (lf 1400875) (lf 116559171977292) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 900815594260594734) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925227) (lf 891797948303196180) (lf 1925227) (lf 1925227))) (node (node (lf 79174434898054) (lf 1008895936393117712) (lf 114362497499206) (lf 79174434898054)) (node (lf 31339638579237) (lf 6715389541134645952528) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 7896071249239915102252) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 882806692436803640) (lf 2023543) (lf 2023543))) (node (node (lf 1677910035) (lf 963877533110681628) (lf 1153052357631524902) (lf 1677910035)) (node (lf 101717107974313) (lf 819747501359153176) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348809) (lf 9371846808334429126708) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067201) (lf 7305586267904576503816) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 114358739402766) (lf 2483134469)) (node (lf 95119098552453) (lf 954870335466537012) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 7895990175650529263644) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1062934733338279944) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454317793297612932) (lf 3457393) (lf 7674737329858134196246) (lf 7379454317793297612932)) (node (lf 59926403915789) (lf 1144030862041055299) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595131529) (lf 900825489865244736) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 1044920335768289302) (lf 8523735087) (lf 8523735087))) (node (node (lf 79724190736521) (lf 878297595049787416) (lf 15838576728) (lf 79724190736521)) (node (lf 134702591025317) (lf 7084360451406527102992) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 9371954890327439704108) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 1071964473856475204) (lf 16577650871) (lf 16577650871))) (node (node (lf 118209782145159) (lf 107215269986368) (lf 8707755023276515573828) (lf 118209782145159)) (node (lf 12953526441) (lf 9371720692151699734552) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 9371810780636921724982) (lf 1810635) (lf 1810635)) (node (lf 3350935) (lf 1153012773199069192) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3408201) (lf 1107963581578280974) (lf 1105927)) (node (lf 10847144912193109418018) (lf 963877534855512118) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 125908377182341) (lf 9371765730346996776988) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547845) (lf 936833944040112140) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740152582149) (lf 3441023) (lf 129753378816036) (lf 24740152582149)) (node (lf 61026049777679) (lf 7084234350616960499728) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1008922876038611028) (lf 44535388872717) (lf 44535388872717)) (node (lf 909393) (lf 1007704) (lf 909393) (lf 909393))) (node (node (lf 14161207443) (lf 954870333587488792) (lf 17181884534) (lf 14161207443)) (node (lf 30239992635415) (lf 7822284257551779889168) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 864786791067549742) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153056760913526968) (lf 1071971070926241872) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 48932092846101) (lf 878297596391964716) (lf 8781713136357328388164) (lf 48932092846101)) (node (lf 1466539) (lf 7084369463003828371480) (lf 1466539) (lf 1466539)) (node (lf 15101305045) (lf 7896107289032050409536) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1153030365385375752) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11208351879) (lf 3359063) (lf 130851816718356) (lf 11208351879)) (node (lf 101716168335525) (lf 963877535526600768) (lf 101716168335525) (lf 101716168335525)) (node (lf 8486466154191170060422) (lf 7896161312436369653788) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 891797947900542990) (lf 15638257831) (lf 15638257831))) (node (node (lf 702640716170477700) (lf 878301992559493136) (lf 12348751928) (lf 702640716170477700)) (node (lf 385041) (lf 7895909104260166680592) (lf 385041) (lf 385041)) (node (lf 1504246260973486094) (lf 7379508371979579588652) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 13724904574675183108148) (lf 1062939682415673380) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 99516339658901) (lf 810737553593761820) (lf 828753596807315494) (lf 99516339658901)) (node (lf 135802505322647) (lf 9371909838938003128336) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426781003799) (lf 9371954891426951331886) (lf 65426781003799) (lf 65426781003799)) (node (lf 134156258083004) (lf 1099009161364930670) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269899) (lf 1008900885470511148) (lf 1153049061244076102) (lf 1269899)) (node (lf 12685058205) (lf 963853888912982040) (lf 12685058205) (lf 12685058205)) (node (lf 141302345474257) (lf 9371900862525073948744) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473695) (lf 1152999579327774732) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 90119) (lf 3227941) (lf 108861046964236) (lf 90119)) (node (lf 1279072875734867980) (lf 1144021519279570988) (lf 1044949469739286608) (lf 1279072875734867980)) (node (lf 1564735) (lf 9371900836136794882072) (lf 1564735) (lf 1564735)) (node (lf 140752589652176) (lf 1144030862041055308) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 7305658333200028598407) (lf 3539287) (lf 882786896731209748) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1144019866924638272) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259987013) (lf 783720904437121068) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1062934733740933134) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 900827137522073616) (lf 135252279214136) (lf 1171471)) (node (lf 1369129474180087824) (lf 810740301567524880) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6510223437) (lf 9371756731943835041836) (lf 6510223437) (lf 6510223437)) (node (lf 16443662517) (lf 140748495478820) (lf 16443662517) (lf 16443662517))) (node (node (lf 99516339626117) (lf 864780749122306076) (lf 1153029267886997542) (lf 99516339626117)) (node (lf 9076626847213796245654) (lf 6641530511643681980440) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104419007622332438) (lf 8264961099116549947444) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 14093884496544902529086) (lf 140753998405750) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335435) (lf 3408183) (lf 1153055654421626892) (lf 1335435)) (node (lf 1351843) (lf 1144009973803499566) (lf 1153052362060709992) (lf 1351843)) (node (lf 1144019871287656622) (lf 7379472334386467536924) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1925351) (lf 698140414741495816) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499205) (lf 3514795) (lf 17181098006) (lf 110510650499205)) (node (lf 15772000427) (lf 123158389325900) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 1144009974139043886) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 1071941933398343700) (lf 15772246187) (lf 15772246187))) (node (node (lf 1187857) (lf 1143993478645571600) (lf 134153707094086) (lf 1187857)) (node (lf 64325255864341) (lf 8264916043329066860560) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097864) (lf 7896107278036934131756) (lf 15034097864) (lf 15034097864)) (node (lf 13798732086116386390070) (lf 1071957876786708536) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 3691175955) (lf 1144000075715338268) (lf 891813887195267128) (lf 3691175955)) (node (lf 12953526455) (lf 963862689435271192) (lf 12953526455) (lf 12953526455)) (node (lf 48933972287513) (lf 7896161325630509187124) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105537) (lf 101164197019656) (lf 2105537) (lf 2105537)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 135249460641806) (lf 9463472261)) (node (lf 99517413499013) (lf 1008913530995081268) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630403) (lf 810733699934355484) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 140746616168456) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3252619) (lf 9076734915458884042774) (lf 5033287691)) (node (lf 1062952877763674276) (lf 1144031961552699459) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 1144019869743693888) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139654017663206) (lf 11007123492) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 936828446616682632) (lf 819738699561877528) (lf 129757942218856) (lf 936828446616682632)) (node (lf 6936804533563976614036) (lf 8264952072126085890064) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972369477) (lf 7822230230848925761582) (lf 48933972369477) (lf 48933972369477)) (node (lf 17249001717) (lf 936857584546742342) (lf 17249001717) (lf 17249001717))) (node (node (lf 963870386017198214) (lf 116559508168788) (lf 936856480538820676) (lf 963870386017198214)) (node (lf 499763) (lf 7822203197156533583896) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 954863182198439990) (lf 1728715) (lf 1728715)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3490125) (lf 7674521155976508391444) (lf 1543626759)) (node (lf 127005338443943) (lf 1144021519950659638) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026937276495052932) (lf 8265006121918684200988) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986815079) (lf 1098963530625744908) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 734170311808974864) (lf 101166210285606) (lf 42334217805837)) (node (lf 855780147877691534) (lf 8264825971336519286800) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344237589254090412032012) (lf 6641611587432091074604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1657385143260479568) (lf 16375570548) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 8781532974780047196196) (lf 29139004497941)) (node (lf 93696104730988573316399126) (lf 7822320286348798918672) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1098999269653364884) (lf 8265042160611307880494) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1040507) (lf 130852286480472) (lf 1040507) (lf 1040507))) (node (node (lf 101715094462613) (lf 864785697394393132) (lf 936857580050448454) (lf 101715094462613)) (node (lf 4362575925) (lf 8264961083723387158552) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 1008911876090331200) (lf 1810589) (lf 1810589)) (node (lf 3424537) (lf 1062924286098604040) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 548883) (lf 3162407) (lf 129751768203276) (lf 548883)) (node (lf 990878240020267148) (lf 864786790463569966) (lf 1153049061915164752) (lf 990878240020267148)) (node (lf 8523358271) (lf 774711505353801756) (lf 8523358271) (lf 8523358271)) (node (lf 827427) (lf 9371909876321398472788) (lf 827427) (lf 827427))) (node (node (lf 9740205138888510980100) (lf 3359067) (lf 8560181044298291658772) (lf 9740205138888510980100)) (node (lf 128105521160329) (lf 954873083104755784) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535120453641) (lf 94569274900524) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621353597059760200) (lf 1107970730014720014) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 3154239499) (lf 107212048007184) (lf 13154058308) (lf 3154239499)) (node (lf 12282405043) (lf 92368641032208) (lf 12282405043) (lf 12282405043)) (node (lf 663625) (lf 7822239236948668891180) (lf 663625) (lf 663625)) (node (lf 16443547861) (lf 91269867700262) (lf 16443547861) (lf 16443547861))) (node (node (lf 6641530511650192507012) (lf 85767007789084) (lf 1153035864956862502) (lf 6641530511650192507012)) (node (lf 35737953558581) (lf 702645109854011416) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951382) (lf 7822284277342989189172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153061708850118878) (lf 5534689829625983565832) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 9076473702282449567758) (lf 7158066364012550996100)) (node (lf 1351717) (lf 864790095440904244) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 8264916049926136627228) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 747682759421771784) (lf 1990891) (lf 1990891))) (node (node (lf 92919001391241) (lf 3342691) (lf 7231871356900223533078) (lf 92919001391241)) (node (lf 1417261) (lf 963886879429279828) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1008905283852566580) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315497005) (lf 738675561106538518) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973577) (lf 878287699444989976) (lf 127557308317776) (lf 1140973577)) (node (lf 101716973740197) (lf 7084333429808762830864) (lf 101716973740197) (lf 101716973740197)) (node (lf 123159329702032) (lf 1008900880974053420) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577880279) (lf 891820486613844036) (lf 16577880279) (lf 16577880279))) (node (node (lf 84023517546404981246148614) (lf 95668787241006) (lf 1071957873766629432) (lf 84023517546404981246148614)) (node (lf 106115288703145) (lf 6641602569237720039448) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691792317210304249880) (lf 9371909858729212428340) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 9127526408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 8781532962685419290638) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 864791188510081078) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 9371756723147742019612) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906709733) (lf 698140415009931276) (lf 15906709733) (lf 15906709733))) (node (node (lf 13624254603) (lf 3449251) (lf 9076843001849941131286) (lf 13624254603)) (node (lf 1062952877763625100) (lf 1144037463741677664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181279307) (lf 1008916278968844360) (lf 7181279307) (lf 7181279307)) (node (lf 139654017630382) (lf 12349038648) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1204243) (lf 878307490654584856) (lf 17181769832) (lf 1204243)) (node (lf 9002857884217955877012) (lf 819734302119346192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 7084369475098456277038) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249001657) (lf 1071965573368102982) (lf 17249001657) (lf 17249001657))) (node (node (lf 31337759301653) (lf 117660831776854) (lf 1062957271447437380) (lf 31337759301653)) (node (lf 1564861) (lf 6715425574329711493144) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 8265096208204882935862) (lf 1810525) (lf 1810525)) (node (lf 3326217) (lf 8781532959386884407304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3457359) (lf 101165002326036) (lf 4764917767)) (node (lf 100617059360903) (lf 105558217089088) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 7896107269240841109532) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927719) (lf 698140415144149006) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 107213659176976) (lf 130853024677926) (lf 95117487743115)) (node (lf 1071961176664227982) (lf 6420169578360718196752) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 100344827939109294114897932) (lf 783720898263105580) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577880243) (lf 2097275) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840614172431630340) (lf 107213659275292) (lf 1153030367264423972) (lf 83418980840614172431630340)) (node (lf 135802102669479) (lf 954842291477512208) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 1008901980485681198) (lf 1761367) (lf 1761367)) (node (lf 17248919773) (lf 17180876888) (lf 17248919773) (lf 17248919773))) (node (node (lf 84122707067016) (lf 94568939356204) (lf 1044943972181147718) (lf 84122707067016)) (node (lf 4094074909) (lf 7822284261949826400280) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 9371900858127027437632) (lf 1843297) (lf 1843297)) (node (lf 3440925) (lf 140746615881736) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 17181016076) (lf 1204357)) (node (lf 19193315342) (lf 900815587818102830) (lf 1062977062656868440) (lf 19193315342)) (node (lf 8523341871) (lf 92369446338588) (lf 8523341871) (lf 8523341871)) (node (lf 942187) (lf 85221547401228) (lf 942187) (lf 942187))) (node (node (lf 84122371432583) (lf 3490139) (lf 140747421188116) (lf 84122371432583)) (node (lf 8560118005452542083208) (lf 1008916280780783688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933703852101) (lf 1144008874627416108) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241449) (lf 747682760227078164) (lf 15638241449) (lf 15638241449))) (node (node (lf 96216999387275) (lf 963859940119330832) (lf 134153572876356) (lf 96216999387275)) (node (lf 16308953267) (lf 1144006673993547792) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 7379562415175108132908) (lf 53331750395977) (lf 53331750395977)) (node (lf 16443547829) (lf 1098969578946330662) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957683957892) (lf 954870333855924252) (lf 1107976775717814310) (lf 7822230220957683957892)) (node (lf 1405154423445291032) (lf 774711505085366296) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348821) (lf 900818886621462580) (lf 53332287348821) (lf 53332287348821)) (node (lf 1148553160883421374) (lf 1153002877594271752) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 2483101701) (lf 3473723) (lf 101164599672846) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 98961147322420) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 140750441922744) (lf 7084333436405832597532) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990819) (lf 936833943771676680) (lf 1990819) (lf 1990819))) (node (node (lf 6198790635083801870468) (lf 3309929) (lf 1153022669743390742) (lf 6198790635083801870468)) (node (lf 3020201997) (lf 1008922871206674499) (lf 3020201997) (lf 3020201997)) (node (lf 128106595147913) (lf 963870387090407478) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 891797948437413910) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 878296495538143256) (lf 135253889826896) (lf 44531361882121)) (node (lf 103916265447589) (lf 7895990169053459496976) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 9371900847131911159852) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 107760394633284) (lf 17114783927) (lf 17114783927))) (node (node (lf 118207768879239) (lf 100066833752118) (lf 7674737355146901635140) (lf 118207768879239)) (node (lf 12416622761) (lf 7822194189957278826520) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547454173258) (lf 7822284278442500816950) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3285391) (lf 135249057988616) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3260743) (lf 1153030365788028942) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 100060658950198) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7822239228152575868956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 828747552983023628) (lf 16443613413) (lf 16443613413))) (node (node (lf 1155085) (lf 3359103) (lf 114360215797796) (lf 1155085)) (node (lf 7449468967) (lf 6420151563962208682000) (lf 7449468967) (lf 7449468967)) (node (lf 128656485138570) (lf 123156577386572) (lf 128656485138570) (lf 128656485138570)) (node (lf 909421) (lf 13288562758) (lf 909421) (lf 909421))) (node (node (lf 12013707411) (lf 107212584878104) (lf 17181818990) (lf 12013707411)) (node (lf 31339772698647) (lf 9371765723749927010320) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 8264961095818015064110) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443580601) (lf 114359611883600) (lf 16443580601) (lf 16443580601))) (node (node (lf 48932092846103) (lf 139649252352126) (lf 140750642413636) (lf 48932092846103)) (node (lf 1564851) (lf 7896017195049270280216) (lf 1564851) (lf 1564851)) (node (lf 6241820749) (lf 9371954895824997842998) (lf 6241820749) (lf 6241820749)) (node (lf 3195149) (lf 8560181037701221892104) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 9932832788) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 954870336271843392) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575462789314) (lf 963856087936237596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040927463) (lf 747682759824424974) (lf 16040927463) (lf 16040927463))) (node (node (lf 95118293082253) (lf 783715955024183312) (lf 107764488110136) (lf 95118293082253)) (node (lf 385069) (lf 7379400270195359711248) (lf 385069) (lf 385069)) (node (lf 5033746447) (lf 9371729710346070769708) (lf 5033746447) (lf 5033746447)) (node (lf 1675403390463279156) (lf 891802896575283236) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 1107975676206186532) (lf 99516339626131)) (node (lf 135801968418967) (lf 8265096187314162008080) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 9371900848231422787630) (lf 65426915254295) (lf 65426915254295)) (node (lf 140753864851644) (lf 1108013062084804712) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 101165338624136) (lf 954857689941966892) (lf 8707908146763358076998) (lf 101165338624136)) (node (lf 12953559197) (lf 7822320290746845429784) (lf 12953559197) (lf 12953559197)) (node (lf 193520556802128) (lf 954873077803089992) (lf 193520556802128) (lf 193520556802128)) (node (lf 3359007) (lf 1153055654153191432) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 1153030365653811212) (lf 1204359)) (node (lf 303139) (lf 107214061273134) (lf 1108016358136594520) (lf 303139)) (node (lf 17114341567) (lf 6420241642551826022428) (lf 17114341567) (lf 17114341567)) (node (lf 1925349) (lf 130852286586990) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370119) (lf 3408225) (lf 114359276273686) (lf 110511187370119)) (node (lf 3154485291) (lf 116553870311491) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 95668786528302) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040960235) (lf 936833944576983060) (lf 16040960235) (lf 16040960235))) (node (node (lf 783705509597364358) (lf 1008885487811190800) (lf 13288276038) (lf 783705509597364358)) (node (lf 31339638579221) (lf 7084324422609508073488) (lf 31339638579221) (lf 31339638579221)) (node (lf 5436448785) (lf 8265006130714777223212) (lf 5436448785) (lf 5436448785)) (node (lf 69826975260759) (lf 882806690289319992) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1677910023) (lf 1008895937198424092) (lf 7305793459875714990136) (lf 1677910023)) (node (lf 101717107974297) (lf 864783497632940056) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287348761) (lf 954862082686812212) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067233) (lf 7674521149379438624776) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3408193) (lf 9530179598) (lf 4630618117)) (node (lf 125905692598437) (lf 963869287243235380) (lf 125905692598437) (lf 125905692598437)) (node (lf 581699) (lf 8264925057125391384604) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1071941932593037320) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793767399558) (lf 3482023) (lf 891795195497594902) (lf 7379454317793767399558)) (node (lf 130303739125925) (lf 1144030866671910996) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107132035209) (lf 105564391178304) (lf 128107132035209) (lf 128107132035209)) (node (lf 909359) (lf 1071941933532561430) (lf 909359) (lf 909359))) (node (node (lf 114908697059469) (lf 810737553325326360) (lf 15972810840) (lf 114908697059469)) (node (lf 134702591025301) (lf 7379508356586416799760) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 6715425586424339398702) (lf 16309215443) (lf 16309215443)) (node (lf 140204310421719) (lf 1098986071620747332) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 819738705199775878) (lf 109964250382408) (lf 8781541999571487998020) (lf 819738705199775878)) (node (lf 12953526425) (lf 6641611576436974796824) (lf 12953526425) (lf 12953526425)) (node (lf 1810587) (lf 900819986133090358) (lf 1810587) (lf 1810587)) (node (lf 3449251) (lf 7305739390291907379208) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 140747018534926) (lf 1006706695)) (node (lf 10847144907794593103878) (lf 1008906378532118582) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276696404162) (lf 7379562406379015110684) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16443547813) (lf 85221547114508) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3473791) (lf 130852890460196) (lf 24740957921293)) (node (lf 96218744414351) (lf 7379382255796850196496) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928820162573) (lf 1144030864859971668) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315726417) (lf 15570526312) (lf 7315726417) (lf 7315726417))) (node (node (lf 7748434236364146507923) (lf 963859940656201752) (lf 747687704002871332) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 7896071233846752313360) (lf 34638307581975) (lf 34638307581975)) (node (lf 134704470319301) (lf 7822284274044454305838) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134904) (lf 1098992668690514000) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 48932092846089) (lf 810742494416699427) (lf 1153051260133146692) (lf 48932092846089)) (node (lf 1466523) (lf 7379517368183718068248) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 8265042170506912530496) (lf 1843421) (lf 1843421)) (node (lf 3277077) (lf 936823495189987336) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13355835527) (lf 3408215) (lf 134150351650836) (lf 13355835527)) (node (lf 92919941079177) (lf 1008911880586788928) (lf 92919941079177) (lf 92919941079177)) (node (lf 1035945575395639430) (lf 8265096193911231774748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577847527) (lf 936833944174329870) (lf 16577847527) (lf 16577847527))) (node (node (lf 774698310208405636) (lf 864780748316999696) (lf 127555697705016) (lf 774698310208405636)) (node (lf 4362444817) (lf 8264843985735028801552) (lf 4362444817) (lf 4362444817)) (node (lf 1504262754050588686) (lf 810742496027377708) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 1675403389523623988) (lf 1071946881670430756) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 117108525703317) (lf 810733699330375708) (lf 7305793449980110340134) (lf 117108525703317)) (node (lf 135801968320663) (lf 9371954874934276915216) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 7084369478396991160372) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 1108016360619688046) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1008900880973979692) (lf 8781713137456840015942) (lf 1286173)) (node (lf 1548469) (lf 1008889885857775640) (lf 1548469) (lf 1548469)) (node (lf 1153045214564942032) (lf 9371909869724328706120) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3490079) (lf 81373255860236) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p38293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6ba99dc22100c60256339933a81271a7c35a40018126000404a539d86de09e29cdc43d007211629ccc69f0d954b5e0f392d6a72f1ebc3fc539585560f8a463c8c710914e4e01c931ea723088433a8260a5cf19f4973538f85aa097a9c6c2d102494e2e21f86710ae611b29c4c8b70d1d4e1e44d8814a70b0b5c12f531f887a19242a584588b27111c258931e8b2316442e08592a55f021495753838a72163a9c0c6eb0cba18e29bfc54d08b149662229258a6e70d849b9537d8ce215fc236537b86d6019445b87cd81220e2644d87cc870f0e1c1eb8388a61f087c987537384424dca9bcc017002606fa9bbc01303814dd6110825f265202429b9c66b00da098223bc44708ed1f8e45c87e2a6e301fc23d43518e6a1cdc0e1434d86a20f441a6536f8ece10643c1936da48208629b5c5e90c014a460429290a6d305fc2f28566915b186c39288ad11a623129b3c5b926cb108c3c941c7838e41bc0ed90fc838f07640ef90768387071c00f81c2a6c71cdc9705361a6c241dc87e81cf21414d869b0906f03ae418a9b0c1dd03a2426a9afc155031d4d762ee860086d719a4347436986d60da41f1535b88420e029acc15503814d5e28a810d0d7e416211ac21f007a0af411a535582aa06529a9c0cb01fd4d260bc934884f71a1c13d53518f5618129a7c41d2551181e1de80c08c0b181c2dc8604a69b0d949a5c8dd1053233c41453498bca48d2109c1f904254d1e1de842ea68b07f40fc80fca68714ec37848c191a623029a0c0cb02394cfe3c486c6a67b08ac152802ea6770d641305339883a10ba99bc2d10d954cd621f807108d94cce32582390dfb1bf4998c809118722e4461532f861e0f8a996c3d507c20b12995c2290d0618e2994d2550f8d4c9e0478805900a231e46987c89037231c40d5325a4aa22c2991c08f10a7214c46887c6a6430a8c1734877919e21da98fc04d08c9115e21e8456a63b200c98dc8d110a54c6610f8234a62f0b9c3655315887a190424c8456a6271f6440353118d960a8c1f1530f8646190c0208236a61b190424e868e901f0e5c40788d110594c2e9858139025640f2985cffb02664022984c7190ef14c1e0aa8190820b13342e984e68203040400a8104a60b17b43a18792a60710440d08218a603105408a821aa5ff1c543828638a5f32294453884089df17ac97c44e989d216cc27752fd8ba2168c2f852fb8bc61c2c3be52f98f464bde20f879488731efc3fd41998ef21dec37586570c71064e0c98017033110de113804b0cbe0cf41448254818310e41e78436817f030400980bea5eb015c23047b3804a007c08e47b180221ecc3d852f38d4a135a23fc08308fd4bc639687930b821bc23c2c5f70f0a4bbe91f889c8fcf233c3f3447f888e1624342847ea5db10943cb52eb8ca6117a974c65505021a6a973c22906da0a1413c52e58c8608d2971c3ad0ec54b862118790a5bf0c5c1f152dd8e261d8296dc447096619ec23e52d980ae0652445d2c5105d1ede3db888b0b594b5e0aa81c4906322e441852d58bde14b2969c445044e016401752d18a8a16b2967c4af25814b3615182c48fbb234c3ee52cb9d121732964d2c511654b1e330805908c5213e44d884ea58b234c4024b9b871e2e6a961c4b3258319ec95c52bf8a9a2fda95ec15707c5203602a834503291ef63de880c81ab07f406a52bb9172222a23cc44708f14ae6223847aa56f1a2417452a584524a92957c447255d1f1640085f70f8a22a2952c2790cfa1a2426347f7a54a1fda95ac6b705d94ace27e92518f821ff2437d25110dd4ac634f86c6a55f1a2423d52ad845209ea955c155037d48e62f09238a5530a8c17652a788020842435c86b254b236444e4183831205e4017417582ea060c01742118bca0842951c6852543111c23f529f888e1a2423f529d84521a2413d4bd9a4d62f6294dc84b0fb3231c3ec529987f210d2947c1f9251d4a5e46c886aa52b05bc42687df91721f7a949c8d310914a46344827890fb236443e48858f5e227a3e0c7c110dd220645388848f7f1efc440482b910a229c415527f83f249fa947c3f704254a36427889b10154a2e34c84caa51316b4943c84911a62222942c821119e1fba93fc5e724fd4a0e42488d311654a060fe811ca4ff10141095147a28e1b5c8a4527d85460ba293dc6290c5e1b1a46bc61d0c3e1b1a45dc8d711b222ea45ec7c1117949e63b386bb0f0149de1fa842ea4eb0ec491e5273871649c61ee82f0a4df08ac11683e290331d9c20786bb103210b2936c2a30595206691d87848fdb20fc3d7c8d50fd90a863d78819054149ae11d83fb0589207e46a881ea4d3112422585cca4cf14d42c25265861e498e15183fb07c5498618083051641497e1fe817d24694976109820f07fa065292dc18503ed496632e8464a4af200c92ac8d1101d1b3e08a92548d9b1b3431386cea4ab1afc821412382164912090c121003a048a421c7c51085494e3b3878491571ebc455861aa4a322fc46f524f836a07d2926c155005d492e29c8566a48b1d9c9225249907a491e46c87f6a48b1aec20c87852487086c920c8e10fff229c3ff523f91b2235a1d7c3af247b0fcc217523b91ae236441e52398802084a3e1c7c30fe548de28885f6842307e40bf8210a46b07e410852338baa0fac1025231881a0862917c0b503ed) (ReplayFast.packedGroup 6 0x1934a2a832328b321443de8236a8af20c41cc54558a9a1162a29c64d26324a3422c54518cfa195413c827704aa49941294b6996d2068c56f544f87ea10bc1ec82caa89b1984129544b83a21ede9f185750f6e215aa24c07503d202da127c04b049d511e9628236a88b01e425b80baa88701e44655431809a12f405d4cb7871a0e1c1ab8cb6a73f011422c82370a8a4e7a9d5c04328614cce33a807124aa4eac12f52ad85ca1a0c95650ad85ca4cca855d0ab0aea42b298ac8b32526142c98a53e380de4f8aa20c6e9263e1ca4448884c85830e9421740cd85821a8c066543f8bea50f63ed889ea8770c3c1a354398d0e09daa1bc89111694d0e18b934285570aac31c516d8cae1d92156c56108cd033606682aca15345b485454358cee4e6294dc645018a00fc15d80eb2536115aa19c5c10ac950c62a68454a85f108c1f1542da4f61d12a15c5df0ee950a63d79232a84f0cfc2b153b1a7622112a12c6812541508e458836a91371a7c44d5421a52622cc986541f8c7e1a3a9fcc03f27f150763248458a837068c0d08dc0a833069423654179742068c6665415809a504e3298462a8230c3c1a4540f87ee48d2856c57f22ed42ae8558573215950361438077017545b62ba857722d949662b09258a81701e423c540980f22362a03c2870cfa1a6aa02cef70b9949ce21092728f731ee440a540389ba115aa00c64f0d354ffe03a81c0a5cb4b9486b53e180d24f829fec66b04bd45ee37286dd22f54e1e9c39390a7f3137498a53db8cb2118a9e1c42107054ef633b869b0f3e235a9dac0ed005d4ea63d580c0a70317841fe8212a6fb1e7c302537b8bc2083a826c4f309e241329bac5c10acd4cce3418276a5cb4b948b5848322c94b9624b848b22c54976344847c91b319ec23e410f821e1ec2423c1d1108d235603992b891a7018c9ba48d1892a4dea467c21f266523260fc925c917f01c49de48b989224f6a457c05f27c1205e1ac8816914f018c9c748a580da4ed244dc4452701226603893a8912f10fc9be489580e24f0a449c21f25c9041628381048467087c1194239843e08e2118c21f046108de10f823688ab10f422a425b8442096a236c43f08d9097e110825e84bb088412e47878ece1e1a3c1c7670f051e063b38780908b12749fc4153908a054a064c8450191200642288008feb21143fa47e9908a1fa241ac8a71069219e45388a49077229c43347bb90761eea3e7c83b0f9d1ee644d87b890b3226c42c47b5917e1ed2432c8bf10c9208646788208fb723543ed47d191aa1f42430c8d510c120de46c8836904b23644124891917223223ebc8d30fad1eb646887ac8c3722bc30d45b7913216da447c8930b6d20e644a85b6906f223c2db4835912e16da3edc8910b6d0f3641c83cc8fa720dc1e647d1906a0f320a9c7db02a503263e980c88f6b1f4406440118f6a00423d6c7ad00211ee63dc80108f771eec00853bb83f24eea9c8c07127210dee249837aa6e3111c9b842358c8e08d2979c44925e54bd622292f4a4ef107493b52eb888a4baa974c67d25d148e60fc923882bf07ec0af42ad84560ab213bc22904ed09d6114827489af112426b420d83f20832107c1f9041d08560fc821484af089c12b4255844e0952128c22704a1094e113825284e708a41394461888a1182233c44508cd11f6223847c863308b418c45438896150a127c227049d118e222846288bf111422f53d38d0a4f4a973c08125cd4c162119304a53b021494e52c7888a4b1a941c3dd07b20e0a167c49d25050986335822127e20982164c2c907a60b3a9fdc16103e14a1e25892b88b5f4c7c94385aea6ff12749bf53f980864dfa9fbc07927eb1a0495c53f38cb20ce2932c42124c91fce3f983cd114e20e29cfc31b03294bb62f692eca507010c986928326fd1f969cf87e4a7e34c9434753ef84520dbc3438274a73b08a49ce53ed913e21d646a8874a7d70c6c0b7537f887a19049bf53e3887e4f8a9f4c085253d116621e8458a7cf0884130437f8252023a13dc08104520dfc13d529184524a429f2c03503b602429f1c57508d94e161109384a5230db494853e18cd64e3a9efc135011d4f7644f85f0a7b718fc1b5539d8d0e4e7299fc69f267d4f664638090a79307ac9e453d7a652022a9eac67b09024ae29e9c4470106162423e53d18cf611ee223807908f5205e0318673102d4f3e33b869aa79b0d644078094a797009409253c9809202f2419c8d910660f329c7c221271d4ef62ba93bca78f193c04953c58c5e1b2a9dec43f0cea4ef49e1c3572721212621e81dd10914f0634c80b89197111c33d84b708f522361149290902f02543748729273e205a444c73d070d15b60f280bc8ad315a42dd856c9093153402185ad11122234469889b1092232c22c860b0e514ece03893b2a77f1cf42c84465888a11929ded38708d94eee2f2820ea773187c36553b787a60b9a423c0430a9a054422c81af108e1f8646887e0a76b183c304835704c10ce6222805308c50cc619c833107c54ece9c59387012b088404a53b19092153446988890b5d4ebe19f8192a75b18ac316802ea7570b4408f53a9887e0d849be9391270f4e1c42c53a7888e193c02984af08c54e960dc81f4a7471cb431c437b80ca4e2a1bac37506f60f8a9d0c4af0d354e7e41d88cc84f308a413c40038006)) (q (ReplayFast.packedGroup 6 0x589e15482ec8e2f174cad247078e0e1c5c31c56258996130c33d92a091071f0444156238baa5886b08961f910a17d2b0ec5132c371754b089619910a17dab0bc5c70b86163ab0ac21b2c271fdc2fa561187e2037c103560f8bca1e943859608ac1b1a8426b560b8bc2180ab04c4050ef1581e29a859b0aad56ae2f395aaabbf179caef5605878257f2b01c17d0699580632f8256abff179c92f55fd84ca0a42afdc42505df1cd42f6879285d70bbc1ec82eaa77705fc9dd55c987fa5722afcc535106d57de1318386abeb05fc2b255f38bae5272af8c2632bdf4a0c17455ed8a8e20daaf5c1b703e957a632a8256abcf17ac3cf95e5884a1e52af1c5e124bd57863d28604abbf101491a523ba476563a1d8c41f0f460ec2ae2c5df2b8957763438274abb70efcaecc7a7086555ae3d183f90bbe55ac3bc55d787f21ea4a8255d5877e1eac21955b3877e56caae9c3f90ef5570620c87232b810ec61f983b10865574635e95cf8832494aae6c5eb0c05572e20f879d086557260be820cab8f107493a55c58f521deaae1c36d01024aaa377c6ef29e957060d687872482087295ac107256956fe3868348ab7b0ecc21955bb8e6e1e4aadcc5dd2a5156de91f95b5882655caad9c3f7086556c61fc95af8f4e54baad6c5d30d5e146cad255ab880a1deaad4c4050421569e0b08554ab4b133427555a38f4a54daad0c6570125567e137935aab3b103c3c142c188360b02acdc3bf275156664408584ab2f1e9c0605595a47e563a9fdc19b27f5564e04181f481df03d4077559185461094176558f883255caac6c23b068d562e91f957281df03bc017558984760a42ac3c7c109fd5616385958388061e942ef8778a6971c8c1b2934b0f05560626684e4aaff06142b348bb91761b9aabdc5e12af555f62f5879b0c0555ee91c9235009e03c40b8802eaaf320a43fd557780fa0bb2ab8c4012ae155d691f925290f71fd443d55738d76494aab8c5e12a3155be162956d8cb60952ab5c41f0bd610cc3a5879287770eec04e81f4aad308ecab295678eda0b1aab2c23b0691558e1fa952eaac314e42c6555f81ee49faaaec5df2a51556e26684feaab306141a5555780fa00baaaac52b0c09554e08a821caaa3107c3d08434aa9f494427f542d8cfe50b2aa6c41b074e10baaa5c41b074e10caaa4c3f92a5d551e34284768afb04543b386c109fe21b443887c10fb6200446f821d0afa1e1aaa2c86f09f5550e26686a6aa8306b423592b3043954fe0b382048d4f494c43784fe81a70b2c06986a709ad54f629c8562aa77062c91a553987660302a9bc70d0ef154d641a88e0aa6721dc2a9552781ce549aa98c70b0ef154be20e8434aa5b1784a07552b8e461e0a190c321106554a62f48602aa4f113ca92951d09d154961f685d701ce05b410455238bba180aa90c3bb0181547e46b93ceaa3b21943f8488191022382a8dc4d70b99546607b8212aa2f159ca8ac563247b015c9ed439b88360e6c91e551383361c741c2551184c60b9aa87c65504a154362f0928eaa1717841095509810611e2a83c3bf0181541620d83a50865214e03184930cea0244429846caa071934a3c550183ca4d62944c1dd0a9a010c9448458a9ff1954a04c04b04a54e863e984b7037202f23e9c4b728111ed632993a089a7522c192888a86bf017c097808a86bb0764a3b880500010ad6022948b251a4c7a0d5c21f087e1f243e392c524aa4c6c98c939108da0ad4158835f06ba06ac3e987b109a61ed2926c07b249953f609d8000a9f719d412f54f9a8f204d499354f787120002a7ac157063153ce03e92aca9e306b49c853cb85a201ec9e581c8a9df00dc09a9327297153b61728124a9d7077ca74c1350001539e2f58792a9cb01fc9fa54e38cee538632a869aa9bf00e40ef93d9a7b24c7aa6ec14d161d50762a8941ca9b715bc0e448398f8220e2856c07d21595366335868ea9af19ac98654d5822a2b5aa69c0c504b653460d387b0a99f1f1c92a88aea66f4cdc12f53c58c524f12a66c035093e5152087c7c724aa1f24110947506ae0544309810f04b5532e1918230a95f1984a5754c98c960ca404594c7900a08daa4bc055292d4e7e326939ea98b0a0412a54c38dda0c62a60c08106da09e2a5fc0550cbe0d1412a54bd80a61182a5dc1450a5d52e63219478a96f198402c8466a96b1f4441f842ca96700e4048437f8066017c1bf54b184fa4a42a57c05908c94e261c49388a95b077c00054ab895a0ce2a54c64d28a9529e3269319055e4d4aa52c65309720ce2a51c05928a1496602b9258a943116422b85d7293f14d4a4ec4eb10ca20e2a4dc64b28f151461409450a933194ca3f53858cde4e12a4bc28b0caa525619d8254a927021496754918cde229aa45c3252915523e04192c0a91b193422b54838cf6520aa45c64b046d500e3269402a9130c3c1c2488b91160e5aa43c7570ad1514e2a69452a90b023c994825ea90712cc9b8548181025142a3fc4af08c551f63448276a8f71374664533380e604f40659332a8f300f415b9318a8ef010c1918236a8eb01b41ab93e6a8e721dc44754718cbe0952a23d447116551be1878421070951b62dc858ea8d70fec9365469830a492aa33c1b302bd519603a81e90179518e146804b00ee5142a30c65504a5517e20e83aea8bb1704300545b808a) (q (ReplayFast.packedGroup 6 0x3c727b8c2bb07aa0f7c1c6964e9e0b0aec73183af07aa0f8416581fb07be07f4782838d1ee23de496980552a1e593e1a58c8f2c9b1d4c2718f429ef319dc13c90ad1cea03147bc4f719cc60a047b8964783fa53b27b8cf05026a0aec04483af006239d4b2380c51ee21f243eb80eb09c63bd425c964c9ee300c47b8835eac9b02240a2852a9ef304d415d803106a63de43e487cb0fae20c407584e31dea015c74a9641072e0c9cb25cf070ea63c02782cf0505020a147794f059cc619dc09a82bb07aa0f8416581fb03fa42b413c8f0525a6543c97483a1090239e478e929b89c64a6a782c67704f20f541f082cb0b8a172477992e7273a3abc7828ef90b1e15dc0ea83ad1771591e1ea83e10596051c86b84df164559162a883291a014de61b69378ac8307ec0e581d9039a3bcc757836d037d3de67bc8f7129d13de609a93170062172c2e285bf0b9212047b8835f011639d40328061280a3abca41925d0372435c26f8bb49ee3077c77c4f3b83fa593a789c4e3191d3bf609292ca9d0f05a45da4e638dae3b8a50fc67d04ed0ebe1ea83e1059607ec0fe83af1d0e089c356802f1dfa287c15d9644943f0f840fc83db1cc63de479d82e91e260b5c50f80e712f53cee14086db1ee13bf677083d507c20b2c0fe81fb1d0e089c017822f075e0f6cb2382e91e753a1e1d783d507c20b2c0fd83db03fa4c5c4f78e8705d208a40178efd2c82591636b8e64ac83138cb224efda62e07e44ba8e631dfa0384072964c9d0f4c5c0fd81fd2c86590479d8f791dfa0b5c16c803d1e263a1c114811b005e049cb264f3bac8607f409281fb03fa3dec114802f088a3ceab22c4450dae3cf2b20d64303fa399416c81251c914c5e98b96411cc54c5e15b82bb1df93dee7bd82d905aa3c527bdc5cb0b8a16fc2e48e7705ae4b2a752c1fd0249277678482d51cf51ab60fd81fd0d590ebe4ee83d507c20b2cb2281fb03fa0ebc15c82bb1ca6089c0178ea50dc63972752c2bb088e396c0fe81fb0572394c9698e591caa3a94038867513f6388401c848913d93a96318862b07c20f6c98b49ed83fa049494082d1024e52124f4d329011d1ab612982270c4600ba1d7c3d507c20b2cb2289dd0d5a3a944f78e3d0a06041c35b81fb07b607f44f68f7b044e00bc31189ad04ae13341d784ff13d221c4206880104353dee28186b703f60f540fc85bf03fa3dec017862b0c6225d44d684cd052213fc1c688710d8e210c3bd879d1eb627a27bdc5030d6e0f540fc85bf0c5a18cc4b889ab099a0a4427f838d10e21b1c421877b0f3a279c7adc3eb1e9b103421649ef83f607f44f789f3005d38f671e84df09b6396271ece5d09c63cc24f6c1fb03fa27ec71e8f5b005e27cc7a689ec9eb727bc4f58f4d8a0a3b62752c3e103f60f6c0fe82e72c863cec0178ea513dd3cee4f98ea5822a39ec2718e489c7b07ec0fc81fd1c7a00bc4f98975135a02cc7a688f49c7b07e44b889ef1eb626aa356c9dd07aa0f84165964503f607e40fe844525a600bc31689711c7a3cec4f789ab1d4a1ab47adc0b311e23d3628580e11cb91ab624081f912e21ab42848e5d1c6e435c7a380e52c953cee25c84bb052a26aa71ec1fd03f61114017862508c5387639a858a93f7050494049dd87aa0f84165964503f617141ed81fd1cc63c4c4ee802f044e18b43198efd056e26ac71e8f3b1d4a3d347ad89eb08d638744fd8811258a52e4a3c8f710c963dec3638735271b1d4c3c94f5b9cc60f541f082cb13de07e44b8822701c223c40598295097214247ad4ea5a57212c425782949c7b0f541f082cb1e26089c77e8e63056e26ac0fc89710c5a540c40189ef24aa13740708f5b11e238747a692b9258602cc14a4e1d83fa19d40388e1c93bb0f541f082cb2c8a3c4c73186b703fa11142238f3b1e9a00fc33a807113ba3bf415b864d26323a9440149dd9e26111c7a680710cea111479d803f0c4607f4129825713ba3dc41468e3d026a122404787c71d4b495470ed38f04be4e3474349dd9e26111c7a680710cea111479d803f1c3a0f840fc83db090e19047529653109e216422c845727f211b42eb84d90a6a1f6c43684ff020e0b54173897b01ce2772b29c0710cea07f440a93e104be1b9474382d11eb6593e0a0811a9d4b111479d84471e9a121c3468f1300e200fc71e8299026a0cec19e808f1d4a3dec3e49293283959160fd81fd045200bc22284470c4659147318f3b1e9a00fcb278efd04a609fc1408e3d1ee204d4250965180ca19a43209389011d593e2228f3b007e07e415b89f312ea0384b26d64d1ee2111479d864d056e00fc2238f4d135a0a1c71e84892c95593647a84471e9a111479d8487112627b44d6880b01660e2471e8065011d5916b2382b913e6593cb2285bf057227ccb2783d52c9a39aab27c44507aa16fc27186e11e723d0cb26c7530ef9592e03294f8ac8f188c2229647057627cc2718ef504a60a04b24c6e11e71591e7298253050259163708e60ac8707ec0fe89dd13b600bab20c2b91ca558fe0fe800106be049c08e8e48ac7b068c10b53098bc60ffc9844251867a0942b1dc0e7040d58e613183a9053158de0c283b503e5547628385d301ce081ca8e8716ac6b196432b8562ac671a942e65631845608a4173562f8baa54fab16d27f009e577ab15c7670baa1f6ab14c3452c01) (ReplayFast.packedGroup 6 0x13e473d436f9e560dbcb28c6db1ecd53b602f8e829f0b1b6c7a74f2b800e0dbc79594ed1cbe5944b3181fd03f64b4c79a8641044e1a347a484470d024fd4017933f1f0a01547b58f251d42199c0ec938929d1598e34f865b044e17141ed8f49088e1a0431c92a10d8e1cfc3c9565186de53b40fe81fb25a63cd4795836f1cbe04d40199650acbf4c8c33254ed86de53b472f565b9cb2596632c8092a9db3cac1b794ed1df158fe1688ea4a9db53bc36d806300be3d9c78796471d05509e09d81351cb94ebe09a8e50a61b04bc09a8e48a59305349404f878db638fa795c36f1c713b063c986c686df07ec0fe836f1d82388471992d31c5a52e436d92c51c7e22cc0fe81fb25a638b4321836b0dca38d47958e369d833b047684f85800e196c113869f07be1724b2d84c70d0218e499f87550de13dfe0e581df03b63c7474d8055284d3b0600383e103f60f540fc81fd25a60b147608e530c8600dc7bf88b3116e4b141c482372c7e0c6c0e581d503b6393c7258f8380ae4d7a7bfc1fd03f64b4c72986430db60dac3728e651cb63974795c4ad27e93b0632c8f7f1e563b027bfc1fd03f64b4c32c86db01263bfa795c64329723ca696496549d8352e4a7786db1016019403183890d6a3b0434f8f4e86df0dbc0034f179e2e1a0c33f8f189e2f3dfc3438f149d833ca434086851efd1996032846c86df0dbc3e48389252622dc7c1930c86df3e1433286411d824a4c45986db261a59541b586630cd63c5c7948e5b1e9e3d4c785837f06de53cc73e4f2983fa3ca478c8f7f1cd253b41bf8e8e9e5311fc794933f1cca596475f4f299d8a59647354f179e4e3ca499f8f2a9d8300e4320844d108a116498f85451d9a598c09a94e9011e072c760806303f23c5c9d78e969d83598c09a808f00ca53a40ea81cb03f607f41148f8704fa3b0474e805b2cbd3b060fc8ec0acc707e47258e67067e064c0e581e7012201847274f8783f204d4a74808f039607540328f871d83570c0c9833f1d813e1e74e92911d213e163328e211c623e14333866b1c8638bc9ce827d1c5a52e4405884f1f053e1601f864103f607e434782cf1166389494992c508b24c7ca8185451c8238b419f8055032d199632081fb03f2199434782cf116622dc94992c5071253ac7108e25007e540c22c931f1c5a15147208055068a065a332c6630cca199cb3187c91f0e53ac7c25663a5263e0ab2fc447005d53ae01c81df29d258fa7c3ce3f29d639927c1c66b0cd2199c33286632cbe3e0c71f8f859c864cfc7224f83a7263e1c7be8f83267e3e127c3d6630eda3e1ab31c6570dd61d1c7c08f1b2cc31a7c995565f888e38d47a98f5527261d1c7a8565d8a9a265ab2dc445088e131aa13c1fb03f216fc2e48191284e063ab2cc1d529d1595e31386b4acab199c347564f848e0b12b24c065275b077c048538d83f607f49d6472d8e5a4e3437856458a9a334a782c70b0acd3a1e402808a82c7058c11a4e63827213745914007800e3b8271ec061039a022a1d7c3d503f20f7c6148d2b191e05b47438cff076a0d1a003c3af07aa0f8416585bf0b92398c0038f050576591402680490aca593c05396552c923cc471e81391645592625f96489d0f3a1c61456558576138c6958b232cae04ac09c8e6d13f63a7ab27c5c90b7e013402485651e0a0aecb2a84e31a56595c750964f27ea3a72b2bc54d1db559560268ed0aca7031409580eaac9f12146915645800e38a298bced5090e3b7a7b8c0a5164604e476c4f059c4201340258049262e1b847308f050ea639aa782ce4b1ca639641ea85bf07be1724733834f0ad65912003c0071ca123ce03281fd024a0b9472a867513d9001e00386e11dbd137e24084a729ca3d2a0b1c80b071253a2003c1350576398c1d7803107aa0f8416581f907be3c14117821f0c8e51e4401880b07123dc4b2a8007087e0194a7c808b0912123c7988f5f00ae0d3c74f8329184233fc06d81630f59001e7b8864728f2202c1c488070fb2200c10f81350576022401883d507c20b2cb2b8481000e022c26f814729ca594a26fc03103f22c8c57688f309be38f406d80570f5a058c74f4007800e017c07584df2c9d595e323947910160e2440387d9026a0aeca7c837f000e03ac26f8e3d1cfe3d1c25794e4acab3c14323947910160e2473183af006207f4961965529f20dfc03280631cfa53b478556559ee2191ca3c880b071204d4018965300ca1224249808b1e6a015c7508f6d03b21d64792565387aa0aec1f082cb1ea208bc1ea85bf07be17247a4849f1e5a015c1a78e9d0ace0ca42a78d009ee3191ca3c880b0712201c3ec8135057600c47b880eb000e0314a7c808b09021d4c3ab8f6d0926077c79094e51cf15936b268f47094a3d22b26c48f09263d5a7b8c6470062137cb268f71090212e425794f900ca3d1ab27ce7f29ca3d1a7b8d2eb07aa4bea789c7531e853c1609a82bb075e00c41ea83e1059607ec0fe8f051e26593c969805504820a2c7b8965309c63c747848e9b03b2018c04587c724aa02543a48f40aca707e46148cff0b7e1724b29816d0aca34aab29ce9b0d32348c24f8ea0ac9f022414887591e0d3de622b88c7011d3c4e7898f710ea63c1a7b8c3d50b7e1df2789c3af07aa0f8416581fb0b7e07f496980550caa543c7b88f1304a21df2789c2bb1e26)))) (q (q (ReplayFast.packedGroup 6 0x137c33d80070c9e111c1f083d50b7e0f7c2e4884919da1a7c35a82c5044e18e4711c7010de21d343bc4ced8066111c0fd81fd119e089c017805519da018c04787c90f8e4a4c92a93851eba3cf475384dd27563d9a676c8cf03fa07ec2238227005e01547868f091d2e137450887c925264eac7874a118002076c78748cf8066233c7868f091de226c6a81928d2805233e0198063011e1f243e392c524aa4e1477f95031e79212696784df88d2016c1b783e103f60f540fe8e611c763d647888033026a018c36e8f7310923ce496982c51df60a5415b8b03028e137ca7c860913d9212603181350066137424d808f0f921f1c949925508ae1824453825f2c7e3a1240dc49f1ec909460a28b0480b70dbc76f8ec1000e0f841ea83db0c9e016c16282511c4238fc40d8a111c6a212414082e909f23a9471148499c7e19b40fe81fb25a638cc01f83e107b613e471c8e231d4a0ba413c8353109259a472148498d3612042b994411c821d5ca5f8e311092389240dce3f03fa07ec96983e107b619f433d8679271a38bc174805505ae38947218e351c6617142df85c91c72162c2b2854d0ae635ca128c251261a0f8476083db05da07f40fd83d500b60b1496983070b9617142df85c91362198c33e867b0cf23dec746881b0f2e233c65386bb259526c66768251261a0f8476083db05da07f40fd83d500b60b149698307044e001c32781f90b7e1724508881b04ee3dec4d8802f048e01542b28e8d00c6304464c808f19421f1c0b692551d4e524473649b19ef626c2746cf151e16389e27c8e7690373b04128930d07c20f6c17681fd03f60f5402d82c5044e08f4140802f1ef6206a70ac42d25f248da508c22703f607f422384b3142133b60fe81fb07aa0f8402d82c525a6089c003864f09023e1c223867b142300bc11e869a9037051447c425187aa0f8402d82c51d820f6c128848125d21a761748ea4860f00cc01c8e5884a3520c0fe81fb07aa0f8402d82c525a63b047688ed51ca200e4032813504a24c8c77194831daa19b40fd86650ade070475585751db50946a418ed500ca07f40fd92d31da200e41f083db039602343e49293024a0ba49748281254a3b6c1d6939303ee52fc772424184820bec17b8b1e8483090458c405b87aa16fc70a87790eb2016a120c301165d016e00385bf07aa38543bc81fd03f6193c35a86310c6600bc018830704a23b0428186ab07c207e41ed83df0b92016c34e805510360904174856b1c4e1d343d38a1107063dec6768e8d19d635746a08d5f2a4e30da746c30119de33a46738cf1071e113c78e4ced99da0c046ad4e27890212cc752930d1e0e3d0c3e492931d1a389c7bf8f349e87023ca5a80651e413c1e00087c925263a347138f3d1e563cb2746cf511efa13e47464e27a83a4e4c750405b800e16fc1ea8e1503fa07ec32786b50c6218cc0178031060e09440fc83df0b92016c1a48f070ac6064c0e584811c4e394c77a8ef91e0253a446393929c4f4ebc7134f0787aa3854003830703fa07ec32786b50c6218cc01785bf0ef200c4128874d0f4e1e9450894ba9c4f12cc98994b50f924b14a458f3f2a06399a70ac1fd03f6001c32786b50c6218cc0178031060e094476083e107b61db470a84810966389c75282e90d3a1d5c989811d0902049ca5a8f431e0d52d6047800100ca077c7a44f439cd61f2496295031e854c4e72b8f211e3a3bcc0328f058c9a53e2713c1450b8a001c3b685bf0c0614b270ac0070eda07f40fd864f0d6a18c4319802f00620c1c12883d50b8a0f6c2df87490eae10c4508860329752846a418f871422498468b830316b128460938ee91daa0dec76d48cf80be229c40a838925863e1c04743078c9e16fc2e484b9247a3c1422f42519d82001c1288e2081d74c4c07542519c6638fc32783e107b616fc2e483070d3a38bc17482d7119e0a2c12894971c8238942b585511941233e34e8e2f05ae39143b68e31044e38cc1ea85bf0b9239043bc881b119e01541208e250ad615441938d46919f07ec0fe802f2c860c043d38a1090370f541ef950f0d5a01541a5469d87aa0f7c33e82812a1e1ab413c870d00aa0c361d0834a860f38fc3278e2d2cca1ad434e83070c9e38b4b3996650d6a1a7432682b7043e00fc21e83d507be540c401881b1c6239143b6830d1c820d2445583250cda233c71a844f096633f240dc5c50b920a149ce94c11c86389c2c78e390aee324a186c76d1c821ba43a68e42860f38b432682b7043e10f471f8e1507c207e41ed8e2f05d20b5c3379503190e307c40188070522038406d92551156206c1c6830705420974186840d07d652d2b39ce2d0cc619f433d8e2f1c6a0b5c038950324ae097ab32c64d28f2193415b803f100e202c3ec884f2ca6115c71194832cca38d2b38c0370066394ab37c6c70f3256eab36c7490f2558a602a96289d830dbc7608ede86f70194991837aacd715bc3324ec18cee001c34f85c507b659ac7608677000e1a7c3cc86c69237246c2cb8914acd70f542df874d0e921de2b34c74d1c8959962428e389f0f3e1c244849f1e913e1e79684931e690dbe00383e103f60f540fe836f1f0e599496982c52cb1599624093f52cca599e25484a11e69599671a84871c653e1e1b78f8709525942b31c6db1e794ade1f083db03fa049495b93709e57) (ReplayFast.packedGroup 6 0x38ee47b8a15016626ba71bc1fb03fa120c26f804d271a00bc31986cb1ef6276c15b904c98d723cc1ea83e108aa0b1476c805b1ca21a745458c6b1c4612342418f389c4704e40fc8e231c5a38bc052947b1da138be5b28af701ce2c82716c0ad014e2bac58780e71605388e09c81fb03fa388c0174c6b827207ec0fe804d005e31ac711ce231d8e0adc06c80b311e1388e4f58c93856e3b1a635c48d09163d92545c00707aa0f8422a82c5278d1a761f083db0d3926b63728e6091e70f541f08455058a001c46cc6230c621ad2307c2b71de9137e2798e7a88b713cc72444559db207f40fd822700b6012c017836f1ca207f40fd8227009600bc9698ed102721374241890f151a02cc4e2436f888e3b52118d275137903660fd81fd135626b4017405b87c20f6c0fe805b09be03647a38ec11eba08c4174812509f239fa118c05b01b238dc26f8f4700ca08c4a138e5d06de11541f081fb07aa07f4114845b058a435c15b88d9050a3c8c479860f005e111479884891e09183e032860f00ae122479848f39e463a7c7178e872995236686b82b71e8e08a40fd85c50b9207f44d6802f11b24b9c9ce85951d723d842bf8c9291b3435c7a380651e46593430747d7864a3222307c2b7011e53e43e4864d258a3cc4a658e4088b7016c1b784df08aa19f476083e107b60a0413b92c905d9036628480d8875f0ebc72d423183f607f4b3892d3060d0366003836f00b6137c22a80d908b638b41188677044e193c34f86c707be17242888e450eda4cfc3cd86f1154e18e222dc3d507c208bc16280d9000e0dbc02d84df08aa4f1c118ce3509e238fa06cc05b09be593402d942706de137c22a80d90462396a1d7c4f11cc908c60fd81fd0462394c969830709e2399427988f31c9108c603280070c9e00dc04787c92526523472c84f11cca1a7c3078e5509e619d44f68e4881b30dbc02d84df08aa001c1f083d500661f5c11788d9058a036479693c702c9036602d80d90fae0f541f0822f058a323ca1384df03f230a459189ef1a46051c02b845b1a560ebc74e803303fa019427894f9011e18243e492c5046204944f6816d1d2e3a9c13192ac8faf016c1b784df08aa001c2e583e107aa17142df85c90fae0b14a0284f11c451f5e06c803300b6509c003836f09be115471d8c6b05023c2c031808f0f921f1c3eb92552ca64e145454c6b83fa07ec9698c6a9c77019402d81fd03f64b4c06c8033284e0dbc26f8455000e023c27887c90fae594c71d8a8b8502089c0fd81fd15164f1c11e802f0d322a3271dc05b09be31ae2618cc89517172c1f085c507b616fc2e481fd05d23bf20b2c4f11e79036654587c724aa1f2415b82af0066016c003836f09be1154635816509e20364711d3c71dfd183e22283d50b7e0f7c2e48e2326550366278843f25260abc01985cb03f607e42e285bf0b9207f496993c71e7a115c304860f0c923df4279962925963a9c4f68f15050203620b2d293056e0abc0fd81f903fa3bdc9698f2d278e10f422b8f4f0c1e19249c28f511e1658a41408e9d01b3305c06c816498d7016ca13836f09be115403280631e163bdc14094dc95170adc157805b284e0dbc26f84551516019403180611e163bdc75b82810d5a4b9c02a8f211d3a07640004a8b8066016ca13808e898b3bfc79394971d4d11560fd81f903fa398471d8f591e9600cca13848f087e01942848eab056e3bec11392d3098a3ce46358a8b151a036401780551d4605943e4808e82cb4a4c3d8816508a93aae7308e3b1eb23d2ca13850900ca123c01981fb03f207f47558efb044e4b4c2628f3918d6348c546802f00aa091c7518d9702ce05b404688c708a93aae2848065091e00cc0fe84f1011e53e47b987c90c121f5cb298e8513da04941728f1089bf0dbc26f8ede93631c043bc48d9893626c226fc4df000e0f841ea864f11b21a7c75582811e0d3aae32784470d3e4cac1ef85c9111a1cc4733c7010de13896114884891b3137c02d85c50b924b3c712828525224e742c7962511b138969ea8e249c87390c79a849b1ead390e24f84a51e61389602d8e251ec61b747c04e259c864b3c0fe81fb088e137c114802f0062389472b8e591cbe53ac3e49293263e1d4c7334e259c864b3c0fe81fb088e137c114802f0062016c7128f311e463d5ca7587c925264c7c3a98f5e9c4b390c96781fd03f6111c26f8229005e389436e8f3c9c4b389436e8f669c4b137401886dd1e4e53ac3e4929328064eac77f80551d4d388678e81df1e691ed675081df1d31137e02d87b51c6e388426f80070c9e111c0fd85bf0b9207f4755869f1e86089c969802f1c66015435a84dd1c4a08f471c85652c893d0e00384df1d561a7c32783e107aa3c1e16286b49d571ed4721c05b1c6e1b7471f48498c9e0f7c2e4869f0c721d5c3a886f08f6b016ca1384df0cf6001c327844707c20f544248e5500c6390c3da83071cb2023c3e487c7252649549c28e650d3e1ad41628e5f044e4c7c31c87011ccd1ed672188491caa018c02d942709be07ec0fe92d3095e1ed4b388e651d4b023c99493849c87212402d8e5d094a397a424c4df27aa21223dac3d507c207f40fd92d3058a137c33d805b07b653943da814705ce0a441de82409c83015c74f4e318dba3cc2717ce9f03b23c8a676c06327ae4e12424c05b284e)) (q (ReplayFast.packedGroup 6 0x7ec0fe86310c6600ba7a1c67f0d953cee46393e49dfb0b4477e4f0780ca00e404787c90f8e13dc949931b29421992782c1db11a13bf692a825e834f069c3e34ec185aa074c1ab835f2652096a755c3e107aa07e40fe80fd020201441634ea38286011c05d4e9383f607f41148085005d3a1e3268045264e4c620d3c22124aa097c12d8613034e1eb2731c4f31da9396616a8b329c8b004c0924e419eba4e147864e319e9e38be75f8f15014e3d9a716d301192749242164c6b938a26b2545c08528f9277627a8e64938b13d44dfc4f31e9d26b62e585c50b7e172473f92cb09e239f2476ce771e2a13d478648bf8b42068c75d445b8b960f842e283db0b7e17241768b05022a39fc9658f7b09e2021473e4455a67e06621d7c6812731098626c883681b3138cb2940ad892622fa053c1d50aea214a02dc0071ca204ac09a8e7100e638a2003c00700b6029c728812b08b5001e003805b014e08c406c83af016602b41f081fb07aa07f4130802f044e0b1422a88f084c3029c02d83af096a001c11880d9016a02cc25f848107c20f540fc88e911da39447688edf1daa190413082c5135a039c47a426187aa0f6c13f82891d9610bc766807112060e4c13049ad9d8e3b4446cc0450c9a2364a81445b93f639c21d7c00700b60ebc053823101b2029429543af83f607f41d786230c4a00ba1d7c00700b6029c11880d907c207ec1ea81fd075e00bc318845b051a3c1a22dc1fd03f60ebc0178631000e116c35a46ad9dfe13e473a445b83fa07ec1d7802f088e4e34003805b014e08c406c83e107aa0f6c162827f08b626b479686ad05d23cf479d8f2a88b70f841ed845b088e3d2c1f083db05d23dcc79d84f91d0926b622383e107b626b41748f3b1ef628642438f84935b4e34356c3e107b6116e4fd82e727310ebe00383e107aa089c3198f068463196402684bb08c50366053805b07c20f5406c8227058a26ac11882b713f608a472a83db2c62392416a89ae846307e44b682271ca6039c4e040d980b60364024803108b608c47288ed11d2652e4405884f26fe3b6a118c04b1d8d03660fe81fb005e188c22383af014e016c00380d904aa08c447786ad137e25be98b8ed08d5b16fc2e48525016227544998eed1db61db42d28563139508c602d83db024e02dc18282308ad703840858e4881b307e44b783e107aa0b1406c8e5101ce271222dcedf075f029c02d800707c20f542e283db0c9e12fc34d86770cfa19e49c682e90f2e012c79d82c51ef6329c64386bb1cca0adc77f436f8f4e10d2053c05b000e0dbc0538683075e15ac7ac828708b515ae02d836f045231ac1d78f3103f607f434686ad0ad6012c01784471e8e121c22384c1137d15ae1d78e5d06de029c35690ad1cfe04ac02d822918d63cc4003869f0b7e0f841ea81f90b920b144ee80d9191e01247168c8d089e1ad464886570ad51ab602d836f04520ebc72e8007014e1a7c1f081fb07aa07f4141827f058a2774356802f0c461ad2356d0d71e460f540fc83df0092029474f83471ee20c8c61080e116350ebe02d836f045231ac1f081fb07aa07e41ef81fd075e04e43568287050609fc16289ad088e00bc02480a5015a02a41a38e2f151612643078e9b15da2b540b38b1a95173ce477d82b71cc526b63728f391df63d2c26e803f056e193498c848311b34a3422b46ad800e0dbc053868308b709e4341869f0b8a0f6cb3743af86de029c34180070d3e17141ed83af2cde09e21d7c05b06de0a1c4d640a788b6029c73081658db63992053c05b06de116c053827f075e1ab40b28a8b11e5059602d836f045231ac22d80a707aa0f8413f82c5075e1ab4003816511b11ab611481fb03fa111c344802f015a4ae2053c45b014e0ebe7ae86db1eb1029e02d836f045207ec0fe80a7009600bc22388d4814f016c1b7845b0d5a08a4635800707c20f5416288d902ca1a244d683af1cc6029c95c43af9c623cf20b2c3af02ca137473180a71a46120c24c8f4a82cb059479648d983f607f446c802e8d5b0abc3568c9313b91ab602586ac9c47398415b8efa992726b415b917a95170adc2788efe93bb397415b90d68c1f183c72c445b87c20f6c1b7867d00b60a1c13b82ed08b6235676c8ed509bf13c4771445b896e23521b7c4df06de1a7222acc931ca10dbe26f845b00b60dbc76a84b129c90dbe02d8ed908aa0f541f082c508b62a2c1b78e511da23b7c24c8e2291e7172c2e285bf0b92396c15b940489bf0f541f08455058a3b6402d800707b60b9c47984df1ef650d471d82b71c7e52e4405884f1c824fe44ee4e41827219640268c6b11e2036405984629c7f3a1416a8f109c773bc416a8e7489bf23cc1ed83e105ce0f5422a82c503f2137c4ed897701ce286a71bcef127c23bea26fced911e604e41ed83e105ce116c02d81fb03fa0dbc26f802e98d707ec0fe8445009a00ba479c3db07c20b9c22d8ed900b6396c72a8e4902660b5447949ef8f321de2479c44703f607f426f938d005e4ae44d780b311ed137e26f8b33160a14140568b3089bf029c0528c9d0a0a327a22dced918d6116c1ed83e118d60b9c47983d508aa0b1476c805b1c6e38ec26f84dd13de38fc15b8d23014e398a4f7ce4113dd38ee1ed83e105ce38dc09c81fb03fa01349c6802f0c6638ec3658f7a9c830adc71fc4f31ce9) (q (ReplayFast.packedGroup 6 0xdee77081f903fa0dec08182c31dea3a5432c84670ac23be48268f011c6e4c9445c476b83f207f442c876b024e03f23b5c6e510b23b840fc81fd1c32019404787c9258a040c3b582af11260dea3b5c065011e1f1c92a87c9258a4a4c770869f01ae07e42df85c903fa040c15782c311261dac71b8ef504521a0c222865908ce413497f85669c333b840fc81fd1e8e4d1409f81031cfa0abc161805f1dee023c402889290b33b8434f885900a2013c00982af01ea386496288931d8d386670c81fb0f9221540478091025e072c76a866908da15bc94081c11cda07347374e1983fa0194031805f1e1639f4455c2e502352166028804f00a6035c0fc8101024e21643e4808f00020194031806103963cb474e8ef71e163adc320835d26f23c8242ccee1258a216474d8ef50c8608dc35a83290cae3cfa42cd2930ed63a744228f488ed7190421e80650cd2023c3e3931b08da394c3b4876b1c32087c455437f810e0dfc09385cb0b8a16fc2e4812f0db64b2c9a2801325010dfe04388591f0a3b840fc81fd00ca19a404787c90f8e4a4c962931b08da1b6c70f837f1126398615781029ca719043728e3108ad387e70f80d700a6014479e8eff0c8252343728e31899a52821bdc1f903fa0dec07e8103027e226616190d690b33b8401880370db60dfa307c5cb03f217142df85c903fa0944a02437f83f207f41288efe86f707e40fe82511ce90b7609f928084a30b0c0814165827e0482043c007010e01f412892d1000e021c03e82511dc20b741bd837f0c1e00cc0b2460f800e017402d808f0f8e49549fe86bf000e01f403d8e3086ff001c02e805b1cc23c447b980331d49094616e8ee104a20dee7b2860f10b23d2a128c0871dc21a7c003807b00fa0b7402e805b06fe094472d8f0b1d6e00cc04787c724aa4ff49b982d11e863d4a128c05b000e017416e808700fa01ec770869f06fe0dec128867f112f4cfc735437b9dc21a7c019808f0f8e495498d88971d624ff41688f431d860dec75d48978cd23b8434f889727c622649fe82d11e863daa44cc6b71dc23c5c78c933f1e350dfe7a58e611e223af401986751132023c7bb87c71dfa3d0a128ce611c9e395473484951131021e16e8251010e0dfc7a54e178f12385c0cc47898b8a0f6c1ef85c90de21db43c9437f9cfa396c770885906fe1f1c92a93e11e16196c00380210026008c1ef85c91f0a1a7c341932b0d961b1c13282550f123d5242cc48109424b1c796408784a20b74003805d00b6021c24a88590102394c019808f0f8e4c6c7478e850db63a22742c0811cde1adc7424e8f800e0204770865b0042004c01183df0b9213e47428ebf0d3e1a0c99586cb0d8e099412a8ec50f131c1c3c486f09d0b19a402e82591dc2008401183d50b7e225c9f18f171ece3dac34f84549ca719a424a8e491c9e4a943e3931b27c6397a42cc669092a001c02e8ee107c20f6c1738e530066392472a88af09f2205473288590d3e11b47a18e5f0ae639a2729c3db07c20b9c003849500ba016c77085cb0b8a16fc2e4808f0f8e49547298e77270a4b2c34f8e851e863a3a742c37b1d05394e24a800700ba016c04787c724aa0f6c1f082e709f2125477093e11d1a1a7c3658f1706f63c3a043c00700ba016c7308e850066183c04787c724aa021c75e80811e22226e33a88a6810f3a14730800700b60b74044819b1136021a70bc69f0f121b2244dc60f09f23dcc341805d0042008c770869f00660f542df808f0f8e4c6c44b84551eed094616e800700ba016c77083e107b659c47b2808f0f921f1c962931b113610fc12882e704de0bb404082651c2e3bec7308e851d7a087ca7c80c50f6218240d4846c9c2f10fc02d800700ba59c404787c726364cb4334846d1c2e39d47298eaf018a06a40d689b50f59385e02d800700ba190c3348ee129de1b9470b8e491e0e596a44dcf4b11e6224c77b4251800e0944044829504da017477082dd1eca226c79c86ad29de059279cd3991dc1226e0038089052a09b4040805b00ba59c477082dd1eca023c3e3931b0f924b140108efb1cc23a1475e950329f213e444b8f390c963dcc7bb889b1ee93d96996860f1e96128479696591f09183e24a84931ec90946044805b04a24cb402d8089028a183a16ec05b000e02241f083db010a01fc17392c9265a0a5416e8147160a183e17b8b0285bb0224003808525920a541ed807f07c20b9c02e80131dc20ebc71182dd1e223bc472a860f1e11388e25693da85bb001c02e82dd1ee63bfc7328f3d0c1f1284a7742ddace24cb4003805d00b64e1440a8389011e4ab416e8c870c1e128471152c987b6001c03f83e1010a0b9c77083af25924b4c74486db1d094b4e95287c724aa4b4445794911ee54b4678886db1e294b2624092c72cce206e40d8f38a55b3a142508e7a834f39fc75c8e5d1e1a4a9401980c505aa069a952c37f1ca14a4678682d51cfd4a361d083b903853dfe0288f7ea4eb0f841ed93ef2aee4e72826c659088a3be425482290b9607ec2e285bf0b9207f402b8e93005e501404086691d5e07542ba93e310ae4aec96884669e4f4134793517b837207c2826c4f91cf13e060f280b69eff196c1618252938b26b44e284f91eb93df609e80069ee3004c02380069ec313cc7384f5f8e1a0d3a7acc3d50b7e1ad432b87789ea3) (ReplayFast.packedGroup 6 0x4d1409f8103024e0abc16186ad1d0e21121bdc37f04ea11a416e808706f62714770869d0452035c0fd81fd00fa4d040178127088a137c032808f0f8e4c6c3e492931eba386c79890d70cda52343268e3108d91a761408f7e86f701941f083db05d21e241bd869d024201ec093808f0f8e495498d8e4108da13c478a94f11d7d0dee23489ad18d60dec786472d8276387a1bfc0870cee3b8434f827500ca0b7432783e103f20f6c0fe837f268a049c04787c724aa1b2c16894fb0e5a0b9c9958103088a019477082dd04ea4d143dac127055e0b0c7688e871d8d1cb61728eca86ff19dc34f86350c6e0dfa13acee1010e09d430ac673000d131606294d084eb019402d808f0f9620c43e392550f92001c21f82dd1dc2021c32785cb07c217141ed85bf0b921ed4176872d0cfa020440d86090c2a19b473292cb1d7e53e406286ad0f620a04a62815104ea0c6c262835303a60e5a40dc065011e1f1c98d846d10363afc2ba8f66903713e473785751d051ed6032805b011e1f1c98d9255000e01f403d878908da1ed49c28eb10aea3c3a3dac00700fa01ec71747898cda19d478a472d88d23a347bd94fa8ce70084011864f08ab1a7c33b86390d8e17141ed83df0b921cb21aec4b927b50b76009800700a2013c0298031010e0f841ed82dd0ce619f422a87890f6a0bb413b828506ba0194793881b108a1f3435648459e563cf240dc013000e013c75384f91cd91f3645781d90f9a202a1aecf2d1d3a3bdc73e8f210c9a04bc1ae47b58026001c16e8455268204fc46a47898026001c0298f8688ab021c339867d00363b84327869f08aa4caa339c78905ba006400d8ee1010e193c33980131e163c5434e8e268f130b74009800700a6021c770825900c63e1c3c4869d1ef61ed43e39255270a097c33a8f4e8f6b004c003804f0062023c048812f108a076c74147898032006c32786738d3e19dc31c84558d3e006400d837f87aa16fc36384550f110dee0318259025e023c3e39255270a26fc72042dd8026001c04380891dc20b7412c837f00c619ec028804f00a600c400c801300363b843278e4306f619cc74a8e9f0276023c74387c7055e49549c293c71d4d19ce0298e4300c601440188ee10f6a1f243e3929324aa4e1440d813b0ce6533477c8f671d0e0abc9e3467380a23b84304864d04be3bfc16886729037435ca548f568f6b023c9f2813b1ead19ce00c801b0c9e0f542df869f0c72385c364437b9c86018c7708e9b1dea3cc479a837b02764f9467694c90f8e3cf479f92550d3e18e43758f410ce6229c4f68e7a85bb021c00992c305b91dae0ed92be85bb0b740438013000e014402780530ed604ec3da87591ec51dae0438013000e014416e876b00a600c440d88591c32076c00087c925264b147118f1d29523bca711c013000e014c02880311c463bd4a0e964a9c4722bca458f131e7d386679a8ef91e4a2846326835c915f1934a3b489991322b640b48af0913305b40b58ad090b31724009867b00363b842e288589037021c009800705ba1dac770804f0cf6006c2e285c91d42206c74c8859850a4b9c71292750b1e4a7a40dc013000e01440278e9500a63a6c3268e9f0062021c77081df00021f249629319055e4f1c0098007009e1b7475347b59e623a7c86b8f2328b63d5a3b5c2dd010e004c0038051009e014c01880891dc23c2474b8ef10c9a0dfc786813b14221f2494994551e1d0dfe33d8013000e01440fd85c50b9212cc96d940105220f043a883ab037e163a1bdc1db1e690b7600993d5010f3b8404382dd09024fccb3382dd010e3b8424093f310350b7676f808701123b840fc81fd06f6111c37282dd006200e401b80351d260dfc0818e2311310b76372837b010e3b843b587b510b20b743da8ee1088e3a4cb238053009e014473d8e9b1dea017c0978f35011e076c3e494c9258a386479f4859810e0dec3b5844710b23a4c029966290b3021c1bd86e50ed61ed477088591c461b6c7ae48599e1221640318e7b025e22bc0474e238cb252aa457cf7b1c6d1ed6770801300ba021403f9345115e049c711808f1e12533c73d476b86f6021c77083e103f20f6c0fe876b0f6a004c02e807f05ce0ebc9a28103024e0abc161808f1d0e38ec71b48af915e3c323dac76b0dca0dec0438ee10f6a0b7616e8f0d00c639aa16ec3e107b60ebc16e82e69cd719ac73548af9cfe04bc4f488ae9cd73b841f083db075e27b417347b58ed61b9404388591ef61ed402f8e371ca704bc0474e378f8e49549fe92d090b3041c3da476b8dca0dec043876b10b2021409787b490b3111c7498051009e0214b2388591089387e0978e7e90b3049c0fc8101055e04bc73a94531d0521160978e6c8ed7021c1bd84471d2601440278689010a1904770876b108a3a5436d8ea70d3e591c736805f2caa3a1c75482af267e3d62422c37b088e3a4c04380510dca21643e49293258a507442296511dc23be47b48e199126195c157809290b30214047800100be076ca7696470f6b1b6c2e585c50b7e172496582dd1eb91dae00988b3116e4a4c962838908b2023c000806103961dac74893790f691daeb20816b046d183e0318eca86ff3bd474d865b1efe0b0c12b833b05310dee04380891dc20dfc3b58031007200dc01a860f06f6140c0fc81fd02060b0c77a84c927e5))))) (q (q (q (ReplayFast.packedGroup 6 0x27ea72bc3f92b95395624f93929c9f010ca0e4e4b83ce570a724c0752a01390e20095189c831794a9d4e3f8bbe55f271dc3f70421183e32d860e898b0cd426242ad8cba0ab271bc4471d2538c602c944c9c5f0fe4ae24e278bce5822712c28d29fd388e25e94149c43021492e4e1fab1e4bbc91b4e1b8ba6146c2fb4e198bb658ea70bc5db085a1fb4b1d4ceda58e4fcc1624c6b842658b407f4b6983120852186c30f03160c3250ac3ff1427061438c834a93db098c9ad49e98bd64d923c1d247247e08641ad87828ce7176c33949dd880255ea4e2c3110f1126fe07b95c8935b22742fa496f834248c2484c737070923ce2ea85f491a3144446848ed87fa084246ac1a3043123462cf85f8919f1d9c2fb8785113a1adc923934f020e086a45fc5f5114f4bbc3c148978b2e499a42cc4212a21212626685d70b6d2116389957e90371c343bb47b587ba0f4411d82c68f130ba417680cb2aad1cb62b9902c8d5b1cd43af467381c2081a30ac7332745183e02882c304ad172e32b96608b9300dc32188d089bf153c194816e898b055ca61445b80c64ff222ad293258a4e7a156c05705590f7e25e93d086f70114326845885bb01d40aa81e50389094634f86810d8d026e1948236810f004c95c405b810e38a402d809b00e63df204dcee10136094403c82dd1dc2026c128807906f63d247418f35046213cc7ab437b9dc2016c04d825100ee026403a807907be08c41bd43df8b8a17242c683db07c20b9c1ef8f4725223ae42ba8ca287bf3b8424584a31cfa3d2c33984f51e9d09462408f71000e4e3412893f325720f7c7a48f47092e3cb21efc3df1e6a122c79843df890a120c7ab437b9da20b7676d84851da9026e02d8f7103f607f404d800704a20b747388ed906f600bc2238e6286f739c41ed82292c62285416a8eca85bb3dc40fd81fd01660b74017844706f50b761ed82292c6226bc76582d51ce1026e1f085c507b6172403c809b00ee01d404c809705ce163464e94170989016e7b8805b04eb4d14003405b80b63dc42e285c900f201dc050809f00e601d42c6827507b60f841738b0515a62c4c0d184c480b70f7c003805b07b601dc1f0807305ce115416e80790b8a172403a858d1dc238fc22d84c5161a02745b444c59d620b54737445b92de08c4948848d09463d2222ac0790b8a172403a858d16622c1459b809d117e2b5a16ec3df000e01e42e285c900ea16341ed807707c201cc173805b1dc219cc7bd82dd051a2c1216ec00700f201cc1ed807707c20b9c02d8f7b05ba2cc459b846b11e50f7e7b8934486ff1934022941d065251621bdced91ec23b52183c67500e2495499b42dd80b60f841ea8b19160a0a34162425182864d120d3c0450c9a4c62043cee105ba069c12880871f0e0d74b264275a68a016a128c1a709020b740438ee107c217141ed85c9088e19ec7498251000e020c03f82e708aa3dec13a847711da163c1838f5d094a3d9a183c089028e0f6c1f082e700b60f7c3a88381165a0c1c27a8eb906ae3c8a183ce6f06ae39e213ac44705ba3a4c7708087034e0d7413a8f09093e3c3a13ac087034e111c16e8e9304a2016c003808300fe3b841ed83e105ce11541ae837b0cf6120413a805d0b8a172418387510b1e11da183c307093e3cf47108cec860f3aec7608f2484eb39ec24f8e8284a3069c2408ee127e6111c16e8e93010e19ec327808903f207f434d810305860a443ac8ed1093e3db20d3c2dd1dc2021c1f081fb03f20f6c0fe81a706ba0dec12884471d2612cca4182e7075e3dec50a802f00ba020c13a93450f6a040a13ac3db07c20b9c7bd8a13142e0f7c02d808f0f921f1c92a8275270a395473b8eb11e3613143ac83811aa109d62e585c50b7e17247328f152596534c75f41a7834e094613a8ed4834f069c16e80871dc2111c74993a704a20dfc94081270c1e3b442238e9303fa07ec0178227060e07e401c808f0f924a4c4f6860908ae040c1578e870a12435a183c3071e110dfe22382dd1d260dfc031805f1ced0dfe1ed844705ba3a4c1f082e703fa07ec128802f044e3d440d380871dc24e9c33d86cb06fd0c1e0fc81fd060e3bc2128c1a7010e3b849d3844705ba3a4c1f081f907b607f402e807f05ce1154128837e88ab19ec9cc437f8e5a0dfc36e8f311c8200e44f4437f83f207f477f8f3d060f398474341a784ea0b7477080870c9e001c02d8023034e0dfc749807f28fe0c1c99693c7119e2774724437f85ba09d4003805b034e017401080231dc2021c3278e5b0066023c3e3925506fe01f4785938508aa3d3a1bfc61518d50c1e16e8275000e016c0d3805d00463b84043864f01120f841ed867b1d26020c03f947f05ce051c183808f0f92116c1bf8e551c9e39247608e5686ff0f7c1ed838106fe3c247588e77087a1374062890929a22d3a1bfc6ad06fe3acc26f8e6e88b7001c010802300b63b84145884908b51ab678e8e7909bf137472c437f87b60f7c1c683571d820e0473d84dd169d069e02e80231e8e3a4c041807f034d09d616e80871dc2019413a8033006a0dec1bf805b2ce2392c72e94971cbe395c0ef80010f8e4c6c9c58e690cf213c444b8e6486ff09d401b8ec71dc20b740fc81fd04a10dee01b803903f207f41ae830704a23bd213ac06505ba021c77081f903fa09d41bf837b06ba) (ReplayFast.packedGroup 6 0x58f2a67c70b0ebd532e35b82f0a993048c6d854c58bb63aca3cbc4230f2d10c620d83a30861386638587748fe70c243f98e188f7301c43dc8e58a9831a6414c54bb90b20f744f6538da71a1fbaa5ac31513d952ae1588832a953012cb00534b88264d2aa50c4191d5151fe162865b28fd524613782e6a91b0c541f154818caa0952a3fc04b04a951f6923923f1e720f7479a4a8b8e7a06e44448a8b0b2151ee1f785d902da0812a3bc40908593cd620c8f349d4f10447534dad9cba36b2a35c7af040951660d683652af20862410c8210ff5515620e8430a8a7005c00f80b6a5374a6c6d8544d85960b1c0289470a883009c00c80fca7af112c22285629ecb0ffca9b47b580a2013c1a3443387fe1ed42194f199e3220f2166c2cd27ae3d9437fc41d0df30ffc1d995d88c171bfc30586f8a84f107473c541d881e55ca75bc6c31d6d505e0098190a6e70ffc9b9877c84a74c1c1295415869601541a45407803a004c07f478388261e0c3f5540588320862a01c3ff0e32178c3be53fd88321e0a9fcc41904354fbe35d8ace9ecf3d9c66253d7860a0c0c68f53d58d6e041c175424d830e09341a64eb19d62494a9dcc22b04520ba29d8d57906c5490eae7841924854ebe08e963084a70d1c7658252a75b099c17553ab8e461e1a381c30f0e221c0c74f53a788223aa29d1c2ed05ce1a0c13c49ef87fe1c344f7539f802a02da3dac7b51c4d4e4e38687991c4d4e3e3fd938d8fce07829bcc7130bca4de279cc4191e714e2e21195ba9d970d1c32f834a879b0f34765537f82c2577a9bcc18b24950f363ff83cca6e70d2432d8efca65723843c34f19a47e49e24e2c4db1cb51f0e3e188e0859b4cac1db83fb1eca4cac16685e70e1a1df435886b3264a39ac4e28ef1860a2a0a4e2c31107ae08b4151931707f608ec16281f91e32271433b8ef09ecb4c941828f489e3303c478c802e9e930bf46b14ee190ea155a3dac33f2bbd0b3699583b7059a1c3463c851f0f6a4c946338127265639ac1878f651e910b3618282cd0d561c34992932b0476379c2ed80e11dc24b6c0b083b706990b3638687b526560fec3be85e3076e08ec1fd8e6b069a3c0418882cd009e06429b6c7ed08594d9615182c68f6b4c941828c6726560ed411d870d1cd60d346f381610bb6038496d87f110ca1ed499fc6ab1d651ed63da932aa65b176499653378bb20fac996c16904094cae992830519894c9e0da959ea64b0eccacb532388ce52dc02982c4a62f0fec1238f709f0b0fec1238f84a627006c0168190a5e30b0c1a452ed88320c3c1c192bf1e7b1c740cd8f3ca5b703841014eff8a7e1cbc3818efea5a7041c92252d188324db4ae752cba1ea0d6488452c98d76455a7b9c4191ee54afe1878380a56b113c8e352ad87f6061c07c820ca54b0b5c8aa529f808e02e294ec4191cba06b49b6529b882a3dd2948c109206d49d689e913f0da644ea199c33307c5499e0b081f2a4bb46cc866904d83a63fba816c30f0e6e0e0a7c2c04705893dce15182e724fa041c35b8f7304353df617682e70d063dee03b82789eef12043474f758d7a3b2c7b9d2412b9d3d5e2128f569ee303e41624f6d8b36499a7b5c1a106c93ae62f28eb89ed3577494e8273010216427b3cba9072632e27b2cb930726316a3cbc7430f2d3d8e3898f61830a0d32770cee10fe13d769e387649eb34a047384f578d8a1b0c7784f558f321cdc9b387789ea71c44121834c9ea3147c7044f4fa72e19ca7a5d26903313d2629690fa9e8f042c7fd4f438b761632758ceb111c53d0644685909e7f06dc2388590938b0f5c1ee89c49e7b4db493c4f39a48e48fc93c951304313bd61168ef49e6b573c95a821a9e63035c355946a9e5b0a9c1f14f2b8f063ac2793c07301753c962dc87949e4714e49b44f2183f60c449314f1d8d2a1c443b04f1b848e06041a64f19852601dc14d4f178212105410d4f1582ee061c0174f1387ba0ba2788c53510913c3e014811c9e1b491c9804f0b8c3a4ee2784c3dd07a60f841554f0784ca028414b4c09835a3022780c3dd07a60d226e9cbe70346374a77fc3130de13bf61a4834b00aa094a77dc3130e064bc277cc73525d93bde9238ea89deb0c440174ef3821639c2778c3fb24c649bc18986389dc3219475942aba4de0aac1f14ed588163b5276fc40d1d513b6e085903c9dab10246ab4ed186260f8a765c10904353a6e74d834e9d8b324c9814ec380a6119a760c52d22713afe2cd90a09d7b01dc1394ebb8a5a145489c432f865e0f8a75cc18b04293ade36286389d67142cad24eb1908610b2757d25727cd3aa6085821a8d530a9c3544e4187fa3902753c1ad04313a960c285689d431a643b24e9f8c723a6413883829d3b0c3c7354e9b87ba0b3274cc7310e7618e274bc3fd24693a5611d829a821f01b40874e9388225502748c04129911e163b3878489bf010426f4e8f897e501a3b5c49f0ed53a360318ec09d130fc4a8e4e8580c64eb2741c4932c9139fe14094809cfb12749d8430d8e260c3273dc65d08bd026e325809a9cf30fe4aed4e778a7257d238bc5070e2d38f601a8e3c9ceb04ac94d4e6f87de54fa735c3fb2ac939a602094ca9ccb00f4a014e6380865152730c069271d0a8611182a09cbf0fc470c4e5d882654aa40dc3ff1035396e022948c9cb301c4a7d49fb80e6)) (q (ReplayFast.packedGroup 6 0x5a34ace57278bee4bbc93c57258b8e16f42b1522b8b8217fa8efd1df24555c8e290852316c916be2a585aea82f007ca0b5721ae42077c24f91a4ae433f447e1848503ae3f749e98fa2ae3f12240e991f527a643328efd21d0a96477aa9ec5dd2a795c662ee9718ae3b4cc4305571b840622142f957198ac617043015717a2de12148b457158342104419b57138f4a389ab88c7a90ef15c3e737939711a953fe18494feae1b0fe43d48434aab30c3c1cf9558ae171e9cae956e18e1a5b82b84d2f90bf15c1e1808aecac831e9cb205705884a1e42b81c67b08ed5c0697785f8aa9f0454aa756ff87de0812b7ec419043940b61d0902ca5b7176c96d4ea187823a8295bd4e5256d3a0e01b8e82accb100cb32568188225a02a5ac3a929690c361fe830c8137010404d562f87de58baa53c3e100b61aac1ea82ca835701c40d548cf8832233a9dcc045294d1e269dc87888afb10642be556987f655a265bc19b196d211e21e8846add70facb7556fb8e7a162aabad5750be95be6663929d19655bde7e484991fc95bd61f88206a77f06e49df56f3880e0f8a54ad6ef152a165c5484f6387723d8ab78c01d0026040ab77c59d0b462acab76ce5f1a115bae9b68206a8cf05cca3356e98baa174c60b56e78cba119ab61c40d11a93fee6a78d65253a35827c6d69f0bed3e267c48f8d026a3feab44d6c32d115a9eb538f8d027640f2669c5d30ba2334a66dccdb1996165c6664cdb8b46167466d4e9b9d361182b72c5c70b7a159ab71c3f104095b861ff877cad1b5a344705575aaea2272b6fc3d7079e0d22b6ec025002e03fab6dc15903215b2e11396caadb3179c3be56d7881e1e1275cc3fd1d715b562ea85d315f15b4e25091c69c2f0fc470b5689ad122b7ab01c2c32c055b460df858cad9f3c5491a56cd87d6081ab63d6c7239a12248f756cb84560b1ab64d6c71f92121c7ea56c7892a12848dc56c58ba617446f14d6b8ba617446b556c38b52168c57156c195ba16945ae56bf8d56016aa33c54128cd5af62e985d116dd5aee963845f25ea19741a656b98bce49fc0658c6aad6f194432a8348ad6b31a46f480e116c55ace64085a517295ac6b588bef0b3e37aab58c5a50b2e2fc263ac5d50ba6174463a4e9b80b23a6ab57c5d30ba22a82383c3ff0e0e1df277ac3fd1dea0d2c1a482271e295ab61138229052d5a8e11396a2ad571f1410b56a985f223dc17988f085f30bfc17c89daa8cf0c44a334b2d965a3a9c59b56a7825e04cc7d656a58f5e081ab51c22905215a868f39207092a3f7ab09c65908bd3b0e32c8ec29f1304bc0958f88a013584cb50900902523eb2b50c12d02623e22b4fc7f70431584e81e8ffb026e3e3219bd61304310cbe19b832ea85f0c3ca174e9b87f6014c02b8e9aad3b5a7480481351f595a7609c813b1f110d3e1ee83d3069d5a6e1c681f4ad3301ec03e92bead1735847538d4ead0f5a1cb455697a48e4c0ab4ac2d905aa43bab46c8670bed5a2e64d968d19155a1eb459686ad2701ec03981f2ad231034b47c5f70fee086ab0ac4152c2946be8be82d7235d5a3617a8b0aad0f5a1c582568b85fe0be464356898b4a2d9ab43c2f316053cd691f92470546108479a426b875a02bc349826aad0b51ec9cb8ea6ad07007c0098196ad0306b410e567f815e052a70cc5e31c31568671395a12b5559f632b86b4acf70c24aed5679836a09bc1c34ebb8c9e195c3ae4dd3824e3aea604c17f042909ae13582988ddb30246e946358c6a1bb2afac4112be939de2f28e768f9b00e43e656778122201498c56758bca084a941c3ab04c64a0c42c567380f60702604c1a1181132be65c8caf071e33127a9c3b71ea53dc611e8f70ace317942b2566f81f205ec106539f80e64e7c08e566982d236a2b33c0270239599635987090eed4a6620f9298a8b30c242089458acc7109c1f14ebd878207d20f6c2731d7a02040f6565b8bc6158ab2acde72ca31064b26c51f02165932a5ac1b12969593635d9542a69706b49a5564b836e01cc0fa4b698bca100407c8b68ac9306848535647842a52fc16253ab88264eaa63fc16718fd51f6210947cac8b035c93f564387f25532b20c3f92a2158fe1f3832cac77352c1c78d56ac4f20f4b12d23f2839582693f962d18d64d4cb13560182d6581aafac7fb10523daaaeec4110832375aaedc29f07da1f427b5c30907223daaaecc3ab13d9572e1c8832cab9300540128194ab8b577cb1681949e7b1084131841913da3cf41c146ed8dda3ada7a7cf4f1d5126c620189b0a75f009c01093aeab874924a3b55bb88060f8aacfc0270042046aabfc735270555ee9cb8e6ea9e31e7420f94f086cb0e441b25285a50a39baabcc743270555de027818eaacb491ca50555788323b12aa0c317070554fe13184211ee554ee131842124f93ac62078eb08e1f15942b3870f08c54f069e08290aa6f18b431986c68c6b18d40168318aa63009400b80fcaa57491c91f8f348f031adc3c05527877a565a63fc16b18fd54760b59082aa330e549b68e6eaa27089c1148292aa23178ca98550f899a142c27f55018d761afc6be54ff834a4d2aa7dc315070953c61fa84348f7310fc3dc54ed8a2a13eaa75c409081e375aa6ec1a303c1532e923923f27f2573c08394ca91a7124c33a88d2a9a714b480454a9852652a414c54d18216) (q (ReplayFast.packedGroup 6 0x1af464e47b9818a088416a87b8868b0d143074b67a70e46a24dbc033026e023a417c6bb1ad120b625094b2904f07742d6480f8cea398492b81a6900f0fe4b88480585724c623f0c16d16cd1ca6320848706d51bee1fb820c8c2f152c32486fa8c2315cc33887288c17105c98086c10ffe4caa2b6c5f525f251da26fc6bd0f09134e08585132d210e661ff85df2b450d9e0d0930307224e3a185c0390c8a116211cc0410c9608e2018c2b92ced003603a80490ad9000e3a697470006003414390f4801b003424091a50ea21d34018972123ae5c7c7f740318e9a0034018806dae2e5cf47ee40318e9a1d248d28481001a000cb8b97390062520c7dc84810072127cb9d922323320d7c97487c922f24b14a454031a3ca461c7e891c525d2520c8b49051006e0d7c402948a80071d34006911b0e9a1d248d29747001a1d4400180310902127c242806d27a632347ee9205051a19242a589b7008a0c94a4588031012495446186fb0c22398482b8087828214aa036c74d0e924694ba3800d0ea2000c018849f010e01b41468fb8810f1d343a491a52e8e00343a880030062121424f9205242a477c7fb406d8e9a1d248d29747001a1d440018031090a152c03689b721860c94043406d8e9a1d248d29747001a1d4400180310a96192424f806d008a0c94a4580871006202486492551186520c37d90310c223982036c74d090219e423d8fba8063096424091d72446483401897171fde47d49e994832e7e5cea018c28d22f20114a45880324aa00c49e991f50cea396473082d12e62417a018d48b10064954866889506ae01b48fa84d304b6520c16a84de800712042819739191a0a3414387d327a615bc018800323ae488c8bc90cd008a0d5c036948b100649549c2825b24420b54a72905e8007125c8f29169100e42ec416835700da075c3f0800309a500c68c3849723310036ba3874d001a00c41b3830b23310d9e1b3848b07325d0c143918a87330f7c25294931f790d9e8c7830b850e524cba14031801a1d340189138810f075c18540318e9a45143a68031091644aa018c74d0e920034043803109020d9c963917886cf1d343a4800d010e00c42408367094a4b1c86b436787be1d343a4800d010e00c424092c71f750c2e1ab8397105a0c2c92a88a4810f488c90a84a507be3fda018d1a50e9a003424093d3010e0d5c06c83250c960f7c01884650a8a0c2c1cb81d720990c2e417882d118249541cc4087a192433425283df1f4500c601880572e82134a006c481061600342408679010d0c2e06c8462801b5294ba391a501b21d443a4874d001a0c2c146823105920d9c813901f2032409480d83250c9619d415c82331006495472c8e611ffa050406082fb05fa2c7a26fd05f03ae40c21b3c30b2e8e0a343a68367007a43921b3c0d909020c2c02684650e9a1d248d2836722b61514b8e442b9186182a1b3d747051a1d34872430b86161d348a2849322550c2e3a68fb88543203c9c8400da94a120414392e922de5d24006827b80ae118a006d741213209ec1508f971f1600ec04d84d310120034a2b42a1806e4244a45427b9fde47d484b902300ca5d12006c4091012230c3ef88030c96096438e90911c8e3e5c7c5842b0a9e137c15b86fb001a054418586171f460d9c13d882705a20a843e8509190160e2440487df1d06424480f84df026a00247485749a4463fdc2499204ae8f120406c86790d355d1609a8e90ae875d0cba291f5091e4832ba2c493094a47b2ba1cfef1fc6122c7ee5741ae823fbc0ee8f96ae83077c0ec9096a2df3eec8bc849322dd323664691ed238a125c8fa509986460c9484c573f893e00e48cc8e8d21995cf68e2849f23e95cee82f849f20a15ce6b9c8fd11fde125c7f15739ae72129424f91caae73475c24d920cae2f5c5c7f7848923ad5c5e24284931fa1323664691d709064832646c469091632324dbd71722f126ce4db89b9071e26cab98c14102415ca603980b8a7970d4c9e553df80664f7a99ac037011d46a633a9334a34b1d343a89108991b472c24291ec846f0c9415c823281b308dc06c8c8d0ca619543a887490e9a5c5c88d848523525ce49024807a34a47948b490bb230e075c1ab8325072d0e6637d861128e908de33c82370d2a11ea06cc2372e6203643a691f481b31d3433c87490ea21a5432a864f0ca61a5c646823723ae5ca44019255100e1f644048831243a488c8d9917909060c9402282b9241a036405f81cb09a60e641a982fb1ef639648cc40d98286050481180d920bd5ca63a687490ea21954327865323ae5ca4b9bd171235a486c022948aae5345e431dc2b9034d08de329874d046e475c3a682371fde1d343a88695191a08dc8d986970caa1d2401c848922f25c7c91184d306a65ca211bcc8d0d2e194c32a86950c761d443a4874d046e5cdc7fb8fbb1f865ce6022854b2e3b0c94b8e948aae6f1d343a487510c761a5432a86530d2e32347e882378926127c8b491e5234a077c01b8325046e134c401880906a6495446186f70c2247149e9888d230e51d485d5331a66208dab9ac46b1fa95cce19291d2a33f469c8cf849f1f7d5cc634a93d0ae5f011411c51df80f24b0a646c6970ca6193c34a87490e9a3864b328ccb191a332435791deae5b1ebcb95c89f246d5ca68fa93d3111a43341ab9198ad1b) (ReplayFast.packedGroup 6 0x26a2409c5df004600a48c5927f155a26a408e88168893008c00d8449268a204a456c52b2bc109d6011801b04e922462bf90b48afb1334285857c8dfb149437e481781c23d1a409d281261a38a2402c095100a38fc54d88130246241a402c445088e130471f85df098e204c4028929218627ec77948058d7618c42228447098218ac71f86c71009204e22384450dfa149426046fd812a18c431585df1c7e2a6c36386bb0dfa20168ab8ee308911bf604a8a9b0d7618c431586c70c021714893911722651ae62f4858c8c230a3434d443b883a4c8211bc671032d025604a843b092208dc2228611222110ee2228237088e442a11bc095090a1274223861122410256222910f088a22b404a86fd08761ae41478237051a205c1438447090601148c68071191a000c3a9920b1122482211bd1a1090646aa04ac0950dfa10ec719828d22f222b411b809508762b0c22291d7243a38d4472905e846f025421d86fd1c660a1c8cc40959c661d343a986fd08760a3c143828d158622b422288050cea01c471c809510224b1440991652342474c323823690271bf421d8e33050e0a3c3a688ad15860a343a988050cea204c038809510224b142228e390c76239482540958c6218ac9c2825f05a23c3c04a86cb235d3c3e318862b0d96487a71cd1cf22e2454c8d6921b008a22468748094902722b437e8ac3087638cc1468287051e1d4c3a688050cea11147308811258a204cb9b91ce902722b437e8ac3087638cc1468287051e1d4c3a688050cea398440892c5088a13e44098647057208cc71a97332341204e45686fd158610ec719828d050e0a3c31587530e9a201433a8e6110262244318916122ea45dc1ac91730dd21c9c3bf86c69c6b0ae44074805888a46048be915f232246548cb864d008a201419286e91012230c37b4e33888a2b0c456913b090e1b848e748e582822392561c43b09021aac02d8e3302862b0a719ce330d56016c2408ac29c6722b437e843b088a38cc88790d9090e0a3489d4e338c62188c35a8403045e0b141518e33087618c431186b502821bf415788ad088a44ec887903f050e203c8764e33915a18c43158445090e1b6c36591d0958714c4224955491cb008c78748ad888e447a37ec447223e120431586230d361bf240bc447088a4b9237ec4452276121c88746b98d72471c24392068d73123424191cc8877495c222844708761ae471984810c56188c249849f0d3622b48cf806d00061d4c8e191c10dfa205c3388ac2902f18c43158447088a38749f786c7237d1bf6374849f0926111c222859d0b46205c8bf828122c600dc325948b064a1bf2456c445088e10ec35c875900d91ae6b6384930952127c8dd46718e163f1221dc447088a10ec7c396c91c723f9221dce33087615bc3388fc5158519c6223973508773e1c21d8671088a111c3cc806c8ce32b24318862b248510ee3158f87088e3fac7ea8e350c62112c7e48fed0b1617b43638fe90dd219c4324843b0d76239435c88ac9f933e1c22284472d92000c7f24fc5888a112cb2d4f87888e38d42428faa95875bbc5618599157138e63a9806c9c3b17b470e4e35888a3ea2719c445088e38e47e28e35090a124c71992689c6b38e47e28445088e3e1c71a92689f0f38e47e28445088e3e1c24f8449238938e622284471c723f24934c44900d9495e2238445221e447c2448faea4871b1c35d8fe89f93111c22292431f923f542418fdea487111c2229243091e126c8dc5243888e11148e3848923cd38e622384451f0e38e27c6c4111f19488e223844b2df5485655085a512ad461e2789154a24f462c54d86310c56111c36386bb2249445e54d84f309e2490a861c6310c56462c3638525088e008c01484492256455c27c811d20911126224844b0bf63abe2fe85cc8c2312043158623088e1844757912b0d361d4c0018759224e44a488f90f90dd2127c7d5828d21aa0c948614eaf8c2212147579144a1d3495ca454eaf8c22121424484810c56188c00187530eb23ebc8a0914321fa19c434d828d050e4364876804500e20d64757948a8c2312043158623088e111488d910b0d361d4c0018759222e446488790f70dd219c42498fa9050e43a4038835927ce204c44886109f8b461c2238445242a3f142458fc6a42b125c2428fd2a30f127c8c35205861e0fecac64225913e17e2111c223044a1f422a4c549106d3876223844b1c39477e22384450d3202d426351b790ca139221ac3f308694696207842c956724841668a46921f148c487491ba34a2acc2d285231236258a8d2c5970b3e2574291891b8162246a8c7c7f51091462e2f59268a30f111c22284a5092646da018c647006145be34f86a305d945a630e9656a187192c02293310c2d42ee03b93c8a133018484c509da4aa4c6ca0c93e6a13300dc0e98090a12f154472783272529424676182ad0429415e38c9558a0a3137446c501ba03644ec896848d223d4136826909d0aee44a2826c5750ae64292818d02720e2152c83f50278a9e153488b502589e6411a811c6471009407e3858ee6a037406c89784912239406e251848b2241406681f84f32259201e2ef88069ffb12c4a054f8180ea3e027fbc2d708b53ef609a806329093eeea10931e8f6f075c3db42dd86a615bc16e4f9780ca00d40ec80909f170154a4a4e4799a2)))) (q (q (ReplayFast.packedGroup 6 0x2b22311c44b0ce22afc4b5889f0f5e188c99b89a893f3562c44e49918a221aecb6b4623805a390c31195c48c6319c4b5746238c62188c550498187d646924bdc0230d762a2249ec023129e50744b5444789e244da12bc6bb2441008e4b182570046557c4bd9069088e09d411b893d0bee22749238991260226024c8d069088e09d411b893d0bee227c3d7889d248e095c467896b260658bc533839b1495260691f958f145125ee834844704ea08dc49e85f7113a48fc12b89a92ba2233c4bd44478046095c13a82370b9e17542e98e43132100a62ea8e1e804718ac0148023023a09d411b8511088e14b481e913309f2447226fc41709bd25d620e927c92af03dc16244e383423e32222c79d25ed095eb208275046e112c500896304ea08dc12b9215003600a408186310c461ad40168191088a138c4ab907b2cba444a4abc6310c461ad4271907b201e255c07389f889c7138c2d286af13f1138e357893684af09d411b8a010c62188c35a905f12c6138c28185f3113e1ebc5039011003600a408186310c461ad43158257130225744ba86bb155940463d3881a92bb58bca3d895c940318c431185e714012ab680890df057a454250cc3f9268d0f363b38419079927ce20f879092c70efcacb42c187ee0b02271c4e304ea08dc1fc964108961e9ca9796af12c6025435f8a1889c7111422384c120d2111422384c31c4a435c31886230d6a1e9c00d8445005256ac908810309c627cc8104a0793522ab472f8a06a0d309d4288823693e70af44f94a8d84ea08da1d2c3a524ed1436283850d15193c9620987848ad716942b54e89ad4a227a53ec4192ae929c60b080d7040529463578e888c5718c4315893d0d8d273e88e912d0aea427a4b1c275046e025454d8a8d0832146c3c249498bca4f5a217c3f7085d24f613a844b046d243e0ec90688d97146c487444b8046241c01686cb037e112c49e91170f3225244a78a7d14a2167c2888a7092933c944a4894112c626f61c783e711a3570c75346cba22e241c318862b005a008c21187370f320bbc3c881c10d9638744de89cf11a224ca752c5d51d4929c6923889d0be6174c538515fad8649247a648d191a25b0a893c1a3214d38761d595f694bb1444750493d8f32241c49e83b7074224cc0118907005a06fc2258a5d0046241c01681bf214d24f688b8907005a008c70e8423084a06fc225893d1e4b008c01681bf14ba429a225c447089617b439a8594927b253c17d893c94bb06840d18a5c9c3b3874318862b0d963c944f74e1d920e00b401182ef0382242488b86310c464e4c984881b0e1a4c4c82f86b5069a1444151823b2746041c9b09691129d23463fb88d094a34c0c70e840d14a1445e3d09298a1db06b48534e1da606235452e4a418f42552a483c907133b107c73c49078ce202544838a9123be272a483c9070ce2417c3cc8e1d21da267453e90e914821ebc44f88ac94831114a3d92331482153c2a6870d23c943b62cb90e98f324512483d02d0f32179c48350c38a22149c89c502d883e40b282fc5d50ba2265a825c51b2e4540b63d095b29f9350f42f948a390ca228a7c3c46b09f53a862cf8ea12d853bc62cf81a3066d21ae43585f094734be421649e382da3f224c0ca3913c6397c4c0436782d60d9a752c5f3110a58ba750c7f70be52b3e20a970e9573059c0f04ab38e1a2a9e3d38e2695431ad4b704a838e263a924d1c17f154121eea3d887b0aad259eaaf86b492431424ad24237924208dc4d189670c62188c2f3955f14031ad4b854967846e268c54189212abe2802490c9211ba61e9c4b34a47889e44324b3cef1124108de11b8acf1f0e2a0c1f58a4712ce081454bd6250fd508de11b8a4713ab1e6484149678bb62a9a11bcf871506259c1f581ff148e18c4311823706361c34559902d030a2ae42ec82050fd65894567879913de206c2dc86b513aa02bc7358ea11d2a0f5c54b80030f2528061808a00a05b07fc016801b2059259e0ff802d0036259c11b83b9205b19c40c84237805a006c11b4feba72e51ea530c30f1e1d259e523802d004627541e083ab12ce29840df81a120c53f2681890769f0f1e9c06083bd13a938e6223802d0046112c91196d0954311142259670948f291c9bf89a2948f38e44b38161088a2a840b385690e26291a787c70d1de70ffc1a54909861e108c4844ee389123ec271cd37f1346058471a8ab902da291c1dc8095152e2acc05881f69c6b11142258e338bc615923f6c7ed0409138e8e584e3204138a644f88610e2d32361db823b0699255e4ab816901ce24da550cab902d2259a4abcaa102d2255a561c89f10c2560254ac4172ae9241e53580950c62188cad58ac3060a2a544834ac3a3be56ac3188623060a23bc54ace430d6929ae04a8a6b23be26f24fdc5230bed246ea8792970fd5239644e9236915b22b422384450bea17dc28184c312362a52456ca950be9205e211902c902714742fb4805ab3a1c7437ec591033648c22b5c1692e351126146825484eb1e9430286fd04ea1124af085df012a430c4834449abc2201445684bf2bc21124318862b0ad61dfc36380290046047435d810b208515ae2ef88050c6218ac011801b005215ac9a280ff23160c1417e86c7151228a408e934e8ad7177c011881307b617141ea92810ef259b40fc8aad0ad6) (q (ReplayFast.packedGroup 6 0xbd44bb411ba3ca08b4113811b068e0794b5141298e920e0a08dc0df04520f3c976881713490376b2280df071a08a41168127044e25f406e811b0336079409483830e3a04dc159873713490ace114822b0ece106410c87f90ffe23843c386b72bb625dc46982f0826f0c7c18e906a8253046c0cd83ed024e101c211842104322694acf89770ff21d9c084829f0fa20c7c814411b87da0e340938229045a089c1c0935b0846567c4bb89a502120a7c819831d079903761c681f501ba59148f280df12fa046c1f680190056066c09b82bd05660c7419181291f6a3e4438581968253049c09482170ff2234c7398e71208a41043e884070ee649ba469c0212ccd04de0938021044e009c90a411b844e08a41c682970396049c0108027064a43447d28129026e40cc86b811b29060b4486a88d321b148567d28129023a40ca904c41b07ee49ba8f2c9ab01be25b28efc92b01be24d21b2c30906c91d061c794588ce31d048bc42ed88420a8c17681f908020f8c18a83170ce203c407c802ea3a71424aad40a9815208f414851c78e3251a28e1c2ed147a0b9a00ec01d002603f2649cc930431470654192c71ec546ee2ee870b0f4a1dd4556923d2e3146be187839f069516d627385b50aa9246e48d8672a35b1e7c83d51a58bd246863d28602a33f167c2fa473f8e821cfc31c51998b3e23ca8cbd60720be23522abc5970a6a17cc9f68556a32b591438b4671854619c28c6c2a3255219c6173926d0ce20b128c5c3b903e11e8e2f587a3083e1e4a8c0c6ab25f51fb61f587ed13013e0e2b38f830ac545fe9239230a2fb1334451c5f7114613928bcc5ed0f1d45de2f395ab1c4e3adcb3e51758d565c2a8b9c40d271e08628b1c0af03ed45862f585df0f263a7c3ca5151aa9e4c0286fc40f117d41ee2f095cc90f7176443d50698a4a181243dc16d10f5417e43b87faa043126c4634fc5806e04ec247965e9ef317ac3664f579ba62472055c0ab013e00ba79dc7790b7216fc3c9926f0c293c5601f8458915701f44554f098072126c0318f789deb032c027801a9453127ca5646298c4e0e8418786290c3a28a275bc403136259943bd86b10c713a7e33f877b0d3e06624f4c73713d1172e38285ca9ca7017c7294e99a7c24ca41af4e398d3e1a0431c4e35a26e411c0988fb695931cdc9714abf8ba217d21b7c3f906dd2ab69ba952295435a7c2f94a9b827e4d4a548c0531d86119c546c65d0ef92a2624794fc8037006c9264a7780365b3a535c01b1de91c1e00d870694cf006c78a470380361c0a530c01b1d6d296e00d8f568557006c1554a4b80363c223c4c01b0f11185600d8614947b006cb3045cb8036172a4eec01b13b928a600d8e9e940f006c74c4175803605d20c1c01b030503be00d80ee93b3006c99e49cb80364bfa0ccc01b033118e600d8638805f006c01749c5893627124dbc66b00c6190c01b89b727ce272c0488391288e53624e5c643271126de335864327e1268e95c862709ad265e2f687350f1d26360a08f2692f701e4943496b80aa5142224c04b0891257679d94cc929f115caf98458929301342304273a8720e141394941806e0184048445582aa07940248454927b013c9dc4933908624be1c7947692530e4caab49158cfa0a1c7bd48c79cca231c4db490780c64cd2481c667059d23f635f86bb1af520be35f882e91f3050c94f48f5809201d40f280b891df0e548af48e982d2080a3dac01b08420a8c18792651e4207f4a5387b5005e5a64a4843d387ba0f4c1a340f3803603cc9da46cba1363e9c0e6906e846f5ac411b46718036196cb304275802e4dda11bcded1be2166c5f940239a6e16945de401b84ea08dc00d890700451436ae89241260102561cf946e8047006c04a91df04ea08dc01185d10ce2272a011c023113a09d491b8236812b008c44e809504ea08dc00d86cb131a268c54885d10a191b2e011889d04ea08dc2ea850d8a1a17da011c0232c4a1b2c00d91df13b11b2e04a8a9a8047006c0118a6a8c57569caef462390ee218a225c523005b17dcab2889c80372a34499844b003624bc2d28941132d006e225801b129200b4182862a805b188c47485a51229006e386802d003619c40ca95de8c57112c011894f0b4a19c453b444b8c56008c2258a890c46240c29185f9113a48fc365897b24a51b2e011844b08322a22315c6230c56112c18289288c5724f431188e90c560bec18088f911ea23bc365953b0bf223f4b4b889c927b103c291893c928300b400d8e351f8a1c640c749378baa17d497c89809267008c0ff802d003619c40c88933129e29dc0b485a520ed24ce0ff802d003619c40c8844b0c4624cc49b8941060a23a24a0c40f07d61754a8c9237113e22a43d78843140e260249bc96b0b4a2afa499c3eb0ce2112c3118933125225ac55f932d0f5e227c29185f8926707fc016801b0ce206442ea86230bea227c45487af108625744c0838d140e23a44a096230e1a0d3449b823b1265281e1c683eb265a0e4c51e8a6114b52806a14889e93f30f9c4fc4805a48e48fc40249f9872a10b24d4c1692dc524f64fc85f88c47188c54646318bd61e3a311c6230c6122b62e98e1e8c63008c2258a890c62387a311c6712d5e22b471c85b9127a227491f941d0c4524f6b579236915b112c456889d248e48fc49e89912d86) (ReplayFast.packedGroup 6 0x25f407396f50fd6491ca839303127d0c861f687670642264c5108a59153a0a7c3f9432187da1d9c11389f7141629544c1829f2a4a039c0b687eb064240024fbc3ed0ece089c184892b12ee286ca3d816d01ce1faca55900092570c241f68767053e576c41987f90fd651eca839303125525c6547841b13c227944fb897128f61fac92393032a0e24d2547c22b045a0fe41f185bf22ea016a53cc2b91d8d29ce115822d07ea5b2cb5f83e2947f24fc0b6892a93af14949a849cd82ce264a4ccc11d2011259e2b9912a92bf08a411693c292a3048c54249178782458a488c3c1120b02bcb5148ef8bba55f240bc2290032008411393c12a251e1e1f388ee86cb1c8c1b2463787561a643b0457d82d205ac4be4343834645ca06ec7a50bbe0374b0783432afa18dca83857d12220c1453946378f4a182ead586330c4a259a2bec5df0f4a54a41148021004e0474a9b82eb2a0e15f418285a785f623da2bec8ff14f22a14536857d14190d0e06e960f05eb00acae240dd8686006401580dd031e0bd430585a712b2059c31b88170f0e29ca40bc7a50c0e271a3c3c2f512b2059c3d2862d0c4a006401087870a4a119c54792b920e241cc24290768f0f0fbc2ef85ff0bd223bc5574637a88224447ff80e11539169e1f7816d0b4e1e1c31b90768f0f51040b68021004e239ca3d87eb248e04743c3810b0806477c7fc4637a65a166c3f592470c6d1e1e115822d02163aa473696f28c6f1e942ef95292afa245ca508ac48b4f1e942ef86370f0e169c2cd95290c0a149454947878c6e1e942ef95290c0a257c292859912a118de0b690768c170374495802b0032063c1a187a50bbe1e1c4c9816b20ee166ca94899885eb1e9431986252a22386420186b481bb037430583ad05e9182e2ef957d0f4a54a44eb83c1139a1e942ef95292afa18b431b8745005600840e492a10707413488f91430afe428217cd0ab215245aa06ec38d102e0e0c1a187a50bbe18b411480190456008411695292afa180c73c85c507c64a84201860b2d4602d44eb838101ba07944758917120a0be4235891102da41ca4ebc62d00320084015863703921d140f894cf032d182e0108027023a18cc316822904561b1c178968687071e942ef86330c5a08a400c822b004200ac11695292afa181436385252376065c0f881f7039202bc0a0838305e21c744d7860b13ad205e1c687a50bbe18b400c802100560f3ca88877b032e11f430281f103ee07241be8763097e500405795548afb175c2be435d837222221a1c343071a1e942ef80192a5255f43028a49102e3864385971906ba1d9240bc5df0ece18142818a3f147614d440b84052b56084c35580d7146a2ab62eb84cd2939205e40b8419003200ac0cb81f103360864469c7ff11172384ab9481780320084015893f038206549b04343804200ac1a1893f08fa28fc0e081a30f0e3afc51d47878f4a177c00c802b0e16583c0c78aac88fb1e94aae43cd8e16492a1a1c7a50bbe18b4010802b0c6e54a4abe8a3f05ea29241d68a2d0e8a072439181ad21490be63d285df1c321c2c2b487650ace0d7491542f58f4a4422159c2b70ee50a861f7951884bb17b4abf420b84160e441c7894a841724fc1c98a2e826f0064015822d044e0d241a38713032103760938229003200841168227004e037412e8817026e1bcc105834307020a84535834d01f6079480282b301710a861a182a113c20be417a8a0886870a8409b86f3102e089c20d96df1ce10a860938021004e047440b8137054208ac114842105cd0a8611381272b3e042c81b83252065082e40b96a304b904de40b825d0452089c148825d102e082c1148137070e1d24a894137826e049c00c80210172072c1a980dd102e0d0c21083cf0c5a08b411381e503720d1c23e8787079a40147ff900720060c8c1504787824e567c114822721ce434481a878720d904de40b813704b91e1e19188d28687082c40b825d01ba049c1148019045608b4013835307060e0418e80fb1ca20f8c8028227200600643a4900b2d5a40343c38fff068607949af478786464c3c0ee888a863b08b411581f9080a0f8a105c81701ba049c00c822b004208b4113802720263b9488290e101f60c74535878707c6082c83f83231ce3278417f8a2e8f0f08a487884212b3e1e1c82248d38212282240bc3ab04b91e1eb5482d514191dce4f0893502ce25c212ec25d13550f3600c802701fd097606e822b045a097472882ff1372106c1fc83e284bb049c00c802701f6097418ec1f92411097617f89b881bb035c06e927f23c9037618e81272b3e097406e83ab206e042406f964512ed0c7621082f9824e4eba12ec9ab07560374093825d13b6567c948425d844e0374869803d0452439c76689ab0c5a189431b822d06a60b4421089ed05560e0c12e8811258a08d498c91010c961dcc882425da722097487c866b026a4f4c87f84b71f4d037606e89ab05f20e34116822908420e0c39b8f3d14050be606e89db0212049cacf8e7105f2279c20d83f924dd0af60eb8fae85670e3409bc6992a25046e15d82b721b9037606e838d0236042c06f8127004204dc7ac926e826f0ffc20283f912fa477c1ca89868237038c06b81270452006401082270842567c4e082912a264c2c25f80b881bb037c1c68229045a591406e811b26b6))) (q (ReplayFast.packedGroup 6 0x5152484c3a1121126ce1ff9056935f0a0c85d49ab8c9a5cba4d2c3eb0ce508e6194823892fb0f64525497780fe4ada4b6c79f13d1112632a84488c6b12d49fb422d845a18d24afc4012c8d1c0e210870292af096465b4951ac263a6a49fc3fd14ed249601e94f8923b0ee4509490b88223daa39fc5ed0e7e1e4a482c301181d23fe44e924729a123de3858f228da317542e98c1719a6101409186cf99b21b263cc95108c670c045cb462d883e1e84177460b881e589c4fc44278a7a15921b7cf631c622a0a17aca390be90b5e786889c853f1e6c8b040eb81d608ae115822d08065b2c355805b00420f8a105c42507c50496200895681d703ac4d540fb85ea3d32075c29f01f6279a06ec03d01d64c62013c3092695008607e8321079e037421382d70042108401382290c6618b436382eb020e0dbc10581252abe03ec47b420b880e0f3c114822b044e0fac2be8e17085a035c41e82c5248e48fc36440278416009c38689b286df49145544125a48a2692013c22d044e0e34105834913650086319862d0d8e08a40108027024a0dbc2d3d69512f90dbe0108027024a18cc31686c7064203f4115822706de289cae786d111b6557c16296cb10c2286c36780d70d56142426685db09d50b5e21380dd080e0f3c19080fd045208ac0108227004e1094211878b024a0b5cb4a89af0da2082caaf82c51436182c36742d781ba101c1e7832101fa08a41158227208640d436885a705ae557c162820b12ee286c305c0d70af9109e06e8407064208a421384250f361e2c50696950c15109e47f86330c5a08a43638a85084e4b4c17548ff88461084542850d1419082e1c6822b045a03ec4829569041523de18089aa8d93267c501460b94fe29b410d87f71c35169e4dc82fb135d15f62ed96ea86df1aec51340dd879e0dbc19080fd0afa24444dc896d01ba24444e883cf2a22271c2ec83eb0456089c18089ab058a270406b8e891c3515f6a88836f003200ac11682270322420c7af857c86431e9c1fc822b045a0c8477683e286435524319862d083e1b2420d822921ea455c16b80210056282c4d7952106410dbe30580fc8213146452340fd81fa04241b785a701ba24722d3c109063a107447b841f124a574447088671c36242a1b7c109045223fc06e891d06de24942d388f71216146c2e9969127aa5b5a2d3c10905f623fa1b7c10911fe0c7421285a682130c14084836f063a257c212895092770e3c184963e87db1ebc44f89fa86df049c07e4109824e0dbc18e841d021226bc4b183ec82130dbc18e8127083a567c319862d083e1b24084436f86de0a7c20e8a7286df0374093836f14463d5c20a879d127d0dbe1b7841f083624ec319862d0d92049cacf8109845204244bed03505ae410a49dc229144e25dc50585d50a463e34b9381a106c20d6c49d83bf21cd257e17e8a0c928b1ebc44f8e1a91e30fbc33940fd8032009c07e88f081bb0e6406e48f18456089c4a288f108060b124a2c22b044e0fe4162829e927f3dd456549358d7a146cb6b48fb822a1afc28490588d9f1b3c4bb48eb875a2a2a473c3eb0bb6081240bc597066d1dce2068c928c4b14d443d4521845208ac368953705d10bd641e9247247e267a159c3931d8904de965915c81f70a7c07d83c1120a23c207dc229003200840158227004e0bd409b881701f60edc0c782b3127e1d3c3ac829501721204290907f20f241ac8408fff0c963ca4a4d45218ee60bfc47388fb02ce23aa159c02b0032063c11390e521060acc80b413785ea00640158227004e04dc0c7852121ca420c3b982b70206405a290c2f5026e08a411386252a260a541d580b30a4118963128934927f1d4c3aa95128a430a7c06e897d0602148249ac29f041600ac00c818f0042089c3ac8753037e41bc9b090d3220a0ca449f4625853e0eaca89874d12be1b4209bc2f5076e0ffc09b411b82360aec8074521926a251429089fc85eb0064010802705ea0edc3868a6a85eb0bd42f289cd0c490aee15d82b9200514864f289eb28ee16a429097088c4b18cc31284050d6a1df24e6c02b0e1657124d4c3eb26da4cda4cfd3f927aa573a4c9c5d5085a5bac41e884101ae491c433821b0bee041c4c1c503028d25f61f383e913c125c620683e71d8925662d28abe8afb15f451f89588afb15f44e68a3a9257179c10748f192560c1418088f0925723fc18189e68417082c495494593ce24d41c989e4925728b4526839512891b4636889db06022832368c2f705f6279a14fca8f053e0f3c1168227076656fa169d23f10660b4c929429f853e2a3c20f841d144e0bdc50143ed877a205a14fc29f151e107436889db12c6106c20e8a0b141224ec0d083ed0ff250121f6c41b083a282c1c8830907da207c196816102ce577c4bb46d18da21ebc547841b13061e9ca8380dd0f5e00ac3d396412b8a24ac521899f28f62ad2495c7af0ece2a3c2038971125659ec51d492b8ba224ac49f89a912f9260e0158a2d0f4e5904a838a5928f657144c146d1951e101c3fc821b083a107c319862d04521b44b4a47f38d820454ae04321837e592449d429f8de61e9c7138019004e2a3c1e787790206173c0159641032e107420d841f080e25c41908a4914c6289c55489a515760fb4184829f2a4a039c0b687eb1c9a20ca190c02b0032065c1908a2d146a) (q (ReplayFast.packedGroup 6 0x4cc89b94a50972405471192c71f6e438c0459142826701c4812412b89f24552048d12909e644da038d081012201ec039807f00fa42947db912921e600d403840918122450a053c6d722a5024696791290256438c0998fb71dd2528c879908103b600d403180a710a6124c852856f01221f1c92a8e5927964e42099c059051a12f479383df225212f43298a47279e4552095d08100d243cc0959137294a520c25c90152252450c0458fb7050e01344c6408b856e010409a81db00ca3a4404591590f924b147348757220d04ae8a1908100d243cc0958133043e3edc143804d0175087e044813b094a076c5868adf050a07da099d081025612f42578fb7225204ec0ed8a8909e21f248aa92c5215a0b94142922f220e2b5c17b8e688257140c33e82290082049c8a1812b090212f42578fb7029a44a40ed806509e200c4748915522a6456434f89cb1d8504ae8a1812b1f6e0a1c1ef90ad230e44a2095c1270a06010404484a503b6053400093f30f92454c9629022823f076c8a14071814e450a034c0712252047c7db806922320f7c8a682dd023e3edc038912900d244641ef812a80d301a4099913680d301a4823811f1f6e01c489486dd22aa539425b82b8826701a4823811f1f6e01c48949483025718d48a680dd8db64552034c0712252047c7db807900d204cc89b863522aa4b0c36d914c80d3047c7db8071225201e403491370dca232c8a64069823e3edc06e901500d20b54083844d00e244a403c8259096a18d447c814322aa0bac9c28b3110224b140d382af166604042278b351cee502a06ec0690c9a047c7db807122520adca81812b018a200c06e925509ba4e1489b863522a9047e08f9119035608d48a6811f2232193401b806300e244a41199047290644dc09d821f1e123a1c8aa84db055e4f1c8a94233825e08ca11ac11f223201c489486e105621b6c8a982d1075e455208fc06300e244a408f914d046a4e149f09155208e539422dc4ad05bb1b9489b4235806e204492a92c5149252e48118481045f40549f99152823f00dc0318071225212bc08f822f208e0b5472987c90f8e4b1492a902304be454c30493f328f24052117c0712252520ca729137043e455208fc0712252047c8239483226e12948a1411f80e244a4257867b011208bc12c8107025e450c2529137294a047c80a814505220adca0082c9160508ce16a82332046069c8a982af056208d48a642b180c6128422d9255149108d69e39155035628fa119c80b0712394c0d5c49f2285047e0389129290612cc33d83df0ca652940a292c300261d6429784772b721192038c071023e3edc2499142823f01c408f911902cb12148a1411f9c46047a038c11f0cea01c411781651f6e08cc89b8893097e06ac88c8231294a454c1649015057608d4590880324aa0bf412f41ab823e05947db8233226e12fc449846905620b74883828f03d202fa0b2c11f0cea01c401b81ab226e059480a8925026a3ef43238a3f05a2454ca1a9154835700dc08f867500e213c409d9155120e19dc3e487c7258a4954811825f22a60b449cc4165806e047ca5291190c9a05943e388031ca64c6482382af1475059633a807124aa097c73082d102ca411a08fc071229a190c0d584e11f6e1b94492811f226d13868a681ab0db63bac11991370dc652e4401880b0dc2495498d884f22a64f848d48231223223641bd84e109b2474c29a8838835706ac8a646e3a29a047c0d5c4912285047e80a86430cea01c477586e31f6e00dc52492551136116c82382d1027e032c08f807b214a42740d58090949300dc32187c71006023c18193188dc7190ca118307a4aa4ccc9f09046846708cc15cc6e5229908ce279904700e60c1c80a8047266604f440193b9223212f49f9943122a60a3c32390230572441c020823321020c9492c9158860f13c48aa86e5229a19dc371915322ba1a7c3a9830722b2200ca4d48938cea050c0a09015208e0adc01e8e61101e204488c92c51c46224c8a64a4789e213e489b8141208d0b7616e90811487516c8a142dd8cea01c422a881110aa4f9c16e91a8856344a4158828f228613462c8904d19990ac6852864d04b23bac8838387112a0d5c4088b67169a4a4c962857b06f6396c31d94790a162ab210fc13b147d032601b821f208e032c06b8eeb045201f401781831dea053c76190a52232018421e849b0c9a023c74387c905624a4c3d8939b1cb6134406485d72286151c2db4a3f920e4ca44e64a3b953604fcb16810094734f8c85248c7918e1f3480a8ef5210128d60ed81d521023bd48524a2d8e620c5c1c240038ebe000c3b24a27880a5b62511c039093e4f62510c49f29bd071600b80130389286e0a8835b039e06ba509c1fb01de529a506ccb1183a33946718bab141758bc442919885cf1084b18842105460b9c1378403141603bc0fd948c9417100c21082a3294e282696f918c94075cb4a3d49fd8bda1cd43cc84250f2527de05881f493d70f5c4f4c3b91e1d27462f689d08da30fac41e883f248e1ebc91881d104091b3e2e996e90da22c3c66995a9174610142068301191e03dc75c8cad13f220f491f958f0d9d1c0e1d0870293cb29e402d48e98bb223a24f0c06327bd276e1c894fe93a306e4abc49cd80c64e121aec3ad06b90f362f183cc938f01247c049c187ea) (ReplayFast.packedGroup 6 0x13c82393b90196049c0648102806700c42b7867d010200cc950912880673ba4040896b21c64b9c8838001223202b489b849b011208a42348065118e411c2618032815b00c4000911902623edc05684b3228644a4826806525ce441c510808a825704ac82340ada28604c47db8001223200c42b78e212252122433e940122a608a4774904d25ce0204883896b015a077c871904702c6087a098c0310ade12fc3e99143001a413208fc00122321d5c8a18e5522b103763ab9158806300c4048c75922b900ce89b8131020e000488c849b0112052c58640318122411c01880331f6e02b6119867d2802454c0009119091200e472987c9258a18ec27c90e329c64552048c03100663edc33e800122323ba403e90ad12d645548718091226e520ca00912922a61224032866d0c764c742364091a15a455427882328063441c7748481006244a4042914312d6438c0009119056a022e8ac80718ea64572018c0331f6e0194240800122323ba4018807d215a25ac8aa90e30cda19342368fc5124a215489b9015258a04fc49e4031a08e022c0198fb70902441c281914303be0194000911900723bac27b812f145228843e487c722b24a4c962931b297e1994871860900620deca818547129d00ce11480770092287c019800d02aa271c25f84b7005e045c89b9025225100ce03b8a1f0cfa3dec2108ee928c6438c0248229000244641c28315005e00cc24084bf096e44dc89484f3208e032c020d051202900ce8a18001223208cc23484850b223332000cee90082015c0008fb7006644a4038914d0ca612f48a1925922b20244879867d28c63a3c4d78077050e09dc7bd90e3226e441c05e800d012a4efc192848b209a366a048c033008201c48a6914300023edc25e8091001a41342c890a500d2438ca4b8957220d0246038914d00023edc03dc28d056101c600080711f6d00de1b59128806700047db83df023d0006000914d01224294019912901064b3a019c0410002453401b90e3292e441c77480570122429473f90f302aa450c0ef8227092602b4823807b1dea405401994e910a61f1c2b7925527220d4c0e440ad806e438c000914d1dd2010402b8091214a39fc87991430926525c88381df113604bca7b881481230104000914d228600dc8719497220e077c044819b03ea02448948591209a02b48798281174d02460208001229a015ca4c403781360104000914d2286015ca4c9129055a456401b91070ca6118c25c913708ce1514240828525ce42942c8904d03aa250466a87cb2576141c2d540378c9600dc7418325298d000602080910902000487980dd225219a41569159228608bc87185c91172077c0ea88b1220e429498d808106da59ac96b422f800208bc879400180020e2445b80910902010415691590c7e5362000c001056301a48714001812212044f090150082000419d860f026508d674291428003024424091070d1a02240208001202a0ac487982990cd626dc4f090e3071252fc11a42b18122120406e912900ca53bc11790e28003024424082b101ba0002158c68d0112441c8798299136e438c144cf7f026509f68528ef5208d000611791070db645543468089053642b4000422f81ba44a403286690452024424080410cc208bc8838289202a00cc09a827d011d0a2689486690122120414490a522861edc2a294b68513010477a8001a08e04bc8a191290cd20244240804103be000413ec389055a08d645b941f22b108be13e8f8a843f3bd480a40dd88b60246048838d0d1a010492c87608123010492c91590c7e441c06e90e3044e52bc0488545051209f48a18fb721e612a4a6c86db116222d445b915524aa4aec1c493e113c2411c80a94e51dea28d482685ac81bb441c03490f301ba0a0c7db8037043e01048a18e4b214a01840ea94ef006208ba10fc0dd01360a0c7db84950465037603490f301ba3edc11a80412286087c72590a4846b072c2e483ad111a44a210fc4a903aa2e8206ec041135e026e03490f2812319847c5408ba04a44da02cd2af21e501060208059229a022c25d82dc8117024496390e280830104823805901ba44a48a6821f0116026a10fc2dd229903767db80dd210200d402c914d1e0a450a06ec059229a18fc31e915922a61db48ae409b895a4dc2048c041208e0164048823522a63edc03490f3229a026c89484950dca019489b94ef0db640548aa80cb027e22aa04dc06921e6453406e868905ca4e62048d14d00e304cc11882dc8083087c0208fb7096212ec0484041843e120403890e300d243cc02c914d2102010402f8e5329de0ac43e4901522a64b14761809b22b2172c06e42b180b208d6370914c843f01c48718059229a08d47db805f0dc2454c9f9901529de087c36d8495002645549fa9128846b013410f4233a55e44a210fc6e127b6454a099c6e122a501c6840866100e200ec01a90151f6e04cc89484f3226e12ec19c407180e23edc099912909e644dc25d92c68267016408fd14d12f6022e34080dc80e301648a69081023e4b1c038845b225101c674c90f30112041c37084f909e6454c8aa91372cb21a7c34182c30d8e051471f852c80b342040389047011644a425783df1f6e00d4097949321e601a48718059259e52bc0418545214a07340a88e8d1c7a441c3e4828b0fba4faca40408ba102)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11642a288b12636003425a914322523eec73193e322b2420485281e508aa055440690e28063000488c801b229a00fc80a804521c609fc144400d808622dc1c488b124aa00c48948001223200347db803900364534729904729ca4dc48aa86891fee43ca018c001223200347db8039003645340328729116e0e240478127262a00c2021c0012232006c8a6864106d61a3c894801b229a19ac02c400d8036453402f91290cd2010c87980012232450c006827f0506438c883945b0e52420445988b108aa4c6c51c400da286006c8a6805f225219a4000911909a20034167908080bf0164021c0012232006c8a68043208e19049f0925511625362021c041010e44da020c01b057100ce31786b4806314ac89b401b806243cc158914300363edc0199443225238941138041006243cc000911900864204a4b94bf00de45642b785910c92152c8d4807502aa271c42a80ef252601f2021c071008619dc8aa801b1f6e510c8948041000244642a6803121e619d4a2590a500be441c03a81611c4a11241fd915906961924188830f29b64a2202fc01b1f6e00cca2191290096519425f84468087006c7db84490636010400091190086525c21b908122b240c4727842b1099010e02f806100363edc0199443225238941138041006243cc0009119220e010c2b785912352215442b9293257601ec84094bf02aa271c8ac80ef0c92152c03ecf15202901ee2a688268087441c00d8fb7097e44dc0208001223201bc840804303ba01c48ac85110b5d01be883803121e6006c7db8033288644a433a804100024464a5f91590a961edc72490a480c3006c7db84bf226e510c89480732049017e01994e08083006c7db8001223212048a1848527a244a2019c01b1f6e00c403d90f28037024401890f30002446401c8033003620541c48234803700c48798001223200e400d805f10a1006e02090e3006243cc0318001223200e400d912900de429404191432586395489b915900fa1824322825f00c2454a03ec0012232115c73184db09ba42048a98345202901be00d9129006243cc0318001223200e41ab9475114a096c337845705a24554a1a915309b644dca418e8d208d006e01890f30002446401c801b10b6017e3e78234803700c4879939106aa396416888950082438c8d4801b00be454a00dc0630002446401c82211dd6191418584570a6a175c266801b111e1f243df8e850b090186168805f806243cca1a92a48037133485282270002446421e8eeb0a6a11442eb888f0f7e1614731908100be01543d880c30226006c823405f8a6e054c42440418062026a019c00103564462018c001223200c41438fb7035600cc8408001223200c414090e30c9a0a1c7db8039050a441c114804122520194492901500c21f249629023034e017c8a982af226e4f1c8c340618002446401c8e53213209f202fc001223200c414090e30c9a0a1c7db80412252019449290150072408c0d39153055e4f1c51d812a8083000488c8031050e3edc01c8285220e0a0487180410f924b14a45808a808300cc8408001223200c41438fb700720a14883828121c608a47299099208e4294a418ef5008244da019c001223200c41438fb700720a14883828121c60764457880b07120d7c82380332252520c89b80a709362842019c4891f2d00c603790e300be01840198fb7000244640189081025e411ca419129091201943e6837f01ba441a037c05f00663edc7748135025e4054823805100fa514202fc06f00663edc00091190062420402180c9208e017c08f88510f9e06ac046411f819201bc0198fb70062420433e8001223204c48a99401023e120488381f714222b4c871869d028904c60198fb70062420400091190c8a53348a140cb810a5142064c06100de00cc7db8001223200c48408043290644a42448065011a1f249498e4f0115018603780331f6e000488c803121023ba489b849b014e01848838a1121c6032403e945100a2053405640c9a26e00cc0538061006201bc0a580ad83ee2b4a053d13702763eda030c0331f6e4b9c85280610002446424d806f00624204021808d0f924a4c72780dc80df00cc7db8031210207640e6910725ce4292019c001223200c484080430cfa3ba4a3190e3006640540379047014e411c80a91370002446426e82b72ca61f644258e65092e450a053c4bf2802454c05391290c6a1b5c8aa40a7800244640b28e7480df01dc33e90ad22aa01bc89b84bf2802029a037c4f1019500ce00091191dd2518c871864d00ee287c33e8f7b08420d4c0189081008e032401990ad05be04f43c49445281a02dc89484810362450c852806f0159032625f8ea28067411c03b913700660324065c8cb22510326852806700024464774946321c6193433e8f7b06a600c484084690906450c056d04d108d00ce023800122323ba4a3190e30cfa3dec03b803121024b9c88393a12252120c5214031806215bc0198fb70fa6450c724904c806702b489b800122323ba40448039093600cc85280610192438ca4b896b297e441c03e915903a638d4324808d0f924a4c22b84db09ba454c34e9014819300cc85280ad226e0324048c091220d032600091190c9a018424d8039213240843e4901525264b144e2931922a60abc9e3915509ea000488c80390c9a4c6415789c522a6) (ReplayFast.packedGroup 6 0x270c4f88403053e2aaca9f8a571252255440c838f238228da14fc42501350a2e379887a84fb1424353425f82ca21fc2c1422b887e110435d94ec844f089c14f830705da5784281825f2ad629bc115810b141e0b8c21283cb01360ae4202898884bf57842818227053e0c1c17685df087a09f45438aab079638bc12f86ab10da0a2c43089a709d2035c9474307853e089c292937d26a22a1a176c9012ad6249a174c40501350b8e21f84412566086a13ec227087e110413e429f881a089c21f84411c7e578413ec5030a4a249c08592b31d51089e3d28227087e110430285030a4a0a7c48642278f4a1814158843d0882140c292827d1c5e097c11386ab10da175c43084e485bf10f422086d70dba139213ec43f0882240413e82dd859e507216ac43f08821424168d58f059f1aecaa242b9887a110c22085db01c220dc42f851f09cd0ac6093843f088209f414fc10b09fa21c440093f88517110c22085db01c25272144c443088216dc4008218850b068c141c6bb25a10a0646d958e84ff501410c840d150d09f62848515121904b622184410b6e20043fa821b025a081a13bc0b103e5097e21f844109f613f435b810b09de1aec493425b8ece1064128c835111508d6a99888e8467110c21f81a30b0508be37988068457045421f84410a0613f44388801260108a62818604844f275cb20891284430fcc997421f8ab216c42ae421387fe1c347aa41d98d0a25ea0d5c42104c60ba407d83dd071a3cf20ccc30f1de5060e09b8175910a23c20b2c44108861f6a0b1c4212be1054e20285e72c1104fe2ef877c827705c404341378ba6204a09ac4052d7104ce15480d4826300bc0c7819501e259d2097c4010425044e1eb9270821f109493e40358d221a4c01a810e81fb557c8b495aa806b1a4c3488035199e03f465e868d02261d4c35d8511023e5b5c35585d5144e3052089c677259103f608986930d2200d466786790cfa19dc0988cd10a22590466585d10bee2274923923f2ba23274b93940527f2066c1b0810724e603f2089c6910d2619e433b812f197a044c66881318f4227ca089c6930d2204bc65e87a70cfa19dc089412f8d261a44097810f821e3342097c6930d2219e433e86770cf6103c35d92532312466c8c988e10ae61ffc37e8ccc82271aec8ce40358f4a1a4c34886770cf204bc66886bb022600d4355803082271a4c34886770cf204bc668867d0cf61d5c089412f8f3e18c201ac6930d2219dc33c87a50c6219f433d86270c3a33240978cbd100e38bc3ab86b512ea391c403803521de455489f93b32205044e089922d233a480c9d99220825f1a4c34886770cf21e943188cd102571a34284941d0d7622ea08fd41d0d76144445d41138d7646d2087c6790cfa19dc3cc878f0f224b842dc83cf01fa1de43ab813681fb1a443498cb481e703cc07e8b8d02da2fda07ec16702d631b2079cc4517a605a46cc40358ea6480a00cc019006903be00c8a1281d7006439f40dd80323bd2055c0190155032600c8e388187006474f40ad80323ada053c01922ed026e00c829e81230064176408f803218a2045c0190f69021e00c80f280fb006449f407b80321c1a038c01914cd01be00c870280d30064530406580323d2a031c0190c29018600c8a0680bf00640ba4059803203ba022c01913b9010e00c81988083006431c402f803200ba015cbdd17620bcc5e04019808a0062010c5e126d5006619080410086089c11589e713ca252c4c380190056008493783ff031e28bc290816713a9010e021891101f90116010831c8087010419089b880830c040754039880a1b2201bc3db0b8a1e5201ac5e50306492a018c7a52855006e1bc837307c500260048031226a00d400d84af24b100d614590fb050243ac1468fad20ea00dc01a81d9259e01fc041903d213e043c1af4037801200c400d91348013510c7d6912d0012525c83a81db006e01fc04196a7029607bc5694037a8863eb4004949720ea00d489692cf221a006c2b49031093e44d498f88510f9e44b47d6907503b62e949f281ef00c652c48754009a8863eb48968ed921f6077c01b92cf221a006c24f8039226a288c0048063212e43ac4b59074806f01fc04196a7029607d45694031851a3eb414090eb00c60a2c87d912d03be288488692cf00fe020c81e96a70296427c0fa82d506ae2b5ca5d8ada80374434896801b051a0a041458fad21d643ec24f80391d0a1f1c92a933b0e92000200dced9288652fc00d90eb010a5144028814d2d3a1d5c8968fad20ea076c056401ba25a4434a218fad093e52fc83a806327ca25743e386090c8a495412f9131139a0b44a1a9132801b1d9c3b4872a8003006c8a680012232003424e9142801b450c00d914d0db64554099801b000200c400684c7006e43cc3418085254244647db8039075e094417282e30bda411c3c98e530f924a4c72a876d22b100de00091190036453432094d900623edc0009119003645348a1806921c6089c03188b1116e49541c493e1105a27848238a35202900c600d914d0002446401890f32286535c0068041226e12d4894801b229a00c4879866b000244644588043060e00fc80a4031801a006c8a680310cd244a425a82dc8063000488c801b229a190401886db0dca455489b8635006e010e00091190036453432088b32526)) (q (ReplayFast.packedGroup 6 0x141c4aa835f153e4de451b839507ce27e4758883d248e0e221edc21f05c629bc2e98405087a110428d83db0be229d444f886123021392190d5df05c50b46112821f05c6577c3b3817f04520dca10fc22505c608bc10f42cf859e2a9210fc22715820c8410f8965044e0e341688a4515661c34540839314be274c1878e6b064b0c044ff42d1844e0e541c88a810457590c52f421f91ee089c168891f059a2adc190843d2bbe49fc0b08325043e08ac4394325844e291421e86f3064a289c3078ec322c90b461138ab70bce10f422184411c8627fcaef927f02c2035c55282290aaa1abc16843218856089c1908a8126f22914224c3e7103110ae21e927f221e43f48a28ec30eaa289a190d5df044e05842158ab702f2179421e843f0642247c9478087221e158488f8a2708e24fca190c22708322a942858320885710f42a2842b043e1bcc553442b8ece110c2208873045220da112c2e3045e0892176c89d252e10fc22084fa844b0894176879915550bb61128aab044a2a8c71395ab080a54441768ec324fd08ce3d38799150d08962028227087a11041198799159a174c28d83db157a4bec35584e510c208921edc5d3087a11041ed964509cd0f6e21e844310c621dc3154233880a179c11395ab1c4e544435586f3212208a41ed82ed04662b021edc229044e10f42218441159a2af42a9851b236e21e2176c7010cae10f421f8997019246e2171c2e308320b8c11389a1087e110435d925311be1f0428884fa85c708bc4cd89a705c618b44c442e3934e103411389a1087e110428882df0bf20b8c4bc889d020e109494b84fb06021adc9548972845f08bc11389a107b60bb44d3837307bf1e647b743db845e089c4d0837b8ba6263a117c22f2b520dea1d8c1b1036a021a1d7c43d020a2aaa114c227076208a455b437b86f60ebc1d8c5d10ba62a7a1d7c37b06ff26b422184411dba20da1bdc227087a110c2208ab7154a577c12d85d702c215544398ed3106d0d7e76e8234863b110c21f835e85bb3bdc44e4235887a110c22085d1063908ae94b822a845f089c1178965125a08d42e98954846b089c4b2843f088608d438e85810f7e22841bd85f0846b08d44b4879905b908d611389650ece08d43d3825f129908d6202843d0886110471395110de608d44ad42dd888610fc16e842306be251a16ec22712ca1e4435b82dd06f7089c288896485bb10fc22082dc86e7110c220943e85db10fc22086bb0a220b7643584fa845f068c117425f8a220b72119c43d088611047a2943e845f08bc119843f0886160c44387e910020bb410c83cb04be173c2e98373132a59044c44373953e0dccb20827e86e729bca07816103c20e3472b4233844e26841198acd05da2a041fb9550846708cc20c888710022352195c2b706550b4631184ec84b710142f38a911256015c15684670cb2289a0ccc3a1033108be11384430882068c11988870f7e200410c83cb111e1744114c5d71549089e1b98227045e0b44114825b06fe0dec4d385e12a1a503c06b8161155610f42218441075d0dee113822907b6096a113c22f05a20dec1bf822706e6166454c907b131508be117837386e6096c168956b158d08be16883b107be08bc21581a312d110ae12d82d107620f7c11781ad2bae2992117c37f0bb2096c21e8443087e160c43f8875045e154a1efd56b04b50ec612d837f044e16642cd8a9912a60ec44b68a332d0a294a1edc4ef07be1e8a1bdc7ab04b508a612d87ab0451096e12d837b129a11441b98a7b1c7e2a1c3b3837f044e29a42cc843d088610fc22084490fb60f6c223885d085511261bf825b0891114612d82270a1e29a2215c19b035a21cc2558a4f0aaa02241d6926687bf1adc38e83de86f7096c1b98a7b085626241bf85d902d210f41138a690b32110c2aa887306f6111e22184410ece20da215c37f06e6096c53d822714d2166421e84430856111c43f88750aaa11262eb8a6e888f0dcc12d8a7b06fe089c5348599046510ae2f0837f04b605840b58e9714610dfe1bf825b05a22a1c4778a7486ff59041bf43df888610fc22084fb110616021bfc2d12ad62af2168c2d104b6089c1bf8a6885a31eac3028503087e110416843db8ece097a1d7c5d709ce188c2aa42df882a0b7a1c4c4f527f10dfe21f84410a1e0b421b9c37f04b60dcc20c82cf14dd0dfe12d837306f738fc54343798f56582a1b9c5e906db177c3d4860284bf110c21f825e857317a49c1425b84b61784abe82b92bc10dae3d285fe86bf06b475384390b050ae615c850305ba2aaa1abc28906ab15dc93c42dd887e110416e434588ee11e430e801308c50cee1c693fa8643042c171431da8e6155215cc40d059e0ae2185c04d060f01e405c42b985720c1c2848227087a10fc3d2960f2e261c04ad58e7b0de6195c35591c501920c2c31889972a8d0c2e2f08abd061654a4563430b887a110c22085d70b3213943118552860f142415c840d044e2a64202829f05be285a176c23308725b0a167c43f08821424167957284a31d9c221844104a10b7e08a82e284b7096c15cc2b905aa38fc4d342b99c7e1e9477785db07d610342218441106a20dc14488e110821fac42f819b1e9a08141c682df02c2073cae781f112d1096e2218441131e0ae471f825b15550ae61f585d9153e0bec50e82270602) (q (ReplayFast.packedGroup 6 0xc940f383eb046500160f38225001600141f582b08017089420682b0800b089413f82b1025a15bc032832503ce175430c843d00160014309860d087e00349188c9305123ab43fc92471da63b5c2c487af113a000410382050bee077409c8725118a233496288c10f9e51e41678ec91dce197ca57859309020234715400d844a09fc158812d00ca079c2ea843d088610fc220819b001a003c1c681d7035e07c40fa8161040a1fac41b8ed303b23b5a0d7c3250e6a25a2007c06503ce17542218441085a20f441b874f1d9d0036112827f056204b42b7806503ce175422184410002003c216883d107e20dc3d7800d0409003e1928619001e002c30981d706b606bc392400d8002089413f812d0ade003476783250f321d5455e854f1dcd0ac6192823284ff01940f385d506fd0036005861306b6286c3f2800c845f02bc0f942259dde079c03285d506410596201845f2c2619743bb412d863a09fc16887991dde0d7c1ab831d00ca09fc15881e70baa110c22085b702ca2004421889f0bee08942069231085a04b40cd838d045e07cc05880af19b50896032831d04fe0b4411282b086bf0c74032827f05a20ac41af81e686af0c74032827f05a21e6415881e706ae0d7e1f58225933a08921abc16100ca079c2ea8443088208143f58eef106d0b4619282d100c909fe18e8065064a079c2ea8443088259041ab85b702ca200442187f5113e17dc1af8a87158e09fc1f5840d2d8610b4919859d033604b44b4838d02c22a6413b892686bf1c2c2f181e700ca17543cc86c91c320f3c1f2820502c215a42b386590b821e4c3ca869f00c50d5e192835715560c9403283db0d5e1aac502840325f50d5e3cc8eee863b019419281e70baa0dcc1ab835f0a8a079c03285d506e617d444e887d064a186422186130c1a10fc18e85810e4e231446086f5203d0d7e0f380650baa0dcc1e485f5113e1ebc10283cb10ea227443e83250c32110c309843f06be3bc418e85810e4e23143ee88c106f651ec1ef8abc86f7079c03285d50c3210f40078005088618340b786f70aa50d7e192835787be2b1a192c06503ce175422184412c565caa16fc1612dfd0b562888064859f186430683270ded0a2e18b8e6684a31ce43af42278e721cbc020421f82c20f32032c227154a089c10f8a8103ce11042218065159a1d9c2ed883511c2507210fc227043e590455b422b87ea553210fc1e7044e087c4b285d900ca2b343b3841905120684115421f83ce1764113821f0fd651ec522822700ca2b34ae38a25082e089c03282511599087e1138065088e2b32032c227043e2a0420f82cf156e0194560828b0b3639e44b2428b844e087c540841f0df2089c1458a5f059e2adc0328ac103ce5a14522428b844e087c54083f9059e2adc0f3844304263d541458a44843f089c20682cf156e079c3cc82d514be084c522947b0fd6491c10c9301043e289216ac2d5044e1e640328ac1059e2adc0f39685063a29142cd870d0ebe0ee44b242d5844e01945608443087e1c7439b835714bd0b3e113964115021b24201832484bf0fe43ce8778846b0fac0d68c9280cb1e6439a85ed044e1e4c2128a25044e2a9428482de806f1e5401b83cf00ca1734350877a84531acc3be421f884a066c11382ef158206b452f87371c3a274a0d7c7e5035d079e113825f059e2adc4d0821f087a110c21f8441154a08a412d82d51582166c4b28235159a4e4c3cc902d148a389cad5835f15021c0438488371e5e03249b18a5f035a0e3c75a8f1f03ce577a11ac22704be0b3c10f82d5158208a43b3823485ab097c1138aa506f61e6416a8acc86f70b3c114825f044e2a9455b89a106be4a5c2238acd05de265c21286b7144a04548e9435fab561aac71386f3087a110c220885f10e613b42ad80d702c224aa176c40101ee0852167c22704be268420296410d922a04566840f059d097e12f837b05d90d5e0d68ea70872161a176c25f05da1adc35d86bf134e25e412f821f1df2266c2cb89950bc659043cc89ef13125c149b1897f0e3a1d044c242ed8a220bb2158c2b10b4a0d5a158c95b0b3e2ac212fc3af05620ebc1af821f0856115412f8a750b4a253222ac7a70c0e24c42d289c888570d7c10f84552bbe49fc22b822f044a04ec3d383bf012e564c215445788aa115c4b1890088af49fcaef813b012e06dc0fa83c1077e26ea22ac25f075f0d7c10f843d087e115455e85a50b46165c4b48a99158e0ebc12d910a875f11c42888abd0ba2089c21e84430882577c93f813b01ae0ebc12d852d10be3ccc41b445586be1152228c799132e56ac340845088ab1e6493f95ab1d8610f488d44518f32265c34f80a6885756ac21e843f24fe3b0c8e2435f86be101436492fb0d562aac1edc43d0882174c28d88a286bf590416a825f14dd0d5e2cb89608643110c220883711c90bb6176923685c70f0491742d1958e165c55e423588861104a9a841906ad08be48c85971225089653d859714e9087e1178235043e089417182d115624dfc1af42d1ac82097c53d423585a2089410f82e3046a0c821c4c5112e02563a11ac3890ece2554b208ab3153e28dc0b5823487131d9c2e9837286430b44112821f05c60c841ed840f02c21d9c2218441071210ac2e98fc8885725541af85f9153e22a49bc884313f228da1c4c40f02c2) (ReplayFast.packedGroup 6 0x41c59d884301223d341c78b56858700b43308b750ba62d8c314851b0bf222a4421840d066e066c1618b4907ce3d3417d8b17071e2cec70e8b568587179c20096e10e1a05f45749715025e2d5c16183a12821198601686610cd24de43858f231322174c5a0860b15c119b6270927e8c53179c39c8629015919ae42088671c3518562f396e10e1a05f477f86b30d625a2423282270d2211bc3b084c70b220edc30a94488cd319840168665ad7a2642330c02d0cbf22b45ad464d881e227479588a88c972dbc2d18b648c8f2ba42d28b7880fb1644320847100fa04ba322c4e1025d19062dd946c8c7f103c4fc43af876e0eba31ec8a713f5135606a961709aa089a31dc9d901a918e69068fe303aa4322315c6910d2a0102314c72f0e8e1822311d1b3216e07547e1461b87260e546c446198e5e11920dcc2a3037114fe51386b30d62089c29f80408c2b03e4309c049125518360ca802f01e224aa304c465144d14fe29f86f08bff00942a0951a837310047b84095837202522e5c3b504760274afe45c987ce24ba2c9c1b70b25138607884e08b5f17442d7450f862a56ea016c02d02460c1420081f917ea37a428e85d30bee227492392971e2e4c0c6b28dbd05461cf421092650a1e17949a48b69246a04c40de810b099a13f42d6c4690b21143e0fc95df0a1e57122c3c4010b761504097923501f20652108d6c5089500b6182802d07be100410885ef1bd237bc2f395df24fe096c0b880f10b0e3784084c5310211161e2d6802e805b0c141ef840104225b14aef927f04b605c4078802f0b0e00b216ec2dd0bed16de3a58e268b5f174c70343bb836e0eea272c865099a57b427245ad8b563cfc39c80ac8b5700bc79f874f0b01164e0d9802e8b1303c416245878a06412c0558471098516162838b748513105408a82888b0706cc0b881f08b0300bc05595ea8afb168c95a4559965e105408a85588abb0f7caef927f02e203c401781b708a31cd422885908ab703c406a85bd025d01f6078807c8ab32cbc5b1828916b50dee00785ef06f614b42628011001e558c2a7c10b024240f22a3c71d0f020baa29bc3d32ace0d32290c23b24d60b243b68f00888f111c4b18010898b1e9c0084033898a53d451386210065111e0088ab32c8257142f3928f2dba00443d3800f2ac603041de84468a3f007c00981948a1f055cadd43198bce0c6227bc5a51c1d13d635d8c0a84671a4411943e584c60ea4aa0401180220f9226ec4032a21110607184dc87cb11040078de509ea042cb288df30bd61e6c14f95e507ca101435b891b18c913d66b081af1bc913c6b32806289df175426944ed80c65c12274c5d10ba6380a1bfc10106fe405a273ce290bed110622080111be1138607c802e82fb179c0be870d07725b84b01892a89bb1abc27544b9889a13a218cc443084a10140fc93930f32389cad587010e1245a403482ab26c6131418c96dd125511060078305088111562f384438f32599405689b100d21cccb824441801e110422a84431bca386c44e9247252e3aa420884b889b71e6405644d18fc6001225ec42107420c3c1c2837526b512ee0b581e0897300dc6dc44b3874251ba255c5d50ba631da236c5d31321119635986b10081116e1d5870d1d39043608684598d7e474a22bc8a907ce24ca221c303088511561828cc2888f0bf46514443860a3472220c2fd060a358221fc3ef040d10f63e28f16887301d40e4442b889e139a1efc4012cdd0f6e1df9276875f08ec14b875306990dfe1bf80e301c230b21bfcd2d01be31da1bdc5231ea10dce0bd80f90df50d7e20784091ba90d6e0af802e80230c140074005800a00421abc0050f750d1e00287ac864b001430d432182ce05a46d3431d83aa429a16ad4bd25ea4dea168c41f0f4256f2167cc591cde3612158c0b52c710a2636085072a850896201809a835f1afc08a930124a2474a032d5f5260500de151953b10b21adc08391d2801f00dc3cc822516be01942018037001e06ba13fc2d71c3501961128064846711cc2634225806e55ac3ce81af96f603ae2888ec080cb08945af403796fa00dc2868b36806f2df401b8b2506022d7c0ec8b12806f00dc5a28233083a06bcb868b7a806f03ac01b8b2506022acc5af403781d607e493286ff16a62d7c01b83931626019457241e7861e0e7479e40eb83ce2d7c11280eb168a079c119cb5f006e0e3c589953f16a503ae0f38b5f01d608961808b2481d72bf40758b1283cf2bf4aa487a900522dea0ecc41d143106be20e82a32a562dc409cc89d1c3504b63d4956281d70a8ca9f926b16a6035c5b8808d28be2d7a046c5db083215f43c196cc806f10341808b13164a0a8c2248b4524d6035c01b8afd0afa2dc201bc301164a2c4ca9f8b5308922d140328ae516e24c0c923889d006e386c5bd4065880208ec9b282a3262e49ac0be83b5069a0d1c1eb83110626195c7b98a3d0f1100de17d8b37162654fc5a9892907ce0e645a2400f853e0bec59b400d8f56552a005c19b04b9001609680050a72178c005800d0bda0194b1a800f0ef21c1404691790ce200da046c0c30192162a007c5ed001d01962f685390bc61dd43bd8715001f0f3c1ea80eb2c661e52006c00b064a0014b209511150e100c1808a0480170014096806503ce175400583cd02c2081416a96188017)))) (q (q (ReplayFast.packedGroup 6 0x1a43228f1d07725b02084c12f042a2d6c5ae800b0bde2d641068108842b08e40048c75025e148c2fb889d113e1ebc430844b042908e609884250efe0a8c00582af0ade3bfc77c873500d2092438883170d2a3c7400085ef0a4614b486b8ed9226a44bc19886e90cce41d439282390f7a233218bc00b02623be477f80690e2209242f785130a5e435c39a831b055e08340009135221a1ba44d588091186185c89642159bde31a40828de884230b5c91b418d8bc6471a098c12f001204c4b6a8b2f16b6146c26f879916c504c600485ef00161e640988c75025e084418b412f81d61e640978009031a5b5400583fb0bde3bfc3868131012a14b42888645226a17dc44e834b07723c6c10a86b10d66119411384670ec2443433d854b100a2de210ad6d52dc244c410a874d0dc244ba10ac641033608521a5c009031a5b542fb889d247e002c1fd812f0e1a025477f96890c8e085493c880503361c74237864108ca5b8204ac30f0e7a10841d0809529120d2ca0a930684170bec582412f81d6002c2be83b900120634b6a85ef06b21cd4098812f0cde1402097c5ef0a62412c097820b0c950d66005857d0ce200240c696d506b24704334467188b623aa1acc001001615f41dc818d0bde14b428890fb0cde3da48758359161119be1dc8699016a3a52334c3b90bde14c4825812f0c961e6410546458bde14b4288912c8afb12dc004818d2daa17bc090852d0a2244b481e85f729aa22742d2924726022cd2075c5ef01d514065878b17126a2c12106c45f0cba2542105c20d2d7615f4105418d8bde063428044b78bde063600581319dfe4c24a0184b70bc60f342328131031a1ce423792dd0a5a16441db94490991161e4c88d708a03002463a84d2843f264462040f99e2e3102005c00900165b5407c8b3d15ea280c91b889f0f5e5bfc0b083cd16b903e6004800b2daa03e42809237113e1ebc10f92328a03002400585870a01130e266850709f903e628080090016161c322889f11521ebc421923328f617240b080f909862d422c3c3e7081a161c44e88a9248e210c9189301043617247a6819b15de041c579838d29762baa322c0090016161eb6a92368a03002c00496d50a021e641778b41084a141c5958549822a5a42280c9911691002e00483050a92140400585d513f6227444f92470f5e23c4b178bed08964e9c6f489d11b69002e085855d113a491ca508217001631a22aec9fb0ba63182280c549060a0024289855d0baa27ec44e889f248e4a5c3d7947b0896042c9d38def2d5636dc2f6819b0a0115762898c630ba2042c22589fb2d1e5aac634889d0822066c2f692970a0231422a4c3050a92100c36481231b29152618285130012310c2ea85f7113e1ebc44e9297248e042c9d38217294235fc0cd84710bda1402082c5d50ce6038426692db0792152408245018e861e5c28085908a5317b43cc938a8a031adc234850089870eb48bd44b78a72178c201870b079a545497d44818baa174463144719bde3654a3d8c68887b05b43f643619bb6317ca3d8d8a866b37a46ca88f118d10c5e6f48d650587147421e42b5a41e1b4c908422995ea51ec59e42158bee3e3444e917f169508365bc84df1669082e59884df16d906fe0df820b090e3b8a105d12109423eaa0dfd10b222212547d4418788061c24114413188061a443a984650ef903e644c8afb15c6059c5a1407d8546082a016c401005e13840bd8214801300242ae802c801300b407c8187001200b42f6873500fa04c20d9c2cb059201544ec4187801200b4aef85ef0a5a04c40d9818705864aac23880750986132434a8466836705542f6840103f24b6428f81950cde4aac270804908de1e5c9828669062e1e2c796931082635a24097c5ef0a62412c8964009805a100400485e516d2097407c817f0b2603c410a40f984ba1cd42f685390b16020c2f2937916d2100405c8179026102e62009234801310042f78009017206dc07c40b9805a1cd40048591017201fc03c812f0bde14c4b53412f805a1cd420085ef1e7e02e407cc1b309c208340d984e103ca14b4b4e40b98e6a17b4320858f0a821912004c02d0e6a17b420085ef0012144c294912d037e04bc106923520ea03e4a5e85bb221a162c3b5808301723eb2097c5ed11ea04bc04193f50f2e4aaa097c58b0b7604bc06e96a6837f44b439a80010bda19042c78591213e04bc2a08587255e52f4270890921d6443403c83611f5a075424f8bde801300b439a85ed080201f496a81bf041a48d42dd858b01064d0400484b12d4d002639a85ed0b1612040008513225a44e488683350eb21d4c00490fb226a0ad486b4335a25a443483a8903225d06fe2f6873500fa05540df92d900ae0b0c23392ab0d2a11c403a84c8837f17b439a807d02aa10040fc866f010606fc270842305860cd40ca84b7002a2662161c3a1058519be26184c10d32271a03ec58f00fa161a19ac4cb009227640ca833107c60cd43b0466989961a5431580c9054e0b2a330c1b7036619b230ac6a501a3034426b4297852e52dc26342c388461d0c20081f9255a50bca4482a5037a06ec017402d880200b42f3866116ea174c16185390e164bec2b186ab0a3611348be42c3805a19845ba85d316c62de412d82c30c8e18542d1862916922db41f38f3f0a36386cb4882fb1152) (ReplayFast.packedGroup 6 0x1cf470e84b30fbb0c0464447d9884207e420082a301ee28223e8ce1b113e21843a1955f0f7614a445687cb9a421abc8ca40b38756098c05994c08f93113cac047c7820e0b9a3a1c7bb01b61f243e88e1b081a227444f88a9248e1ebc4219303246227e40cd87430f8e1f2c3eac30118451f2e39e87cb28dd1f4670d889d113e491c91f87af26061ccc294958f04b91f2e1c683a11e9a0fa4610408b8742022a3e4c7bb01b61f2470d873501b63be435b85ed113a174c28884688f931f2c70d46d187d61f243688f4d0fd6075c8bf47cb8ba6227444f88a9248e1ebc42193030f961034918821b0e86041c17387cf932231723e5c89d248e4c0c91f85d30f961f36ac78dbc8f97227c3d7889d1e6a31a41738e6f0232365407792648f9348cc1f586d103ba3d323e3c40d13f21f161808c208f7b22a4421889f0f5e227492385d30e721d0c918425d84ba31a23ddd5b101b51ede70f8d148c8f227444f92470f5e4c0c32347b5874e3ce23d6ce6f1cbe341a197c89d113e491c3d793031cde36220a4c0d7065d040e0a4814b008e040a299c05906610a9e44e889f248e1ebc98182a6827316941b3412f8a2e04ba06dc13901b61eb429987ad01b6084431687b1ac8216ba3d6c0db0a1a387cb208d6a8a6718b46b84469a52e491c26684fb08d2162c2c88533033620dc1e582188e633174b8a8b94854f30d472f8ce88497016423282cb05920a9c4ec824b0081191e62e8e5f1a29095e5fc844f180d008e12b86472d66586c01142578a3a161209cc5070e62036c09c87a72c820fe43d6954b0ba617dc44e924709be1ec42d282568f634c0c6aa42578d9a095a3d6c7a72c820fe4aa585d30272002c6bb85a50f2d1e8e2f786cd0a5a484c35d86bf1882294467b47918d761afc5e641398ba61e4409c4797ae2a35623c8d2472602387c5e647318c5a036a381c1cf14011bee28986fa8da7042c369454f8806153a11cc9d9047108d620882348da317543684341860a1c0a106c3ef04190cce1a0833289e31e6427843e588420f92258c597157d088620d822086cb104c1b2437b80120dea145c73105150b461f982d0861712c4185478b85462162065ce370195023e210808e865f49dc151841d294e0fd419747838f323cea2abc5d10aad0d960d2836481170fec045477d80122c8a395c0d5005d1c9e2898ae08e2317541f582f48a930e4c38842db882a4c0c0d0830907221fe43fd92d10fa220a416d40db8a22036a12ece5f1a41036e3be854904ba036c393872b0ba635ac6b893790c1635123c0c39507ce3ac2395c727081a17dc454884313f21cac4c88d4c8e5710342fb889d248e4c0c91f84050e1a55cc6ac83a1061e0c041a48cf70476329a393cbc50ba617dc44e923f0e4d036e3be840d0a9209742b784d10bee227444f88a9248e48fc3d7884304321e0406d87430e551e065e68743188113462ea85d31871036e2068bc512722e142e9968d0bee5a4444e889f1152491c3d78843043248ccb66898102a2019c50d803b01b613423bec54904ba35744568d648a930bec2a4474387d648cc0e78f4c8cd33074618845b18b9152612e800b0ba614346f4425d84ba15245e285290f320bbc6a983cf03421b246b58f8c8a930bec3a1425d8e8610342e985f7113a227c45492470f5e210c10c819b0cd225bc4fc85490a52097469f8d5527264cdc61a46698a921d0c20685d30bee22749238219033622a442192970bda1cd4294874717821adc2e484cd177e13ec4f784690cd115262e985490e851dbe15282a709ad1dae5f693031b6903a63ea80e88ed31f7c00247438e8635745e185d30bee227492393030a52353a3a3c799132d1d0e29487470e8636d40d09301022a1afc7c687fd0b66561a3a3cbed0e87174c005c41500151d0618880f503211cfe2e985d117f51ce672f8e6f19f51cceb768c508e5f2eb472f8b848e5750746204727a83a2f3238acc350b9230ca388c3eb28ed1c1e7b296dd03291c1602c926a85b70b6c1b1470385fa0c0c67546fd8606346237dc50716b51be63aa94a8860f0c1c309c0470c251bde3a785908deb1d3c2c746e388de063a347c05b0d1e529a369c11516750a4e11d8e950da60a4c03b8a6b01e20d62369c04907a63e12363c8eb1ed1002600480ea8d4b064c84142d78a220b5c2fc46a18d7a2a5234ed6412d791a2e39c868a88774b1c67682c6812310ec13780908d2b1dbc358951a8d1f1aac755432f865e0b122b5c5d50ad51a0e29c8e328ceb074c862415f87ba057c4ec46718bda1e5a337cc012e2a3732334c5bb0b29199e36d91328c970f4c9354645854a03520d9c76d0365186602680490ac9185e03a80792ac114de11d85368a9f1cbc2a745a98eee18643af457d890a20ba2a7c7390e96153a2adc4c10992154602696e68a9f11943bb41c7838e3e447d381dd1f5d14068a08551221d12de87d912d03be3eb2237c1fb257900263d3800886b308ec780926a8697424c7ef81cd2189089e113876286630b2c32d82c4837b09bc0de8888862f17bc289852d0a9d08e601784e101a90856152855a841b0c240b395ca826312a424e8fc6825f16a455041098bde3b0204ace1f16c5002e08a968e801303ac25b812f042a04c400583fb00122d6c084820d16c61c3470d8095113a56dc5a5420d80163bfc0978ef90e6a)) (q (ReplayFast.packedGroup 6 0x41c3c58cc685ff05841a6426198d25ad447441bd963e397c57a410d826e227c44e9297247e04320ccc70d0331043628e84d4804704440a4802281f30c0c64b40238032008c223859f0ba60bfc07c8a19080e3bc207cd7151975008e0de851d01f2008c1f987a72a5e1e8a011c0f9004630c417b83f90f4e54bc6204023837a03e428e85d30f5a1ebc44f85f92c82008a07cc1bd0a3a174c1bd859f0be6227444f92970f5e0d4c07c86ff04c204346204261a5b605a43d396410c0e337a07cc89d248e174c130841d065e03e21a9c5d3037a0dec2cf851d0be6227c3d782af06a6106c1308669061e0e9c96d83a382c23c3a130c0190bde286450641bd8ba60064580800f2332167c44e889f0f5e21d42c2964116f20e8c29a8169265a15541e48260829304440a48019037a111a26cc7232b3112ee26c85548293044428d84bb0b3e174c0a444d58ba6047a25dc01906fd10261d3927686ff003c262837b06fd044600c8111115a10246f9859f0ba6146c2f8889f10c2557c3e5440987ee174c00c82ff0a36102425d9339071a174c2cf85f111421f9c9bf834c8977174c17f851b0812167c00d87968813138c6ea434d8b3e537217fc3f72a990bc62718db88567098c2a39282849b08ec1ac8a71069906f62cf85d30a3605262f8889d113e48fc94b811f8ece133435d927909f615e43ed41118ba6006445681110b3e17d408f889d113e01bc92387af2c7a5c5412e810705ce36f208fd6430ba6167c2fa889f0f5e3bc400d87310c8e0cbc1e287970292081a088c5d31be6320c70d889d113e491c3d793031cde37541cd8dae81bf58b49aa95de81b71064778403f89ee00fa037cd65003637ca01fd7151ba9006e20a8ef08033036c4fe803f003230043dd8bed003617542e88b8f17f610149bc8bd507ce1c2c97d86ab0d760c0408f8eb1176a1a341c686290ec1006e00c803f0f7626445f6401981b627f400c80090b5a037c01f806f02f2006c0de83e9022106f6182877c8223002408883052d79006e0bc93790dc6006a088c1110b4a0c145b74179881e10246e6411185ea0e4c17f406f8032002406f80db080a179c037842103f204d493f8c6b2dba0aa4ae292df0a724becb1a91c28033036c4fe87b501b6037c2d6803f0032044469883e90379044606d803f0f76037c2d687b5003204441f486e326f21d0c4ac8d2a822300fc06f85ad01b61ed43dd8019081a006c381874312b1006e9bc81bb085a20f492384ba8033103403780190035021e1808d3080371b8c00d83951c2a17441808d2a80370c0467f4019880a179c21081f90a721c2c1e692fb051605e48b496350d6a25f434f811105e209bc00d8019010e13520dec40d056637320ddc3950f6d01be39e842103f20ff41d0808f061e3bfc25981bd272a01040dd806f1d960934017834905520cca3dad55f01bd1dae0d082828e0724a46e342ff969e0bfc68646e387d20f9c67f45ad81b600fc3dd80df0dc636d43b587fb248e20a444e89591bc64de46c6890b0e3a16b2371c73d0b5b27f46f485112b1e1aec70f88df25a216cc3e0819b0b5a13ea06fc0df0dc600fc381830515f11c0e36880df8f7617bc3718009020200fc6308b5b1a32037c37d94d28dc71f3406d803f0dc61b444fe8c7a8da30fac2ea840d0da217d417a8703066d1b8e3e680db007e103c3ef86e318aa4c0c1c9892903421fec1e383e70f6a4b444148c17188e0a8c36e836324d60edc87d825902865622371c03f0f9a036c4c885cf18ea14e438583cd0ac6015c371830118511b8e21082a30806022c37147df8f9a1f462ea89908f9b036c01f87bb13fa37a40148c608f6f0e4c6c147b587d20fac6144743913a491c3b584bb860212ea2b5c7a71ec912ee9818d0c87472c042b58b78842f36f46f78d95072212ea0cfc3e907ce2c6a084c39103c100fe10b803f0ba604240cf80090a360e8c38bcbf515d20bfc5de419f821200fc2e980db115a2fd428d8e1b2d22227c45481070f5e210c1808bbd05ce0a8c5f485c917b61c5c5ca80f7033d1c5eb6680d7033f49ac5d541098a3600fc0cf87a70211067e0cf8e1b113e1ebc4308717177a397c357919517291c5e0cf8e1b113e1ebc06d86ff17b6557cb208b9528f6301a0cfce1b113a48fc93c871d01b61074a9583dd0f6a28640cf470787d61932220c4050bce49fcb1695df2a221c1a01fc03f042f27f406d403f8a2200fc00485d301b617dc44e924708821c5c10b830326063454690873d2462066c70e8c96842f036c00487170ba6085c2fb47178ba617dc44e924726062d5c59483012c862d8a220c5d3074717dcaca889c842f147444e92472606227c43085d3042e1edc2668440842f227c4308217068f038c3578eb2842f107444e9297248e042ca8782170d6e066c64b83a304c63c4c4f6419fa47e491ca02899f03363d020cec421265d062641d8822822306240bc80e9822e0464017403f9c361f443a185d301b62274454924710864c0c28d80e9081a48c4180969113f200fc4fe87b6807f06740cf889d248e4c0c28d889f10c207fc0938401054603dc93686ab022249ac4da803e822328ac01f40e98fa222749239303247e1eec06d89fd0f9900fe2e981110e2e560401f834701d11f4670d87d1081a1d0c06d889d1152491c4219231043627e40cd81070fb2) (q (ReplayFast.packedGroup 6 0xfe43ce8431182d05e601180190baa590c0dd919f113a227c92387af1cde05e20ddc6d11bc9006eb61801b1ab905e6b618d8c81b737943688c76810f008c00c80db1c16167c0dd8de9061a37340bc8393060a2dd43888c7b2abe021a186c02301b6006470581bb1bd210343c386d11de2369463d830d0b5d06ee00c802301b6382cb21859f0f6219ba06dc32f01b6008c00c8335064236d43e88c55037626442e88340837706ec2248d828643167c2098723064216c445f43419c82371a19acde500220cd4aaf82b3860234b206dc28500460cbc06d80191bca103c01180190566368418684e91c06169453e833721be1af40cd871d096635b2159c40f0046006431f883d05f6491c91f8d6d0436041c1598cd481b70d041978023068e036c2ea8c6103464b4435e86cf03ce13421a3c0db0baa31843c38c4686830cbc01180191bca0cd62558990865f008c00c9643065e008c06d85d1253a59046e3432f9b924c0c9239641113a256470143219cba069426c42ff91ba1efc7b64269872a2ae2116c5111d49024617884470b3e17cc44e92472c7a041c0d195ab1c4e195c20280912c8609a2048c1f9012201f49a78a5b04590bc620f8433025d0aa61fb952e854f0fe49c58f5526c616e438480932ba50a960b3938c84d3167c2f98aa1113a105492394d1165904264158f6c80df1ffc47093aa804719ac00c802300de042413485d314ba386c44e9247054a1e6471387010e1201a49b1830112de3442152c40d13f24e4c68182f31a9109a6084955f00de10a400c85ef002214b4288859f225909061a0824082130064037810904d20c042e98c2d0a0e3a82134c6d100dd042600c802300de04242cf90e880a301443c4410984fe042470d889d248e4a5c3688c1912de00dc62c41098da230f2037c06f024e04240f1c019088e0dfa084c5d30b3e147447f85f281670f14339406f804602cc9c98109016601bc01185d30032078c2cf85f5113a227c92387af1d4e084c39941e398ca294468e4109821202ce011806f0166078c122c0190f32389cad587090d6a1a7c9b181c3042f167c0d190cc83c702cc10b801903c6006403780b3042e34740118cc30bce101417b8d6104c61e649b183ab1eaa1dec9e394a8842f008c00c85ef042e003c2cf879d0a5a14449064217804604be1fb841f03f21e74ad595df24fe552472b80fd273203344f983e306d21bba059c0190166085c88b80228207091403440b380de174c00c85ef025e09a42cf82a50bea227444f92470f5e1ce4b1e9715020e1ccc60988590552040c059852684d331943de8e1a825f01bc0118019025e1e741fc85d30b3e17d413482cf2a5e0a9a167c3f9148109a62e9801a83c30c84625816b18f904beb2181e080df04bc037810904d10a4e1fd87990e1a206cb3286b10f0509a601180190386078c0cec1a30f32429a084c2d10045002e283800a80df04bc01185d30032067403781e30b3e0424b8a8b4a8213115407b85d30b3e17d445087e7052624ac0b081090036353a084c1a50211078e2e9850705e101be2e9806f0b3e17d444f87af2e2a078a10bc01115ea282c59e41e39afe58bc62841e18ba6386c44e889f248e1ebc98182ce833b53c4011412f825e084c011412f8046174c0ce81e3025e167c2fa889d248e0c640f087d8825f006409741e3833a174c00c821700de167c2fa889f0f5e078c2e9859f0bea227492382e703c3041cb1e406f8ba62514037419d804600640f0819d065e174c134955f05fd0cbe1c68023084610ba134c07104d106762e9819d042e0a962cf85f5113e1ebc149801b2c5e30da0cec023003206720f0c5d30032078410b8269054a0bfe00d8b2e854b03dc2e9859f0bea22843f382ff12550a4e00d8d4084d309fc6b04261822a585210bc07100450786011801903c1078e57a8e6f167907862e9819d00e2167c2fa88a10fce006c1a68d4102ce30da0cece1b0ba6227c3d7806f00e30fd4520406f98ca39bc6c8403f85520672011c023007e00642148127002214742e98ea0807f085c03780230ba60064038803f14ba375469d839307d20d7c7628dd4807f174c130840d085200fc0088b570b3e0e4c0d285f505ea227445083c7104a1f9c1b181e303c209642f3808902c22c5c1d78f64807f3bc407b8eb9007d0986206861b0ba604bc2cf82f507ce557c5a4412faabe003a038c21700de008c2e9801900e209841348a5d061e003c69d812f1082219c18689591c1d04be1f485d3081a10b41c68ce313da02cc0cd812f1bfd09a603885d314ba34ec1798d7a84c30064011806f0ba629746d7840d04c101c62e98a5d001e10341308daf19c603dc1ce823b24d60f4c1528071013209a4ac442618cd627e210bc019004601bc2e98a5d042d052644f87af0291085e3688c82829348cc088c161033101be23680238222008c0a48b6300de085c13083031a4109862f381f907fe1c34b708cc704760edcb6f8f011da211943498292842f044401180190022052403785d30b3e2d8c28e85f3113e21843d796b504c237bc99f940280df04440118019002205242e9859f16c614742f988a10fce227c43087af066a085c03783471a41085e2028d951b7a06941c8821703c24bec38581610d5624ac2b480d7097101be2e980110b3e2d8c28e85f3113a491c008806f2c7a) (ReplayFast.packedGroup 6 0x347c3578799014e319c1fa85db07e2248443487f50412058448b8cc485171e6414542639a3e0bdc6b14235812e00ba081c3ad0e6e59e4057928304c652d414883e502c6045c081802e831330fc17b8c2e81530624aaf80fb0746321422a84030152375c22082352a2236c4708870d077210ac1288e1281530b9c08c80ef19ca0b9c15383a904c6046408b80a9005d11560d78d7c84a309442d443a38746110e212879908850fa615184d4821f1094151840305ce046407782a725be092c13886c5021d0e8eaaf80fb0f32137419681af187e35d428485db074617b43a382ef0e6a1adc1eb8468870b164432080c90ef50cb63cc84030e6e4d8c9b3877b286a2b220c4c0fb03120cb40ce8d3d0f321152196c189060230bc69e842509b10c560578144814f07e42f395df24be101407e8e27014e05c41c24189831235f417b8d3c831312cc0c482fb19e906261f486af0f320bdc61f85e724fe577c92f95a9062a389c06b81611a9635d46ab963b0de6175c184832d03122482271c0972c0913660fc85e72bbe497c20281710f320a2c07e8e27014e0e16a6193948303066c0fa417382e60604017431581fa56ac9cc936280d31cdc21282a3145a0e1403483d1062a14ca220c19d1a7a08d46d883b9035e35f42208e1328ce339405785212b12099402c44418772100c2158e11030a14dc6724235871e08d42208e128887110c2dc95e50f261b0c278446988d21fac473947b02c227a46a543a38f3213740d78d791aae35d475396850ff2352c3d782930772239c1eb83a289ab172c38244b9875252ea22ad5fb08a912ce0ce846d835e33d222ac3011a7206bc67a84250516344c7538235071e1fe464a8d050f5e27bc77d88e70b720584af28f5300d10a2e9c5873726c60eb42e085b90d8a1b0c14580410e123aec3ba444985f630fa220c5c9107e1ebc473947b02c20f3470843b584760ed4325443385f63292215cea72d0a1fe46d887af0e1a239c0b08c8d19c9108e2dd86b108ca1dc427886f087eb347c0738c6687e70bdc1808d6286f317a41bc43c5835a2e22123c247005d09f626686bb04f90ebe2eb84cd0a0a10aa1b4c4170d7a1334284836881370ffc04d437f899a14147c34369822a1a9a178c79d05e10d8e1f78f4e869b108413183ab00c25502122cb9b1739078e2ee856680df01bc75341798a6a463ca3d40fb81f62ffc0bc83f90f4e06bca978bca833b176c357819c82f303ec5f98179060a2b9a0bcc0fb17e62ffc1808bbb0806557c0bc966509ba30140d78bcb05464c8c88d91450a9615348ad870d0d4905e6aaf8b930bb61e6460682fb17960a8ca0e8ba911b6238ca9f87af10862f9cb6685c901ae2f6207dc0fb02f204b43d4956b048905e671788070cae1ad434f956b0732590419a81e3032605e45e28c01171e2f545fd86bd02da41f20bcc7a90c0e2e5c17b817883c759041cc8e2f22d21ea42ef950d2a5a096c027851f2a521104950860713ae02f4a0081e2866b1ea4aa440fb81f60cd20bcc6af170a05e439743358f4a0cd471f8244866b0cd45f68bb30d5e0d343d285df080a583c14f8bef24fe54a45fa85d701ae2fc426685090ece527a1a6c34d17150d7e1808bb486a70e3c5c4434d8bb6067219ac3350f4a0e641808b83175e2e5c1a68bbd12da57ec5d88bb9071e08d21a6c399175e1e9491d89810b920e345d8947d1e7a1fac1e8947b2a222eda19ac7a52e2656ac38491690d6a1a7cb8987090e0225f4202829f2c1e1e941cc85df2bbe58b4a9495c526aa147c23792a108421d140009157214e0cd489543478bb65b3212bc301060a2b520bcc7f10bb6039c0bc40fb81f61e9412b8bed06830bec5e240fb8682100c14f85df07321e9412b80ad17da30045ea82672a7e0f9c5f0838f01f50d065d187a504ad0cd62bf84f4865f1b748a442a5a392481c24f8fe084af177c12b89b108061dec35882a50c56100ca8883992ae2177caef962d2a5245148a79355088e1b6c85391570aee030c00043218f661832152d5710806544412d852b054a14648e5844f17de0c1457142a78546108428742a597d60c1456f42579c7e091420195110732064c2ef89b10ef61ac43bc86571c7e0a8c12b862b2646420c88d914f1cfa451212bd5550546177ca9484032a220e643bd87790cae4c8c83481932106446c079844f04ae146460184cd2b1e1aec2359544848b1b343c89156842f1a0495782ea837706ec5cc41e3837e2e820ddc2fb173d067672f80e70fe205e6432892080fb07e4200807c81b7138491c407180e20a9a011c391054a39ba00dc08701224e4c09c801b010e008c00c81c3033a036a09cc09105a2021a048c01b010e006409c8091088e1e640e191268273006c04380230032070c048812f0f32085c6e48da1072237246d089711bc9024600d80190386021c0118799224e372463b8da1027206ecb208e028037006c0bc9393010d006e00d85d10032008c04381790122078c2028f550e16378c3c38d9e80370064011808702f202440f1919f113a491c2f3801b088609120f1c4051bca368420689f91082219c4ac86c91c0502460bc8087025e144404881e30b3e17e444e9247010e235420a9641063235aa048c179010e14443ce801901220a9a186d6dd280e07020bcc0870426021c011801902f231dc623878718c2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0e44131831204c41524189892e128c2528fca822f41dc83181d51f2103be7f096a109223f4a064d6f71fbd029e04181c080e30054722405980b20324a9c87a700b3045c06480a7039601c407782a300b24c240c4821d1ece1c340c8421d80e203240778059022e0a8c0c4821d2612029c0e5870d0476064693583b7191a1d04735418981ee179c713926b12bd016607781170192029c0e5807106ca062402c8f668313032408b80ef06ca087405381cb00e2016405381890322316c1d18dd6847708ec0c4c1891b7508eeaee824b0323339449483eb1835016638682a3080608ec93583b7191a03d4b6f846f00b2064210ec44300e103be10e80ee8497316c4d48dce843b032405381cb00e21c341db8c8d1cd60d6418880f701ea064402c9308823319fc0204059a8061c642908e6b00b20c4c04c846504da562208bc0c900e2022c1cd80710192116c077c4331989032606495b100e20324aaf80a701de368c0d78d4a81df590c0779641222e107c08b8c3f1aea3fac9814117822e0fbc3b382da822f316c63c86bd034204548e992512df903be2188d568193029c03880c901de364c6f3836518ce176c2218df5022e0b9c6dd8c672af64c0a08bcc67020e55ec9fc40ef8192029c0388365088603bca758117072604646d18db1189a176c2a489a90fda20f46d48161247e0f346d64119814e0d9403880c9088603bc1f3811729d60f7449483f2822f53ac10e40ef80e20a8c20182e70842045c08c80ef054e4b7c02c802f04960b14138823d1ee6339210ecd8718b60e2c6e540c981920f8a069c5cd0d2a034a064c0c90439097e3b785cc843b0bec6a540c986ca029c1ca821d039601c420183f50efe1b243cc819318fe097cb328285086a153c2b782ef0e8e1bcc00083d707b24f143bb877926461ba421180c9286a41c4331907320f21ca4a1b872487eb0d94053821d1daa0e541fa842a886b110421a8d56888310c421ac93b2d2e2072218c1af1b9510ae1f98e0c843b0f8c10e80a705f61aec3c08d4a87eb0bec1d18c3e843b029c038840307ea37d46b18d931bce1b242948f55082a37b46f886f30bae068c08a960120be08721fac0a700e2100c20f86c90a520fd4b6187f90f5e0d9422483eb265a0bec6ba441f9afa06bc70643f59af206bc70443f38716321212fc1cb0326097c837966918990e2e2ed82a0814f03ec4b180a686cb557c038434d8a1a37d2195c0a327b5085e10b92b885533c644c0410986ca1c8c0d28108850b1bb40e1906284bf064c63f906e841310640d68723269a4eaa100c3ad274901c603889630396029a097c34d008101c603882091a3e080420e812e840311b4697407180e2097c20e87a714320aa4100425f80e2565c1de838a8403335c0ce8c1a83131dac6fa4071841201c46fa8bf303121dac6dd4189841201c46fa8189041237d439e82f71ac61aec968819b1c3a33120c4cbf3050a37c2038c20900e2347c20f812f94323252038c12f083e1e7421a8070825f01c41048de704124e4c0ce8c6680e3082407d81891a3e34bc682812f0f3a30bc2ed8e6f0fd6491c98180711a25062607d818907e6097c0ce82010722372a100c16707e206746e5830926061fe43d7881f065608021f9c19d1b45097e10482cf033a379a0c4c0fb041210ac1fa818905e20fcc1c88dba8313319c63c8c5b0f3a107c0c480650e3a27cc3c986c30b72574cb3e825e87e7082407d83f505e236ec0d083f30f3227f4ad08e2703865c143a590b687e708241f9442b9b2604bc62643f58412098c63383f90f3a10c460d42638f32098a1f9c2f107c7379c0d78d62841308241808d2e87bb38344948dca876b05848c5438b85ee3292198c6270d8a13b2196c3e305c20e2a131d5a126c508261808429014e0cc461785db065a34f420782a11a0a08243b5826303ce344a196c799185e10341da8d1307260cb21dac2130a523414b878d3886630c0421480a7066234f41da876b1a250ed618083311a7a10a405385e705f633d41da860b1a090ed6187870d0742079c9b94331880a10a4053879927261b2471395a11a0a34d4379899702d610342eb91971a7106262598188865b26a41508d3526123412103c86f06fd06061eb83dd0626470a053c0a71bce03ec0c08e0d065a372c94e8e09060234bcaaf8c7907d60bec1038d6e865b0c0469782fb065a35ba103c819071e368c1248cd68303029c6f380fb0302557c63c83eb0f32110c26e8d6f1c0a176498087f90f5e51ec10382051b46035c0b083b519ad06060538d2f0602379a053c0a703023312002c8310009029e05380fb0302098c21983f32abe306c1f585db0546100c1968caf0e1a32e4046929d27fa035c67087eb06620634102932319ba409c28043f3aabe0e8c60d43a9875a0ea21f4c309071e4d2a1f2c10704f9060607d80a7015e0f0435d818125a10ec61e080af07530ec40fa4251880609421d1c3eb10310cb696982e684c70c0464a423f8e1a172c1f4823f19190926a3383e8847f00940b9420985f60fcc67a40a98d2e08fc14d40a781f602a40538df5080608246dd84cd0a121e64b3284110886358c35f811509fe21c44009681043a37c40cd87470e6a4f141c2407b88060a8c163926d084a3c8412487890d8a1b0c52d85bf00f50826087832c814f37d4131828b084a) (ReplayFast.packedGroup 6 0xb762ea825305ba08dc16b80291c3634c216bc40d011e227444f92470f5e0864919819b0769094e180825283330ee41ff812f0331094e12982d718c60b76ae3808e85af094c12185d1011e571c70f8c6884bb18ac3b042538486023c2ea8a511c3e571c6f44243884a023c3cc83b90e1a27bc21885b91eba1e5211bce1f1a4108d66f285971bc507f62258d20837b0c1457941a98a260b72097c30f264e05cc01fc1fd007d049613c82ea81ef09746f440c7837a2d6a047c08f063608dc045808f063608dc02e82a3018e006c221812f03f203dc720812524d624ac199840703520a4c258889d248e48fc753957317d106a600c8ba6825f0064220812f03ce0b5c18984b2825f00645fe80e517ca302c5c887071c35031e18d86ff046d0176047831b046e022c00d83b3063608dc04786ff06f60024221870d046a3904aef927f144e1cfc149816102ee035c27086ab0bee165c29a855700ba227444f924710c221d414285550c92079c0978ea72d2213ac22981a912862fa406384cf06ae5c9c390871f064908d61d984410bee079c16b889d248e3a9c259421397c22e2472f8bb0825f0a4c40b841908222fa2047c31b046e1bfc097939304261c3451381f907fe108418783a106924e5432d808e8427006c00c82d703ce386c44e923f06020fcc5dc41e7803600641778148825f0c6c11b86ff003610d438683ff078a0c3c1d08213025e3bf40f384ab17e904be18d82370dfe10d41e2830f0e1a0ffc1d08349282a084c210865b04865adcb70940304a616fc25e92bf05c249d423485970469023e04783a1061e1c341ff812f1df90f1600d8019038610cc3cc90a7078a06b45f08bdd12860012219c01b00320bbc16b84330967250c0028b88886712ac94e843285af0b5c5f844ab86022ef2247cc81253a315a236d58f18d111a600d889d28fa30045ca8a5117790b6e00c814905b62e42101c5d52c3e080a22dcf7b05d511563d9967288930ffc36444418baa174c5c74439a8d6227a21ac01b00320394219c301177110c63cc881a8857099c349829888474834864857523d9107e24791ee87eb3fb47d0857f1fa90fce5d88e5d17790d6e1ad8bf487e31aec6f743e3a18a15fc8f343d787e21754102435f86be2fb21d9c51b0e4d0e6e8ea857f21710e5e15183fb2c9d08de992823686bb243c7d042d797ba4a745fa429b8d320a6a142cea717b908de048806300360bec11b8285171508de72082fb0ade17bc11b82d685df2f8494e8c0085272f8c94e8c06846b006c70d8bfa80c70244031823512c606bc0a442858baa0842126c19b13ed08d600c80912bfe08440c68c74845f028c11a40dd81ba07d20a4c01b17f9018e0a4809105f608bc2558de501ca146c1dc82f709be34740318df2845f57fc17d80e48293024417d809100320634b62821081cb006c5f840918122032c07289631a8103960658149045d00161f585d5081a386c28d889d113e22a4b4892470f5e210c9188ea7068e10b403381a9072e03140728004845f032c1828b2a8293052461983eb012210346a28e1b113a227c45492470f5e210c9189233085a326410fc19b02c20e341174149aabe032c10f8d490292350404883f90f4e59046a384b1113a491c75395051a7d087e06581491a8218b46a6821f005230ca10fc0cb029235040488e3b1a8e17443168e1f1a990526065830119cd044672e8723035a0a12065c09112c6024408880cb137e13440a483b900c626fc268870d043e26446b88e1b113e1ebc1268ca6843f0ee403184d1043d018e386879913de0a4c40d96650b720f5c358842300c61d7433b878e8293357470d889d248e06ec38683b90f32084c356968a8197044404880cb15063d8c71880af2c6e066c476818507720ffc364818d1366285418881c92d263fec91887f9248e1ebc44e83b70baa5b342fb80d71305032e04883f305de107c0a483f507360ecc38683ff07720c3c9df873d06ba50541a480cb0ec10ece1f5830119de33a467b864d1c350e6e1d9821e82930ecc1db83e3081a12c40a4839a883f103438683b307721e6410986ad07ea0f8c1cdc597066e06b41cd43f5860233ca1f9d5ff0121044604883b904820fec0048111030a1c4c48e91af062207c421c925a8223090404883f507721c341d9837b02222cd457784b1113e1ebc1268b04822304441d984d282230ecc1bd8b2f1abe30dc6ae84b101c2227444f92470f5e0fcc088820287eb09040be809087e70dec7538009186a2cb42778d4e876717542e88c3a8627146c1ee42ef9aba30dc5288cea8377387c6b241398ba2387a048c13901222efa09cc1bb027200645e28bc90766386c44e92471d4e2f0420d830f1e720b445e641bb80360c4c5c281bb00522f320ddc01b178610341898b85037600645e282ef14a22eb41fd86c8837717545e187110bea0e340dd8301113e2eb43d7870d04990c4e00d9393179a2f0c7208313178d0f8e1808cf087370e6c6a743dd835a3e321dbc301183d0e6e1808ce886cb1f042b884fa86b739745ee43599842340cad485971a010c4e2e8899085df0bbc2cf85a51ae50bbe5e3859717910b6e72f8bb8850b220444b426d96f239745a8424b8de6155a0c5c71303163232027c04f0092051211dc4152aa5087605181eb06b506460d894fa819304c40644189802e)) (q (ReplayFast.packedGroup 6 0x25428e84e6812b174c04a418586320902081c03b0356174c07b95a92bbe58b493f816101ae03b409d8097040a164c1008103020207d40c28cbd0a2e067c6f78db707e23c92102c03b2bbe49fc09d80d72b52174c10287990a2256ac2fb86ab1c51081604b803b0ba603dc1d485110bee227491f8205043756d40a8420585ba37ca0d5c0f703562d6c07b86fc835700ec07b962d24fe03b40d58593020232fa0d5c03b2bbe49fc09d809702c203dcad481ab075236d20d5c0f71bc65b146f282350a6a03dc01d8063035a04446f480330f323574713823b0de63b843fc40f7840a386c0d583010076018c1208033060a03dc5944205860206ac1828b22835700ec18080632b52577c93f81610276035c0768097040a06dc1d481f5071a061410d823707ce06aa11bc0631a02067c67e421b8dc634ac6868d230ba2168c2b64205840a141c01d8301081a081410d83e70ba649fcaef813b012e17dc44e88a9248e210c9188f4d03365a6a10dc5d324fe577c09d809703fe018c1ac8d03066e06b41d48cf8840b00ec93f806306021b8c67f8d2d043e34341d88c8e835719ac7a6419f8ba6145c22785a327ba218443a85b4830b577c0b8962d1e7e16ac2db41038e8e1e64ad0400b8ba6002a019c5e70f3210143bc87090e0207e4145842506620aac01995de81ef1034031819f113a22a43269247247e210c58e821b24a63d341c682d928fa2c62073c40f05e9019e34c83c11e0d00ee08185d501ee00ec08380630a225a3c2fb96ab07961064208889d113e019c94b87af0692039c68c8d09099a130c4e887db0af63472073c0f70206175401d81070a225a3c2fb889f0f5e218444e92470832019c20a80e71cbe06120c6c09128f6357a0bac1f502aa065a081c03b01ee040c630851b0ba6041c2668e1b2d1e5aac44e83cb08224a5c41b8c510986474c2bd86b70ce23192081cc61020e31a420c827c820302bc75e40f781ee00ec08385d50a225a4207bc0f70076041c206821b0ffe2384923883d00c61f141f385c9013a241408083010206308a080c09d04c204041808c308203573c35b81aa81c714740ba40c791b61fe444f83550be900ee01d82050df6038c2ea85f7113e1ebc0639611031a23c468c40e382022bd46128c6101c63d1a102c03b040a175428885f7113a227c45492470f5e210c918923306763d6a102d7070a2617bc2968eda831b018c0c640f786020c14576406781ee25146f4403b80ce00ec10282371a3206bc67542058076019c1028c24846f294417b8d5c840b0bdc61b406780ce175401d8237040a08dc52885d50a2217dc3fb8184846f175411b85d514a2387c6f4420593fa0a2c129418593fa0a2c6f28ea71b6905be1d681b503e5054670f8dbc80cf00ec03380c598d222b4630406798c2386c44e924713fa0a2c0c2403b840a15140e580c50baa0c0401d83eb0baa018c2f79237113a227c45492470f5e210c91892332d9a3d340cd81610646035c1c682770a4e1444033403b80c633fc28d8e1b2d22227444f92470f5e00ec91840c580c60c0461482e11841019e86b8147015e093a01dc06700c61f144ef92332d9a00ec0a8816f018a1da2102c2ef040a12041b78481064a1204501833286df08446af433384220242192c211186d0bbe102832505de318c68d8a511bc50bbe240806305de5cb419942ef8b2e31846328e1b113a27f41774325840a120403185f5113e1ebc1b78c63064a346a1b7c20500c612042fa889f0f5e0ccc630889d247e11b4266879913fa3dbcafc8c6486670c94199435586aa5012005c00b0121087e1c788d0840b31d41b7820506020ed4a3d87eb0f5e491c41f889f05f648c42e48e1b19de323c0cd84b91a1908161f58063060233fc70d889d113e22a492387af10861f749188205043e3d32170c2e11c350dbe63a836f05c248da1dad23705f622744548cf1248e210c91885c91922066c25c8d0e85c322744549247108648c42e4819b05c10dbe03187c486af0bec0484349864a346c199d47b19f50c9672f83d71bc605b46c642efa47e11b2170c09d120a12e43ea42d7aae6313a0bac1750bed0986611830118a10886863920b0aea47aa073cd5d01ce56b20c6d61d19f5032e6348e5d18a1027617d83b680c7023caff831b013a018c065808f04420ccc13085cf0baa17444f782d7031a26cc179848085af30ac61889b3253a308a0c6c31b013a032c20a8063011e123c1b7818d033608643ff88e105e65744634426184c20c6c04e82f70195098618d809d0442032c13082fb1849098618d809d00c60984110856f0196023c16b89b305f60b8216bc31b013a018c1308597044215bc04781cb04a60b5c22489f5000a34aa16bc26106660c6c04783b9013a018c2b782d70bee140c177836f142a06348e080af0622072434c808309910bbe2b7832505dd098618d809d04c2032a199c09d0482088618d808f07720274031856f0ad616fc2dc87a720221c343af876501b24f1c22291690d6a18bc35182210e89090e1828afa831b02bcb1b418598a23a9c632409d811e090c0c689b30bc606141dc884506de14f492d81f1013a072216ecdbd08224a740d688171bdd090e04795ff0485094e6848d1906263472121c24304a60b74615813918610c962cb929d1a1d0bbe69b85971a750b8668d85971a39) (q (ReplayFast.packedGroup 6 0x3ac2ac403f87f60e7c01f812f061e50ec993824681d700ac07540958b2e0252075c79901d507ce2bd84fc83cf31444788db483772e2c4788bec831b00640048032830300cc5d99623171505461148b5c82933a0441c405d80ba2b620a3c3ad00c21d8a08ac5e51811040e70381031bf104462e88517089e17cc44f88750aaa154c19490d7296e4432011c1a50045043ea058479018b01fc0a2409192762084753408b822a060203dc4cd2bf2217c3e44069872a039a015c02b0016006400d83f900d20bc404786c900f605245eb8b911806386c442947a80f7002c015806905e208d41fc801b00f6110c520824f018a17da03dc06900560fe4364800b011e0bc400d808b00f6006c04840c5913a227c92387af1d4e084a048c15104fe02445c29685178101a601595b10056006c00580692c8208dc04581e70526031418985970d422fa2034c019003601a2062cbcd178204445e3408bac8600aa03dcbd517c22e3cb428bfa8057006c005807b00562fb40728e1b113a491c142808b1786043c5d98a5104c62e2a045c00b003600ac13f8bec805700ac206800b011e006400d808b17aa2f5c2e9851b1c360c04b47889d175e041c92382e71d4e2f3a045c02b001601ec00c801b07ce022c5fe821f17c2043c1af408b8a36386c22b85d300f6002c01583e7081a006cb4785f7020e22744549247108648c47a6819b071a022c18084431761022e08794bb0c6500ae0058019003600ac5e4827f029100ae005808f00f6006c0a3802b06022eba015c01b06820f9c10f801b0f32031404595a126c600aa062c27f0189051e005808f0036051c048827f17a9051e00d800b068201ec00d800b028e179c176816100721e6412781510496389a0a8c27f178d051e2e98403011e006c04587992a22093c0c985f7210622740b6924726022f1a03dc00b0032006c047807b028e30046058bf517b6174c20683e7043e2fa428d83012d1e1f1c5de41478016006c456835f2abe08d470f407b8016006c0a3800b003601ec4568340828f300413f8bcc80d301a460540c580362f145288bac81170bec5c2407b97da0a245e140698032006c5e482890291016e1f48b888017258c03d800b0baa016c28885f7113e1ebc0a3803300d207fc22180c508e2022c1dc8151049a3e3203dc03300d2110c00585d500b614442fb889f10c21ebc0a3803300d207fc0628de11bde08ec6f484711e6201ea062c00b0baa016c28885f7113a48fc01980c500d1051e00585d500b614442fb889f10c21ebc03480330806110c97d870b0d56051c6f49581089a2a0c2b482df1b29051e01980690886002c2ea85f7113a48fc02d80c59e6a086a054d29d1b6901a605485110016016c2ea85f7113a227c92387af00d102a602d800b0baa00cc05484030d920842054c05b0016175420c877f037501a6980818c80b7016c288803301521094151800b0baa17bcb4885f7020e227444f88a92b22491c3d7884324625b349198f5b0336035c0b0838d04ee149c0a380af012e01a47be40a98066100c3cc86c903e602c4206800b0baa00cc0fe838d018a17dc28180a90a360bec64f41f38bde430a02dc40d0016175402d80b103fa0e3491b80c5913a227c92387af246248cc0cd816104ed016e02d80330546002c2ea85ef0806149c28896910bee041c44f82e70f5e5b3491980d702c249b41628147015e025c05193a313d655b202dc1f30016175402d80c4815302a414d928b047a119a062c00b0baa17dc44e889f1152491c3d78843246248cc7ad819b02c20e3413b800b0baa17dc44f87af2d9a035c45488431eb648cc44e92472d22041c2f78527028e02bc0629301012103161f5816d063e337c0628ca080b7146c02d41f38016175491b803308064bec385800b113a227c45492470f5e210c91892331eb6066c0b0838d0ad207cc13b832a847f00cc20192fb0e160fac44e889f11521ebc4219233085a0584191831f064e08fc14e82bf1e0620ca11fc4030e1610ec2b44211842235920ddc5110f0a1b040dd423b9bd20ebc6f741819bc636dc6f584cd1d25031620b876705a501ee28b92fd089e2b0a005c9630066557c005405b8422161a005c05b001600cc2218c370a22084435f85b322a1016e062800b8016016c03d85d3030101ee01984030ba631d403d86c918f501ee01985d307ce491435d81071d620b9c1c78c5480b700cc02d84430636144417d85f7115230443cc88430e2a1cdc135936709b5016e03d805a83030bec61c407b80661444b4885f7020e22a417388430b921f3a02dc99105f63102005c07b0016103403d8e1b113a016c019923f08860b5a02dc5d30066016c11f8e1f183901ee62383570066016c0458c7b18aa4a7463b8249182d016e212823b1e4201ec07486ab0d66060402d9262825f0e7c09740e580320392130c4212bdd052600c814884a70ecc07d424f8a2203ea11dc0f5072d08de39f80fa846b006c220420583f60a9a100c0911a95021e0e580868037072c00d41fd87d6264a0d5c1fb0bfd067e055924f005d061628e9618812b0fbc04a410387de168c04ac5d102da025207bd13b0dc244f206ec0dd03ed00ce4b18032812b10e42fa403b877e07d2019c0f7012a34642e98103163e0b0c675803b00c600cc0fe409583561abc07b803b020606140d585d32c8a) (ReplayFast.packedGroup 6 0xd60149641005a0064621830515e100a60148019025e00dc2ea803500b62d0c02885232c3a233c680405b803216942cb821b06f60174b0e8bae80a32d0c1828d8e806f00640168c49006a16942cb821b170d00d61c4802981d600640148033810e2f6a014c01901d636ac01680eb0032313c10d859711e6227c43087af113a2d240828da480330544015802900a200dc00c840f006600d41bd805b0baa0a8412b405b80320144014803307ce00b40888818806b00cc2cf83e9060a2b6a019c21b0fa2040a00cc02900a200dc00c85d5006a03942cf8bdd00662b7201ac03700a200a400c821b00ce060c054403388261c8c31e4019805a2bd40198b8b0b3e0062019c02d01d6086c06588e110ce1572014c03300520142019c02b0065006600c8c64806700cc10d810c806700dc016859f00662e2c1828ad0806700dc2ce8597005a00cc1d6805b0486100c2f1870b25f6061c358806126861d8401a846480b7100c631805b18bd0146015806902c6175404a962f0f5e20fc44f89fb00a10256075809504360dec38b409582c600b404a803301c60612034c01b006e01a404a8033043602ac071c4ef043d02ae0168184812b03ac5fa84ef15d101a601680eb00d2021c5ca4069805a03ac019821b0806165c2ce8c8118e60eb402dc70b25f61acc35880612686097201bc02b006d01460758b630b922d5a01bc0952c82014401b8095005a038c02d85d50bea227444f88a9247e1ebc421962f00d2588c0c180ab030217245d840ab86f639745f0406995ba172456d405b806e025402880e300d2016c07380ab021b006400840ab93b602aa073c02d037a3142055c02d17120fa40c04069805a5b54568806915e9016e1bd80e7005a006c02d80aa81cf00b4075808715a1038e016821b01c6039c479889d113e48fc3d78e5d060a079a073c0e3043600b407585230bf2227491f83050195038e01984030436178c01696d50bea227444f923f0f5e39745798b4b2dfe103c49b90df02c20e3438e870b25f6159c3b086b1047e14ec3154051812a59040288037005a006c11a80e30bea227c3d780e7060a06ea073c01b04a600b411a8add126e437cb6b838d0e3a1adc0b740e3805a006c11a80e71715014601b809500a200cc09785d511e6227c3d796ff02c2227415184030842178c38592fb075a061c358856700c214ec3b084650cfa532a028c12f00660e940288037060a086c016810d18c1014601b802d025e5b5457a840f21be0eb4aba871d0d6e014201bc09502fa00dc479889f11521ebc4219641005a03ac0c285c91b9a26945ab403782fa00dc071822d0baa03ac57496211779038e016837b1416038a01bc12f02fa00cc1d288f3113a4a5c0168185060a00cc09780eb16ea00dc58b417d812a59040b1c0eb005a04e61018b0082230e541a9410387d200b40de40e7881e0f9c016812f21be039caba871d071a0e545c086b702c502560168c75020617d444e889f247e1ebc08883e7081e437c07395750e3a0e3435b81391cba00b4075816f060a09b404a8af282df006c097816300a20c14569405184c209c421080330322100c151868f25be11941658051058d04460168c750bea227c3d781110273006c016821b06f60b6a088c02d18ea040c2fa889f0f5e227491f8e5d022204e40a8c3f92b5e04ba09cc1e702a104460819643005a31d42fa889f0f5e227494b923f02a2084c2918095023e3182081c02d18ea006c071821b03fa17d44548843027206b42e48103005a03ac62e80951ba1040e075802d0036038c10d81fd18ea17d444f87af0bde14b40b7817d022223c40814111803600b4071821b01d6320463d8535022105f601680eb18e602546fe416f843604bc0b78699056105be01680eb183a025466f4139803600b40718c75043617d444f87af113a491c0758ea70272590c62e4139803600b4071821b01d602544788e06805b03ac043802c826f59045bc40ab81d60d6c09b8bec805b02ac091802c815702ac075802d024e06342238c010ba614742fb889d248e3a9c5f4812f02720c0c5de413981d610241828bf4826f4bbc09b40ab805a048c05585d301d616bc71d83051bd102ae22584d3015504560758de91b7a14741ee40ab843603ac0d48513021627ec1e584112d56227405584cd1bd20b046e640aba52e07cc41b402d805600b405580eb15d2590409c8ae2815700b456e80ab06f60452055c0eb005a2ba456e805d07d22b6c055811586022b52055c02d15ba03ac574812f15c2094c2e996d70d6e54ec5694067a53a2d2a016c033005a03ac0be8b49115a2d02016c31b025e00cc200821b0bce258c10f822907d208dc385817f022a2da497d856901e24da430793db0a7a02ac016806702de2c2211bc0330436199410f422992c6197a10fc12f01d62d8c2c28b7507ce174c10f969116ae041c3c58b1680d30f9c034421b8066002c1bd42139bc6060c63142118eaa3e0a101c30518d10616075802b030a2d8a0fec0eb16f2025458040e383fa03ac0158b951802038c57441fd81d617542e98c7a830b03ac0158c692d6a37a42ea8185087d06b6075802b18d237bcb5a816d0b2e080a097c02b062e03ac0978b3b115a2cca097c18d001e105417d812f0d3a59040d682890d42165c5b741adac8203ac5bc8597066e06b4b218b56825f)))) (q (q (ReplayFast.packedGroup 6 0x2dda088c0051bcd04360028dde820b00145a34103800a364a078c005164d03ae0028d1e81cf001464a40e5800a3312071c005185d03360028c668197001463840c9800a2bfa063c005162902d60028ae6815b00146b140ab800a37d2054c00516fd027e0028e00812b00145b5408f881a0e4c0d0892926060f1c9d84087a432475c24391f480ff3ee418e914480f7178492f802a80d3177c1b5401b8bbe006a02ec42529cd016e0028b6116aa0e3c5a340598caa1842022c00500b1010600280591c7e0c0401fc04100b6177c3d286050c06140c29285c1008a00fc69d8daf1c1637fc707840302ca176c227947b0ef63b4c02e403f8bbe1e9430286030b821494022803f1a0634cca0e87c328f500fe2ef87a50c0a180c2e08525008a019cb32801b02ca01a4043807b1b3600fc1c78dc080bb443c3f587f10d56139202dc0410bbe1e9430286030a4a1704022806700ba016a03dc627075a051c39d82710cee098202dc07b00fe021c02d8d36810f100c0b282a30ef6018c036407f9b3a37e46fe8eef02f101ee366912b22ae11ac41740698d9a451489591570afa446a02ec7a500b9019ea84847928165a0c0f74063815e050ca3f405da28a44ac2ba857326dd016e2cc9144808b1c2ca8b8e18808301046168c7719060da461e8c190bbe006c05783c1085501062ef87a50c0a140c2928045008230c463d8c73080613743bd816519021aac2eb8599089e3cdc03d40418f4a181429283e900b630a461380412839016e3d286050a4a140c2ef84030036061c3bd86270d56507435d88df0f8222f4373868d028e31541bf8c52808b313c6238c452b1e010635d8206807f37ec637803b8bb210f201bc0050056002422380330bce469401f402b860a002422380330bce46940158240806b03240988035054a126c8e64035894e5b4a019c009088e002c1bc800b07b60024223862d0066374c09080368067001400583db0012111c01986c7077e160c3168373080210bc1ec80450a6200d407884e10b26592c366804100761d3403c901b0b4e359a022c3bf0b060dcc2d5804501e255b4a2740338012111c00583bf0b060f6c019404586e610042c1842f0b020f642c44035aade513a019c373077600bc09082148017002422386290012111c0058035006501062c9802f0b0216440fa847508f500ce33095df24fe1644b0b817109c2010401940358632002e00484470c520484004844707be100410a85932c2e190491a80351e7e0024223852b26d60f7c0048447042a164c228800a808306dc03f8590806f1b342968036806b05ec0b882388067179c0c38475010a01e40568033022600d429f40338bce02b4151840124f64ac430487550ea60a64a26400b800a14bca8086cd0066103401b8edf0ffe2384929800a806f001459c88fb16e500ae0029655005500d6380876d0d520102019c005069a358a004d5ff006600dc01a80452aaa00242b795a924fe56acad0813500b6501c8b48124808b00d40199555008a4a9c04f805c80b70f0402d405d8bc2006c12d823280b70b8c05a869902e207d40e4808101060a5a01bc033006a0eb4aaa803700121084ad08152806f011491c83df01e2007c0cf40358f4a00ce0028033168e002418c94c8806700cca138008806700cc01a8037060a00141f48b54806f00d401b830500a3001401fc301164d00de0048033006a048c002840f16e609f4083878b162900d6019800508322d84b268de6806700240158009000a0c641828b7e8057001418c8df48013258c00491ad0bc2578c1208401247200cc91a84010bc207e43d289b12b5603340154033875a178402281b503ea01dc1c3873b00371e940564009800a002400d8201005a2ce200dc0092bfe00145a3929b0f32006a016c0050599006e0028dd3168d0026004801b060a00b48d680330ece1014a8580d72b522cd429a87a50c0a56ac59985030d562ab2019c305167500b600283051671006e17d800992c6002400d927f2bbe05c43d295ab019a389cb1684050efe0c6c0fc87012aaa00ac1d6819f01e20902015d4f52cc5006e0028f4916c100264b18008803300146e98b6080170014366852d16fe4d5c6be4009ab5204840048e3f1aca37bc6f486d30d9a1afc29a85d7099a11647458838801300140908de716c2358c6f6852d0216142c26685350bae052422c4005805600d401680090baa0064047821b0832031c94e87670016006c18d83eb060a088c0028b4e80130064047821b0056175406387af08324a74031812f2b8e002c01a800900ce36d496d8523077205843c2968f1e1e07dc35b81070622044c03b81c9006d00b6097802d0032018c047802b04364a74019800b006a06f201bc01903e2023a01ac019011e018c014812e8067571c0148c50805700ac2ea8019011e086c0058063025e571c0758029006604545b140338032023c10d800b00360c6c07584ef124600145ba402b8032023c10d8063005a04bc075802918ba3a9c923889d1c3631ea014c205007d006601580192c8200a200cc035003200cc01a803700b6175429185f7113a014444f405b806e016c01a4037806a175400c80eb16920fb401b40338066016c00d830517a1016e2ea801913222cf2019c0eb0065014694b923f0436175400c8523060a047c6c6403781d62d246ca89a51b49) (q (ReplayFast.packedGroup 6 0x2440ff95ab1c4e002c8b4870124fe1814aaa8143075201443a280010e46377418080c8812302448dd8107027a05c2083c7a5237601bc1cc819906c251ecaa4810683331d9c3fa95071bb23c446ee41718122376a09ed6412a4e332a04fc06f0732027c6ed8d991bee201c2ed813c813f01bc3d285df0bb2027c08381711ab62b3ca948ddc82e31764403813d8de606f4b218050820f0e646cb81af1a85027e1cc87a5013e55246c5409f80de17643d285df28f61fac3f7924710ee027cac181870806006c4d8812d08861bcc6f081bd2c024fe4a0280511bba041c0cd873b04e20e14939409f80de0cd46ec819d1a2d024603783990f4a04f426e809f000a063454b8171060a239c3f0809082e3365ca3d8df6827b46ec037809f000a0634930409f881e10a404f838b072a26a46fb40dd8c16027e8dd83991b32362c09e806f013e0c0467e409faae20c14048c399167d008e04f802300de583c011806f01222fe46ff8dfd0b36027c1cc8d9d01ba0d9c6f0800d00a1008e0488bf91bfe027c2ef83990f4a36741f781711bfa166c2ec932d0c4a008c3f786f300a21f9c40395830ef2378469483d104d20bcc0cd8d692bb233420b8d1bb013d02460cc8de11bfe027c0e6818d2e2649fcaef95ff0de603b40b081711b3a08bc04883a900a107361828b6c8333566c04f403188be584c0184151822e0012092cb11160e0374585411f8b86180a030c76326c201841bb837d1e59032e295820080df049457b80cb0bbe469463791bb023e55f463983050d76317c03795d700a1049606591bb0bbe4694637811f2afa31cc35d806f00a2590c0c68c5e823f2e3406585df234a31bc1cc8c4518da047c06e8c5e823f032c1cc8193171a177c8d2964301e5035e4b68050801755c4af1800a819331bcab88d26811b100c14f4051823e01446df81af1aa20a7c202840318a606746854051811a36cc06480511b8902366df811f066a0232018c709006102360d78d5080a3023402840c99b7e047c06b91ad0192371206bc11f060a06345a640c98192023420780d718a63d3c5a69245020e59fc65a40d7823e00846e080092ae20c0468540c987ce0fac6c095ff18a502366df811f081e14ac922957306021aec08388db11c6342c96887af108655c4629898111ce0d1c0e780d7196a0c545ef405197be047c02883950119014608f8051011b0e646c0405197be047c1f3915f0402370200cc125035e05440e680a9024a0064064812f07460bec180838d026203c402881990e1a04d4046929d01ae0044063852104a1073609281af024a00640648131039a0efc3d089c1033a03c20e6c1cd051604d20e6c1cd0ff23a9c4fe8010839b1ebc72f844301e1016e180812e80a308a402d4019824a079c05a80c90bb6080c00788d52e1e1fe408287af0032014409796410226073447440198f320b442248019266e044a101c20313fa06bc0984203819202d4101812f00a3014405483eb05f624a40988135045354fc06342038bb6590c09a93030ff21ebc73793250209079e208840d083204d409782cf015107362ed88750f5e4cb40b4859b0a6a0f2425d87da80cb149403241bda50a0832081c02d11e2040a0a5c14b000903ee04b80fa81df03bc0e681bd03ce3f52079c1c301e6506c831414b8326071a032c203016201940a542238bbe011210fc2750179085610a9085211e12748464215842a42542429088842b124410a421d88be584c5464185830a0ad436a86d92449086e0ee90f8842b121c8434213842642fc8d381d31fa9084e10990b103aa3efa109c1d703be3e72103c39d2409080e0588525029908062f4806883fb175c8cb41f3a1663f040ea91aa83cf07342468fe4839b03bc0de84a309163f5a0dec4a7094a107a077c0ef2d4212a424991e8837745247d99443224906de89f8fb303aa428a0d6d0a3227e075c88141a98b7651720cfd04d236222448d34197a276065c8fd85772181065e2b98575219d06560ef90a0822f045c0ca81cd03b642820cacfaf03a23e620c8d2c1291e007c00981f503de0ee40cb413f8cba04fa0c6c5df073246940204185a452489c36f921283071aec35f8d6483035784022417f87c2097a0becde91aba37943f98db482f7025c0518143028218ec11741798f4a54420b1c5e10012058a006c3f7001905be29c8541032905ae8ff86e123f104f654b933681c70e64b07819481bb166c0b5409d85fe5672001c0030f4a038a032c13d01b9000e0328b8302de30940718305013a2bb460780af0782181448b842b0a4a309c001962924b2138c95c806c82df01945c1959b01c5019607180650bd205bc1b68c2480cb30b40d18065050630c20b7c0e302fe30b40bc8c310f3e05bc0be8c2a82f305e40bd8c2082ff1e1c0bc8c2082fb56e4071417b872a0f9c20680e30f0e27e43b98c2d107a066c91f92790e3a0ae461587a502df072c2a2816f02f30e64071416f9842064ca8e416b872a05ac1a1406581c60194ab58c2480cb038c2f5879f2716308c1cc8c2100ca1c7402e809c82cb1e9c6e94163aa52003a0a9c15306ba077c0ee8f8e82a73e6c85a81db20c90546ad881308293549c06340e781ca0c0407340fb83d20872002c00501f504d60028b548263001459c412f800a2d82092c00516e5047e0028dc2822b00146dd4113800a) (ReplayFast.packedGroup 6 0x2ce0598ea8823f17a43028603096a3d0a05dc5e9017503ee026846101db177438740bb8b1a16ec37b952880f716f408f4021873646e2005c15b001607ac2f0923507a24dec0a180ed035203ea005c15b03d64dec023800b00f607a4004940702c6004405d86f7096a00820afcb0b05fa326a0aec0450031056e1df804500320c14072400d893e00320a9c4a10019054624e800c829f1264006414b8b4200320a4c599001904fe24a800c826b124c006413189220032097c48b001904a6244800c8227121c006410d890a0032083c4830019040e254800c81e7128c00640e3934a040a01bc429006d01ee093807a8057049c01540dd88420cb2069c395072632a2063c245173d01262f0937b0092232204fc6270c3a00bc35a409b8ca609ea04cd6410021022e23e808a8123125c006408b808a00b2043c09b03e501d618082fb190d01b61cc809080d71314ae9801080cf1aec58b4063a58e5aec7b0855f0e36118c30c925a80c31a2404285e9254100fe65f9651198d00f635d86bf167500be02281810a4a019c017847d281500be022840302f20184033802f1c9201140c08e3f0806149404c8141028601b400685032ae2088c15780e30b8617ec322877b0ef201ac057809703d605ec0b994bf029e055c031803f07b20a8c0c182731ef20e040be808b089e40748279183237e459c01e87b880d7011403095710732064a017c06700c201240c08141028601142929571044617a4035802f282e037405e402f8092025c0f2802f0b1901ae022818100ce088c2f486030806149404c81430c2e54f406981b280c3011423e80c7008a06040338e3f0806149404c814100da0034281957104460abc077877b0ef2180c2e085c300c2072c057817b00ea07a40d8808705460afc1e98f7903da00fc0c1817d013e1d24079808b089e468c8279183237e459c845832300d64f32045c08b1abd027e10a8cc1182605b4655408780c2019c0c08045044603bc201877b0732018a03ac097014607c40af809e80c301840228181000a019c11180ef08061de4063852501320034ab893610eae0e640434061808a06040028067044603bc2018779018e149404c800d2ae24ffc0e1807502b6081c03083d9010e0a3c1438128810f08540f085a1010d01860c080670446100c3bd86b30ef2050ca5382c5013e0a34030407580ea087a063c0450302019c20185250132050c11180c70ad2159421386830eda171c0bd82c9000a4ffc21b93608133013404c40c78ef6180c118943280cf100c022817900ce0114ab88403020a031c1cc8175029504160fb81c70009029636580a502a5019e02280672b0503d60ac815d01c103ce900921f090a4782033c045080605e403340c780aa031c0274067844601140c0852508060874ab880e30bd200341cc8757037e11e4a84806701e3505c0a840ef8f4a0112071c04504464682070c1ef02a101b602281810a4a55c41118403100e035cb8683d90876027c07080f512c65c3420d88070f52003400286030bd2070c08b833f031e007c23c806c81c3100c0c08045100e035cb8683d9013e0cd43d482c5028a0cf4038860728e1027e0a184370589027604f809c81bb064cb6d817f24d5034ea5382230806009429e80d28137026c0ef867481530d2c05481d103b63e7a06bd3a90089031e07a92cd00e102d64eb80448153424c83381d51f2500d601a84cb001902960e781d703a63e5204fc6e50ccd0276197912e81373f7c0eb8f9e81334f6c09f846281230114011402f8b8e1504322802e811f44248a281dd03be420c7248fb880fb029404c814102861caa037c16702d2340202dc4c901de0032028c083284900e60df800c805b04f400c4023805a0066028802300720e84187801907fa179c93f870d25e25b8201cc135004600642f380390292497c09780a9016a016c078807d0e46069404e806f022501f605a805b01e2008c386812f0032179c0088eff0c1206840478e9724fe4b4412c817709c21adc06384750d261a2a037c0230032062c063403980324e4c011c105029200640978037016a00e4028839507ce3d3441e95c52bbe055caca80a900fa008c0984039829204bc0828019006e02d41ca83e71e9a20f491f80190072563c054405181e2052402d4023829204bc2058105003200dc05a839507ce38b2006c09b004604340068e3f1bc10036011809b021a0034028806f013e2faa037c09b004604342ef87a501b9014604d802323760432011c02312c6003404880510f520fe42ef96410326552ca9480f280a302444b18bd312c60034037805128f659045fb4051ac8601444b180052d2e1faa064c0e129890256a98957681230e64011400d801a026c0868023808a059404a400d8f4a55548d695ab2ae2389c32b86b50d461bccaef81612c5a10142f0809b2c1e46940118091000a038c006846f1bb2376c6ee840703f900361fb952f001a1b3441781c32836428a04dc0d70192026c17d8d6881af38fc083409b86020c14064810701362db46949571081a37e403780c9020e0e640c68d9d07162fe204dc425020e0ba421281070bd601bc3cd8225013633f406b883f0f5e51eca918d2481af041c2e480d681930324083413d8f32374a083c045060a0252064c5df0f4a032400280ddaa520242064c42901b902463bf87a52b36))) (q (ReplayFast.packedGroup 6 0x46b4016402780f25092010c02d02ba55c40198021007e0c1c013403f805a006c34086850cf6583c3d2812d2ae200cc2398763078606e419093ac804f00b4010801b2c1e096cab8867b0a5600d2010c02d0036189cb07825b0bc21e944d895832ae200cc002815d025a009c01c87570cf218ac01080cb038500862c882130022052c08c81290041009e016801b0c4e1e94ad5815d025a55c401982a300e600fc1e180bf0d22049c0138762807f00b4039801b007e4eb2039c02d0c26583cab8803300e60c8201fc02d0bc255c42008033025a0574b07825b0c26059400d86930c4e198cac187a5055e030c3b1852b086e0284966860d268200fc2f481aa807f00440e1819705f200fc3218f77116622c49629255034e398401091850aee42ba0b2c02d00361a4cac187a50402156c00881c32e524eb406181970dca02320aec02d2ae200cc102960f2b89038e5858787160d00e6263803881bf038c06f412d825a00b209dc681018b4ae403c80c4824f45b4113402d82ba05941828127005a05a206fcf99057a037a084c29105320154af440e38112037c0e981948077040c00691da806f038c7f740198276006401b956b2c820fe45ba8b6f00762d3c23e800f02120014aea841d0fe62cca01dd643006f2d6c1f38037000a05dc01d881916e900ee5ad8037000a05dc00c896d01162d3c00782fb28b22ccc38e815a806f2d6c18d8019006e2be401d8b7512da022c5a7800f2d0a2dbc1809585164500ee18d8b5b006e2be400c87a502f200ec1548b6f0e3a11f404c94cf137a0eb45a7417996b60bec599838f161e2d3ca9f8301164505de5ad8395027701b45a040d38282116a019d5e3006500ae069802a81d7322c17b8c9a81cf082c585401d803a54c40e040d781d6050c25f867700b20b2409d863501ce050406b40e7850e2454b2180e6827703ac25f867700b218d40a1814102560a1c06b412b8cee1a6ca8f93bd01b2017206bc11b01fa035a075c63500de01162928044809711ec30e940b00f2012ca048255017a1e94a33807b02f501be09580eb00de04c48de412ba39e485c08991f081fb444c086912281af473c8b891f120b6203c8c840ab81563ebc8878129223d02ae055800d026a442a02ec63100ba3c2a05ac12b0bc24a3ca0787a9100e035c07e82ad016a181423b81430eae00e2095d27f235a04ac6f984191bca0f948d6812b1be637942f08e430d76142409d91330f4a568209dd5df02ee04ac2f08e431a3a050c17b8d61198646b46f986bb22d24ac4175826502764d640db8bf082571784721812b056505de3d295aa8257583caf0852505aa05dc93f87a501fa050cad584770d5604ac01c4177a35a178472183011a7505d60419359038d05ce839821b223d05c601c93db029905b68e891bf026a3f3a0a6c14d02da04c409f8fe682db3f6408191f082cf5c0c09e4031a37600c20a6cff1242e04d48fb413d9f72446c094912a822b04547f38fcd02a23fc208ac115239e040c8ec411582a6003490b411182223f647f3810d1f99044608891cf026a46f2088c00d025247c207dd2c30e9a162a037c0eb23b1017e4a4805f01f5000e0378002819b3ec40668fae81e752f44a4814c80cb059c2fe80f300c903ae0a8810d23ed03961e793b6811b08841f185770ae642f201fc03f011a15dc2bf9052811b1cb4815403fa0aa41742ba902e8057031c65983911955008e011802b02be058c182808d007d038e7fa81511fa103360a88fa8815b1d6402d40ab9f5604347d4402bab36008e4b180ad060a008c07580e52a7e04f40554023824e05b40088305004600ac08a80cd1d4e1fe43d780e3022105b6182808b02d3048c05540098012111a067c0cf09ad03ae181830501d5057e093830502bd02b618282fd0159058e18183051915056e3cf805c82af514c9ff4065a22205a489d406380ca018a08cc14b07e9037e7d390fd03aa426a06ecb5b01ba2d7408c8019099a17ac5b187670bd2003c35d85092b1e037c46d88df06ca1f6a08cc0190bb6583c57a40df8bd61e9491088d72b0a024c70c40dd803217a4007854501ba2b740048af501be1ebca3d806d1679037e00c85eb05022d8a06ecb5d003217ac5b184190bd2003c0368b3d01ba2bd42ec970e81bb2d7400c85e9001e17ac5b1806d167a04245a586bb0f4a166c0d181cb2b56389c32b84050b8a037cae295df2196055c34f811901ba3de208cc6eb02310356184820880170efc005402785d63df43c6942c8017009c0b681eb02b6002c0d480fa8017009c295802702da01344c6823102c6002c0ad81eb0286252423192c70592046c076865d0b8e14f411780d5069e0104645416d82da058c00581e903d61f4c3ab856907721d441c18011008237ac63289e31b2105b60b180272816053e0b091212276043488840f381e6053c0a8912c81e7443c079910c82d302448974167a28a446c0a8914e82c711f40ad416182c204c40a8910a82c3447c089910e823f40fc81d810d2071009e0b1800b0162047c0b08305004d058e00580b1023e058401381230162047c008815b03d2058c1c184b52bc1058e0b080b1023e00440f483ad0e9e43b46de402780220e34575816316c60eb41dc8b4b004e2cf20b1c38d07d62c5c0338eb082c338fc0ad411f82b607a405dc11f0bd202ec37a84b50351) (q (ReplayFast.packedGroup 6 0x7ec040403781660114017802d007100be0018045005e010c34b8917020a00dca434043816600340a28045008602cc0068145008a3c2c01c807108c500be0598045005e012c785827b0071012e059802f001a0514022804385ca0a549638038805f02cc022809b0155000e00680450086117c02e806f005a000c08080af0782245c0598155028a04f402c80a105221b3402a80e88007011402e806f005a003400181f9009624ac07b81652b924bcc0178141050e01240728159023e0302017c06f016600340b2892b2abe011402e802d0086117c0a28059005e042202cd4f305ca049c3664003800601b40c9400380da01bc059804500ba010c22f8003020a00be3ac813c800701bc00280b3008a017433b8043005e117c00680d700b20b2415d800320e241cc086907680df0114037804308be02fc04f8053011301148959145021a446a037c05d00de017434680450086117c04b8089012606ec36b91228127024c36b9115021a44fa049c0fd227901be00694432906051202ec09300de0174059914681270114021845f029d01be04f8053008a010c22f802f017e0174051922680bb0114021845f00ba02fc04f802f00a61b6c066402f805e024a02ec04500ba1b8406b811480bb1b84022806f24e9010e02188d7017e0174064861d008a033c91392252c26014c051c0a323fa050427c9060819f1b6c02188d7017e0174064861d008a48a4b098053019b478c089920281931b8436b922680bb193c05f865102d1010e30f861d01860324050805d0f2a0f3c0198042819302cc0648f0b008a056c06c814e8193030c006804525d6252497a8461002a004c979800727ea03240b7805d00560d4407040c9808a118400b86210116150a062c14b11ad02ce00680450275020629e80c080a7003402280c48077032c0638539018100de22f827b08c6038408283cd07560712006c0450286014c01b80cb00ca059c006403781920204063804b00a6050c0228037027a4b04a47819101e100de04080530286011401b803b2432054c8eb40a3816647f48e281531fb9025e08886d7012d0036022814300a6003204bc09702da043405140b38166044c09f8fd0810b02fc04240c981de0212060c16f0109014ea5280450182014c0a181710dc2050c02294a501823ec489d81352241030619c861f019e18749f992c7297a4ae41a280cb01e614e40b781f907aa0f8416396f08057011401540b39fea04a48ed400d819a00340818153221d003689d800d222102c60968010814704a47f44097a3e605b40068fda80eb05ac36d86d723ed01be0a886db23b9018e141830116c5017e064885f10d2491c3fa80b28033142428a8018808306240e4846101ea03b2018c14d24ea1b8436b91f9026a3fca015c00b006200e2005c18100560194057800b0082017c32880d90ebd017e058802b00ca028c02080af005a002c060898d0d3619f4175806e808302bc005802b00ca030405180b1131a030c020809f2562017c031806f805e01d2031c09f01a610848b792a90d69017e057800b22d90106057800b005601940608143014602c44c68097019611e406185c30b721704037894908c6018c02f93bb11ae0104099927503064524098816a80df01bc37091fd243204348ed407580ea03aa016c12b005905be757802c80bb01740164169a85600b202fc05f005902d605a802c82cb4e040164031806200b205dc0bb005903b6076802c82b7056c016406380c600b2030c06100590126024802c82c3078c016407b80f600b20aed5850059052e477802c825f06a4016406980d200b2096c47d0059006e00d802c824f25b4016411f9ef200b208dc80700590466b89802c820f560c01640f7aa1600b2079d5b90059036e9a8802c819717a401640c78bba00b2061c5eb005902fe3d2802c81431e7c01640918c0a00b2042c603005902062fe802c80cb17ec016404b8bc200b2019c5df005900ae057800b0162028c019804b21f200ac87e404b805a00cc05780b10146012c88f806526ba44b40798107221d01964c680650462388c07b4065805a40fc88f814f025613e489f404b805a00cc05880a3015e0224025898d02860194803903b0102053c0b0812b03760b64017802d28c2435415b8c872bce1aec64b40818462388c89186e1224101960168143014602c4057898d001604c40868065129208c471192c708c6177486d811b0592197403187d722950196016814f023e04ac27c9114809700b49ae80f300964474086910c809704bc048910a8067510c01680b1014602bc04b803326ba18040798064806700b44c681430c6a4abc23d8217013e012c2d3811b0592321a015c131021a43dca0990fe80431eac016401f805a178420092350142020400f8021025a00ac9ce802d2ae200cc9ac801127d20e0a015c02d2ae200cc04080a1080204b4151808500561084237866c810b00b400f9571006602049ac80a1080204b40088021054607e49f4819f0d0e0dd413c4081805a55c40198005005a55c4019812d0142008413783c300ee020406f401f805a10042f09235005a0084ab88033003e004c042808102de1ae200fc02d01b60284010801f0a82055405f82790e7a00b42f4858e817f00b42f486870d121652050c02d0042099c00d4073a4ba188c0ef81d71f4500ae01580c6807f) (ReplayFast.packedGroup 6 0x200cc04240018006032c0008007098a0fe4aa58005000600044b180cb000e00b40368099032601140f081c30016418a002c003000e032c000804500da16e403586ab00861bcc007800508323aa402f87f9103e36841068dc8800f001c032800112c6032c00481c3008a0e9c0154009800201140d18008800f036c00040058006030c00280cb0002011400781a312c6001c0e190a10b3604da003d6430001001600380030196030c0028012800f000400380cb008a258c0d1822b03860004004c021214d001e00080c306060bf407c81d919ed001600180cb018616e403586ab00be382a000c00102460012000c003000a030c0038001007a003496840058006030c003800501ba0bec59d4005800e0c1400180c30da61b340908004800f004420680c3002a10446de80bf0006000406180dd0216032c0048007209206d49a096b5202d004600a8011002e01b400180c301ba36541b18de88023000c00b80cb0186005400883050032006c5ab89bd007d006e00180cb0002030c00885b900522d2405f818702ba006c0838b790c4e1bcc0a386250d22052200cc003002a030c1828b2900c6066c00180070001005e00180cb000200240618139002b106446980030002106410c800d8336001a002c1832085000606585b90b82000400a801d003200340028083014e01449ac92a1084e159c30e8627095a1d5401c8184800b000400a801d0032008c0028017003d008e06585b90b823ff42b18755008d006600a8001019616e42e080191ffa1c2c2b14019803a00540008005019605d400180230eca019400c8086804702942b0803500ca01ca00ec0150002001406585b90b8219eca219703095e4a842b180830eae037a00bc06500fd00560368001000a032c00a80170326007408b9361281612d43aa8090803b000c00b8001000a032c00881c308aa020c23f950925421a4405f80910ec612d400e83ab1f12049200bc0050b72008c05c820f002e009408b40178006008c2dc80b9002a000403080cb2816510c25a8079002e02dc37c80908047000c00080610196147cae492a1284a11e408e8691017e56ac93f80910c1e12d414a82eb0091005608c8003000200140658011032600540e18455010611fca8486372542008c348875b00ca5a9c07140158196045ca059443004e12d404e4001800600040658011002a000c00c89ce802b000c00080cb0022019401b40018196070c00a8503000201940158004802b00bc00a80cb04ea0014048803b00821d4c389805b26be00c2020c003019617040b08e49003212da01dc0cb0b7217049468210805f00540658275000a4c1c0178091006202b40e340318006032c0e1845500460eac0b98031203200ec0ee84f3206d00ee2799028806344b483a81dd21f500be00a80cb04ea4c1c0e180050a0600bc06581c300ca001401183ab0055009600180cb0619005600a8024805f00040e340258006006406581c3000a009425b80650057032c047402580060064000c3710006032c0088001005615cc012912c8057000c0658011223a0096032802e802b000c06585b904ea39249ff80250029008e0018156803f000c01180050076006400f83bd002200ac31c874f0002427c2bb912c8057000c00c803b003e0ef40088031017e011a00fc0030032008c002803b003e01b4015830b006202642a880428057000c011939f00760034260804700421314015903c806302343a78422803f008c01d806d000600d4002801901520ab4021805701b6038c00f8003031e02543d99008804701a41d683c1077200ec1c680c30006008c018403b8006006400680bb00760104048403b819600ec90690a71fc60754002401f82c6007c024400d817e0032024c15f0006039a023c00d096a0242022c9630009005e00b80470091010e08d8010807f01b45a4403982ba1ad2003c039000e258c050814b011600fc0fa81ef228a429c00883b90aee00dcb4192a3000100e64b180390161010600381f5019600ee09786f48073001c0fa856f12c60e341e083ad07725be41828030800f02fc0968007012200e425a8963006e004201cc963025a001c008940b006f45148958575214d00c60078b09162e2c1c03380d4805f259c8a2402d816a111a001c003030100ae08580e2802b02e407f892a8027111c641400d8122000c295400b9722068462c40078122000e0068045000604b40874003800e002c7118231008a000c93a80750262451a001c00b008a001c0268463018a000a005c045029e02240038003018e01140058013005a19dc0a587530d2e49ec36685632e4a25f429e807c8017001c00581410006011403b82870ea602f402785688027000c003808900261d64005800502820bac0a5874d0ea615a472481ad070623f2009c0650a72185c07d4007801a01140a280070156000c006804500a6043c4bb862701a200ea003c02b008a001c30e86530cb2014c01840078056000c022827b08c6005400980071346583403d96e50ea600c2003c00d008a118c009800704f6000c01d810501c200bc1d68040805f011413d8003001a118c0098007002e00ec0e080e0805700340a28003008a02cc30a802f005a00ac0028037007209ec2318013000e00ec13a81168073185400180c708ba235c78580e90186)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38293 : (runProg 6 (evenMask 217) (s38293,get4 s38293 0) p38293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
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
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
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
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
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
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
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
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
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
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [60] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h15 h16 h20 h24 h39 h56 h64 h79 h80 h102 h103 h108 h120 h124 h126
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z6903,(R u1 Z3 1)⟩,⟨(R (R Z692 u13 13) u16 16),Z4352,Z7792,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),(R Z5028 u102 102),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5782,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z128 65),Z3719,(R (R Z7200 u16 16) u80 80),(R u65 Z128 65)⟩,⟨Z1019,Z4535,Z1019,Z1019⟩,⟨Z1818,Z5177,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6139,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z297 u102 102),Z4007,(R (R Z7439 u16 16) u80 80),(R Z297 u102 102)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4767,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5436,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z6390,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z499,Z4140,(R Z7590 u108 108),Z499⟩,⟨Z1407,(R Z4905 u20 20),Z1407,Z1407⟩,⟨(R Z2210 u47 47),Z5588,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6698 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R Z7015 u64 64),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4394,(R (R Z7829 u64 64) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1590 93),Z5089,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z5954,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3760,(R (R (R Z7300 u16 16) u80 80) u108 108),Z177⟩,⟨Z1065,(R Z4596 u102 102),Z1065,Z1065⟩,⟨Z1834,(R Z5333 u20 20),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R Z6206 u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4032,(R (R Z7455 u16 16) u80 80),(R (R Z350 u79 79) u103 103)⟩,⟨Z1316,Z4803,Z1316,Z1316⟩,⟨(R u56 Z2047 56),Z5463,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3016,Z6498,Z3016,Z3016⟩⟩,⟨⟨(R u15 Z518 15),Z4171,(R Z7690 u108 108),(R u15 Z518 15)⟩,⟨(R u124 Z1443 124),(R Z4942 u20 20),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2251,(R Z5619 u102 102),Z2251,Z2251⟩,⟨(R u124 Z3297 124),(R Z6772 u108 108),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7077 u16 16) u80 80),(R u1 Z43 1)⟩,⟨Z923,Z4448,Z923,Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5114,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2525 49),Z6018,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z193,Z3843,Z7364,Z193⟩,⟨Z1131,Z4675,Z1131,Z1131⟩,⟨(R Z1865 u108 108),(R Z5366 u20 20),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u39 Z2807 39),Z6282,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z386,Z4072,(R (R (R Z7471 u16 16) u80 80) u108 108),Z386⟩,⟨Z1350,(R Z4829 u102 102),Z1350,Z1350⟩,⟨(R u109 Z2122 109),Z5510,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3042,Z6562,Z3042,Z3042⟩⟩,⟨⟨(R Z560 u79 79),(R (R Z4278 u20 20) u102 102),Z7738,(R Z560 u79 79)⟩,⟨(R u124 Z1459 124),Z4967,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u109 Z2318 109),Z5666,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3335,Z6831,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3672,(R Z7162 u64 64),(R u1 Z90 1)⟩,⟨(R Z960 u20 20),Z4496,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R Z1760 u102 102),(R Z5139 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2558 113),Z6078,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3885,(R (R Z7408 u16 16) u80 80),Z262⟩,⟨Z1187,(R Z4742 u102 102),Z1187,Z1187⟩,⟨Z1942,(R Z5403 u20 20),Z1942,Z1942⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6330 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z459,Z4099,(R Z7515 u108 108),Z459⟩,⟨Z1380,Z4854,Z1380,Z1380⟩,⟨Z2182,Z5536,Z2182,Z2182⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6622,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4318,Z7764,(R Z588 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4993 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2359 109),Z5716,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3422,Z6857,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3493,(R (R Z6938 u16 16) u80 80),(R u1 Z9 1)⟩,⟨(R Z696 u13 13),Z4370,(R Z7800 u108 108),(R Z696 u13 13)⟩,⟨(R u29 Z1554 29),Z5042,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2490 49),(R Z5802 u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z141,Z3726,Z7251,Z141⟩,⟨Z1029,Z4552,Z1029,Z1029⟩,⟨Z1822,(R Z5314 u20 20),Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6154,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4013 u102 102),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u15 Z308 15)⟩,⟨(R u29 Z1255 29),(R Z4787 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5443,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z6410,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z503,Z4147,Z7601,Z503⟩,⟨Z1411,Z4909,Z1411,Z1411⟩,⟨Z2235,Z5597,Z2235,Z2235⟩,⟨Z3242,(R (R Z6716 u16 16) u80 80),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,(R (R Z7038 u16 16) u80 80),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4420,(R Z7845 u64 64),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R Z5093 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z181,Z3764,Z7311,Z181⟩,⟨(R u93 Z1082 93),(R Z4618 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z5340 u20 20),Z1838,Z1838⟩,⟨(R Z2731 u125 125),Z6226,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z354,Z4048,(R (R Z7459 u16 16) u80 80),Z354⟩,⟨Z1327,Z4812,Z1327,Z1327⟩,⟨(R (R Z2078 u102 102) u103 103),Z5472,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R Z3023 u60 60),Z6526,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u15 Z525 15),Z4188,(R Z7704 u64 64),(R u15 Z525 15)⟩,⟨Z1447,(R Z4947 u20 20),Z1447,Z1447⟩,⟨Z2260,Z5633,Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R (R Z6783 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z63 65)⟩,⟨Z927,Z4466,Z927,Z927⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5120,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),Z6030,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z218 u13 13),Z3855,(R Z7376 u64 64),(R Z218 u13 13)⟩,⟨(R Z1144 u88 88),Z4692,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u108 108),(R (R Z5373 u20 20) u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R Z2835 u120 120),(R (R Z6295 u16 16) u80 80),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4076,(R (R Z7475 u16 16) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1355,Z4837,Z1355,Z1355⟩,⟨Z2145,Z5515,Z2145,Z2145⟩,⟨(R u124 Z3080 124),(R Z6574 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4287 u20 20),Z7742,(R Z564 u79 79)⟩,⟨(R u29 Z1472 29),Z4973,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2324 109),(R Z5674 u102 102),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3352,(R Z6841 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3679,(R Z7181 u108 108),(R u1 Z100 1)⟩,⟨Z970,Z4515,Z970,Z970⟩,⟨Z1765,Z5147,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6094,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z268,Z3976,(R (R Z7413 u16 16) u80 80),Z268⟩,⟨(R Z1196 u88 88),Z4750,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1947,Z5419,Z1947,Z1947⟩,⟨(R u49 Z2895 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z472,Z4119,(R Z7530 u64 64),Z472⟩,⟨Z1390,Z4862,Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z5550,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6642 u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z599,Z4328,Z7770,Z599⟩,⟨(R u29 Z1502 29),Z5001,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z5724 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3439,(R Z6865 u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3500,(R (R Z6942 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R Z720 u80 80),Z4380,(R Z7811 u64 64),(R Z720 u80 80)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z5074 u20 20),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u49 Z2496 49),Z5846,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3735,(R Z7264 u64 64),(R Z165 u20 20)⟩,⟨(R Z1036 u88 88),Z4564,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1826,(R Z5320 u20 20),Z1826,Z1826⟩,⟨(R u124 Z2662 124),Z6170,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4022,(R (R Z7447 u16 16) u80 80),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u93 Z1286 93),(R Z4792 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5448,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R u124 Z2987 124),Z6426,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z507,(R Z4156 u102 102),(R Z7613 u108 108),Z507⟩,⟨Z1416,Z4915,Z1416,Z1416⟩,⟨(R Z2239 u108 108),Z5602,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3259 u125 125),(R (R Z6749 u16 16) u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R Z7067 u64 64),Z35⟩,⟨(R Z904 u20 20),Z4427,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1654 u88 88),Z5101,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2516 113),Z5986,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z185,Z3793,Z7344,Z185⟩,⟨(R u24 Z1096 24),Z4651,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1848,(R Z5351 u20 20),Z1848,Z1848⟩,⟨(R u126 Z2769 126),Z6242,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z360,(R Z4059 u20 20),(R (R Z7463 u16 16) u80 80),Z360⟩,⟨Z1336,Z4816,Z1336,Z1336⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5480 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3029 124),Z6538,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z541,(R Z4260 u20 20),(R Z7716 u108 108),Z541⟩,⟨Z1451,Z4954,Z1451,Z1451⟩,⟨(R u45 Z2298 45),Z5646,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3319,(R (R Z6787 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7136 u64 64),(R u65 Z67 65)⟩,⟨Z931,Z4472,Z931,Z931⟩,⟨Z1729,Z5127,Z1729,Z1729⟩,⟨(R u113 Z2550 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R (R Z7398 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1148,Z4733,Z1148,Z1148⟩,⟨(R u45 Z1880 45),(R Z5381 u20 20),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R Z2839 u103 103),(R (R Z6310 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z408 1),Z4082,(R (R Z7479 u16 16) u80 80),(R u1 Z408 1)⟩,⟨Z1359,Z4842,Z1359,Z1359⟩,⟨Z2156,Z5522,Z2156,Z2156⟩,⟨(R u124 Z3087 124),Z6590,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z569,(R Z4294 u20 20),(R Z7750 u108 108),Z569⟩,⟨(R u93 Z1485 93),Z4980,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2330 45),Z5692,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3366,(R Z6847 u64 64),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3688,(R (R Z7192 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z980,(R Z4520 u102 102),Z980,Z980⟩,⟨Z1800,Z5152,Z1800,Z1800⟩,⟨(R u49 Z2589 49),(R (R Z6110 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z281,Z3990,(R (R Z7420 u16 16) u80 80),Z281⟩,⟨Z1200,Z4755,Z1200,Z1200⟩,⟨(R u39 Z1983 39),Z5424,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R Z2942 u125 125),Z6350,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z486,Z4130,(R Z7547 u108 108),Z486⟩,⟨Z1396,(R Z4870 u102 102),Z1396,Z1396⟩,⟨Z2191,(R Z5558 u102 102),Z2191,Z2191⟩,⟨(R u126 Z3201 126),Z6654,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4335 u102 102),(R Z7777 u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1508 29),Z5006,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z5738,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3455,Z6869,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R Z6958 u64 64),(R u65 Z22 65)⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),Z4384,(R (R Z7822 u64 64) u108 108),(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z5082 u20 20),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2502 49),Z5899,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z173,Z3741,(R Z7291 u64 64),Z173⟩,⟨(R Z1040 u88 88),Z4587,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1830,(R Z5327 u20 20),Z1830,Z1830⟩,⟨(R u124 Z2674 124),Z6190,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z332,Z4027,(R (R Z7451 u16 16) u80 80),Z332⟩,⟨Z1304,Z4799,Z1304,Z1304⟩,⟨(R u56 Z2042 56),(R Z5455 u102 102),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z2991 126),Z6442,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z511,Z4166,(R (R Z7617 u64 64) u108 108),Z511⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z4938 u20 20),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2244,Z5610,Z2244,Z2244⟩,⟨(R u126 (R u124 Z3291 124) 126),(R (R Z6764 u16 16) u80 80),(R u126 (R u124 Z3291 124) 126),(R u126 (R u124 Z3291 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,(R (R Z7072 u16 16) u80 80),(R u1 Z39 1)⟩,⟨Z908,(R Z4436 u102 102),Z908,Z908⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5106 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2521 113),(R Z6002 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z189,Z3823,(R Z7355 u108 108),Z189⟩,⟨(R u24 Z1108 24),Z4656,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1856,(R Z5358 u20 20),Z1856,Z1856⟩,⟨(R u56 (R u39 Z2790 39) 56),Z6262,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩⟩,⟨⟨(R u24 Z369 24),Z4065,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u24 Z369 24)⟩,⟨Z1345,Z4821,Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5494,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3033 124),Z6546,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z548,(R Z4270 u20 20),(R Z7734 u108 108),Z548⟩,⟨(R u124 Z1455 124),Z4960,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2313 109),Z5657,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3325,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3649,Z7148,(R u65 Z71 65)⟩,⟨Z936,Z4486,Z936,Z936⟩,⟨Z1736,Z5132,Z1736,Z1736⟩,⟨(R u113 Z2554 113),Z6062,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z255,Z3881,(R (R (R Z7404 u16 16) u80 80) u108 108),Z255⟩,⟨(R u24 Z1158 24),Z4738,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1931,(R (R Z5389 u20 20) u102 102),Z1931,Z1931⟩,⟨(R u56 Z2846 56),(R (R Z6318 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4094,(R (R Z7486 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1369,Z4849,Z1369,Z1369⟩,⟨Z2160,Z5531,Z2160,Z2160⟩,⟨(R u124 Z3096 124),Z6606,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z579,(R Z4312 u20 20),Z7754,Z579⟩,⟨(R u93 Z1490 93),Z4986,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z5708 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3375,Z6851,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3712,(R (R Z7196 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z986,Z4530,Z986,Z986⟩,⟨(R Z1813 u103 103),(R Z5160 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2603 113),Z6126,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z290,Z3996,(R (R Z7435 u16 16) u80 80),Z290⟩,⟨(R u24 Z1209 24),(R Z4759 u102 102),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u39 Z1996 39),Z5431,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2969 u60 60) u62 62),(R Z6374 u108 108),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z492,Z4135,(R (R Z7551 u64 64) u108 108),Z492⟩,⟨Z1403,Z4888,Z1403,Z1403⟩,⟨Z2203,Z5572,Z2203,Z2203⟩,⟨(R u126 (R Z3207 u125 125) 126),Z6674,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4344,Z7783,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5020,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z5760 u102 102),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3462,Z6884,Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z6932 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R (R Z693 u13 13) u16 16),Z4366,(R Z7793 u64 64),(R (R Z693 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5036,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z5796 u102 102),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z129 65),Z3721,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z129 65)⟩,⟨Z1023,Z4536,Z1023,Z1023⟩,⟨Z1819,Z5182,Z1819,Z1819⟩,⟨(R u113 Z2614 113),(R Z6142 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z298 u102 102),Z4008,(R (R Z7440 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u56 (R u24 Z1217 24) 56),(R Z4784 u20 20),(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2030,Z5437,Z2030,Z2030⟩,⟨(R u124 Z2976 124),Z6391,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z500,Z4142,Z7593,Z500⟩,⟨Z1408,Z4906,Z1408,Z1408⟩,⟨(R Z2211 u47 47),(R Z5589 u102 102),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),Z6702,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R (R Z7021 u64 64) u108 108),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4402,(R (R Z7831 u64 64) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1592 93),Z5090,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z5958,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z178,Z3761,(R (R Z7303 u16 16) u80 80),Z178⟩,⟨(R u93 Z1070 93),(R Z4599 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R Z5334 u20 20),Z1835,Z1835⟩,⟨(R u113 Z2714 113),Z6210,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4045,(R (R Z7456 u16 16) u80 80),(R (R Z351 u79 79) u103 103)⟩,⟨Z1321,(R Z4804 u102 102),Z1321,Z1321⟩,⟨(R u56 Z2050 56),(R Z5464 u102 102),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3018,Z6502,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z519 15),Z4172,Z7693,(R u15 Z519 15)⟩,⟨Z1444,(R (R Z4943 u20 20) u102 102),Z1444,Z1444⟩,⟨Z2253,(R Z5620 u102 102),Z2253,Z2253⟩,⟨Z3300,(R Z6778 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R (R Z7078 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z924,Z4450,Z924,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5116,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2526 49),Z6022,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3847,(R Z7369 u64 64),Z194⟩,⟨Z1140,Z4676,Z1140,Z1140⟩,⟨(R Z1866 u108 108),(R Z5367 u20 20),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2828,Z6286,Z2828,Z2828⟩⟩,⟨⟨Z392,Z4073,(R (R (R Z7472 u16 16) u80 80) u108 108),Z392⟩,⟨Z1352,Z4831,Z1352,Z1352⟩,⟨Z2133,Z5511,Z2133,Z2133⟩,⟨Z3044,(R Z6566 u64 64),Z3044,Z3044⟩⟩,⟨⟨(R Z561 u79 79),(R (R Z4279 u20 20) u102 102),Z7739,(R Z561 u79 79)⟩,⟨Z1460,Z4968,Z1460,Z1460⟩,⟨(R u109 Z2319 109),Z5667,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3337,(R Z6838 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3674,(R (R Z7173 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z967,Z4510,Z967,Z967⟩,⟨(R Z1761 u102 102),Z5141,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2575,Z6082,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3886,(R (R Z7409 u16 16) u80 80),Z263⟩,⟨Z1192,Z4744,Z1192,Z1192⟩,⟨Z1943,(R Z5407 u20 20),Z1943,Z1943⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6334 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z460,Z4100,Z7522,Z460⟩,⟨Z1381,Z4858,Z1381,Z1381⟩,⟨(R Z2183 u108 108),Z5537,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z6626 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4320,(R Z7765 u64 64),(R Z590 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4995,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z5718 u102 102),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3427,(R Z6862 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3495,(R (R (R Z6939 u16 16) u80 80) u108 108),(R u1 Z11 1)⟩,⟨Z714,Z4374,(R Z7801 u108 108),Z714⟩,⟨(R u29 Z1555 29),Z5046,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2492 49),(R Z5806 u102 102),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3729,Z7253,(R Z162 u20 20)⟩,⟨Z1030,(R Z4553 u102 102),Z1030,Z1030⟩,⟨Z1823,(R Z5316 u20 20),Z1823,Z1823⟩,⟨Z2626,Z6155,Z2626,Z2626⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R Z4014 u102 102),(R (R Z7444 u16 16) u80 80),(R u39 (R u15 Z309 15) 39)⟩,⟨(R u29 Z1266 29),(R Z4788 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u39 Z2034 39),Z5444,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 (R u124 Z2984 124) 126),Z6414,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z504,Z4151,(R Z7604 u64 64),Z504⟩,⟨Z1412,Z4910,Z1412,Z1412⟩,⟨(R Z2236 u108 108),Z5598,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3246,(R Z6730 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3578,Z7059,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4421,(R Z7847 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u24 Z1617 24),Z5095,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2513 113),(R (R Z5971 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z182,Z3765,(R Z7313 u108 108),Z182⟩,⟨(R u93 Z1083 93),(R Z4619 u102 102),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1840,(R Z5341 u20 20),Z1840,Z1840⟩,⟨Z2734,(R (R Z6234 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u24 Z356 24),Z4050,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u24 Z356 24)⟩,⟨Z1328,Z4813,Z1328,Z1328⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R Z5474 u102 102),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z3025,(R Z6530 u64 64),Z3025,Z3025⟩⟩,⟨⟨Z528,(R Z4254 u20 20),(R Z7705 u108 108),Z528⟩,⟨(R u124 Z1448 124),(R Z4951 u20 20),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2264,Z5637,Z2264,Z2264⟩,⟨(R u124 Z3309 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7088 u108 108),(R u65 Z64 65)⟩,⟨Z928,Z4468,Z928,Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5121,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z6034,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3856,(R Z7379 u108 108),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),Z4706,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5375 u20 20),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z6298 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4078,(R (R Z7476 u16 16) u80 80),(R (R Z404 u80 80) u88 88)⟩,⟨Z1356,Z4838,Z1356,Z1356⟩,⟨Z2150,Z5516,Z2150,Z2150⟩,⟨(R u124 Z3082 124),Z6578,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z565,(R Z4288 u20 20),(R Z7747 u64 64),Z565⟩,⟨(R u29 Z1476 29),Z4974,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2326 109),(R Z5675 u102 102),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3355,Z6842,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R (R Z7188 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z971,Z4516,Z971,Z971⟩,⟨(R u39 Z1770 39),(R Z5148 u102 102),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),(R Z6098 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3978,(R (R Z7415 u16 16) u80 80),Z270⟩,⟨(R Z1197 u88 88),(R Z4752 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1948,Z5420,Z1948,Z1948⟩,⟨(R u113 Z2921 113),(R (R Z6343 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z475,Z4120,(R Z7532 u108 108),Z475⟩,⟨Z1393,Z4863,Z1393,Z1393⟩,⟨Z2187,(R Z5552 u102 102),Z2187,Z2187⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6646 u108 108),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z605,Z4330,Z7774,Z605⟩,⟨(R u29 Z1503 29),Z5002,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z5732,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3451,(R Z6866 u108 108),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,(R (R Z6943 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z721 u80 80),Z4381,(R Z7814 u64 64),(R Z721 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5077 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2497 49),Z5856,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3737,(R Z7265 u108 108),(R Z166 u20 20)⟩,⟨(R Z1037 u88 88),Z4566,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1827,(R Z5321 u20 20),Z1827,Z1827⟩,⟨(R u124 Z2663 124),(R (R Z6174 u16 16) u80 80),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u39 Z316 39),Z4023,(R (R Z7448 u16 16) u80 80),(R u39 Z316 39)⟩,⟨(R u93 Z1287 93),(R Z4793 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2039 39),Z5449,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u124 Z2988 124),Z6430,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z508,Z4162,(R Z7614 u108 108),Z508⟩,⟨Z1419,Z4916,Z1419,Z1419⟩,⟨(R Z2240 u108 108),Z5603,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3260 u125 125),Z6756,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7068 u16 16) u80 80),(R u1 Z36 1)⟩,⟨(R Z905 u20 20),Z4431,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1655 u80 80),Z5102,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2517 113),Z5990,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3794,Z7345,Z186⟩,⟨Z1101,Z4652,Z1101,Z1101⟩,⟨Z1850,(R Z5352 u20 20),Z1850,Z1850⟩,⟨(R u126 Z2778 126),Z6254,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4060 u20 20),(R (R Z7464 u16 16) u80 80),(R u24 Z363 24)⟩,⟨Z1341,(R Z4817 u102 102),Z1341,Z1341⟩,⟨Z2083,Z5488,Z2083,Z2083⟩,⟨(R u124 Z3030 124),Z6539,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z542,(R Z4262 u20 20),(R (R Z7717 u64 64) u108 108),Z542⟩,⟨(R u124 Z1452 124),Z4955,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2299 45),Z5653,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3320,(R (R Z6789 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R Z7138 u108 108),(R u65 Z68 65)⟩,⟨Z932,Z4475,Z932,Z932⟩,⟨Z1730,Z5128,Z1730,Z1730⟩,⟨(R u113 Z2551 113),Z6046,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3868,(R (R Z7400 u16 16) u80 80),(R u65 Z239 65)⟩,⟨(R u24 Z1152 24),(R Z4735 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5383 u20 20) u102 102),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2841 56),(R (R Z6311 u16 16) u80 80),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z429 u13 13),Z4083,(R (R Z7481 u16 16) u80 80),(R Z429 u13 13)⟩,⟨Z1360,Z4843,Z1360,Z1360⟩,⟨Z2157,(R Z5523 u102 102),Z2157,Z2157⟩,⟨(R u124 Z3089 124),Z6594,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z573,(R Z4295 u20 20),(R Z7751 u108 108),Z573⟩,⟨(R u93 Z1486 93),Z4981,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2331 45),Z5693,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3370,Z6848,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3707,(R (R Z7193 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z983,Z4526,Z983,Z983⟩,⟨Z1801,Z5156,Z1801,Z1801⟩,⟨(R u49 Z2590 49),(R (R Z6111 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z284,Z3991,(R (R Z7421 u16 16) u80 80),Z284⟩,⟨(R u24 Z1203 24),Z4756,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z1984 39),Z5425,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2946,Z6358,Z2946,Z2946⟩⟩,⟨⟨Z488,Z4131,(R Z7548 u108 108),Z488⟩,⟨Z1400,(R Z4871 u102 102),Z1400,Z1400⟩,⟨Z2197,Z5566,Z2197,Z2197⟩,⟨(R u126 Z3202 126),Z6658,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4336 u102 102),(R Z7778 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1527 93),Z5007,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2457 u16 16) u47 47),Z5742,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3456,Z6870,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3547,(R Z6970 u64 64),(R u65 Z23 65)⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),(R Z4386 u102 102),(R Z7824 u108 108),(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),(R Z5083 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2505 49),Z5923,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z174,Z3756,(R (R Z7296 u16 16) u80 80),Z174⟩,⟨(R Z1041 u88 88),Z4588,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1831,(R Z5329 u20 20),Z1831,Z1831⟩,⟨(R Z2677 u120 120),Z6194,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z347 u79 79),Z4028,(R (R (R Z7452 u16 16) u64 64) u80 80),(R Z347 u79 79)⟩,⟨Z1307,Z4800,Z1307,Z1307⟩,⟨(R u56 Z2044 56),Z5457,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2992,(R Z6446 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z512,Z4167,Z7628,Z512⟩,⟨Z1440,(R Z4939 u20 20),Z1440,Z1440⟩,⟨Z2246,Z5611,Z2246,Z2246⟩,⟨(R u126 Z3293 126),Z6768,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R (R Z7073 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z920,Z4442,Z920,Z920⟩,⟨Z1659,Z5108,Z1659,Z1659⟩,⟨Z2522,Z6006,Z2522,Z2522⟩⟩,⟨⟨Z190,Z3826,(R Z7361 u64 64),Z190⟩,⟨(R u24 Z1111 24),Z4670,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1857,(R Z5362 u20 20),Z1857,Z1857⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6266 u108 108),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u24 Z372 24),Z4066,(R (R (R Z7468 u16 16) u80 80) u108 108),(R u24 Z372 24)⟩,⟨Z1347,Z4825,Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5498,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3034 124),Z6550,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z554,(R Z4271 u20 20),Z7735,Z554⟩,⟨Z1456,Z4961,Z1456,Z1456⟩,⟨(R u109 Z2314 109),Z5658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3327,(R Z6805 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z87,Z3651,(R Z7153 u108 108),Z87⟩,⟨(R Z957 u20 20),Z4488,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1753,Z5133,Z1753,Z1753⟩,⟨(R u113 Z2555 113),Z6066,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3882,(R (R Z7405 u16 16) u80 80),Z256⟩,⟨Z1161,Z4739,Z1161,Z1161⟩,⟨Z1936,(R Z5397 u20 20),Z1936,Z1936⟩,⟨(R u56 (R u24 Z2847 24) 56),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4095,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1370,(R Z4850 u102 102),Z1370,Z1370⟩,⟨Z2161,Z5532,Z2161,Z2161⟩,⟨(R u124 (R Z3099 u108 108) 124),Z6610,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z580,Z4314,(R Z7758 u64 64),Z580⟩,⟨(R u93 Z1491 93),Z4990,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z5710,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3410,Z6852,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3715,(R (R Z7197 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z988,Z4531,Z988,Z988⟩,⟨(R Z1814 u103 103),(R Z5164 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2604 113),Z6130,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,Z3998,(R (R Z7436 u16 16) u80 80),Z294⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4761,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R u39 Z1998 39) u47 47),Z5432,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R Z2970 u60 60),Z6378,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z496,Z4136,Z7553,Z496⟩,⟨Z1404,Z4889,Z1404,Z1404⟩,⟨Z2204,Z5576,Z2204,Z2204⟩,⟨(R u126 (R Z3208 u125 125) 126),Z6678,(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4346,Z7785,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1531 93),(R Z5022 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2469,Z5768,Z2469,Z2469⟩,⟨Z3463,(R (R Z6886 u16 16) u80 80),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R (R Z6935 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R (R Z694 u13 13) u16 16),Z4367,(R Z7795 u64 64),(R (R Z694 u13 13) u16 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5037,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z5797 u102 102),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),Z3722,Z7248,(R u65 Z130 65)⟩,⟨Z1024,Z4550,Z1024,Z1024⟩,⟨Z1820,Z5186,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6146,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z299 u102 102),Z4010,(R (R Z7441 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z4785 u20 20),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨(R u39 Z2031 39),Z5438,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 Z2978 126),Z6394,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z501,Z4143,Z7595,Z501⟩,⟨Z1409,Z4907,Z1409,Z1409⟩,⟨(R Z2212 u47 47),Z5592,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z6706 u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3572,(R Z7030 u64 64),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4403,(R Z7836 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1594 93),Z5091,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2510 113),Z5962,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3762,(R (R Z7305 u16 16) u80 80),Z179⟩,⟨(R u93 Z1076 93),(R Z4603 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R Z5335 u20 20),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z6214,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4046,(R (R Z7457 u16 16) u80 80),(R (R Z352 u79 79) u103 103)⟩,⟨Z1322,Z4807,Z1322,Z1322⟩,⟨Z2074,Z5466,Z2074,Z2074⟩,⟨(R Z3020 u60 60),(R Z6506 u108 108),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z522,Z4186,(R Z7696 u64 64),Z522⟩,⟨Z1445,(R Z4945 u20 20),Z1445,Z1445⟩,⟨Z2255,(R Z5624 u102 102),Z2255,Z2255⟩,⟨(R u126 (R u124 Z3302 124) 126),(R (R Z6779 u16 16) u80 80),(R u126 (R u124 Z3302 124) 126),(R u126 (R u124 Z3302 124) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7079 u16 16) u80 80),(R u1 Z45 1)⟩,⟨Z925,Z4451,Z925,Z925⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5117,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6026 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3852,(R Z7370 u108 108),(R u1 Z195 1)⟩,⟨(R Z1142 u88 88),Z4690,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1867,(R Z5368 u20 20),Z1867,Z1867⟩,⟨Z2831,(R Z6290 u64 64),Z2831,Z2831⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4074,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R (R Z400 u80 80) u88 88)⟩,⟨Z1353,Z4832,Z1353,Z1353⟩,⟨Z2136,(R Z5512 u102 102),Z2136,Z2136⟩,⟨Z3051,(R Z6567 u64 64),Z3051,Z3051⟩⟩,⟨⟨Z562,(R (R Z4280 u20 20) u102 102),(R Z7740 u64 64),Z562⟩,⟨(R u29 Z1468 29),(R Z4970 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2321 109),Z5671,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,Z6839,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z7177,(R u1 Z92 1)⟩,⟨Z968,Z4511,Z968,Z968⟩,⟨Z1762,Z5142,Z1762,Z1762⟩,⟨(R u49 Z2576 49),Z6086,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3970,(R (R (R Z7410 u16 16) u64 64) u80 80),Z265⟩,⟨Z1193,Z4745,Z1193,Z1193⟩,⟨Z1945,(R Z5411 u20 20),Z1945,Z1945⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (R Z6338 u16 16) u80 80),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z466,Z4103,(R Z7524 u108 108),Z466⟩,⟨Z1383,(R Z4859 u102 102),Z1383,Z1383⟩,⟨(R Z2184 u108 108),Z5541,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z6630 u108 108),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z593,Z4322,(R Z7767 u64 64),Z593⟩,⟨Z1500,Z4996,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R Z5719 u102 102),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3430,(R Z6863 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R (R Z6940 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R Z718 u80 80),Z4378,(R (R Z7802 u64 64) u108 108),(R Z718 u80 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5050,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u49 Z2493 49),(R Z5810 u102 102),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z163,Z3730,(R Z7258 u108 108),Z163⟩,⟨Z1031,(R Z4556 u102 102),Z1031,Z1031⟩,⟨Z1824,(R Z5317 u20 20),Z1824,Z1824⟩,⟨Z2628,Z6158,Z2628,Z2628⟩⟩,⟨⟨(R u39 Z310 39),(R Z4015 u102 102),(R (R Z7445 u16 16) u80 80),(R u39 Z310 39)⟩,⟨(R u29 Z1267 29),(R Z4789 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u39 Z2035 39),(R Z5445 u102 102),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z6418,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z505,Z4152,(R Z7605 u108 108),Z505⟩,⟨Z1413,Z4911,Z1413,Z1413⟩,⟨(R Z2237 u108 108),(R Z5599 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3255,(R (R Z6733 u16 16) u80 80),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3581,(R Z7061 u108 108),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4422,(R Z7851 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5096,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z5974,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z183,Z3767,Z7318,Z183⟩,⟨Z1091,(R Z4620 u102 102),Z1091,Z1091⟩,⟨Z1845,(R (R Z5343 u20 20) u102 102),Z1845,Z1845⟩,⟨(R u56 Z2746 56),(R (R Z6235 u16 16) u80 80),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z357,Z4051,(R (R (R Z7461 u16 16) u80 80) u108 108),Z357⟩,⟨Z1330,Z4814,Z1330,Z1330⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5475 u102 102),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 Z3026 124),Z6534,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4256 u20 20),(R Z7713 u108 108),(R u15 Z531 15)⟩,⟨(R u124 Z1449 124),Z4952,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R Z2266 u60 60),Z5638,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3317,(R (R Z6785 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7091,(R u65 Z65 65)⟩,⟨Z929,Z4470,Z929,Z929⟩,⟨Z1712,Z5122,Z1712,Z1712⟩,⟨(R u49 Z2532 49),Z6035,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3857,(R (R Z7382 u64 64) u108 108),(R u65 Z226 65)⟩,⟨Z1146,Z4707,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5376 u20 20),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z6306 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4079,(R (R Z7477 u16 16) u80 80),(R (R Z405 u80 80) u88 88)⟩,⟨Z1357,Z4839,Z1357,Z1357⟩,⟨Z2151,Z5520,Z2151,Z2151⟩,⟨(R u124 Z3083 124),Z6582,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z567,(R Z4290 u20 20),(R Z7748 u108 108),Z567⟩,⟨(R u29 (R Z1483 u13 13) 29),Z4978,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5679 u102 102),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3357,Z6843,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R (R Z7189 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z972,(R Z4518 u102 102),Z972,Z972⟩,⟨Z1789,Z5150,Z1789,Z1789⟩,⟨(R u49 Z2587 49),Z6102,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z275,Z3980,(R (R (R Z7416 u16 16) u80 80) u108 108),Z275⟩,⟨(R Z1198 u88 88),Z4753,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1949,Z5421,Z1949,Z1949⟩,⟨(R u113 Z2928 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z478,(R Z4126 u20 20),Z7537,Z478⟩,⟨Z1394,Z4867,Z1394,Z1394⟩,⟨(R Z2188 u108 108),(R Z5553 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z3195 126),(R (R Z6650 u64 64) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z612 u80 80),Z4332,(R Z7775 u64 64),(R Z612 u80 80)⟩,⟨(R u29 Z1505 29),(R Z5003 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),Z5733,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3452,(R Z6867 u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R (R Z6944 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z722,Z4382,(R Z7816 u64 64),Z722⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5078 u20 20),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2498 49),Z5875,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3738,(R Z7272 u108 108),(R Z167 u20 20)⟩,⟨(R Z1038 u88 88),Z4568,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1828,(R Z5322 u20 20),Z1828,Z1828⟩,⟨(R u124 Z2668 124),Z6178,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4024,(R (R Z7449 u16 16) u80 80),(R u39 (R u15 Z320 15) 39)⟩,⟨(R u93 Z1292 93),(R Z4794 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u56 (R u39 Z2040 39) 56),Z5453,(R u56 (R u39 Z2040 39) 56),(R u56 (R u39 Z2040 39) 56)⟩,⟨(R u126 Z2989 126),Z6434,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z509,Z4163,(R Z7615 u108 108),Z509⟩,⟨Z1425,Z4920,Z1425,Z1425⟩,⟨Z2241,Z5607,Z2241,Z2241⟩,⟨(R Z3261 u125 125),(R Z6757 u108 108),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R Z7069 u16 16) u80 80),(R u1 Z37 1)⟩,⟨(R Z906 u20 20),(R Z4434 u102 102),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5103,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z5994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z187,Z3797,(R Z7346 u108 108),Z187⟩,⟨(R u24 Z1106 24),Z4654,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1851,(R Z5353 u20 20),Z1851,Z1851⟩,⟨(R (R Z2783 u102 102) u120 120),Z6255,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),Z4062,(R (R Z7465 u16 16) u80 80),(R u24 Z365 24)⟩,⟨Z1343,Z4819,Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5489,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3031 124),(R Z6542 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z546,(R Z4265 u20 20),(R Z7729 u64 64),Z546⟩,⟨Z1453,(R Z4957 u102 102),Z1453,Z1453⟩,⟨(R u45 Z2306 45),(R Z5654 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3323,(R (R Z6790 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,Z7143,(R u65 Z69 65)⟩,⟨Z933,(R Z4478 u102 102),Z933,Z933⟩,⟨Z1734,(R Z5129 u102 102),Z1734,Z1734⟩,⟨(R u113 Z2552 113),Z6050,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z244,Z3875,(R (R Z7402 u16 16) u80 80),Z244⟩,⟨(R u24 Z1154 24),Z4736,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z1917 109),(R (R Z5384 u20 20) u102 102),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2843 56),(R (R Z6314 u16 16) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4087 u102 102),(R (R Z7484 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1362,Z4844,Z1362,Z1362⟩,⟨Z2158,Z5525,Z2158,Z2158⟩,⟨(R u124 Z3091 124),(R Z6598 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z574,(R Z4296 u20 20),(R Z7752 u108 108),Z574⟩,⟨(R u93 Z1487 93),(R Z4982 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z5697,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3372,(R Z6849 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z984,Z4527,Z984,Z984⟩,⟨Z1811,(R Z5158 u102 102),Z1811,Z1811⟩,⟨(R u49 Z2591 49),Z6114,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z285,Z3992,(R (R (R Z7422 u16 16) u64 64) u80 80),Z285⟩,⟨(R u24 Z1204 24),Z4757,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u39 Z1987 39),Z5426,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6362,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z489,Z4132,(R Z7549 u108 108),Z489⟩,⟨Z1401,(R Z4875 u102 102),Z1401,Z1401⟩,⟨Z2198,Z5567,Z2198,Z2198⟩,⟨(R u126 (R Z3205 u125 125) 126),Z6662,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4341,(R (R Z7781 u64 64) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z5011,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z5746,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3458,(R Z6873 u64 64),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,Z6997,(R u65 Z24 65)⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R Z4387 u102 102),(R (R Z7826 u64 64) u108 108),(R (R u15 (R Z750 u13 13) 15) u47 47)⟩,⟨(R u93 Z1581 93),(R Z5087 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2506 113),Z5935,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z175,Z3758,(R (R Z7298 u16 16) u80 80),Z175⟩,⟨Z1042,(R Z4594 u102 102),Z1042,Z1042⟩,⟨Z1832,(R Z5330 u20 20),Z1832,Z1832⟩,⟨Z2681,Z6198,Z2681,Z2681⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4030,(R (R Z7453 u16 16) u80 80),(R (R Z348 u79 79) u103 103)⟩,⟨Z1309,Z4801,Z1309,Z1309⟩,⟨Z2045,Z5458,Z2045,Z2045⟩,⟨Z2999,Z6494,Z2999,Z2999⟩⟩,⟨⟨(R u15 Z513 15),Z4168,(R Z7629 u64 64),(R u15 Z513 15)⟩,⟨Z1441,(R Z4940 u20 20),Z1441,Z1441⟩,⟨Z2247,Z5616,Z2247,Z2247⟩,⟨(R u126 Z3294 126),Z6770,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R (R Z7074 u16 16) u80 80),(R u1 Z41 1)⟩,⟨Z921,Z4444,Z921,Z921⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5109,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2523 49),Z6010,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z191,Z3829,Z7362,Z191⟩,⟨Z1114,Z4671,Z1114,Z1114⟩,⟨Z1860,(R Z5363 u20 20),Z1860,Z1860⟩,⟨(R u56 Z2796 56),Z6270,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z380,Z4068,(R (R (R Z7469 u16 16) u80 80) u108 108),Z380⟩,⟨Z1348,Z4827,Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z5502,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3035 124),Z6554,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z558,(R Z4272 u20 20),Z7736,Z558⟩,⟨(R u124 Z1457 124),Z4965,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2315 109),Z5662,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3328,(R Z6817 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3653,(R Z7156 u108 108),Z88⟩,⟨(R Z958 u20 20),Z4492,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1758,Z5137,Z1758,Z1758⟩,⟨(R u113 Z2556 113),Z6070,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z259,Z3883,(R (R Z7406 u16 16) u80 80),Z259⟩,⟨Z1167,Z4740,Z1167,Z1167⟩,⟨Z1937,(R Z5398 u20 20),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2850 24) 56),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4096,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1374,Z4852,Z1374,Z1374⟩,⟨Z2162,(R Z5533 u102 102),Z2162,Z2162⟩,⟨(R u124 Z3100 124),Z6614,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z581,Z4316,Z7759,Z581⟩,⟨(R u93 Z1493 93),Z4991,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2356 109),Z5711,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,(R Z6855 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3716,(R (R Z7198 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z1017,Z4532,Z1017,Z1017⟩,⟨Z1815,Z5172,Z1815,Z1815⟩,⟨(R u113 Z2605 113),Z6134,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4004,(R (R (R Z7437 u16 16) u80 80) u108 108),(R Z295 u102 102)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z4762,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R u39 Z1999 39) u47 47),Z5433,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2971 u62 62),Z6382,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z497,Z4138,(R Z7581 u108 108),Z497⟩,⟨Z1405,Z4893,Z1405,Z1405⟩,⟨Z2205,Z5580,Z2205,Z2205⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6690,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4350,(R Z7786 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1532 93),(R Z5023 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2475,Z5773,Z2475,Z2475⟩,⟨Z3464,(R Z6900 u64 64),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3491,(R (R Z6937 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R (R Z695 u13 13) u16 16),Z4368,(R Z7797 u108 108),(R (R Z695 u13 13) u16 16)⟩,⟨Z1553,Z5041,Z1553,Z1553⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z5801 u102 102),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z139,Z3724,(R Z7250 u108 108),Z139⟩,⟨Z1025,Z4551,Z1025,Z1025⟩,⟨Z1821,(R Z5313 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6150,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z4012,(R (R Z7442 u16 16) u80 80),Z300⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z4786 u20 20),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u39 Z2032 39),Z5442,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 Z2979 126),(R Z6398 u64 64),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z502,Z4146,(R Z7596 u64 64),Z502⟩,⟨Z1410,Z4908,Z1410,Z1410⟩,⟨(R Z2215 u47 47),Z5593,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3237 u47 47),(R Z6710 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3574,(R Z7035 u64 64),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4418,(R Z7839 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1604 u79 79),Z5092,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2511 113),Z5966,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z180,Z3763,(R (R (R Z7306 u16 16) u64 64) u80 80),Z180⟩,⟨(R u93 Z1077 93),(R Z4604 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z5339 u20 20),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z6218,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z353,Z4047,(R (R Z7458 u16 16) u80 80),Z353⟩,⟨Z1323,Z4808,Z1323,Z1323⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),Z5467,(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R Z3021 u60 60),Z6518,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u15 Z524 15),Z4187,(R Z7698 u108 108),(R u15 Z524 15)⟩,⟨(R u124 Z1446 124),(R Z4946 u20 20),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2257,Z5632,Z2257,Z2257⟩,⟨(R u126 (R u124 Z3303 124) 126),(R (R Z6782 u16 16) u80 80),(R u126 (R u124 Z3303 124) 126),(R u126 (R u124 Z3303 124) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R (R Z7080 u16 16) u80 80),(R u65 Z62 65)⟩,⟨Z926,Z4452,Z926,Z926⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5118 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6027 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3854,Z7375,(R u1 Z207 1)⟩,⟨(R Z1143 u88 88),Z4691,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5372 u20 20),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z6294 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4075,(R (R Z7474 u16 16) u80 80),(R Z402 u88 88)⟩,⟨Z1354,Z4833,Z1354,Z1354⟩,⟨Z2138,Z5514,Z2138,Z2138⟩,⟨(R u124 Z3079 124),Z6570,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4286 u20 20),(R Z7741 u108 108),(R Z563 u79 79)⟩,⟨(R u29 Z1469 29),Z4972,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),(R Z5673 u102 102),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3351,Z6840,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3677,Z7180,(R u1 Z99 1)⟩,⟨Z969,Z4512,Z969,Z969⟩,⟨(R Z1763 u102 102),Z5143,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2577 49),Z6090,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3974,(R (R Z7412 u16 16) u80 80),Z267⟩,⟨(R Z1195 u88 88),Z4746,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1946,Z5418,Z1946,Z1946⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z6339 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z471,Z4104,Z7527,Z471⟩,⟨Z1386,Z4861,Z1386,Z1386⟩,⟨(R Z2185 u108 108),Z5546,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6638 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z594,Z4326,(R Z7769 u108 108),Z594⟩,⟨(R u29 Z1501 29),Z4997,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z5720 u102 102),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3434,(R Z6864 u108 108),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3498,(R (R Z6941 u16 16) u80 80),(R u1 Z16 1)⟩,⟨(R Z719 u80 80),Z4379,(R Z7807 u64 64),(R Z719 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5073 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2494 49),Z5842,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3733,Z7259,(R Z164 u20 20)⟩,⟨Z1035,Z4562,Z1035,Z1035⟩,⟨Z1825,(R (R Z5318 u20 20) u102 102),Z1825,Z1825⟩,⟨(R (R Z2652 u20 20) u60 60),Z6162,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4016 u102 102),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u15 Z314 15)⟩,⟨(R u93 Z1281 93),(R (R Z4790 u20 20) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5447,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R u124 Z2986 124),(R Z6422 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z506,(R Z4155 u102 102),(R Z7611 u64 64),Z506⟩,⟨Z1414,(R Z4912 u102 102),Z1414,Z1414⟩,⟨(R Z2238 u108 108),Z5601,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3258 u125 125),Z6748,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,Z7066,(R u65 Z34 65)⟩,⟨Z883,Z4426,Z883,Z883⟩,⟨(R (R Z1653 u80 80) u88 88),Z5097,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z5978,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z184,Z3774,Z7322,Z184⟩,⟨Z1095,Z4650,Z1095,Z1095⟩,⟨Z1847,(R Z5347 u20 20),Z1847,Z1847⟩,⟨(R u56 Z2750 56),Z6238,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4052,(R (R Z7462 u16 16) u80 80),(R u24 Z359 24)⟩,⟨Z1335,Z4815,Z1335,Z1335⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5476 u102 102),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z3028 124),Z6535,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z536,(R Z4258 u20 20),(R Z7714 u108 108),Z536⟩,⟨Z1450,Z4953,Z1450,Z1450⟩,⟨(R Z2268 u60 60),Z5642,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3318,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7133,(R u65 Z66 65)⟩,⟨Z930,Z4471,Z930,Z930⟩,⟨Z1723,Z5126,Z1723,Z1723⟩,⟨(R u113 Z2549 113),Z6038,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,Z7386,(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),Z4708,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5377 u20 20),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6307 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z406,Z4080,(R (R (R Z7478 u16 16) u64 64) u80 80),Z406⟩,⟨Z1358,(R Z4840 u102 102),Z1358,Z1358⟩,⟨Z2152,Z5521,Z2152,Z2152⟩,⟨(R u124 Z3085 124),Z6586,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z568,(R Z4292 u20 20),(R Z7749 u108 108),Z568⟩,⟨(R u93 Z1484 93),Z4979,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z5688,Z2329,Z2329⟩,⟨Z3359,Z6844,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3684,(R (R Z7191 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z979,(R Z4519 u102 102),Z979,Z979⟩,⟨Z1799,Z5151,Z1799,Z1799⟩,⟨(R u49 Z2588 49),Z6106,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,(R Z3988 u20 20),(R (R Z7419 u16 16) u80 80),Z276⟩,⟨(R Z1199 u88 88),Z4754,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1950,(R Z5422 u102 102),Z1950,Z1950⟩,⟨(R u113 Z2934 113),(R (R (R Z6347 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z483,(R Z4128 u20 20),(R Z7538 u64 64),Z483⟩,⟨Z1395,(R Z4869 u102 102),Z1395,Z1395⟩,⟨Z2189,(R Z5554 u102 102),Z2189,Z2189⟩,⟨(R u126 Z3198 126),(R (R Z6651 u64 64) u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4334 u102 102),(R Z7776 u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1506 29),Z5005,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z5737,Z2435,Z2435⟩,⟨Z3454,(R (R Z6868 u64 64) u108 108),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47),Z4383,(R Z7818 u108 108),(R (R (R u15 (R Z746 u13 13) 15) u16 16) u47 47)⟩,⟨(R u29 Z1568 29),(R (R Z5079 u20 20) u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2499 49),Z5879,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z172,Z3739,(R (R Z7277 u64 64) u108 108),Z172⟩,⟨Z1039,Z4572,Z1039,Z1039⟩,⟨Z1829,(R Z5326 u20 20),Z1829,Z1829⟩,⟨(R u124 Z2669 124),Z6182,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z329,Z4026,(R (R Z7450 u16 16) u80 80),Z329⟩,⟨(R u93 Z1293 93),(R Z4798 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,Z5454,Z2041,Z2041⟩,⟨(R u126 Z2990 126),Z6438,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z510,Z4164,(R Z7616 u108 108),Z510⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z4937 u20 20),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2243,(R Z5608 u102 102),Z2243,Z2243⟩,⟨(R Z3263 u125 125),(R Z6763 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3594,(R (R Z7071 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z907 u20 20),(R Z4435 u102 102),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z5104,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2519 113),Z5998,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z188,Z3799,(R Z7352 u64 64),Z188⟩,⟨(R u24 Z1107 24),Z4655,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1854,(R Z5357 u20 20),Z1854,Z1854⟩,⟨Z2787,Z6258,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4064,(R (R Z7466 u16 16) u80 80),Z366⟩,⟨Z1344,Z4820,Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z5493,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u124 Z3032 124),(R Z6543 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z547,(R Z4266 u20 20),Z7733,Z547⟩,⟨(R u124 Z1454 124),Z4959,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),Z5656,(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3324,(R (R Z6791 u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3647,(R Z7144 u64 64),(R u65 Z70 65)⟩,⟨Z934,(R Z4479 u102 102),Z934,Z934⟩,⟨Z1735,Z5131,Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6058,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z247,Z3880,(R (R Z7403 u16 16) u80 80),Z247⟩,⟨(R u24 Z1155 24),Z4737,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z5385 u20 20) u102 102),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z6315 u16 16) u80 80),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4088 u102 102),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1368,Z4848,Z1368,Z1368⟩,⟨Z2159,Z5527,Z2159,Z2159⟩,⟨(R u124 Z3093 124),(R Z6602 u108 108),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z575,(R Z4310 u20 20),(R (R Z7753 u64 64) u108 108),Z575⟩,⟨(R u93 Z1489 93),Z4985,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2334 45),Z5701,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3373,Z6850,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z117 65)⟩,⟨Z985,Z4528,Z985,Z985⟩,⟨(R Z1812 u103 103),(R Z5159 u102 102),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2602 113),Z6118,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z287,Z3994,(R (R Z7434 u16 16) u80 80),Z287⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4758,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u39 Z1990 39),Z5430,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z6366,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z491,Z4134,(R Z7550 u108 108),Z491⟩,⟨Z1402,Z4884,Z1402,Z1402⟩,⟨Z2199,Z5571,Z2199,Z2199⟩,⟨(R u126 (R Z3206 u125 125) 126),Z6666,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4342,Z7782,(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1529 93),Z5014,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z5754 u102 102),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3460,(R Z6882 u64 64),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R Z7008 u64 64),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4388 u102 102),(R Z7828 u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1583 93),Z5088,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2507 113),Z5939,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z176,Z3759,(R (R Z7299 u16 16) u80 80),Z176⟩,⟨(R u29 Z1044 29),(R Z4595 u102 102),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z5331 u20 20) u102 102),Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z6202,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4031,(R (R (R Z7454 u16 16) u80 80) u108 108),(R Z349 u103 103)⟩,⟨Z1310,Z4802,Z1310,Z1310⟩,⟨(R u56 Z2046 56),Z5459,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3011,Z6495,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z517 15),Z4170,Z7688,(R u15 Z517 15)⟩,⟨Z1442,(R Z4941 u20 20),Z1442,Z1442⟩,⟨Z2249,(R Z5618 u102 102),Z2249,Z2249⟩,⟨(R u124 Z3296 124),Z6771,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3615,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u1 Z42 1)⟩,⟨Z922,Z4446,Z922,Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5110,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),Z6014,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z192,Z3830,(R Z7363 u108 108),Z192⟩,⟨Z1128,Z4672,Z1128,Z1128⟩,⟨Z1863,(R (R Z5364 u20 20) u102 102),Z1863,Z1863⟩,⟨(R u56 (R u39 Z2797 39) 56),Z6278,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨Z383,Z4070,(R (R (R Z7470 u16 16) u80 80) u108 108),Z383⟩,⟨Z1349,Z4828,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5509,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3037,Z6558,Z3037,Z3037⟩⟩,⟨⟨(R Z559 u79 79),(R Z4276 u20 20),Z7737,(R Z559 u79 79)⟩,⟨(R u124 Z1458 124),Z4966,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2317 109),(R Z5663 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3333,Z6830,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,(R (R Z7157 u64 64) u108 108),(R u1 Z89 1)⟩,⟨(R Z959 u20 20),Z4495,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1759 u102 102),Z5138,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2557 113),(R Z6074 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3884,(R (R Z7407 u16 16) u80 80),Z261⟩,⟨Z1186,Z4741,Z1186,Z1186⟩,⟨Z1940,(R Z5402 u20 20),Z1940,Z1940⟩,⟨(R u56 Z2852 56),(R (R Z6326 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z455,Z4098,(R Z7494 u108 108),Z455⟩,⟨Z1377,Z4853,Z1377,Z1377⟩,⟨Z2170,Z5535,Z2170,Z2170⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6618,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z585,Z4317,(R Z7762 u64 64),Z585⟩,⟨(R u93 Z1494 93),Z4992,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5712,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3417,(R Z6856 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3718,(R (R Z7199 u16 16) u80 80),(R u65 Z127 65)⟩,⟨Z1018,Z4534,Z1018,Z1018⟩,⟨(R Z1817 u103 103),Z5173,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2612 113),Z6138,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4006,(R (R Z7438 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R u24 Z1215 24),Z4763,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z5434 u102 102),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R (R Z2972 u60 60) u62 62),Z6386,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z498,Z4139,Z7588,Z498⟩,⟨Z1406,Z4897,Z1406,Z1406⟩,⟨Z2209,Z5587,Z2209,Z2209⟩,⟨Z3211,Z6694,Z3211,Z3211⟩⟩,⟨⟨Z671,Z4351,Z7787,Z671⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5024 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R Z2482 u108 108),Z5778,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3465,(R (R Z6902 u16 16) u80 80),Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38293 ok38293)
