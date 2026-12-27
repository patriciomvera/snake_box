import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31168 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878288799225069596) (lf 118758262046756) (lf 57349)) (node (lf 8486322021408760414342) (lf 783712102304301084) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1679437) (lf 9371864819434403758126) (lf 1679437) (lf 1679437)) (node (lf 1990771) (lf 90170355744804) (lf 1990771) (lf 1990771))) (node (node (lf 1122313) (lf 918841537642201128) (lf 130856380121168) (lf 1122313)) (node (lf 11215908654132681343016) (lf 7084324430306089467934) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330671253) (lf 7896161326730020814902) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056435) (lf 108862053679174) (lf 2056435) (lf 2056435))) (node (node (lf 3422740499) (lf 1135006070465912884) (lf 3422740499) (lf 3422740499)) (node (lf 1564843) (lf 7895990182247599030312) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 138552693194836) (lf 14832738461) (lf 14832738461)) (node (lf 3440925) (lf 74772159791112) (lf 3440925) (lf 3440925))) (node (node (lf 1279038238836817932) (lf 139646433083459) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1728707) (lf 7822230229749414133804) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 698139315632504846) (lf 7449927719) (lf 7449927719)) (node (lf 3178833) (lf 1153052356020912142) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1204363) (lf 878307490923020316) (lf 1153056755543883812) (lf 1204363)) (node (lf 11342749833) (lf 100066027552796) (lf 11342749833) (lf 11342749833)) (node (lf 1062970472097464516) (lf 819754093462863924) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139104664576213) (lf 1130511269750145062) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 24740957888523) (lf 918841537910636588) (lf 24740957888523) (lf 24740957888523)) (node (lf 99517816152213) (lf 7896017198347805163550) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540295949585793046) (lf 112163071557696) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 14093884496544902529086) (lf 14496522320) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 29139004465157) (lf 1144014371850010678) (lf 29139004465157) (lf 29139004465157)) (node (lf 8389107765) (lf 9297978760649094119464) (lf 8389107765) (lf 8389107765)) (node (lf 17248821471) (lf 698140414741495816) (lf 17248821471) (lf 17248821471)) (node (lf 3211559) (lf 6125057699778824273932) (lf 3211559) (lf 3211559))) (node (node (lf 1843359) (lf 15033983072) (lf 1843359) (lf 1843359)) (node (lf 125907840311429) (lf 7527172396562072010796) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876169) (lf 1071941932995690510) (lf 1876169) (lf 1876169)) (node (lf 3440987) (lf 118757188304916) (lf 3440987) (lf 3440987)))) (node (node (node (lf 10000343173) (lf 774706001822973982) (lf 118760409694256) (lf 10000343173)) (node (lf 59926672416781) (lf 7896125283639350624284) (lf 59926672416781) (lf 59926672416781)) (node (lf 12322920480632667160590) (lf 112162266251316) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 69826975031351) (lf 138001863180336) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 13758603405) (lf 900815593925050414) (lf 13758603405) (lf 13758603405)) (node (lf 65424633159703) (lf 7896071241543333707806) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 138551351017536) (lf 15101272279) (lf 15101272279)) (node (lf 1157564759124213952) (lf 17181638779) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 2080563207) (lf 1144021520621748288) (lf 2080563207) (lf 2080563207)) (node (lf 4362592303) (lf 8265060171711282511912) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 118757658787848) (lf 1876163) (lf 1876163)) (node (lf 3178809) (lf 8707754992490189996044) (lf 3178809) (lf 3178809))) (node (node (lf 88255274414894044227608610) (lf 711654508266242076) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 118210990497927) (lf 9371909854331165917228) (lf 118210990497927) (lf 118210990497927)) (node (lf 68726792429613) (lf 137998642053140) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195245) (lf 1153056754470141972) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764852231) (lf 1008893184392585246) (lf 118760409792580) (lf 4764852231)) (node (lf 61026184060943) (lf 9371954881531346681884) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 138550545711156) (lf 14430134419) (lf 14430134419)) (node (lf 9372058511608756486326) (lf 891820488761327684) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10671480971) (lf 900818892459933748) (lf 10671480971) (lf 10671480971)) (node (lf 532533) (lf 138549069316126) (lf 532533) (lf 532533)) (node (lf 2056415) (lf 7896161338824648720460) (lf 2056415) (lf 2056415)) (node (lf 3178761) (lf 972855593964519432) (lf 3178761) (lf 3178761))) (node (node (lf 963870385950048390) (lf 963882476215304259) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12819226783) (lf 139649252048936) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 1130494775330652172) (lf 7852564549) (lf 7852564549)) (node (lf 3227973) (lf 1153011674090078222) (lf 3227973) (lf 3227973))) (node (node (lf 1368103) (lf 9297915703657241051164) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 7896026214343152943150) (lf 110514274869385) (lf 110514274869385)) (node (lf 1135037413930401964) (lf 882787994900324374) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3342711) (lf 972886381230080022) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 548871) (lf 878296495806578716) (lf 140748494602276) (lf 548871)) (node (lf 2751782949) (lf 9371729701549977747484) (lf 2751782949) (lf 2751782949)) (node (lf 44535388872717) (lf 1135002771931119662) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 1130512369127571492) (lf 16577896691) (lf 16577896691))) (node (node (lf 13490004103) (lf 13087604776) (lf 1071986461069115472) (lf 13490004103)) (node (lf 92487031301390908245950482) (lf 9371720695450234617886) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9003002018649834406036) (lf 117659958689846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1711436586065756220) (lf 138003206422598) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 14161191059) (lf 1144021519816441908) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 7084360464600666636328) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 9371954913417183887446) (lf 15101321375) (lf 15101321375)) (node (lf 3408159) (lf 1153029265873731592) (lf 3408159) (lf 3408159))) (node (node (lf 14832345229) (lf 14227767363) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 9297969755648862617644) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958119) (lf 1130494775464869902) (lf 1958119) (lf 1958119)) (node (lf 3293523) (lf 675621313334919188) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1597587) (lf 85767142006812) (lf 140748628820006) (lf 1597587)) (node (lf 11745468587) (lf 7527136358968959959068) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 7527136372163099492404) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980549813) (lf 137999850012710) (lf 16980549813) (lf 16980549813))) (node (node (lf 42334217805837) (lf 963864884029186092) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675319574692) (lf 9371756724247253647390) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804653068439) (lf 963875879145553984) (lf 135804653068439) (lf 135804653068439)) (node (lf 9445881521099734106302) (lf 130852286480464) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 117110136283283) (lf 954868685058244672) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953559221) (lf 8265006128515753967656) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 1130494775062216712) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3391789) (lf 9002749775282748817420) (lf 3391789) (lf 3391789))) (node (node (lf 1843393) (lf 16912769148) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 7822338316140471222316) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925227) (lf 698140415546802196) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 882786896194338836) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 810734798842003486) (lf 1062958370958917680) (lf 11074117765)) (node (lf 130304812884133) (lf 9371864809538799108124) (lf 130304812884133) (lf 130304812884133)) (node (lf 53331750395977) (lf 12080234548) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880247) (lf 16844980272) (lf 16577880247) (lf 16577880247))) (node (node (lf 112711552835717) (lf 918841538044854318) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 109961766567966) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 112163608428616) (lf 14564368585) (lf 14564368585)) (node (lf 3219847) (lf 1130537662727225452) (lf 3219847) (lf 3219847))) (node (node (lf 47832447049751) (lf 13423108168) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228309023) (lf 11274928168) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1071941932593037320) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 140746884251660) (lf 3391803) (lf 3391803))) (node (node (lf 99517413531813) (lf 9297870667660967264284) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035937878814244998) (lf 6715425586424339398702) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13429788191944845590572) (lf 1130533258775068692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3162479) (lf 7305649325995941199894) (lf 3162479) (lf 3162479)))) (node (node (node (lf 79187223900077411688054791) (lf 13087522846) (lf 1062968272469459012) (lf 79187223900077411688054791)) (node (lf 91277957943850287122169870) (lf 6346436652957855711262) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 864791189248278582) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105591) (lf 118760409694235) (lf 2105591) (lf 2105591))) (node (node (lf 11745353871) (lf 954862087988478004) (lf 11745353871) (lf 11745353871)) (node (lf 516157) (lf 6641602578033813061672) (lf 516157) (lf 516157)) (node (lf 1728667) (lf 123158993305676) (lf 1728667) (lf 1728667)) (node (lf 3326217) (lf 972858892499451912) (lf 3326217) (lf 3326217))) (node (node (lf 188425) (lf 13691805772) (lf 188425) (lf 188425)) (node (lf 1441187619047702576) (lf 7379481350381815316524) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2007269) (lf 1130511268005314572) (lf 2007269) (lf 2007269)) (node (lf 3211591) (lf 78070694674446) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120682653817520134) (lf 7379472334386467536924) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270277) (lf 864786791201767470) (lf 14564270277) (lf 14564270277)) (node (lf 69826438324271) (lf 1130512368188047382) (lf 69826438324271) (lf 69826438324271)) (node (lf 3375485) (lf 140747555340310) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1138821) (lf 810737553593761820) (lf 1153029267752779812) (lf 1138821)) (node (lf 2751782921) (lf 810733700068573212) (lf 2751782921) (lf 2751782921)) (node (lf 12248998395249496195084) (lf 9298122879135705120814) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007157) (lf 1130533259848810532) (lf 2007157) (lf 2007157))) (node (node (lf 900812293645844612) (lf 878297596391964716) (lf 140753462034542) (lf 900812293645844612)) (node (lf 12282388627) (lf 783713201815928862) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345131196) (lf 1130534361642156102) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 7896017203845363302440) (lf 2056347) (lf 2056347)) (node (lf 1144037465621446814) (lf 139653010145376) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3522847) (lf 1062924286098538504) (lf 3522847) (lf 3522847))) (node (node (lf 1288046537603203086) (lf 1008923970718318659) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 97926681115941660810297348) (lf 9371765739143089799212) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 1130511268139532302) (lf 16577847527) (lf 16577847527)) (node (lf 3424597) (lf 6125057704176870785044) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 963877533110681628) (lf 1153030367398641702) (lf 1409359877)) (node (lf 15772016811) (lf 105563585773596) (lf 15772016811) (lf 15772016811)) (node (lf 44535523106831) (lf 900818886755680308) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104664461525) (lf 1130533259983028262) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 9887797121271134789636) (lf 11544059948) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1098981675319459988) (lf 819741998834958366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798002144061571222) (lf 7896161332227578953792) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249067261) (lf 17181925456) (lf 17249067261) (lf 17249067261))) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 900812289685913640) (lf 12685058221) (lf 12685058221)) (node (lf 827427) (lf 882790748243132424) (lf 827427) (lf 827427)) (node (lf 3178801) (lf 76971183046668) (lf 3178801) (lf 3178801))) (node (node (lf 352291) (lf 17046683715) (lf 352291) (lf 352291)) (node (lf 56630687948871) (lf 954857684640317484) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906726091) (lf 1130493676355878932) (lf 15906726091) (lf 15906726091)) (node (lf 3473761) (lf 972886381095862292) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221798021) (lf 864777994370547742) (lf 130849266335792) (lf 13221798021)) (node (lf 1062944631225090188) (lf 1134992876326469660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 9371900851529957670964) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 138004547862576) (lf 16577781975) (lf 16577781975))) (node (node (lf 25840603750411) (lf 963877534318641198) (lf 25840603750411) (lf 25840603750411)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558312546783019034) (lf 9371909869724328706120) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 3350935) (lf 1099009161364930670) (lf 3350935) (lf 3350935))) (node (node (lf 118209782145171) (lf 1135017070347386952) (lf 118209782145171) (lf 118209782145171)) (node (lf 8523341855) (lf 8265105207707556298792) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 140754333794312) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 6051207674188580175886) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499013) (lf 6715371533333206204444) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453701) (lf 98967723868206) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307900154029) (lf 1130537656821645332) (lf 130307900154029) (lf 130307900154029)) (node (lf 3482023) (lf 747680006884605974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 1144021518340046878) (lf 1153051260133146692) (lf 13355786375)) (node (lf 1071961176664260774) (lf 7527028273677414498334) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1531270608053633044) (lf 9298023804341949300790) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248985305) (lf 1130533261996294212) (lf 17248985305) (lf 17248985305))) (node (node (lf 9597722761) (lf 963877534721294388) (lf 9597722761) (lf 9597722761)) (node (lf 1007679) (lf 7895981175048344272936) (lf 1007679) (lf 1007679)) (node (lf 15101305045) (lf 14227767374) (lf 15101305045) (lf 15101305045)) (node (lf 3211535) (lf 972859992011096072) (lf 3211535) (lf 3211535))) (node (node (lf 237595) (lf 116561319460942) (lf 237595) (lf 237595)) (node (lf 1597507) (lf 7895990184446622285868) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 1062934733606715404) (lf 15906676933) (lf 15906676933)) (node (lf 3375433) (lf 1153029266276384782) (lf 3375433) (lf 3375433))) (node (node (lf 100616656707719) (lf 94568469331996) (lf 100616656707719) (lf 100616656707719)) (node (lf 972888033719779464) (lf 900815588220796974) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13503516619794991923246) (lf 118757323137046) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506557) (lf 747687701318516772) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 819740898585133084) (lf 118758262308900) (lf 1138823)) (node (lf 3288670217) (lf 7084369465202851627036) (lf 3288670217) (lf 3288670217)) (node (lf 112713566560397) (lf 9372080992216517935150) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724904574675183108148) (lf 140754334023716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 9597722763) (lf 864785690750451747) (lf 9597722763) (lf 9597722763)) (node (lf 3557072917) (lf 9371729702649489375262) (lf 3557072917) (lf 3557072917)) (node (lf 65426780905495) (lf 109964048269376) (lf 65426780905495) (lf 65426780905495)) (node (lf 2089087) (lf 140750777180230) (lf 2089087) (lf 2089087))) (node (node (lf 1946329093) (lf 12214362166) (lf 1946329093) (lf 1946329093)) (node (lf 4362575917) (lf 7527091329569755938856) (lf 4362575917) (lf 4362575917)) (node (lf 2883681) (lf 698134917183275016) (lf 2883681) (lf 2883681)) (node (lf 3260709) (lf 140751984984072) (lf 3260709) (lf 3260709))) (node (node (lf 10671546511) (lf 1144031961552699459) (lf 10671546511) (lf 10671546511)) (node (lf 112713432342661) (lf 7896071249239915102252) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 137998239399950) (lf 16577781927) (lf 16577781927)) (node (lf 3424599) (lf 8707601874500905631764) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 13087506460) (lf 1071975469710950438) (lf 2483134469)) (node (lf 59926672416811) (lf 8265042150715703230492) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197523471) (lf 918833285265195060) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298262528114529304756) (lf 1130538757541249062) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 112711552835723) (lf 1144021519279570988) (lf 112711552835723) (lf 112711552835723)) (node (lf 3691307031) (lf 9371765731446508404766) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 117660629778496) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067201) (lf 130856380227694) (lf 17249067201) (lf 17249067201))) (node (node (lf 954862087049461892) (lf 1135012670153392192) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980091053) (lf 109962437656616) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1130512367248523272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326257) (lf 972885281047347212) (lf 3326257) (lf 3326257))) (node (node (lf 1400995) (lf 6198817663272125448220) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 116559775957036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224444023324234301610) (lf 882786895388696596) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162467) (lf 140747421122580) (lf 3162467) (lf 3162467)))) (node (node (node (lf 2617319431) (lf 918841536971112478) (lf 140753461166128) (lf 2617319431)) (node (lf 26941189349391) (lf 117658213859356) (lf 26941189349391) (lf 26941189349391)) (node (lf 14430150867) (lf 9371909858729212428340) (lf 14430150867) (lf 14430150867)) (node (lf 135805995245751) (lf 138005219033136) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 9961448981879698046982) (lf 1135014320159031342) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 4362526761) (lf 9298122870339612098590) (lf 4362526761) (lf 4362526761)) (node (lf 2056413) (lf 139651399532616) (lf 2056413) (lf 2056413)) (node (lf 3514795) (lf 140754334679156) (lf 3514795) (lf 3514795))) (node (node (lf 118209782145159) (lf 112161125417036) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114341567) (lf 123156577386536) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 698140415009931276) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7231862345302922264590) (lf 3522881) (lf 3522881))) (node (node (lf 8412526040113757855906) (lf 7822176177757792567324) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12101424440460528091144) (lf 7379517380278345973806) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 139104127393965) (lf 747682760361295894) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162487) (lf 1062931982679670806) (lf 3162487) (lf 3162487)))) (node (node (node (lf 11208417415) (lf 810740302842593320) (lf 1062968272603676742) (lf 11208417415)) (node (lf 8781505959233624260750) (lf 9297915704756752678942) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 117112149942421) (lf 112162400469046) (lf 117112149942421) (lf 117112149942421)) (node (lf 1024123) (lf 140750642249755) (lf 1024123) (lf 1024123))) (node (node (lf 9530605704) (lf 12080930868) (lf 9530605704) (lf 9530605704)) (node (lf 1548459) (lf 6715398561528040243240) (lf 1548459) (lf 1548459)) (node (lf 14832804045) (lf 16912449614) (lf 14832804045) (lf 14832804045)) (node (lf 3408153) (lf 8707601867903835865096) (lf 3408153) (lf 3408153))) (node (node (lf 1269907) (lf 639043) (lf 1269907) (lf 1269907)) (node (lf 680003) (lf 6715425585324827770924) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 1098963530625744908) (lf 15369543845) (lf 15369543845)) (node (lf 3391821) (lf 1062927584633421838) (lf 3391821) (lf 3391821))) (node (node (lf 127005875364007) (lf 6715398554930970476572) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 7822338317239982850094) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696983726) (lf 1107970730551590934) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408255) (lf 8707610890496253411364) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 90117) (lf 756694358065217564) (lf 1062939679261065252) (lf 90117)) (node (lf 8486322024707295297670) (lf 7895990175650529263644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 954858784151945262) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986913395) (lf 137999715532836) (lf 7986913395) (lf 7986913395))) (node (node (lf 4899282953) (lf 107213658636328) (lf 134154915053648) (lf 4899282953)) (node (lf 1369121227842879528) (lf 7527046288075924013086) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 134704470204565) (lf 116560447045686) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056427) (lf 138001997496390) (lf 2056427) (lf 2056427))) (node (node (lf 5570224147) (lf 1135014320561684532) (lf 5570224147) (lf 5570224147)) (node (lf 1564827) (lf 95668786282536) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 139652204838996) (lf 16980353181) (lf 16980353181)) (node (lf 3490077) (lf 118756382998536) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281468424212) (lf 963886874261880899) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1613893) (lf 7896017206044386557996) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 1130485979371716622) (lf 7986798663) (lf 7986798663)) (node (lf 3211601) (lf 6124994653782087483412) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335435) (lf 900805692213452828) (lf 91264834207782) (lf 1335435)) (node (lf 92919873962120) (lf 9297978754052024352796) (lf 92919873962120) (lf 92919873962120)) (node (lf 990904631520952460) (lf 7896026217641687826484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664576181) (lf 891803996086911014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 42333143932939) (lf 94568939372588) (lf 42333143932939) (lf 42333143932939)) (node (lf 103915996881045) (lf 8264952079822667284510) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804250415303) (lf 9298077853035035983936) (lf 135804250415303) (lf 135804250415303)) (node (lf 141304358953199) (lf 16846094416) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 46732801187861) (lf 1144014369366499382) (lf 46732801187861) (lf 46732801187861)) (node (lf 4094009373) (lf 9371765736944066543656) (lf 4094009373) (lf 4094009373)) (node (lf 15101305049) (lf 738675560167014408) (lf 15101305049) (lf 15101305049)) (node (lf 3227943) (lf 738667307924226060) (lf 3227943) (lf 3227943))) (node (node (lf 1581213) (lf 1135030262339436640) (lf 1581213) (lf 1581213)) (node (lf 8412670172896167502018) (lf 900814488709169196) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876137) (lf 1130534357884059662) (lf 1876137) (lf 1876137)) (node (lf 3473755) (lf 1098959680723877908) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074084997) (lf 878296495940796446) (lf 140750642249776) (lf 11074084997)) (node (lf 59926403915789) (lf 8265060165114212745244) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535523156041) (lf 9371864822732938641460) (lf 44535523156041) (lf 44535523156041)) (node (lf 13798700558169410289718) (lf 108862053597232) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758734477) (lf 900827139535339566) (lf 13758734477) (lf 13758734477)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564384969) (lf 139650862661696) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 17181925592) (lf 3162371) (lf 3162371))) (node (node (lf 3691241495) (lf 918844288233209928) (lf 3691241495) (lf 3691241495)) (node (lf 4362592287) (lf 112161460944936) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 138003205914632) (lf 1876131) (lf 1876131)) (node (lf 3211577) (lf 1153030365653811212) (lf 3211577) (lf 3211577))) (node (node (lf 88255274378863047984037892) (lf 7895918118056491204636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044231) (lf 123156845821996) (lf 127008023044231) (lf 127008023044231)) (node (lf 59930162339885) (lf 118757658886164) (lf 59930162339885) (lf 59930162339885)) (node (lf 3244397) (lf 6125057705276382412822) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2617434119) (lf 10603487262) (lf 1062957271447371844) (lf 2617434119)) (node (lf 61026049810447) (lf 138548935098396) (lf 61026049810447) (lf 61026049810447)) (node (lf 16309182611) (lf 139650057355316) (lf 16309182611) (lf 16309182611)) (node (lf 17249001717) (lf 1130512371275055172) (lf 17249001717) (lf 17249001717))) (node (node (lf 11745222795) (lf 900827139937992756) (lf 11745222795) (lf 11745222795)) (node (lf 434217) (lf 139648580960286) (lf 434217) (lf 434217)) (node (lf 1826971) (lf 116561923440716) (lf 1826971) (lf 1826971)) (node (lf 3211529) (lf 7231790284410349322248) (lf 3211529) (lf 3211529))) (node (node (lf 963870386419851398) (lf 1008918477656555596) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 17114325167) (lf 9372080988917983051816) (lf 17114325167) (lf 17114325167)) (node (lf 7852564517) (lf 85221546786828) (lf 7852564517) (lf 7852564517)) (node (lf 3293509) (lf 747675608838094862) (lf 3293509) (lf 3293509))) (node (node (lf 56628003266567) (lf 9371702679952213475356) (lf 56628003266567) (lf 56628003266567)) (node (lf 14564270279) (lf 100067235512366) (lf 14564270279) (lf 14564270279)) (node (lf 1135037413527748780) (lf 882790749182656534) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3449251) (lf 1153030366324899862) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 783715955829489692) (lf 7305793448880598712356) (lf 548883)) (node (lf 22542605918217) (lf 7084360458003596869660) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162573) (lf 1144009971320078382) (lf 59928820162573) (lf 59928820162573)) (node (lf 16443662515) (lf 118758262923300) (lf 16443662515) (lf 16443662515))) (node (node (lf 11342520453) (lf 1134999476013858856) (lf 140753326932048) (lf 11342520453)) (node (lf 12282405043) (lf 6641611579735509680158) (lf 12282405043) (lf 12282405043)) (node (lf 9002984002601856041108) (lf 9298122883533751631926) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1711436586065690684) (lf 1062958374113345606) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 7379508369780556333096) (lf 2056371) (lf 2056371)) (node (lf 17114587351) (lf 138552827412566) (lf 17114587351) (lf 17114587351)) (node (lf 3440927) (lf 972886380290555912) (lf 3440927) (lf 3440927))) (node (node (lf 8117414155484147122316) (lf 14228676692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 46734412128261) (lf 9371756731943835041836) (lf 46734412128261) (lf 46734412128261)) (node (lf 2023655) (lf 85221681004558) (lf 2023655) (lf 2023655)) (node (lf 3342675) (lf 972859992816402452) (lf 3342675) (lf 3342675)))) (node (node (node (lf 7158066364012550996100) (lf 107212853329948) (lf 972885282792177702) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 864776895597117468) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 7822284277342989189172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547861) (lf 118758397141030) (lf 16443547861) (lf 16443547861))) (node (node (lf 9887652997285959254020) (lf 1008900885470511148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1098981675319574676) (lf 7084369466302363254814) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804116066455) (lf 12885540928) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099733975230) (lf 138004682096720) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99516339626117) (lf 963875884313002048) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953559213) (lf 105564391079976) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 85221278351368) (lf 843877) (lf 843877)) (node (lf 3457325) (lf 9076536751577721241612) (lf 3457325) (lf 3457325))) (node (node (lf 123158188507292) (lf 16912449603) (lf 123158188507292) (lf 123158188507292)) (node (lf 8412670172895966150788) (lf 112161729380396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 675621316220600340) (lf 7449976939) (lf 7449976939)) (node (lf 3375457) (lf 8707745989688981749780) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221601413) (lf 878300893987373086) (lf 140750776483888) (lf 13221601413)) (node (lf 130303739076749) (lf 963856087936253980) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502292552) (lf 1135006070466002996) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 17114783975) (lf 14496784432) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552966797) (lf 95668451000366) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220161174) (lf 7896125284738862252062) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272265) (lf 13422411848) (lf 15101272265) (lf 15101272265)) (node (lf 3227907) (lf 1108015261108060268) (lf 3227907) (lf 3227907))) (node (node (lf 84023517546408279781031942) (lf 13422362691) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8523341879) (lf 1144006672785195048) (lf 8523341879) (lf 8523341879)) (node (lf 1892515) (lf 1130534357481406472) (lf 1892515) (lf 1892515)) (node (lf 3506491) (lf 1062968268711362572) (lf 3506491) (lf 3506491))) (node (node (lf 95119098552453) (lf 9371657643955939688476) (lf 95119098552453) (lf 95119098552453)) (node (lf 8486466154191170060422) (lf 7527082325669036064814) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13429720636300764741676) (lf 1071941933398343700) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3244399) (lf 972867689532129302) (lf 3244399) (lf 3244399)))) (node (node (node (lf 9597689991) (lf 1134993975838007326) (lf 1098997069488488516) (lf 9597689991)) (node (lf 131403384971431) (lf 6420223629252828135454) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158293) (lf 7896071254737473241142) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249001689) (lf 118760410406980) (lf 17249001689) (lf 17249001689))) (node (node (lf 96217938911371) (lf 963869282075574307) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 7379472340983537303592) (lf 499739) (lf 499739)) (node (lf 2056395) (lf 138552156323916) (lf 2056395) (lf 2056395)) (node (lf 3195149) (lf 8707529810309797806088) (lf 3195149) (lf 3195149))) (node (node (lf 172041) (lf 1144026466477916236) (lf 172041) (lf 172041)) (node (lf 17248559295) (lf 7527055302971760164908) (lf 17248559295) (lf 17248559295)) (node (lf 1876165) (lf 891797947766325260) (lf 1876165) (lf 1876165)) (node (lf 3227975) (lf 118756785651726) (lf 3227975) (lf 3227975))) (node (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 7896071250339426730030) (lf 119310502109321) (lf 119310502109321)) (node (lf 69826438291535) (lf 85222218137622) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391869) (lf 1062968269382451222) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1204357) (lf 810733699330375708) (lf 972886382169604132) (lf 1204357)) (node (lf 3288670245) (lf 8264952078723155656732) (lf 3288670245) (lf 3288670245)) (node (lf 12249124497688531386380) (lf 123156980039726) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 68727329415253) (lf 1071946881670430756) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1006739467) (lf 810742501865848876) (lf 140753864687732) (lf 1006739467)) (node (lf 16308953267) (lf 7895990176750040891422) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 139650191573046) (lf 65426781003847) (lf 65426781003847)) (node (lf 9445872513900345000124) (lf 1098987171132375110) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1946329107) (lf 963870381587324982) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150015983770) (lf 98967321215016) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843297) (lf 9372081019704308629600) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 140746615816200) (lf 3178789) (lf 3178789))) (node (node (lf 1288063580369010710) (lf 1008923977362178134) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 97926681115943859833552900) (lf 7527136367765052981292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 891797947900542990) (lf 16040911047) (lf 16040911047)) (node (lf 3539285) (lf 738671705970737172) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2483101701) (lf 1008892084880957468) (lf 118758396526630) (lf 2483101701)) (node (lf 15771984011) (lf 9298023790048298139676) (lf 15771984011) (lf 15771984011)) (node (lf 61028331806735) (lf 8265042163909842763828) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104664461493) (lf 1071947981182058534) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11610988683) (lf 13087637548) (lf 11610988683) (lf 11610988683)) (node (lf 1499191) (lf 8264961087021922041886) (lf 1499191) (lf 1499191)) (node (lf 9076770979996205891734) (lf 116561118134336) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141304359002337) (lf 129756868862060) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 810733704834072708) (lf 12886237248) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 7822320299542938452008) (lf 12685058205) (lf 12685058205)) (node (lf 942183) (lf 1130511267736879112) (lf 942183) (lf 942183)) (node (lf 3211569) (lf 118756651433996) (lf 3211569) (lf 3211569))) (node (node (lf 417827) (lf 17047249022) (lf 417827) (lf 417827)) (node (lf 47834057990151) (lf 963864884029276204) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726059) (lf 747682760227078164) (lf 15906726059) (lf 15906726059)) (node (lf 3490145) (lf 118757188567060) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 878307491057238046) (lf 129756868476976) (lf 1105927)) (node (lf 1062952877763674252) (lf 1144000075715428380) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5839167571) (lf 8265105214304626065460) (lf 5839167571) (lf 5839167571)) (node (lf 16577781943) (lf 130852286480432) (lf 16577781943) (lf 16577781943))) (node (node (lf 43432789794827) (lf 11677319203) (lf 43432789794827) (lf 43432789794827)) (node (lf 4362526773) (lf 9298113863140357341214) (lf 4362526773) (lf 4362526773)) (node (lf 1827037) (lf 123158724870216) (lf 1827037) (lf 1827037)) (node (lf 3416479) (lf 1130538762373087342) (lf 3416479) (lf 3416479))) (node (node (lf 100615985488007) (lf 1144024267454660680) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 117659019165736) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 698136016963354636) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 675618014800035854) (lf 3408193) (lf 3408193))) (node (node (lf 125906229502117) (lf 7379454319987958022172) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 9297969756748374245422) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590605) (lf 140747891441684) (lf 139104127590605) (lf 139104127590605)) (node (lf 3178869) (lf 972868789043773462) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134610055) (lf 774711505823563816) (lf 118760544010310) (lf 10134610055)) (node (lf 1071952929991475342) (lf 7895963155152276619294) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1531287650685304852) (lf 900819986267308086) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007257) (lf 1071964473856475204) (lf 2007257) (lf 2007257))) (node (node (lf 1171597) (lf 1008905283517022260) (lf 1171597) (lf 1171597)) (node (lf 94905178124558540946620442) (lf 8264916056523206393896) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101305037) (lf 1144030862041055310) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 8707538817509052563464) (lf 3244303) (lf 3244303))) (node (node (lf 253979) (lf 117653516173379) (lf 253979) (lf 253979)) (node (lf 565315) (lf 95669054717996) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 1130533258238197772) (lf 15906676901) (lf 15906676901)) (node (lf 3457353) (lf 972886380693209102) (lf 3457353) (lf 3457353))) (node (node (lf 127005875314855) (lf 9297933718055750565916) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663051) (lf 109962840309806) (lf 1663051) (lf 1663051)) (node (lf 140203773485231) (lf 138003206029334) (lf 140203773485231) (lf 140203773485231)) (node (lf 3539325) (lf 7231871364596804927524) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 878301993364799516) (lf 140748494864420) (lf 1204359)) (node (lf 92919941079177) (lf 7527091322972686172188) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629957) (lf 7084369478396991160372) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980549875) (lf 91269867372582) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624270987) (lf 864785697394393132) (lf 13624270987) (lf 13624270987)) (node (lf 7852171301) (lf 7084360459103108497438) (lf 7852171301) (lf 7852171301)) (node (lf 1540295949585891398) (lf 918839882334961728) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 1720444884832141422) (lf 140750776918086) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3557007381) (lf 13087719478) (lf 3557007381) (lf 3557007381)) (node (lf 4362575901) (lf 7896026211044618059816) (lf 4362575901) (lf 4362575901)) (node (lf 23623114832) (lf 698136016694919176) (lf 23623114832) (lf 23623114832)) (node (lf 3309861) (lf 5534689831825006821388) (lf 3309861) (lf 3309861))) (node (node (lf 8191210140077751713934) (lf 1144031966183538774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 105564659515436) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 118757658837006) (lf 15503777959) (lf 15503777959)) (node (lf 3539287) (lf 882786895388868628) (lf 3539287) (lf 3539287)))) (node (node (node (lf 4630618117) (lf 1144000075715338268) (lf 140751985229862) (lf 4630618117)) (node (lf 59926403964941) (lf 109961632350236) (lf 59926403964941) (lf 59926403964941)) (node (lf 12322920481182758551622) (lf 7822338320538517733428) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 2023543) (lf 140748629696550) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 810743593928343587) (lf 11610988677) (lf 11610988677)) (node (lf 7986405415) (lf 7527136360068471586846) (lf 7986405415) (lf 7986405415)) (node (lf 119311441764553) (lf 9298122889031309770816) (lf 119311441764553) (lf 119311441764553)) (node (lf 17249050849) (lf 138004682965102) (lf 17249050849) (lf 17249050849))) (node (node (lf 954862087519248516) (lf 1135012667535679552) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091037) (lf 9371846801737359360040) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 85221278613512) (lf 1892581) (lf 1892581)) (node (lf 3162419) (lf 1153029266142167052) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 6420178592157042720796) (lf 1466531) (lf 1466531)) (node (lf 98531217821732469624815622) (lf 9371900847131911159852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 882790749048438804) (lf 1941613) (lf 1941613)) (node (lf 3195235) (lf 140751985082388) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4764803079) (lf 86866653634590) (lf 891820483728162884) (lf 4764803079)) (node (lf 61026184060971) (lf 9298122869240100470812) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 140204310323383) (lf 17181138992) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 9961593097067773902854) (lf 1144009971319988270) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 532535) (lf 9371909846634584522782) (lf 532535) (lf 532535)) (node (lf 1810587) (lf 13690847308) (lf 1810587) (lf 1810587)) (node (lf 3547567) (lf 140754334695542) (lf 3547567) (lf 3547567))) (node (node (lf 819742003734659206) (lf 112163272900684) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819292335) (lf 9298167911833444024360) (lf 12819292335) (lf 12819292335)) (node (lf 7852630117) (lf 738675560435449868) (lf 7852630117) (lf 7852630117)) (node (lf 3547567) (lf 7305649321597894688782) (lf 3547567) (lf 3547567))) (node (node (lf 8412490009117514285188) (lf 7895963154052764991516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101424440460528091144) (lf 7527091332868290822190) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1135037413930598604) (lf 1130494776001740822) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211639) (lf 1107967979624464406) (lf 3211639) (lf 3211639)))) (node (node (node (lf 13355901063) (lf 819747502097350696) (lf 1071975471858434118) (lf 13355901063)) (node (lf 35737416622125) (lf 9371702681051725103134) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 12214452278) (lf 134704738771141) (lf 134704738771141)) (node (lf 1040507) (lf 140750642962500) (lf 1040507) (lf 1040507))) (node (node (lf 1204243) (lf 12080144436) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 7379481348182792060968) (lf 1548443) (lf 1548443)) (node (lf 16980353237) (lf 17046683726) (lf 16980353237) (lf 16980353237)) (node (lf 3424537) (lf 747672310303211528) (lf 3424537) (lf 3424537))) (node (node (lf 1269899) (lf 1597518) (lf 1269899) (lf 1269899)) (node (lf 1614019) (lf 7084360466799689891884) (lf 1614019) (lf 1614019)) (node (lf 1892455) (lf 1130537656284774412) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 1071934784022380558) (lf 3457357) (lf 3457357))) (node (node (lf 127005338427527) (lf 7084333436405832597532) (lf 127005338427527) (lf 127005338427527)) (node (lf 13758980235) (lf 7896125293534955274286) (lf 13758980235) (lf 13758980235)) (node (lf 131407344877742) (lf 1130538756467507222) (lf 131407344877742) (lf 131407344877742)) (node (lf 3506559) (lf 1153012775078117412) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 548869) (lf 878294296783290396) (lf 1098968476816900132) (lf 548869)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 59928551710733) (lf 963865983540903982) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 882795697320525860) (lf 7852679251) (lf 7852679251))) (node (node (lf 9740205152082650513412) (lf 1008913530189774888) (lf 135254426697808) (lf 9740205152082650513412)) (node (lf 1369129474381430828) (lf 94568603549726) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002018649834406084) (lf 9298113876334496874550) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2072701) (lf 118760543928347) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1144013272338382900) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 9371729708147047514152) (lf 2056383) (lf 2056383)) (node (lf 15101321431) (lf 9372081013107238862932) (lf 15101321431) (lf 15101321431)) (node (lf 3522845) (lf 1062924286098276360) (lf 3522845) (lf 3522845))) (node (node (lf 1279055281468424204) (lf 1008922875703066708) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 46734412161093) (lf 8264952087519248678956) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798631) (lf 738675560569667598) (lf 7986798631) (lf 7986798631)) (node (lf 3244369) (lf 675621311187435540) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597579) (lf 900827138327379996) (lf 118758396264486) (lf 1597579)) (node (lf 1400875) (lf 9371765730346996776988) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 100067638165556) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549861) (lf 1130512369261789222) (lf 16980549861) (lf 16980549861))) (node (node (lf 42333143932933) (lf 107213927071788) (lf 42333143932933) (lf 42333143932933)) (node (lf 134702322458773) (lf 98966650126366) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441649815) (lf 9371864829330008408128) (lf 119311441649815) (lf 119311441649815)) (node (lf 141304358887647) (lf 129752774836304) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 99516339626131) (lf 900825489529700416) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107757) (lf 7527136365566029725736) (lf 8389107757) (lf 8389107757)) (node (lf 17248821469) (lf 1130493675550572552) (lf 17248821469) (lf 17248821469)) (node (lf 3309863) (lf 7305649320498383061004) (lf 3309863) (lf 3309863))) (node (node (lf 1843357) (lf 1135030259721961539) (lf 1843357) (lf 1843357)) (node (lf 7822338331541218279556) (lf 7822320301741961707564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1646761) (lf 1130538755930636302) (lf 1646761) (lf 1646761)) (node (lf 3490139) (lf 140747420860436) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221568645) (lf 783713201077731358) (lf 108857020432432) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 112160655638556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53331750412365) (lf 954862082686828596) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783987) (lf 138001997414448) (lf 17114783987) (lf 17114783987))) (node (node (lf 95118293049477) (lf 918829986595848227) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 9298023791147809767454) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 9372081002112122585152) (lf 123709622493385) (lf 123709622493385)) (node (lf 3187075) (lf 1130534364192292972) (lf 3187075) (lf 3187075))) (node (node (lf 5838725143) (lf 109964249645128) (lf 5838725143) (lf 5838725143)) (node (lf 8523358271) (lf 9298077839840896450600) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 1062934733338279944) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 118756651696140) (lf 3277113) (lf 3277113))) (node (node (lf 88255274414891845003001860) (lf 8264852999531353325596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1035945575462789314) (lf 138550008840236) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 68726792233005) (lf 138003206012948) (lf 68726792233005) (lf 68726792233005)) (node (lf 3309933) (lf 738672805482364950) (lf 3309933) (lf 3309933)))) (node (node (node (lf 4764917767) (lf 10940039198) (lf 1107993268392165444) (lf 4764917767)) (node (lf 61026049777679) (lf 139648446742556) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929188018558074372242) (lf 9372080995515052818484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023669) (lf 107762542051396) (lf 2023669) (lf 2023669))) (node (node (lf 10671480967) (lf 918833285130903604) (lf 10671480967) (lf 10671480967)) (node (lf 532521) (lf 9372080983420424912926) (lf 532521) (lf 532521)) (node (lf 1728715) (lf 117661435084876) (lf 1728715) (lf 1728715)) (node (lf 3227913) (lf 7305577260705321746440) (lf 3227913) (lf 3227913))) (node (node (lf 1543675913) (lf 1008918479804039244) (lf 1543675913) (lf 1543675913)) (node (lf 17114325151) (lf 6641611587432091074604) (lf 17114325151) (lf 17114325151)) (node (lf 6778560549) (lf 137998104920076) (lf 6778560549) (lf 6778560549)) (node (lf 3342661) (lf 972868788506902542) (lf 3342661) (lf 3342661))) (node (node (lf 88858040197222780681601030) (lf 6420241642551826022428) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502125705) (lf 9297978763947629002798) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 1130511268676403222) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 118757322784790) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297595318222876) (lf 972885282657959972) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 7379508363183486566428) (lf 3288670247) (lf 3288670247)) (node (lf 59928551661581) (lf 116559910174766) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 138003206144036) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490004101) (lf 783720896249823267) (lf 1108015265201700972) (lf 13490004101)) (node (lf 12148170899) (lf 7084333437505344225310) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 9371909859828724056118) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141304224719085) (lf 1130533262130511942) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14161207443) (lf 900827140072210486) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 7527082322370501181480) (lf 1400987) (lf 1400987)) (node (lf 14967038111) (lf 139652339056726) (lf 14967038111) (lf 14967038111)) (node (lf 3473695) (lf 1153030365385375752) (lf 3473695) (lf 3473695))) (node (node (lf 1302559) (lf 1135023667417153620) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 7084369473998944649260) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892551) (lf 137998239137806) (lf 1892551) (lf 1892551)) (node (lf 3375445) (lf 8707538824106122330132) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 954852741669879836) (lf 1153029267886997542) (lf 1089541)) (node (lf 15772000427) (lf 7822284264148849655836) (lf 15772000427) (lf 15772000427)) (node (lf 44535523139655) (lf 7896071253637961613364) (lf 44535523139655) (lf 44535523139655)) (node (lf 16443547829) (lf 138003206160422) (lf 16443547829) (lf 16443547829))) (node (node (lf 9887797112474035109892) (lf 1008913530458210348) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1098977826827436180) (lf 7379517371482252951582) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9076798002144061571270) (lf 1135012667535769664) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445881521099197104318) (lf 138005084799056) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 117108525670533) (lf 963877535526600768) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953559197) (lf 9298023796645367906344) (lf 12953559197) (lf 12953559197)) (node (lf 876645) (lf 137997836484616) (lf 876645) (lf 876645)) (node (lf 3359023) (lf 1153011673955860492) (lf 3359023) (lf 3359023))) (node (node (lf 303139) (lf 16913031292) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9298077842039919706156) (lf 1630279) (lf 1630279)) (node (lf 7449960523) (lf 1130485979774369812) (lf 7449960523) (lf 7449960523)) (node (lf 3408225) (lf 1153029266679037972) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11074183301) (lf 819741998096760862) (lf 14496170032) (lf 11074183301)) (node (lf 846771849111306380) (lf 1008892084881047580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1513254010252525640) (lf 1144013269854961716) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17114783959) (lf 16846094384) (lf 17114783959) (lf 17114783959))) (node (node (lf 7527046286980775231620) (lf 107214061289518) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986125593821334) (lf 112160789856286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1008925627905638600) (lf 8265096218100487585864) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3293443) (lf 140753327317100) (lf 3293443) (lf 3293443))) (node (node (lf 100615985488019) (lf 13423370312) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 1107970729612066824) (lf 1990891) (lf 1990891)) (node (lf 3522875) (lf 140751985016844) (lf 3522875) (lf 3522875))) (node (node (lf 99517145063557) (lf 6420223628153316507676) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575395639430) (lf 810743595673223214) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104127639757) (lf 1130534358286712852) (lf 139104127639757) (lf 139104127639757)) (node (lf 3285391) (lf 1153011674626949142) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 1135014319085289502) (lf 1108004268743245892) (lf 10134560903)) (node (lf 131403384938639) (lf 6715371534432717832222) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 8265006136212335362102) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023641) (lf 138003206406212) (lf 2023641) (lf 2023641))) (node (node (lf 96217938911367) (lf 963869287243235380) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007677) (lf 7527046293573482151976) (lf 1007677) (lf 1007677)) (node (lf 1663131) (lf 139651667968076) (lf 1663131) (lf 1663131)) (node (lf 3244301) (lf 1153002877594271752) (lf 3244301) (lf 3244301))) (node (node (lf 153933104447496) (lf 1144026463994478659) (lf 153933104447496) (lf 153933104447496)) (node (lf 17248559293) (lf 783720898397323308) (lf 17248559293) (lf 17248559293)) (node (lf 1876133) (lf 85221547048972) (lf 1876133) (lf 1876133)) (node (lf 3293511) (lf 140747018207246) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 774704903049543708) (lf 100617059377319) (lf 100617059377319)) (node (lf 13490495625) (lf 105564793733166) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291503) (lf 137998776270870) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 140751985098774) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1335429) (lf 878300893853155356) (lf 8707755005684329529380) (lf 1335429)) (node (lf 26940786647049) (lf 98966515908636) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531337228) (lf 138550143057966) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 68727329300565) (lf 1130537657895387172) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5033271307) (lf 810742495423397932) (lf 140753998905462) (lf 5033271307)) (node (lf 16308920467) (lf 95668115193886) (lf 16308920467) (lf 16308920467)) (node (lf 47834326425623) (lf 9372080996614564446262) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513899808129212) (lf 1107994370387132486) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29139004465171) (lf 12214255651) (lf 29139004465171) (lf 29139004465171)) (node (lf 1548349) (lf 7084369471799921393704) (lf 1548349) (lf 1548349)) (node (lf 23623114832) (lf 139654889193596) (lf 23623114832) (lf 23623114832)) (node (lf 3195173) (lf 1062968268442927112) (lf 3195173) (lf 3195173))) (node (node (lf 1288063580369010702) (lf 14362001475) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 117111747322053) (lf 864785691690139692) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911015) (lf 1130512367651176462) (lf 16040911015) (lf 16040911015)) (node (lf 3359063) (lf 7305649324896429572116) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 10940022812) (lf 1062940778772955174) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 9371810766343270563868) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 43435743043599) (lf 109963242962996) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664330421) (lf 1130534359494672422) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 13758472331) (lf 1144008874291871788) (lf 13758472331) (lf 13758472331)) (node (lf 7986405427) (lf 100066161770526) (lf 7986405427) (lf 7986405427)) (node (lf 9076798002144061472918) (lf 9298113881832055013440) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141304359002305) (lf 138004548747372) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 954848892909928580) (lf 12885450816) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091061) (lf 7896107275837910876200) (lf 16980091061) (lf 16980091061)) (node (lf 843843) (lf 891787497707888648) (lf 843843) (lf 843843)) (node (lf 3244337) (lf 1098955282677366796) (lf 3244337) (lf 3244337))) (node (node (lf 1351843) (lf 1144052852273938499) (lf 1351843) (lf 1351843)) (node (lf 56630151012359) (lf 11543363628) (lf 56630151012359) (lf 56630151012359)) (node (lf 16040943819) (lf 1130494775867523092) (lf 16040943819) (lf 16040943819)) (node (lf 3514795) (lf 1062930883168305172) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 900806791725080606) (lf 130856380121136) (lf 1006706695)) (node (lf 1062952877763625100) (lf 7896161312436369653788) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7718232147) (lf 117659824472116) (lf 7718232147) (lf 7718232147)) (node (lf 16577650871) (lf 138004682096688) (lf 16577650871) (lf 16577650871))) (node (node (lf 43432789794823) (lf 11678277678) (lf 43432789794823) (lf 43432789794823)) (node (lf 3691421737) (lf 8265105202209998159902) (lf 3691421737) (lf 3691421737)) (node (lf 1810643) (lf 9298167929425630068808) (lf 1810643) (lf 1810643)) (node (lf 3449251) (lf 140754334629998) (lf 3449251) (lf 3449251))) (node (node (lf 118208171532423) (lf 1144024264971190339) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 9298122875837170237480) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 698139315498287116) (lf 1990819) (lf 1990819)) (node (lf 3473729) (lf 6125057700878335901710) (lf 3473729) (lf 3473729))) (node (node (lf 125906229436549) (lf 7527028272577902870556) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 9371756733043346669614) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590573) (lf 140754333892628) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195253) (lf 82468741185558) (lf 3195253) (lf 3195253)))) (node (node (node (lf 11208351879) (lf 878296496611885096) (lf 1062958370958999622) (lf 11208351879)) (node (lf 1071961176664260750) (lf 8264898036627138740254) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1531287650685190164) (lf 109963377180726) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 2105561) (lf 1130534361507938372) (lf 2105561) (lf 2105561))) (node (node (lf 1171593) (lf 1008913530995081268) (lf 1171593) (lf 1171593)) (node (lf 1564861) (lf 94569274638376) (lf 1564861) (lf 1564861)) (node (lf 16980386013) (lf 14362001486) (lf 16980386013) (lf 16980386013)) (node (lf 3326231) (lf 1153003977105915912) (lf 3326231) (lf 3326231))) (node (node (lf 1286299) (lf 117660831105102) (lf 1286299) (lf 1286299)) (node (lf 581699) (lf 9297942734051098345516) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 1071941932861472780) (lf 16443547845) (lf 16443547845)) (node (lf 3293515) (lf 1153030365788028942) (lf 3293515) (lf 3293515))) (node (node (lf 127004935774343) (lf 9371720694350722990108) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302231115) (lf 9298059828740921819182) (lf 5302231115) (lf 5302231115)) (node (lf 140203773452463) (lf 1062934734277804054) (lf 140203773452463) (lf 140203773452463)) (node (lf 3359103) (lf 7305658340891777351716) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 864780749122306076) (lf 1062968270321975332) (lf 1335431)) (node (lf 11342766245) (lf 819740899323330588) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 7379517383576880857140) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662549) (lf 137999849750566) (lf 16443662549) (lf 16443662549))) (node (node (lf 7453250302387237781643) (lf 900814494413422636) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171285) (lf 7527082316872943042590) (lf 7852171285) (lf 7852171285)) (node (lf 1540278906820018198) (lf 7822338327135587500096) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 1720444884832141374) (lf 140754334302278) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 5704491029) (lf 1135007169977540662) (lf 5704491029) (lf 5704491029)) (node (lf 8389140541) (lf 8264961092519480180776) (lf 8389140541) (lf 8389140541)) (node (lf 23623114832) (lf 698139315229851656) (lf 23623114832) (lf 23623114832)) (node (lf 3326245) (lf 7231790286609372577804) (lf 3326245) (lf 3326245))) (node (node (lf 1302685) (lf 15033720928) (lf 1302685) (lf 1302685)) (node (lf 125908377247941) (lf 9298023798844391161900) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892553) (lf 118756786266126) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 891794094777827348) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630814725) (lf 1144021518205829148) (lf 1153052357631524902) (lf 4630814725)) (node (lf 26941055082509) (lf 9371846795140289593372) (lf 26941055082509) (lf 26941055082509)) (node (lf 12322785372643846045710) (lf 7896125296833490157620) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 69826975260759) (lf 140754334040102) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 13758472325) (lf 810743601377476654) (lf 13758472325) (lf 13758472325)) (node (lf 7986405399) (lf 864777995108745246) (lf 7986405399) (lf 7986405399)) (node (lf 14564384981) (lf 9371909865326282195008) (lf 14564384981) (lf 14564384981)) (node (lf 17249050817) (lf 138005085618292) (lf 17249050817) (lf 17249050817))) (node (node (lf 1237015) (lf 1144019869408149568) (lf 1237015) (lf 1237015)) (node (lf 9298023808193998979228) (lf 918826688195428392) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925349) (lf 137997836746760) (lf 1925349) (lf 1925349)) (node (lf 3195187) (lf 891789697402585100) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 7379409283991684235292) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 117659287601196) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68726792478797) (lf 891797948303196180) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260771) (lf 9003074038853966594068) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1543626759) (lf 954849988058832926) (lf 972886384317087812) (lf 1543626759)) (node (lf 26941189316623) (lf 9371909845535072895004) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 9298167918430513791028) (lf 14295916691) (lf 14295916691)) (node (lf 140204310192311) (lf 17181925424) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 9961593105863866925062) (lf 819754099167117364) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 450601) (lf 123155906297886) (lf 450601) (lf 450601)) (node (lf 1827027) (lf 1135019264605536332) (lf 1827027) (lf 1827027)) (node (lf 3358983) (lf 6124949611188743929864) (lf 3358983) (lf 3358983))) (node (node (lf 963857191810515078) (lf 954875276826345539) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819292319) (lf 9371954888128416448552) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1130493675819008012) (lf 7315693637) (lf 7315693637)) (node (lf 3178821) (lf 972867688995258382) (lf 3178821) (lf 3178821))) (node (node (lf 8412526037914533249156) (lf 8264898035527627112476) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 119310502125765) (lf 819750794927980590) (lf 119310502125765) (lf 119310502125765)) (node (lf 1135037413930598572) (lf 85222217875478) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3252619) (lf 972885281718435862) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 900827139132686376) (lf 140751985492038) (lf 13356032135)) (node (lf 35737416622121) (lf 6420241643651337650206) (lf 35737416622121) (lf 35737416622121)) (node (lf 119311307415701) (lf 1135007169977630774) (lf 119311307415701) (lf 119311307415701)) (node (lf 2072827) (lf 140750642700356) (lf 2072827) (lf 2072827))) (node (node (lf 3422724115) (lf 13087703092) (lf 3422724115) (lf 3422724115)) (node (lf 2056381) (lf 7527055300772736909352) (lf 2056381) (lf 2056381)) (node (lf 14832803997) (lf 9298122900026426048596) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 972868788104249352) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 138546787237955) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 7379508371979579588652) (lf 1630403) (lf 1630403)) (node (lf 7986864231) (lf 1107970729880502284) (lf 7986864231) (lf 7986864231)) (node (lf 3359055) (lf 1071975468100337678) (lf 3359055) (lf 3359055))) (node (node (lf 127005875298439) (lf 7379481341585722294300) (lf 127005875298439) (lf 127005875298439)) (node (lf 15772246155) (lf 112161863598126) (lf 15772246155) (lf 15772246155)) (node (lf 139654017663150) (lf 140754333909014) (lf 139654017663150) (lf 139654017663150)) (node (lf 116561319460899) (lf 882795691481890852) (lf 116561319460899) (lf 116561319460899)))))) (node (node (node (node (node (lf 90119) (lf 774708756574732316) (lf 1107975676205858852) (lf 90119)) (node (lf 26940786663461) (lf 9297942725255005323292) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162629) (lf 11677581358) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986896979) (lf 891802896575283236) (lf 7986896979) (lf 7986896979))) (node (node (lf 11342520455) (lf 11275624488) (lf 17181638736) (lf 11342520455)) (node (lf 1466419) (lf 9297933719155262193694) (lf 1466419) (lf 1466419)) (node (lf 8117540287063797563540) (lf 8265105215404137693238) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 14020088513050675347516) (lf 118760544624710) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12013707411) (lf 1144013269854871604) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 6715425583125804515368) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 123159664394326) (lf 17114603743) (lf 17114603743)) (node (lf 3359007) (lf 972885280778911752) (lf 3359007) (lf 3359007))) (node (node (lf 10537312397) (lf 1008922877850550356) (lf 10537312397) (lf 10537312397)) (node (lf 46734143692805) (lf 98967589650476) (lf 46734143692805) (lf 46734143692805)) (node (lf 6912794663) (lf 747682759824424974) (lf 6912794663) (lf 6912794663)) (node (lf 3162451) (lf 7231799298206673846292) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1335443) (lf 918820090991370268) (lf 1107976775717486630) (lf 1335443)) (node (lf 3154485291) (lf 7379562406379015110684) (lf 3154485291) (lf 3154485291)) (node (lf 1062970472097464460) (lf 9371765743541136310324) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549845) (lf 91269867634726) (lf 16980549845) (lf 16980549845))) (node (node (lf 42334217674757) (lf 954857689941966892) (lf 42334217674757) (lf 42334217674757)) (node (lf 846776247694688404) (lf 9297969747952281223198) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804250415255) (lf 954868679756595264) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445881521099734106334) (lf 138004547862608) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 117108525670547) (lf 105558351282211) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389107741) (lf 864783492666884136) (lf 8389107741) (lf 8389107741)) (node (lf 17248821465) (lf 747682759421771784) (lf 17248821465) (lf 17248821465)) (node (lf 3326247) (lf 972867688861040652) (lf 3326247) (lf 3326247))) (node (node (lf 15101075613) (lf 1144037459110920259) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 918828887218683948) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 126459139653800) (lf 140754333843470) (lf 126459139653800) (lf 126459139653800)) (node (lf 3539291) (lf 7305793440084505690132) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000375941) (lf 810737553727979550) (lf 118760543928368) (lf 10000375941)) (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412361) (lf 963869282075787316) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880279) (lf 10402529328) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093893) (lf 918829992434565166) (lf 112710479093893) (lf 112710479093893)) (node (lf 855784546461073558) (lf 9371810767442782191646) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 918844280381472840) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 1099008061853302892) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 963880284506996808) (lf 5838921751) (lf 5838921751)) (node (lf 4228309039) (lf 9371864816135868874792) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130533257969762312) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 1062926485121794060) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044026257412) (lf 86871887822876) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 963880284776317062) (lf 139649520484396) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 13429788191944845590604) (lf 1062934734143586324) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342701) (lf 7231862349700968775702) (lf 3342701) (lf 3342701)))) (node (node (node (lf 4765048839) (lf 10603749406) (lf 140750642348100) (lf 4765048839)) (node (lf 91277957943850287122169894) (lf 9372080982320913285148) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 7527136373262611120182) (lf 1744981) (lf 1744981)) (node (lf 16577896665) (lf 138001863278660) (lf 16577896665) (lf 16577896665))) (node (node (lf 11745222791) (lf 918841538447507508) (lf 11745222791) (lf 11745222791)) (node (lf 1405158271735988264) (lf 6420241649148895789096) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 2056403) (lf 9371909871923351961676) (lf 2056403) (lf 2056403)) (node (lf 3293449) (lf 666607517010395144) (lf 3293449) (lf 3293449))) (node (node (lf 188437) (lf 13691543628) (lf 188437) (lf 188437)) (node (lf 1581121) (lf 6715398563727063498796) (lf 1581121) (lf 1581121)) (node (lf 1941733) (lf 882790748511567884) (lf 1941733) (lf 1941733)) (node (lf 3162439) (lf 1153012773601722382) (lf 3162439) (lf 3162439))) (node (node (lf 88859811084653856798556166) (lf 7084324429206577840156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490512009) (lf 9371765740242601426990) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 891797948437413910) (lf 69826438324303) (lf 69826438324303)) (node (lf 3219847) (lf 1071939182068891670) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 810733698323603484) (lf 9076680879959936892964) (lf 1106053)) (node (lf 26940786663433) (lf 7527082315773431414812) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386436) (lf 117659421818926) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224480056519836713138) (lf 1062939682415673380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13490266249) (lf 783720904101576748) (lf 140753327816812) (lf 13490266249)) (node (lf 16308936883) (lf 7527055295275178770462) (lf 16308936883) (lf 16308936883)) (node (lf 9003002018649834291348) (lf 123157516910646) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445872513900345131228) (lf 1071965573368102982) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 7748434236364146507923) (lf 954863182198366262) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 7822230227550390878248) (lf 2056363) (lf 2056363)) (node (lf 17114587295) (lf 138553498501216) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 118756383260680) (lf 3490079) (lf 3490079))) (node (node (lf 34636696838159) (lf 1144030862041055299) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681079912863791333380) (lf 100067101294636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892519) (lf 882790748645785614) (lf 1892519) (lf 1892519)) (node (lf 3391829) (lf 1153003977911222292) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 963856087936163868) (lf 972886382303821862) (lf 872488965)) (node (lf 11745452171) (lf 7896071240443822080028) (lf 11745452171) (lf 11745452171)) (node (lf 61028331806791) (lf 105565196386356) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443416757) (lf 1062940781927301158) (lf 16443416757) (lf 16443416757))) (node (node (lf 9887797121270128132100) (lf 11543085091) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 9002857884217955877012) (lf 7527091324072197799966) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8191327264458147414166) (lf 1144019866924728384) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9408965512754617893054) (lf 17181139024) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117110136348821) (lf 1008911880586788928) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980123837) (lf 7527172394363048755240) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 882780298318929928) (lf 827459) (lf 827459)) (node (lf 3506479) (lf 891789696731316236) (lf 3506479) (lf 3506479))) (node (node (lf 319523) (lf 17046986878) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 9371864818334892130348) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 738675560972320788) (lf 16040960235) (lf 16040960235)) (node (lf 3440993) (lf 891794095449096212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221666949) (lf 864780749256523806) (lf 129749620490288) (lf 13221666949)) (node (lf 1062952877763674276) (lf 10469621788) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1513262256791076936) (lf 116560312827956) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 17114783927) (lf 129752774836272) (lf 17114783927) (lf 17114783927))) (node (node (lf 1171471) (lf 963865983540813870) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 10603839518) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 116561655005256) (lf 680011) (lf 680011)) (node (lf 3326211) (lf 140754334613612) (lf 3326211) (lf 3326211))) (node (node (lf 118208171532435) (lf 1135017068199903304) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523341871) (lf 116559507521576) (lf 8523341871) (lf 8523341871)) (node (lf 1925315) (lf 140747891343368) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 6051198666989325418510) (lf 3350935) (lf 3350935))) (node (node (lf 125906229469349) (lf 6641584557038233780252) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 7896017207143898185774) (lf 1646665) (lf 1646665)) (node (lf 139104127639725) (lf 1098963531162615828) (lf 139104127639725) (lf 139104127639725)) (node (lf 3309935) (lf 747680004737122326) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11208302727) (lf 1144001175226966046) (lf 140751985475652) (lf 11208302727)) (node (lf 855780147877691534) (lf 7084306415907579953182) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1531287650685304900) (lf 105565330604086) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105589) (lf 1062957274601717828) (lf 2105589) (lf 2105589))) (node (node (lf 783713206178758790) (lf 963869282075697204) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516123) (lf 7822194198753371848744) (lf 516123) (lf 516123)) (node (lf 9224371956932425629850) (lf 9372081008709192351820) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293453) (lf 675614716265152520) (lf 3293453) (lf 3293453))) (node (node (lf 1269787) (lf 1144026468625399884) (lf 1269787) (lf 1269787)) (node (lf 140750441922748) (lf 7822203208151649861676) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 118757658820620) (lf 16443613413) (lf 16443613413)) (node (lf 3342663) (lf 972885281181564942) (lf 3342663) (lf 3342663))) (node (node (lf 96218610196615) (lf 7895981168451274506268) (lf 96218610196615) (lf 96218610196615)) (node (lf 14564270217) (lf 9298023799943902789678) (lf 14564270217) (lf 14564270217)) (node (lf 69826438094895) (lf 118757658902550) (lf 69826438094895) (lf 69826438094895)) (node (lf 3441021) (lf 1153051257046138902) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1597573) (lf 819744752848519196) (lf 1153030367264423972) (lf 1597573)) (node (lf 2751766537) (lf 9371756723147742019612) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871749) (lf 139649654702126) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727329169461) (lf 1130538757407031332) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5033287691) (lf 819749701120606252) (lf 1153056760375722092) (lf 5033287691)) (node (lf 1482805) (lf 9297942726354516951070) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 900825483825446976) (lf 65426781003799) (lf 65426781003799)) (node (lf 9335178535360133824700) (lf 1130538759688732742) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 46731190509587) (lf 12215148598) (lf 46731190509587) (lf 46731190509587)) (node (lf 4362575925) (lf 7379517376979811090472) (lf 4362575925) (lf 4362575925)) (node (lf 23623114832) (lf 85221278965768) (lf 23623114832) (lf 23623114832)) (node (lf 3227941) (lf 1071975467697684488) (lf 3227941) (lf 3227941))) (node (node (lf 10551816850382935736334) (lf 14362894422) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 125907840344261) (lf 7822284272944942678060) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 85221681266702) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 972867689397911572) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 10469531676) (lf 1071947978161913894) (lf 1409392645)) (node (lf 1417261) (lf 900805692616146972) (lf 1417261) (lf 1417261)) (node (lf 61028197556239) (lf 9371846808334429126708) (lf 61028197556239) (lf 61028197556239)) (node (lf 134705544077493) (lf 1098969578946330662) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112710479093899) (lf 1144008871808360492) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228309031) (lf 9297978755151535980574) (lf 4228309031) (lf 4228309031)) (node (lf 9076798001593970114710) (lf 9371900858127027437632) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249067233) (lf 130856380489838) (lf 17249067233) (lf 17249067233))) (node (node (lf 954862087519248530) (lf 13087801408) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12684992669) (lf 8265042157312772997160) (lf 12684992669) (lf 12684992669)) (node (lf 942147) (lf 891797947497889800) (lf 942147) (lf 942147)) (node (lf 3309873) (lf 140746883989516) (lf 3309873) (lf 3309873))) (node (node (lf 1368227) (lf 1144052856904466556) (lf 1368227) (lf 1368227)) (node (lf 56630687883271) (lf 1135001672419491884) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943787) (lf 85222083657748) (lf 16040943787) (lf 16040943787)) (node (lf 3539297) (lf 1098959680724140052) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1543577607) (lf 900827138461597726) (lf 17181638704) (lf 1543577607)) (node (lf 1433647) (lf 116558702215196) (lf 1433647) (lf 1433647)) (node (lf 102158438002440724053245970) (lf 9298122882434240004148) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140204310421687) (lf 138005084799024) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 43433863667727) (lf 13087653934) (lf 43433863667727) (lf 43433863667727)) (node (lf 450613) (lf 117658348077086) (lf 450613) (lf 450613)) (node (lf 1810635) (lf 138551887888456) (lf 1810635) (lf 1810635)) (node (lf 3482023) (lf 1130538762775740532) (lf 3482023) (lf 3482023))) (node (node (lf 118209782210711) (lf 1144024269602144328) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 9371909852132142661672) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1130484879725854732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506497) (lf 738668407435853838) (lf 3506497) (lf 3506497))) (node (node (lf 6641602578041397330052) (lf 756690504540028956) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120437257) (lf 7084369475098456277038) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 738675561106538518) (lf 130307497500845) (lf 130307497500845)) (node (lf 3277173) (lf 118757322522646) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13355835527) (lf 783718705078321192) (lf 140750776565830) (lf 13355835527)) (node (lf 1071961176664227982) (lf 92369580261406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704470319301) (lf 7896125297933001785398) (lf 134704470319301) (lf 134704470319301)) (node (lf 140753999134936) (lf 1107993270875504708) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1155209) (lf 12080021539) (lf 1155209) (lf 1155209)) (node (lf 1548467) (lf 9297933724652820332584) (lf 1548467) (lf 1548467)) (node (lf 15101304989) (lf 15033172046) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 972867688592605192) (lf 3375385) (lf 3375385))) (node (node (lf 1302683) (lf 1335374) (lf 1302683) (lf 1302683)) (node (lf 614467) (lf 9371729710346070769708) (lf 614467) (lf 614467)) (node (lf 16443547813) (lf 1130534357749841932) (lf 16443547813) (lf 16443547813)) (node (lf 3375437) (lf 118756785913870) (lf 3375437) (lf 3375437))) (node (node (lf 100617059360903) (lf 6641611578635998052380) (lf 100617059360903) (lf 100617059360903)) (node (lf 99740291179273090748661770) (lf 918829986730311726) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139654017663206) (lf 1071941933532561430) (lf 139654017663206) (lf 139654017663206)) (node (lf 3383707) (lf 972868789983297572) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 864776894858919964) (lf 140751985213476) (lf 1597575)) (node (lf 11342766217) (lf 7896026204447548293148) (lf 11342766217) (lf 11342766217)) (node (lf 130305886822541) (lf 7527091336166825705524) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662517) (lf 882796796832153638) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 918828892922937388) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 810734799580200990) (lf 64324987297813) (lf 64324987297813)) (node (lf 1540295949585891350) (lf 7896125303430559924288) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 1720444884832075838) (lf 14496784464) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5704687637) (lf 1135014320695902262) (lf 5704687637) (lf 5704687637)) (node (lf 4094074909) (lf 100066832859176) (lf 4094074909) (lf 4094074909)) (node (lf 15101321433) (lf 1130484879457419272) (lf 15101321433) (lf 15101321433)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))) (node (node (lf 1581215) (lf 15033172035) (lf 1581215) (lf 1581215)) (node (lf 117111747289221) (lf 9371810775139363586092) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892521) (lf 1062934733740933134) (lf 1892521) (lf 1892521)) (node (lf 3391835) (lf 81369229557780) (lf 3391835) (lf 3391835)))) (node (node (node (lf 9463472261) (lf 756694358199435294) (lf 107757508788272) (lf 9463472261)) (node (lf 59926672416805) (lf 918820091125661724) (lf 59926672416805) (lf 59926672416805)) (node (lf 12322920481182758551566) (lf 8265060178308352278580) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 69826975162455) (lf 107762541953072) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11611119757) (lf 819750800632234030) (lf 11611119757) (lf 11611119757)) (node (lf 65424633258007) (lf 7822284265248361283614) (lf 65424633258007) (lf 65424633258007)) (node (lf 123709622509769) (lf 123158187999296) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 17181638811) (lf 17248821441) (lf 17248821441))) (node (node (lf 2080563219) (lf 1144019866924638272) (lf 2080563219) (lf 2080563219)) (node (lf 1564735) (lf 7822338313941447966760) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 118756382826504) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 972886380558991372) (lf 3277107) (lf 3277107))) (node (node (lf 88253503491431971867082756) (lf 7526983236581629083676) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 9298122878036193493036) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792429645) (lf 85222083919892) (lf 68726792429645) (lf 68726792429645)) (node (lf 3309923) (lf 1153052356423565332) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617368583) (lf 963857187447791646) (lf 1153030369411907652) (lf 2617368583)) (node (lf 61026184060967) (lf 123155772080156) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 9371954894725486215220) (lf 16309215443) (lf 16309215443)) (node (lf 135805189939383) (lf 891820483057057819) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 9961593105864873598982) (lf 864790095440904244) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 4362510377) (lf 9298167906335885885470) (lf 4362510377) (lf 4362510377)) (node (lf 1827019) (lf 1144026463994495052) (lf 1827019) (lf 1827019)) (node (lf 3383707) (lf 630578719991365640) (lf 3383707) (lf 3383707))) (node (node (lf 963870386419851410) (lf 954875284275494988) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325175) (lf 138549740404776) (lf 17114325175) (lf 17114325175)) (node (lf 7315693605) (lf 747682759690207244) (lf 7315693605) (lf 7315693605)) (node (lf 3195205) (lf 8781388847497343172622) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113556504708) (lf 92369446043676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490512069) (lf 7822239238048180518958) (lf 13490512069) (lf 13490512069)) (node (lf 1067481769849749676) (lf 137998776008726) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3277175) (lf 1153029266813255702) (lf 3277175) (lf 3277175)))) (node (node (node (lf 7305658333200028598407) (lf 918826693899681832) (lf 129756868477008) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 6715389548831227346974) (lf 35737416605737) (lf 35737416605737)) (node (lf 134704738771093) (lf 1144014369366589494) (lf 134704738771093) (lf 134704738771093)) (node (lf 2089211) (lf 140754334285892) (lf 2089211) (lf 2089211))) (node (node (lf 5570207763) (lf 1135006073083625524) (lf 5570207763) (lf 5570207763)) (node (lf 1564851) (lf 783718699374067752) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 123159530176596) (lf 16980353229) (lf 16980353229)) (node (lf 3391773) (lf 8707610875103090622472) (lf 3391773) (lf 3391773))) (node (node (lf 10478020865789331144716) (lf 138551552344142) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1663171) (lf 7527082324569524437036) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 140747891376140) (lf 7449927751) (lf 7449927751)) (node (lf 3457359) (lf 140751985033230) (lf 3457359) (lf 3457359))) (node (node (lf 8486285992611741450374) (lf 7527055294175667142684) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1053954476615417994) (lf 9298077843139431333934) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017630382) (lf 747687708499165220) (lf 139654017630382) (lf 139654017630382)) (node (lf 711654507528044572) (lf 891802890870849572) (lf 711654507528044572) (lf 711654507528044572)))))))
set_option maxRecDepth 524288 in
private def p31168 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eb43c7c7ed0f1d1206240917887230dcc1c841e9835e07a28cfc1af23b209948cf420380f206dc1628202a3f3013c01551f7830e04ca3f5c1af0fd547d603b90eca3e716bc35185f6a3e316c427746e78f521b9c04250eb80fa43aa8f7c6e705061ea439b518780f6461a1e4c58d06fa0f228f6c37d00f612ac1e551eb89f212221e4c3cf07911f063f387c0a3d3087c04851e7808a02423e5c7dd0f954796120855d081a470a8f1c71f050547860208090a34715ac8d151df833205728d1c47d23451d1e3fb874705e547762d185568deb1d3c37a51db8ace16bc2ef51d98afe10e41dc51d788da2c3a8eac2b9234d474e1be858d07ce0f22890c6550599123e0db91208917122c26a848ea3a30cac12651cf8caa12ca1d4c37b075147361dc91cb81ba1bcc3b551c98a7a17ea8e3c4e509be12b2398c30704dd1c7e398871ea38b0af432151bd86f6012c8de5169835e45a28e1c5ab0b95461e2c6837d07c6461a8e0c5490a9600aa8cbd1970ed946fe1be856700960f7c8dec41f074d448e1be858b07c6448a8ddc6450aad1eee3f387bb0a7108060db8200a373190c3ecc7d30fca1f628dbc76d0be21ea43e751b5835e01648b4c58522d146ce12f85f0a36316bc2fd51af8b1217ea8d1c37b234546b635185fca3571bfc38451a984620c4a80dc58d06fa0f8c1e45019a03640628d1c04f2345469e0d7858703d1406e33a901aa34b1eb428b51a387d20ea28d0c25701dd467e3b6919703cd46760c38047228d466e007801f0aea11ec1d4519988fa04d28cbc7a90e49465626f84208fd7097c0f344b586fa0f843f544b38966137425a50f580fa43d28c9c4590961182630485750aad46462ba847b22ad1ee61bd87b8a31f1ea437342cf80da0242166c2cd05fe0b3a8c6c1af04ba079c8c5c0d923131c8c379c7dd0de5461e25283caa30b004c007815aa307003c0ae43c586fa0f128c0c07707910ac60e68131055b0ac417b82aca2ff128c1e2416389b2134c1af86aa82bf058c00d815ea24b193c892517d868644da2f1c105026517862f1853d0bc11cae3e8872aa2f715e40ef517988f213ba8bbc35b058d45d6082815c838706b401c8243038545ce09782aa84071664101517186aa43c28b7c37b09e213cc1d5474d85e61d6c3a6516d88b6183a3eac7e70fa945ae0dc822b00551d9e02d8766a2d30aec0f45167803a155a8b2c58707730dd41dc47d78f9a1f5a8b1c28b062545860278134a2bf06dc2ca8556a2bb17fc3704715810a1c543f386e28e6b1f7439a47318fca1cc28add1530f011d9e1ba83b9010a1d9c3f286e0a2b308a413747ef853237423f1c46f0fde1e463f18790a2af0dec1f587eb808a0ea2369c7eb0da645563d68518871f0dcc1c751538fca1d9a8a8c4db09da108a8a7c1ad03851a1e33c8686a29b09bc2fd514b8dda1c5a8a4c6350d25451e0828134a28b143c1b286aca26f44dc28c514389f20e5421151418cfe142c32e86aaa27f05cc1a48143032544f60b9834d01ae065288cc341223144ee19285c50d1544e628d913786d244d63d987b50ead44ce33e84fb0c4e1a5a898c3590d59127e24f86c98daa1c2a34ac4ff0d2904ee33e86930d2a18242b78556826f04dc009813a8d8f003436486c6879b01ec1e6512f8cfe191435584dd0c1d44b628d869f22571fd43d546fb8fc61bea1e6c37d0956165c1e6512986c61aba1d1c56b0745449e2b6821d0b4d44961af86a8a247128c1e551218b1e080288fc2930625447627c8426a2370a2c1645119863a0da288bc02102b9445608281608d5f19fc35747458f9a1d12889c37b036a0144015511188b213ba887c3df220d1f263f287c8a21b368c6d084eea21715e402883a68ec71ea43b151098fce1c52883c58d22091c7608383128da31b4438e409d82f602721e3c37d078d44161be83c8a1fb164c2cd8270a1eb0df487e4707a1ea1c1a386c5e504e91b5e21e86d70e19440e2b985dea20316bc2fb50ff8cfe080c2ca85990d5d43f62cd83c8a1f7166410050f9836e080a87bc10502b543d63fb87aaa1e704b4093802aa1e308a413a50ef89f2121a3bec43d0dbf1b7c3be50ed86fa0f32875c37d0b360f32376c7dd0dd943a63fb877c8f871f743e150e789e6108a872c67d0d291d7e3f3875e80030024000855d0b960e3c3e187dd0ec1438e3d587958fee1e523bfc6ff0f591b5e36b877e8e531fb439446df8dbe1eac28d4799a15e1eb236ac6d50f3143863b187a90e35437e27f8428a1bb0cac86346a98cfe1aa286dc5af0bb943662c885f6a1af08a413850d58a8e15342fb50d38a7614f42fb50d18db21fc2867c09f0b76431a866c7f50fd1432e168830704f143260dc81bb0625431e1148252a18b0fec27750c38cfa0ce42ec86968d1319e434450c18ea61bfe3f686fea17f0724198824ca17b0dfc1c084eea177114c24f50b98222184424450b7851642d611483310625060e0b88182a16742bc3a947b98aea0ea23acc7130bff1f9438f45fd8bfa15142ff46db8db61d62362c6c50f7214e2396c7f70e5942c622c8488a15f1fb43f550ad8ea242ae3fb8706a1531fec387c7b50e1d1fd63fb87f4a14f027c12950a585ee0b22851c331049d42861b487038fea1fdc3a846d98db21c0a84fc1710636060a84ec1730686064a84dc3f9084142662dc830d09dd) (ReplayFast.packedGroup 6 0x40640568f59077a01bc3de821f012200b4022803f0b1e07fc12b8f1f00822cc47c88673055a0b8c6184f1f9f923f1c78f843100c2024c2048f5b9eb60372790c129021d0ef679083bd22763fda1ded019015a3d647f98431078e405c07b9189240e1dbc393858700c2050c0f5825d077a40028cfc5610721405e903876b0de601842188fc504ba0374049901181ee3c7a7f9c3c71f9b405c33a9012955b051c0a28aac9f97051c1dd47b3828a1eca7cbc0930fbd3e5612e81e69f23059c7cb4f59815a3e447a890191f960f1c7ac91a31e9f059c7a74f919f9602b480c8f9100de1ef410f809123c201148cf86752022059c7ca4f91a0323f2c1e380ad0cea3f3484c83d123ce3fcc8d181671f21479e7e583c721320ef680c84310cea0ef480450ffa1fe03721dec20d0779403e0228c738ad60e9a1dec675015a3f3402e90170b0e1e84392876d077a40240a28c728fbf09743ef4fcba032403c7e58f5ca01f403c0228ff580de47a27e5d019015a0f1c8008ff51f96017480984311fee161c3d08c730e4a47563b6814507793016602814917b9467e7e483d11f8d43fe379800ca197121c2728422a01f0f1c3e6500b89061ee21e3c071078d3fd6800820d1fed3d86287819a9e570fec04e4e099c0e382427740db86b6432a06cc6cd0e4902b680c806d015a004c0168045007e467c0ae818d21fe036406d8f219eba19d47b040db886201848c480db058a163c0ff825701be1bc4379875f0ed60ee42958583201e3cac64bc409071d036e03084311e423fcc64b809301b63d6e37886f30ebe1dac1c7852b0771036687f80ad002601b40ae818d02c2467c1e3803f008a00b480c8f5b1e4a402c04984091ffe068406c858f1fea0e343b086ed015e090480a91978ace169a7fac467099a404a06cc2b3232e3d6c7928fff01b23fd28cfc06d078e02b402290190f9a19d480c901720230f4480851979fea08347ff518d8ce6123206cc09300be097406c4f599eb60f447ac518980c2481c3b586f301b6037c049825d1e4543fe04580ac992f3c842048ff298e7017c12e81e72312037a056c06d20320f1c64b82cf043e19d4056909921fe19d41028c7305663fec8b29149a32e469a056c67500da0f1c84c80ad21ff10c47b040ad80da0f1c1678205043e03dc84c83d11eaa0dd4056806d078e087c84c8f550cea3d8407b821f040a43fa852d0a506dd02b67fe91a3015943fe87f913b8cea3fea87fc58704ba079c39186f301ba024c33a8f2c815b3ff42b5866d0159426633a9016992f01b41e3809101ee081410f901920263d547ae90011e4e3fdc218825d0126161c3ef40d981b246240f24c7382be31cc0cf82db192d1f763ee9164a00f15c41d34ff1806e1b1a7afc5a30cda19cc30785569eaf0d6c16440ad9f263d5c7f88f23200e3ff401b81af012645a41d3872108021bac363811301591fde2c485a70d6e434a3f6d2070b0e09743ee47e78b1244023f2c431085e3d7a3efc0dd2312079a3eec76f0e4e079a3e8c59503fd1f3680983d120191efe159815e8f7b166c1e547b580d644123d9c05f23191ea62bf919e8f4f0fa48f347a5836e43fa3d1c683213118261bd86088f43019c8ea479f8cf244ea3adc67d229106560b98194838306b40e041c7835a071a0dfc1ad037d07160d681c4830b05c40c2417f82e205fa0c0c17103010e361b9838c87270dcc1c9419782e6065a0c9c173032506460b9819083d706bc0f541e5835e07921ddc3750775079e0d781e68d4319ec350469d8cf61a7234dc67b0d350ef61ba83bc8d1719e4345469f8cf61a7a388c75b0e211c163ad87048e971ed43a5474f8f6a1eca367c74f0d9d1ce63a787388dd31d3c374473d8f521cf21fbc7a907ed1b363d486cc8edb1ea43b646ef8f521bba3bdc7d10ef51dce3e887728e931fb43a4473b8fda1cea3bcc7ed0ef11dd63fb877480d31fdc03446cb8f9a1b2a3cec7cd0fbd1e163ee878485131f9c14446eb8fce1baa39fc7e50e7d1b763f286dc8d871f9436145398f7e14e23c5c7bd0a7113463d384d08f131e8426847878f4613423bac79d09a11d2e3d284d08e931e7c26844578f16115a39fc78708ad1cf63c4845687ef1dd41fb42f38e960bca39dc74905e50a2639e82888dbb1cec14446cb8e7e0a22034c6dd00d10036365800c8d871b0c00646cd8d9a0032367c6cf0019481e2c3806708620ee28ecc06123b1469e03391a6a3030df48c0517b836a45ea8b6c68122d9070e2af81c2a2cb019c8b246958cfa1a52898c67f22610e8e1bd83a2a24f163c893410f82f2043a307c6810c1d08d60dc82348d4f19fc35346ab8cfe1aaa356c67f0d5907fe0db81fe87ff0dfc1ff418b82ea062a0efc1b503bd07760da81dc83b306d40ec41db836a076a1d2c37b07490eae1bd83aa8b731a0c2dc46938cfa1a4a348c67d0d211a3e33e868e87970df41e54465870211920ebc1b503ad066e0bb819a8d2f19f434b5205864e1a221d3c37b074d0b1603c82c4a3db165c8f6514186be45028a2c67f2289442e1bd910aa18713fc8614f5580c2019c7aa5203860e0c04164520188b212b2296c0e10055095629685f084a3094417c8254a3ff0f8488251fd8b2644128fdc5af0bb546f62b891bca16f0d6c85b47278e9e1c9a87dc3fb084d0b160db82c521f545fe2cb917ea2f3)) (q (ReplayFast.packedGroup 6 0x1d9469586e926094c3e1e982211a554c2e0bc817b261d4c0698084ed02f2136c0bd930b047e09046ad81b5222600ac214930d12d148860bd817701de095c910530f83b606d42a0802aa6170bec186825326024c2c26d84ed08524c3444fc17902f6227c450802aa61b4c3420584071acd4c366b6840d1cc94c2e17d830d04a605e40bd837b116200aa984c3ed260f4c1c10382151a4d4c1e6ff820f1a454c0e25e84aca60305e40bd8d71260200ac0da8e0f047a0bec186825311614c0617d830d04a64c047178d7102f605dc1bd837d1cde3a2c01d858700ce4c1c707823d0aca081c8a793030e254c1e717837d1d16019c2c3837b1cde00ec2a0817b02ee076c10282211a8a0f4c04286e1260717fc7ca81e72342367a980c4ed02f2136c0bd81b700560dec2a08429260635c498393011c1d4c1e1bd8e6f047a22842048ea4a60b016c042530389b613b41bd84292606136c276837b085208fc45093051ace101c6b6530586f64c12981c54106f64c0c12088a1260b10342058e64a607356c980c21d03b522460bc817b1122223c01552ff847e356a97ec043009a34640b58d54a5f705140c8475b89f60cd43ad52f98152061297bc5710ade121297ac50d0caa055c25852f38d0616d427752f1837206dc13752ef829e055401552ed8cf605c43a452cf854a4b3a975c22f04e94ba61bd837f084118ce31186330aad4b9e8958518a5cb0fc42c690eca5c71dfc28d52e18e0e147296fc18b20161092063c0c703154b7627284df09614b6e0ca92d98e0e146296bc4fd0d76189c96952d583da09ca969c33b0d254b462298472a573140c95c528985f20bd40f79288a59f15dc0ef42778c9a142c355427384ee0c04139527ba4f61e7a966c4530ee94b2e0f682cca5930d6c0f692c7a40609c2962c5070d6e0d8c35647038e061a72961c461021d4b0619790e4a57f1354258527d86a21a7a397c11124f91c36067870c84d31cbc13441d98ae6076295ec64f0d551cbe387872ea57715dc2b98696a5730cec872441387ea104a95bc6bb256b18a434952b38c760b32958c1f722ed4abe1a2869ca55b0c8430b8688a5570eb425652a9817602cc01552a78392088a952c65509614a8e14582aaa543137c213529f845203ba94ec57107514a6e31d813d05994a660f882c6a52f42cc345529589ca109a949c3390d764a4627a8692a51f0fd4207528d8fea1a7a945c1f72513039c13752878e0a1e4a942c24d250715cc0ee5281864e16ec345527f83920aa2257c459095d49f630882aa887f0fd421f454d80ea00aa29fc53f0a9949ee3f892798e9e14527acc5911eb149de8548194a4eb17bc34f52738236060a938c307049d49be180824e82ff027c0bf526d8c821a72935c0e904e949a686992678b12169a932c63b0d39498e2bb81d8a4c3093411685daa00f121402790068a9b15342ed525f827a18ec165525d83da09ba92dc0d7176949662b681d8a4af2ed466d80a9149d49562b29214a4a715b4928c04303b5493e1099214878f0f9c1e3524d8b0e079a925c7152429492603a8f5aa3bf01cc8ef52478a0e1aaa922c07723f9467e236919e8dcf1b9c39247d180ea1f42921c299037d48de2bc9236a483012407c523f83fe42dc100523d809a15dc15281dc874b012c1d2523b8af201441d552398e6a0a0a91bc051075148d60289016a017013c8055017843a405a90bc56b242d1fae2c087eaa46701f4887522b853648aa918c07b220d48be200922d8aca0e3a915c5630389325e2b28c96a43715fc017921a8b730fe42dc522985160b2a913c391244b1d943748084a44701dc8835221810a487e8ae81e6a43b15fc90dc42f0ecd486603c9016a42f0f7c1d34f9780be3e5a90ac039047a453a909c3ef00860884167521180c60ae40f450978aee0772846d08d0cea425a907c28b06b60b2a906c4d30961482e0218090a4130cc486351e980de02428f3c221008601bc80b51d38c5e45b28c4c56d03b544ee07b8426a02f163c2b69011840207fc0ee90b703b53ff62bc81dc9fe70c04129400d81561bb40064ff18af2076a7e6c07123a53f26038910688570b3415c8b1a884b109426b842a8fbb161c033825f085e1f727adc26d0b2a43e2296c1050a5a45d23e8c26d0fa11c9e1ae82ca81bf186c2ab40ad8e4e037c10f806f01ee163c0ff8257015a0fb41f783cf20323f242188061201a3c9c049840900763d6a7e2c35306dd3e4e28c87490f593d7603091d904c2472a791c28b054d1efe149916c8edf08c42ab476989060eaa06fc0df0e4f02b41f78f5c81bf02b406f83ef1fed1bce317848481bf3f2403080ad079e4064903876f0e4e161c3b4825d03d610c43b586f301be050c7e48061015a0f3c80c92070ede1c9c2c3876904ba10c43b586f301ba024c3df90108ed33f2480c80ad079e3e4c7e283ed1ffa03dc9038769035e0184218837523123c8c049803b027e1b1a7c9d2070ed206bc030843106ea01b407b91891e460634049917502ba3e4c07d8ff08f7f1efc06f4fc9815a0f9c1f790129f8f144c0d547bf831a1efc0f54f9186be0c4a7acd0d50cc13d4627a868e9e9f1bfc84f4f1f80da45d2618c59321d91fb63ba86fc8f7b13c424343bd80be1fb2056c0ad077a01bc3de8f51043e02440208f4e8f7b0ef403787bd203230c42188fcc9863) (ReplayFast.packedGroup 6 0x1f1c6a287b5011a47f23dac00126021f1c6a280431c1e1e8c7378d710f6a00b43e247b5861a0c0c10282071c5e163c0ff83e70f6a09d23e3c00126021e8c737802d1ae21f1c707804d0e711f1e10a92550e36463c3e38e8b00b60f4c04247c7842a1f1692a871b0ec60f2464b8ea48f4701140278d450e7305ac6e3459b82ea2ea408e89ea835b024c057400185f60c341299301000206b412084ed09b6166c2e5c4271a76102c5d5459b835a13b426d80450852172c02280411b760904986859a8b97136c2768045085209042068baa8b3705d44f5804100860bec18482a7263506b668c80450086010497f81ad0cde35fa0d6cd551ab6359c17d84db061213a46bc82af091a06b22ccc3e31add00060008d6f0cea35fa2afc05b02f605dc077826d1abe11a610782858b0e48820e3c28304ae4c1407c416f823a36f2068ce8707aa3a7a000c24126020bec186825309da05e426d817b000203440b79113009a073421481c7050a1034989428582ea27ac5bf811b0ce6370a0e3c4db09da10a417d817509d21a5c246930d16fe27ac5d68ba90c2e048c6e7416f8102088a068c0010482020417d830d04a603449838af481a34c0417d830d04a613b40bc84db02f6444c02692590852090417d830904320aac576866f081a39ea000c00100ae05ec0bb826d01dd015e04080f88003000410c80012602015c1c18213038d015e2af8d190482345c17d830d04a64c0418180d104ea015c01684ed02de05d426d8177085234c42ae91e5081a1f143e389eb15061bbc3b187390726033c12b80af050a02541a1831b032a1c2437f874908d2060a2afc30d0606034414fc0f504e906b6236829f1701015e07a8d4880030c34068825726020bec1298001005a06b42af8d19008a010c6b392ff1ab6157402b455f84820a0c39987c1221247940e181c7838e01440228d22838f34c40218e04835b13b426d8d751a92090402284290b3239ca000c0d104ae4c04016800125fe06b42af8057a29e48e438b4001861a0c0c068827104ea4c0417d825309da05e426d817b222610a4026817b02f2444c12b802d0002015c0e3859b04820a0c39987c123ca4c4a2cdcd6707a6172a0e3c17b02f2444c04286e30dca1d7c39a82830482359c6aa919f1ade19cc6bc40579aea39cc120840d043a2bb2000c17b02f2444c0e3805700b605ec0bc911302ee4c7c000815d0b3618060b58dbc8b37015c00084a502d6370a000c5ab1ab2378c120840d0001071e02d83cf0b96166c0e38e8e8b970f3c0e38d6a8b37090414187330f82479473081c78b3646020d6d2ff1ab6384c14187330f824794702804f02d636ba068d2fd038e06b42e58d2305f60c34129930101a24bfc0bd81770f461b9439a93110c011e8e01684ed09c6136c27487a3010a016c02b8e091bae461c70547a382d605a46d78e0b1bae013c8c38e0507a6381a300c0ef1b0906b60e392fd035a172e1029317260d06b60d682fb061a094c98092fd01a216ac97f855f03861c5c3e185cb08161cd4988817b02ee03bc6cb41ad838e0bec186825326024bf406892ff09b6138c27684e90f4600b46ad8d190abe08548a787130bfe06b46af80590fd506b62d58d5b0abe00b410a914f0e2606b400a801705f60c242c790f9112a359c1b98b650d8a18042ab85691af20aa414d8b8696cb15f42bf8d7d1ad6448c6b748959ab606b400a801705f60c24027856b1aaa0a9c2ab82990c0222545b286c50afa17b46be865717152dae6aa81651ab1071e17d830d04a64c0497e80d125fe071c6ad8b6b040a081c98b8d5e96d7157c02285ab005a4c548a741c789b613b4980804508520bec186825325fa03442d592ff038e2dac2af81c3262b1c5c3e1930d0b954c46130828296d701147028599881a022c57641c7808a08140e38e05081a2dac12f85991bfd071e1028045040e071c2069318838f081c2af8205008216ac016817513d6172c3e386d10b32071c08d8db281a34bfc27684db1aea384c98a80d11a9201142148e73081a2bb4103931081a335d4016821503861c5c3768d7509da136c06853158abe35d410281c30e361d8c98a8045009e352498fc16b1b9503462138ea9081613b427184db09d205ec0bb8b6b150602bc068931d81de443298acd75005a13b40ba84db085239cc20689eb071e0e4c98a8d49008204746e5531587ae3aa297ed30105f60c3412984ed02f205d426d817b2226010c026842925fa39cc6ba8d491b96103412089eb262a073498dc11b16fd4c56576820f26234c5c71952fd89b613b40bd8179222610a4980804305f60c34129931125fa05ec0bb8241262a10345b5859901de4c3a2cccb6b09c60c0c0ff85990d5e2ebc2f78ba6a62b090469893152633387c98bc58f03fd4c5612f820f15cd4c46026804302f605e4889802d039a4bf49888d31262705ac6dd471f84be160402c82830e3e079a988c24102ea10342ae91e516d627ac5bf87c504be1d8c1c98123043a36ca97fd31125fe35c2988c23d0482383a987d30f04c20974719530f89da138c26d84e91b0e097c886530582f605dc077530185f60c3412984ed09b64c047278d63260a109c7008243113e102c72353059ac6393c17d830d04a613b40bc84db02f606d4889930b005610a471f820506fa10342ae803b1c864c3c4a1838f011e))) (q (q (ReplayFast.packedGroup 6 0x346469b84091a62444c1268d2323b608f46a4842f1769028600087b5079213b40bc84db02f6028468c85311a46444c2118d3104aa476c2c485af036a34dc0bc817b0bf60e342188d1b04da349c4b4802b039608345a1438d9a6e05ec0bc91131a620f4466391c107e1095669b83d1007605ec0bb8d49085e15fc87c838d1a361e0c3c080ef0ebe1f2412b8255071d14c617d830d037a09340508d190f6a08f400083c90ace13b40bc81750b32347443a85af0b12476c2ee91510a62013c2cd9143026921d669b817902f635242178ba7114622948fc91508b330bec18681bd049a34643da823d02221662403c89501f1166e11185a68163159c2cd40a180021ed41e4856709da0c340bc82fb09c6136c274817b01420f541eb80d11ad639848d191131b7a09347048215047a02c408b8e8f0b3716bc98985dc822f05ec0bb9311050646846c940b1805e1ccc37591090162046c0df40a18f6a0f240508d6b0432045a0e3c42f1ae9045e02d87b502f205ec08b8d5b22264c6c6b380850dc61b943af8785071e0e342958d750ece05be218855f1aa5045e02d80010ace0c3417d81bd0066093404286e30dc21b943af91530f0a48b46b3838d1aea16bc2ee85311abe481c2c392211aa502863da83c9000213b418682fb09b600bc08b81bd042a2dac12680a1084639848ed921b1ce5028605087b5022e085417d830d037a09340e383c902ea05bc4f5889f174203e4027839b1752166c43a8dbc82df0dec17d830d037a09343da80010792159c276817902ea05ec0b7802b036e1544403889d01f2450c45385dd13d204d443a49e9842a00bc7118e9900b21a3492585631d2505be17d830d037a09343da83c902ea013c1cc839f13d22e9407c816f10eb0854017817b02ee016c90d924b010a14ac3719109037e03bc91081231b66372c0f68f5a838f05e40bd887315da21d45758db722a1045e3da83c9000213b418682fb09c6136c27481c7049a382410c805b005e159c90d80851c261b842d791db22a617748a88531022d071e050802f0f6a00041e484ed02f2136c0bd91130846071c6f38205043a388c02c80850dc61b8437585ff035a1fac64b4de782f605e40da817504322bb44ea8881005601340e88dbd02362c320e3c05b014200bc3da8219038e021264bc21d036a05e40bd8c9723b6072c4b4802a992f13b418684e30606136c274817b02ee09c498e438d885e113208bc05b260e379a050c38d0dc2454c2ff86e30f6a08f411b802f00020f242b38219192e045c90d80a11c2616bc8ed85dd22a214c46f3cdff240e161c9108d848a630dec17d84db061213a492a915e8143486c1ba875f046e00bc276817902ea138c26d84e902f6444c21191db1ce60e3c29585310ac21d9c7688431259e44346e592211c66087405041178ebe08f411b84ed02f205d426d817b1c0e444c2118e6123b60dcc1c78e8f0a6215843f58e931c464b3c10e8dbd014327540508116992f0f2464b438d8f6a08f411b83c9071a325e02d80591c46381c10e930b009a18021c6c7b5005e0e32363cde702ca36f21c6c2190109045e3af86c7022e0e325b5c3d7192e4bfa5b4ce6b07ae3a7a1e4d10707c635bc88383e31d3e2da488383e309da136c8878423079239ac3da830d05f6102410c8b43043a0934705823d17552da675b91068b33347417d8309054e0a645c343c9879216642c6837d09da05e426d817b16d22dac8898423264e3ade1f18d4096d700045b485af0ace13b418682fb09b6093499184230bbd2da62cc8d271a321ed4186817905f60c0c0bd82711a92097c5b5911307be0934691823d16d12dae69d8d1909da136c2118d3108122ff22ccc7b504321ed42c6837d09da136c75b8d5f00b22dac8ae84232636021437085ff0fd635d42cc9326a2bb2dac75b8d5f00b21ed40bc817b22260f7c8cf930d1aea02148ae87ea96d73adc6b683d71ace35bc8d1918716d53ade1e48eb6a65f013c6df532d82d636fa995ce2707ae387a994cea907ae39ca993c0010ace0c340bc82fb02f616bc2ef85a7049a072c0da802a9d6f1ed42c680010ace0df4276830d05f6136c18484e9221e108c75b85af0bbe176c12681b50aae495630d860f0cd21a4a75bc02f24aa016404286e10bfe1fac80d8eb6a4ab49540bd817906fa06d4015804d1b6605946ec91871c55495601793271c4e387c6ff9255192f438464b5327805e016404286e30dc244242ff87eb1c26495473953259c4e387c6ff8409047a2e82991c3df233d4c866af8e331c4643e46c3531f8b4a230a982c27126094c6e01780351acd4c662b2924a815f452c057531585f60c2410e9259261618a402682aaa6270bec26d87c4a61b00cc0178d5aa60317dc35892bca5ff085492a52cf809a4b3a97ec5890bed353e3348d4ea3cb057416551c18cea353a0e3c6e50e6a071c3da519fa48a03e287cc09308723d7274ac49102b936de1cc802a9aff013c2f14d7d80b60eea6bcc17902ea013409a4d598b5e457a68bce951d32198c7494b8183a209323e2c6730f892d9615d88dc950705e40bd91c0912b09c407747c78b5e3d7c2d347c58cea1a4a000c0010f6b392c33a8e5a8f4705ac6db4001a6020bec186825309da136c0008d710f4610a473787c71a8a010c97f87b5011a3a2c752840907a22e823dac0012602) (ReplayFast.packedGroup 6 0x1b46cf8d45041e0ef243bc30d0606033c218825d00fe09bc0448bf0901701ec038880a90eb21dc6a283c987ae21d47378eb31bea468c1e4487790ee0f3c0008d71009201c474583d11cde08848c480c3201d21de0008d71009206d40bc817b222600ac1be8e6f07a23a2a054c0a900de01e4405cdf502d235121e4c1651b8d02a602b821d02f605e40da80011ae20124015837d1d16367c2188e4f110603dc10c8d4480af00040798d70800302a46a280571b3e027c0008073079102a602b8d9f013e202a02bc09f00ae351405484311d1601c400040a990ee38bc06784ed09b6027c213830d05f605d418182531c9e09bc12e8a0117ee02a45b6488f88120f440448cc690ef015c6a2809f00de000202bc0cf013e015a43ac3d51d16461c759480b80d60002403c04d26151f967238ea90fd6389a3efc3270d151f260a486411bf11d563e3843308623a3a395c72b0ea91f1e27684e309b613a46cb910d085e364a3c1c43115fd172e0bc8175233111a61ea921a879305a46fa429f9a560bec186829f04a634646a2824109da136c2e5429f800e0a7c68d807700ea349c0398d2b061a0c0c2348d4904e2097c6a783c888d3001c14f84691a351e068f9813a8dd7349c695830d06063524138825f17c511a62c484688b33097c8f187ea8a63159c00e801f061213a42c487c688d316bc07385fa879334846938d3709c60c0c18484e91a9a0b4425b849905822f8214fc0cf01f10a162018774838f1ae435541bf8c9a12b2050c4391199001e05081bf0b2a00042d784ed09b6001c0db87370846138c18181c70402159c98085da838f001c10f80a0837f001c050830d0606087c2c7829f03fd02860e3830d0f6a0004181826f014205bc98740a18f6a14c4181830d04de0a1417d83c9049a001c0ba80a10a96223c405823d0152381c46391ff22a1028605087b506060c3413782850792001c276817909b605ec39b84230b3206fc1e7802b09da138c26d84e908d2441c375473782f205ec1bd80450055166605087b50a620c0c186826f050a0bec1e4824d000e13b40bc84e309b613a40bd8423037e00ac2cc873707ce1bae3758e228e6f13b427184db09d2441c99286eb840e38222ccc08d01162bea298c303061a09bc14283c90142001c3da8d6b1abe354c6ad820704ba14c22afc6b10d2514c61be817902f611a4541802b220a023c43b446989da136c0228423011a022c57f8afb08862bf2142c3c90142001c3da830d02f20c0c0bd8285038e09bc2348d5f1aa6356c103843104ba2bfc465808b005511a6181830d038e09bc276828505f60f2412680a1000e1ed426d85310abe108c23484090b321bac11e808d17411bae6ff8f551b0a161c218809304ba47322ccc17902f600ac44f859912b1157e181830d04de14c40bc817b008a2a0c01585510abe17ec9874599847a10c46c2455f9182023c98488768a6305e40bd83d108d20114541802b0aa217ec987888f119608f43f244699c0a363c70f823d086209745b6438d861a0c0c9824285838e0bec18683c9049a000427684db06f6108c05087b5060609bc142838d23b64c3a1e4c0a1000e1ed400084ed061a05e418184db02f606d4889804308462a0c01581bf038e09bc142838d23624c3a1c6c8c9119a10242188d8e850b357c6a982558862097446641c781ea001a0dfc37d000e1ed46b58e61081203d41be8e23061a0c0c1378d9304ba2322050c00702f205ec0508e8106fa06fc0da8043005506fe7138d6d000e1ed418682fb0606093480c823d040e03d41378d9704ba2b9c04588908143389c00387b5014208346b687b50002161c033817b02ee03bc6cb80930fbe10e4754816f8b5e46ba050c30d060603d41374007861a0c0c0bd81770142201c0038d3b07923a0402d85310f6a35b40bc817b036e08640b79019265a06fc015837b1cca0f4c98c41bf80b606fc02783d31cc906fe11e808524961b8c2b291091cca490c997416f8f6a0f240038d3b1d0214c410c858f01423aa42bf805b02f205ec889821d1cca08041e980850dc2454c6be849102de19b474f416f82f20c0c184817723c9045e6df81651bd502860038d3b0f6a086405080010b5e0f242c485fb000e34ec740805b0a620c34181811704de0a147134117800216bc2c485fb04da03e2050c3c9000e3a0469d8001061a05e417d817b01a20f4c0588e6522260932003c2550a6202843da83c900020e342218007015610246b5816f038d02ae730805b085e10c47398d8f0b5e16242fd826d08d2387a003c0a104aa14c41c684430f6a10041e4800109da0c340bc82fb09c60c0c26d84e902f605dc1bd9113049a476c0e3855f1c123a3c10a823d022e10cc39987371b261bac884918f01de06fc0428271000e06dc055802b0236013c6de455f89da138c26d84e902f605dc02d842f0862384c8868215047a03bc042825723dd071e0e38d6a8a6305e40bd930d22264c6a1c6c25507920e346b583d50f6a14c42bf8d750abe03e2298c2190ecd0e3612a80a108021ed41e4800108120e3473083d50a62476c2cc4531814210241c685308b3339cc10c921a8a630bec186824d036a05e40ba817b149e25ec015804d03a236ec08d8c48871b0284200830d02f20bec0ba817b2226093492b4255814210043da83c900020c340bc82fb02f6)) (q (ReplayFast.packedGroup 6 0xdec20f876680ab2b9c02a40c9800600c4017802d00021c540ba817b1c46016406481bd049613b406680350802021437186e10ebe17fc1c791690ac2345a064c0310006388c02c87b5005e000438a8e070066021437085ff0fd63a3c2d7858901e60c34181914c80ab00cc04286e30ebe05d40bd8255019248b2018c02f01e60df401687390062016402a8d8680630c0c1be802d0e720c3413787b502f605e40f3802b036a21d40178001237e163438a85fb0061079e0178001237e0df401687390f6a1c541868175060605ec029807b00ee09bc141930f0062092c0668401089a00d404286e30dc21d7c2ff838f077a14ac33781e71c7511360b48de2877b00d41c7852b0ac2079c71b42838b1a46c2018c283006239943f280350dcd0a0e0ba817b1c2639cc0198255010a08dc37180cd0ebe48ba018c17502f600c411b80cd08020a0c3f587230e4a1e148c7844d010a10cc01a8d8e850737fc70f8033244a48b2018c5991bfe095470f402f8102001c44f87150f6a000c00382830062014c00e801f0002159c0408d6b005e021437085ff01f201d471187eb1d1e16bc2c4876685073a0403d80ab82d237aa018c401000e020444f800700a6000c3da8715000235ac3d1802f010a1b8437285ff0f0a014c74787eb089a388c03a8754800702ac017803100064c6c6aa91a31add000e000802d015600cc01a80030f6a159c38a8283203238141bd841f01e623241de84311eba37fc70981b70b1e16bc3b3c5f70bb61e042ab4283800200b405580350f6a1c540ba817b04961cd4066841f118e387c1de80f31b1d02ae05588a300b60eb43da802d0e2a0004141873501e602143709153114a1d9c3e3875523b23aa23b3c05b0e2a0214371875f000205d40bd8767192e15fc11b80cd0802107c9168e728e6b087443b428381e623041d687670f8e1d545d28e268157228c00085670b5e02ac2ed80c30bb902ae2c480010b5e228c02d87b5005a159c38a830d02ea0c0c0bd88a712b20214371875f0bf6095c079826f22be0a0c0669315080202ac916838f1b0a40642958aea81570dec38a80010ace16bc2c48959075a399405589450b4a220a141c05b0e2a021437287350f6a08dc1414959803e459a453c5890b5e154c2aa88a68f0316bc17d84db0f0123062bf85871c65228e02d8715010a1b842ff8007010200043d180f900ea01cc3f2921d22a617fc02d8e331bee161c46047a3803a007c2b385af0b12155c2fb84e306060c2427486450d5619bc3074601871e43848a740c988022562016c00f000e011c3d1800f000e011c38a8afd01922e845fb860102d6003c0038047005a372c6c0857f1145325e37186e12212454c1dc852b0afe453c7094bf7801e2fc6079800681932fc42c7800f000e005c00085670b5e03248af4bf197e22bf40078007002a005c00085670e2a2fdc00780070096387c71183d3005a38cc1c6857f1146361a602c4e306061acc3564bf195fa003c0038015002e00042b3871517422fc45fbc5af0b12155c064c0c90b5e005400b88a785f6136c2fb87818f02229a5f8c1e1005a003c1c68ba51b26365c3ee8da0974b01640f080850dc217fc8a987eb0fca481c7474ba1801e001c0258b6b96d60f4c1eb8e8096d739841ea8e648193176c06485dc95fb05ac0078007008e370c007901a95f706d4024802a95d710c43b34ae780aa03cc6c949e9823e07124acc2370199231e20f8e6489db13b40ba84e309b613a40bd8e09118e3982464c17502f6363c6c288c7883e092c06648c19f96469a453c4e306060c24274860f0d1a1aaa452cd8523b2384a451c4390ecd16062c087eb03ce09946c5489f80ee03e238ac001040a227c43b8715053e228c10c81691bb9228e38a8205113e21dc14f800700f2084410c8e1a90ef012443b489f8e2a227c69582131a45227e10b82191c01172e02785ca90ef15cc12581da8e2b21dc44f8041040a22941f785cb23c201ac038853101ee1c5243bc567040a0bec1848877114a0fbc048806b00de01c429880f70e2a46448ab82ab03ba12f433a80ad0426396a38ac715114608347138e1f07a24c82452c0f7000e01bc725820d1c55228e711820d1c85227e037880a912b03c4003489184ca10e4447cc05152121de007803f000d21d60bc817b0a9e1544015480b81ee001a38ac4ed09b6108c003806b00e2391c6c58d631c7e390c218888e8003000475243c9808204d2054c759229d015e1e983b88003015c00080f71ae1015e02b8d9f1a8a01540548e0f0066393c10a83c9010a1b8c884922b1d8e1c5474584310ece160c76586631d991c560548e0f1a8a393c10a80571b3e0f240008d71061a1c54025837b06061ce4717826f044609741ef8afa8e7305e40bd81b700fa00aa38ac0a91c1e39bc26d84ed0842015c6cf80011ae205d40bd880b1a8a0f5c02a871504aa08dc06680470e71202e18682fb02ea05ec01f824f01991c5605482171c1d09562b2803d0e2a453a054c0011ae205e40bd81b5009202a471788751016444c0158e6f06fa3a2c03385871c9e09540788d45006a083c9104255800235c40bd804902f2202c72781b500560df474580a91c5e0c341818d9f04de0952405c80b1bea2244727480b90163a2c43a80a91c5e04f402b8d9f10ee393a448c80b1d1621d40548e2f00e6) (ReplayFast.packedGroup 6 0x39de34e872f0ff139ce19881d102560a9a737cfed1cd705a478c4e618516193c1644e2b9c56396e03681609ca700fc1264e4f83a61b1a725c06f0401391e02082ac9c8742a493e4e3f82a64a626b1c3631ac538ee32786e49c6f0d8485a4e338caa055c1654d2b89fa34aa717c40b0d15387e1458dcb216e1a0470f417f822205fa58ec2e505b62c72101c50f06ca080a715c28d020a0a9a713c31d0d11388e32e86ae9c3f0a2c85b835b0d0607e270dc1c904a1358e2fa85f31ac5058e358864f02c61a4a709c62d039e0ab2707d0bd027536062dd868d048a06f41544203840636046984e0b8bca18ec6984e09827a0b1a703c7c71c0b42a40c94e018f8e497c0c94df789aa13942144df58376359a386d27d0e1a06526f5c68b21a223226f3c5bb2411378e26992a09bbb1a0c11683129b970cc40e9862d0551371e54881fe9a47032c6914dbf8ea60da26dec1c90b7618443634da182f20a3485a40ed864e36840c140eb81da03aa6dbc12b018d368686892049b3f01e40ff4d9b824a04ac0154d9789a6062a6c9d0c106d1363e1ca84249b1716bc12747a586620c1c150824c8407080c3d280750899361e855913d19ed361629d91c89b0349243d28079033535f618382f9061a1dba6bac30705f20aa2075c0eb0055321e6438145156535c6147860e9adf0aa415588ad809a076a455c8ab115a155a6b6c99d1342155a6b5c28f0c3e44ba6b3c28d0055358e19890b521920a3c2ab4c9789f20e5464b848484d344f41a682689a4714040c5465b8cb6348a6afc1ef01da09ca6aac2711aaa09d23b7d0c90ede0c4a6adc0492311355603a82009aa70a3c18947178f861c5a6a7c313219208b42ab4d4d83a609426a4c04b0755351601081609a6f1f4c30c4d318a1e0d943574d2b825e062a693c5f50aad348e32b85569a43116c2424d1d845a16e25d2c4c91749346e90281110c22122a68cc5f30b71345e1ae8312998f1c4437141498292064a64bc4e508412fde198812f0196062a5d2c395091507e62ab8b6903f20b225d0c28b15212dae30987ba96d3192432985568e4f0a2c3934b018a024b7a57ec21524952bee33d912c95d7087490c47c98c5e1f2202bc05b00ad104e222841295cf0c7c9394a91866249fa541c05f1f291cf61bc873c8e7f0de439f445786f2115a36ec1b30db91b2e0d986ca851306cc14443f786ee0fda466c32325f1232e1a5926c8dc30cd437048c9864e0612463c03d24592306033924c914f10e42bf82610b5617c21c6c57507191ce61be8738914b01447f848a38a064b4a44fc22124a522561f6900e910701448bd487586a242ac3fa87c7032618ec09e84b08fcb04b40c547c9851645ca3e3c3510d391cbe19386ff215e060c39792048f6b04743d4c32703051e8e0f691768f0b141c1af86aa8f0713cc2944781a1561fd40c982bd0d391da631784888ecf050c84e449f893e064a3aac30105ea093a39ac14503251c5628c912b0d391bae1ad925c8dcb143c1b286aa8dc70fd426846e18c521a422a6c30705ee0724127409984e209d404c854c8d8f0cc493882a88c030cc40e4927124fd16060278481253914c62ec869489db192c8dd444d86ca3d821f1c417083613ba1dec56f1ab10e360278768853f0fb47e4428380de087c3d3425580da44520f3c17902f62bea064c6270d2500b603980ee8007000c0168d410192045e035889481930c0c186802d101601bc137808700e21c547438e4b1b3638ac12e87831d3d02ae7438e6b07a23a7a017c565015500b6017802d00e2202a058c0c30bb500be01783e3005900be001829f005a00041818309230e34840178d230e6a092c69380b1058e0ae4375402f80060a7c0798003000200b469d91871a4234ac14f837d061a0c0c1848d1b019202c46a4827508660984883917f00fa3534168802f1a4d03268c38d2100ba00048de8d31007a15941be8715046e02ec8a787390e26349c2ff8f950fd616146a48d4d0a62448a055c03d0c0100b6001802d07de4702016c0010ace000c016858f0b4e087c8e0402d8002159c01685890f4602c42d380070496015607b8222805b00042b380030e2a0c342718303061213a413880c900aa00b4035806d261e021c8cb858b0d5e0b2425b80aa805b000c38a8001053e46f401640d1807a15948a740558002001c8de80030e2a0152064c30d060609c418484e91a56390c7298e1b11820324003838d007e362c43a8a83087209942d388cb119a3d7a064ce4300ce394c0bb806b00da362c2c08ddd0872099439291d5152102ae0bb8a6b160a2c043e48af880ab0e3402a8e431c8e394c70d8e3f1b16019c1e887a880ab001c07b802d9a6e34ec6a48d311a4e0f443ee4003800600b40688001000600b41e7808116d646f48d1800701f201cc08b83d50d8d00b6040802d113e001a018c1691bdd00b6079800106fa00b439c830d060609bc1418003079e48c41be802d0e721ed49878303061a09bc00183cf000246f4184932b16d24ca48bf82d101560f5c6c78de31cee10cc017c2c117b9000e00187b5005a1c54000802f0062032439a8e070066079c747825500aa398212ac1b70e2a00040bc817502f60dec20f802b019a014c03a8237010a364c37282612471079e0188003000200bc06487351c0e163c0db802d0ace1c542d780551cc2)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfc464809f0662094c183872e9a931cbc4648307214d1c1e383851a883f107c6a453838a760f2a9c0c4e509ae12229bfc32303054df619a8696a6f749e43fd53798a320d14946d28d0f554dde17f82f505514dd61a29138a6e718bc2465371821204d29b2c1b526c94dbe2818696a6db0d1457d536b864e2e72695c3331a553c8622e8f20a3a70a3c8e94d1782ee345a9b4c67105551c5e39787ac8b931c5c2e45367863606129b2c1b9049d4d8e18e9112a6c316ec001535f86a24b6a9aec23f047a3d1a9adcf010422408a9acc5690ada0aa29abc56b075142b68569156a1670d148594633866a18cc34b5001a00240941058f02a6ab13fc2104ff7866637d415582a9036a366a77bcff71dfa081c77b4ff7842a083c7fb5353869a4d0a9a2c1b526894d460a4892aa69f02f40154f21851a3c829a6c57324a1064696c8190a69718dc1545349855a0aac19881da9a9f0cc46a7534785ea1aba9a2c1b704454c2e37f88cc9a9315c46a4465786be195c98549f386360c6418e89f28e0f1c1c0c95343a5b2064a7c8c67f05163e429a0c07300ea3ada6b3d0c91ace0c4a81cc26104ba40e282ac26520a942ce18e90b31c4d3cce799824320014cfe1a1933d8a361c1c0ca4a87868244648ab8a869a8b0d0c96d401980323512925d2572356052230ec61d2495430646690c122ad459e1b29166a5a713ec969533b8ade177a987c2e316b1433619386ff215e2324345809f261d321e866868a95ab2b5464353398ace436a99bc1ed24061baa99ac4fd090d45ee1b281750cfe0cec864917aa667059c7dc52638baa1894348468f85360a647d141d9a4c60764347516782ee19fc86491669a470a6480447e5866e348a062c4fd066e03143f25331831648f4126532f8a1a464a938c35b24e14cb632a815ca6570cbc1a99300a6530cbc064532784ca40a2992c04d04994c8e18e868aa643047c96840db819e036a703c35b03da0d443d18e0705914c7632a84bd0ced47e668791f9178514c619c8530a6370ce430d8692a6330ce41895315849a16bc1ffc5730bb5026e04d83fe9c1f0d9433f81772192383c87252ff8c9a4bfa989c64f0d5d383e2e78e0ea62313e4277841909194c3e2dd8250a61b0d6435c836ea4df0d54195926ea6170a4c164530983da0d6c86b446388c6183a983c54b0aa217da386d0ab0fea1c3295ec183240a044495e525d8c764972982d25721a24ab2064c4fb01913a4e7498d10a6031af41b74e939d26304a97fc4bd232503661ba80d8a5f313b4711c4ff1c45036e09e863b0bca036a711c5d30c4a1a3a34ac35f1c45037e27f86950d2617342e980dea5bf16342ab52d38c4e1a3a967c6b11c75406e1ae901aa31f0c1c8c740d980ce036446052c786b607b4967870f0ff61f1c93e863b0bca4b1a967c35118da064c067813d25434a8437541c786be193c0e352bd8c22443a852c3530d72193c85252a1860e1e8a939c57324e54a760fb826e85870b0c137529985220c4a93fc24f009249de2b681dca2db18748b6527380860772938d0ab0fea3804183870ca4df08a486787f90e121c32936c56d04a1497e2dd8424a4bb184433b462b8c5618746935257863e048c0c150cf864e1bfc85790ce8e1b0d44386414986920522867c8c9219e1a2a92ac64b0b4d494e37f81829ffb01447fe524d86aa0dba36cc7f10db22b9a925c62b0aad49260248047054d091618c82449a4f17cc693524382a6113291cc00f026948be19a91230d2d48b68a391c8a44b0aac02682a8a4430104111521b8552073c2ef521986a2064a877c3350c6a13ec34b4c6d86a20652594c39f026243ba214c4f90852139424648c7879e231a58ecb1d18da0b7459451f98b8a33a205bc22f016e3caa56ac14702862b528f9c4bb08b247be1ca90eea3cb054c95851e38ade1772095c12b03ab0754156518f8d46463a8eac1b9036e09c28e6d27d06a249da8e4c2a7229a076a8e0ce43227d46fe2f2869aa3770a2c316861f03f146a634191a8a31f09ac1644ecd88b212ec27c8395090908963fa8ecd0cf60d240b990ab0fea06548c780cf0e8e089413a51a182a60534015519fa2fe466603c826ea32313e4887518f86961f1c15f81929aa71a046a95187808e0124156517f84ea09bc2ca82008abf0cd4314855ea22313e4888517b8a0605d495c8e0f0b5e45128b9c6290d62228a8b3c4ff0d2a17347074db78a020ccc6db515d88c213ba8abc31906d1454e308811125a138ce1ae8e3292c7258c4b2802aa25718bc27e912a9c030d4485587f51c0145461af92bca29b0a9c2bb82aaa25b0d741644e3f86ba38fa68bc28b1a2d44ae097910ea2470aa42b98d6ea2270d141b4510f897a42c2882c50d033543e632782caa16742cc1b4501b8a1a055c0cd500f89ce13642434ff18a1e42f224fc453093d3f2e18d8fc9823a060a7cac06b00de09ba707c67d0dca451428785911c1d3d86937836e9ebb0eac91d804b04993d6e2a4854f0bed394e19881d11ca53d5600b802902693b461a8828b05923adc703c63b027a381a766c5e524f93b2e30882a89d8f117c323861f1ae138161a88e0524f93ade14582c69d03027c7404deb864e37aa759ce1d042234b2754c30704992fde27e8bf69d4b1c3c3fd87c69d2717bc67b4e8f85420c4a745c7f10db21ed2740c6d91191) (ReplayFast.packedGroup 6 0x3a246a183d51d4522460d786ed0dce1364273842b1ffa4634849442b85fa0c2c31782aa835f230c03586ed00da01bc00f8683061e1a04182830b036a09bc448890d035e3a0c6ca8e251bd2391412e856d0cda155c1688e970b120b0475f8e90835f230c376889100da01bc035801f0dce1a0c34081b5113e15b411b8557121a0c14187826f09c2066c18584e7058e06bc1e88de51c8219b42c484b70855224646186ed0dce396c182830f00d601bc137806d0cfe17f46c18e831b2a38947228e91086622426c1c305061e09bc4478ddb1bbe37b46c1843111230974603488f89c20c14187826f0cfe17f40cd830b09ce223c6c68e1d1caa162c16884b71121223e33f85fd111e38a46c48e3508620984603488f89c219fc2fe83050336223c6cc8da316d7097c2178c06911f19fc2fe84e1060a0c2c273825d16d63aac2c5843105a212dc4474b6b84ba10e41068afe88572dac6c4842b1b492dae5b58e391c6a126415e826117c12dae4488ed30857083424c842a91870f3c46141af9c9238a47358589041a166475540d9835e0362486ce6d1d120f4475147c18dce1f02461c6e724151f06038920a8ddb06d42b692de89471a0433f85970945171e3e08b6b0b8d1b9e10e859f036a15b496f931f04421a0c3408e5b0aae1bb473180350dce424c33a8e9c8dcf081437386691d391b9e71280591d2e1b9c8da46ed89c20c1433f830b09ce4ea41e986ed0592230c2d28957121a0aec3208e3d128e19d425648c39c72396418783050b4a4ec41388ed304be230a9d4ce6d0cea39fa98fc221036a15b42cf8e5b1a664b7c34186810aae34b469486830cfe4edc98f93a8a76f0e0c84986751aa14b7e341868106fa4b7a9d8c67f1eb54c7e18783050bca097c138931ea7174e2c91b53a98bee352a251c4a30cc14ade74e92339cfe0f4c6a850939a863a241e98e6c9e4f119c2664ebf88662f72735ce2900ce3a0a72dc6830d0206d41bd85790aad03462c3820715061d640684d63847e3c9a161c30705851f561a191388f4319fc6b14743870e162c2d34741866a13d495b47238e9e1462377c11d0f5214ce3bf851885cf0cc485a8ddd0bf50a7e03691e083834edc83e40638cd219b433293b1038208141e793bb276a088410f91ed207641bc849901f20ae3fb401e82b900c648ac38985ff0fd60794848825d248a3dfa0e0d3b10cda19a40e0903b043e48cc9dc41c18cd219b414f8ebf277222541c383cf008a0ea427c93b104421bb41028665212641f480f90570536158c0e087130bfe469c3d082b31fda0b9c244910f08ba396a173c2e704a907060e0924f047e3d348de908e85cf19a433686652126088480f85630536415c2338205070e162c32386ef095214342828fed0f420ae4299872105ce44241b3924f0356061c7a646ef88f222541bd848107c610641fc908f1e9a09442ab93a911610a7e334866d079e47b47f6829f1cd514ce3a187410faa17fc29946ed8cda19a4761452b807208f40d686ed0dde14ac38d924e8ddb2a0c0d686ed0e454ee678c93b920f93eee78c816b1f754ed69da907ca7773c6483783d7210d4ee61ea9086a76f3c641e9906ea76b41bc1e89086a767030421253b1870e162c1e785a6a053082481453a9846e090c44f901ea1c3016410780848a67186429992109b27494c3fc47039b26427a2acc3450e064d8a1c3c3870b4616842ac8b3905ca32622acc6690cda15ac2ac906e9d6f0b6c58f4559a1c219a433685a11d6e156478c4eb78b460e1c59586650ada4ea49bb82ad0b42010416d8eb705ca2c7a75bc09100da01bc75b53a98b460e1c9d48c2f275f0b9458953ad8dfe1ea29d5d37b255d4ea617185a3070e0b8459553a785ca2d7a9d2c4f109090e1e870838689af139426b8484a747141425753a189e21214987c4dd0a513fe69878c5a9dff3fe477c82091dfd3fe610b82111ff14e7e10c821720054e7627c8484a1c315b4336866921c148e680f82171e31438680f8f618426415a1c3c5a30ad6159c2b686650cda19a49ce939f232a0e1a3a2c01b24711c661958f608ab30f4c0b4907d23da3fb21c3c6690cda19942d0856d0ace15ac2d1939d273e0d9c2ac8b3916b241bc8708b4f070e407c849861724561c643a282e7272e067c53b50e1a0de1004233901f212600f491590e107254e7e5a1908f203e424c2e2829b15ea1b1c589539d8b4619942b3866927322d7a9cdc32926ee0dba8cac4f3232a14a29ccc32f0d214e5e0a1834926854bde35d88a2a16313c425c90b08f3314543cc9204a4bf1eb437f90af11921f7c04f925ea3e34bdc2ed868323e146ae3d491ab03254e5657391ab0e694ca635e92c0a5f318a49be528d8d624b4c37285cd25f149d635e9328a4c70d8c35443c58b1a0f122dcc5cd0b7147562e986310d2d415618f8182a08b0d3c38a50398fb6190a812c31b2089400619c92629a3308c468c47c9869e49d2231c3330f910c3614a846285f70c3400185bb05f6094a04cd1d5013110ae09e842a8a5b01cc2964f5f8b3e3d7a77bcef72001393e2b48e4e9ed74a3428c4f65a04a3d947be825f1ed5409681c905520494e4e1928688a7230c8c0c2538f85ea0b2a9b5c79f13cd4116191936aa07f40fc78083d320894e362ba83aaa71711ec1555389a1a21e7a9c3c3430e694e1603c9174a14f)) (q (ReplayFast.packedGroup 6 0x3eac07b840b1e392c662a785490a82154c6b64b178a42149485e4b0f86f614643d686ff215e273c55688c90fbe027c2dd8425161b1ed44af4aad864e1bfc8578e2f119127664bd844512d1273e37f90af1a361ea2453c409080e37aa448d0d10fbd11b637f90af0f5211b4902487d86f60e04278887d090e223e308811101d921f61bd8381274921de29187c38cfe141c85e47c186fe0dec97484230b761dae04f8dea872711b41c9476181ee1d767a29019047a4132376c5af0b6609d2373c53b0a8a177a2ccc11f023627622bccb0f023a273a2bbc41f071a062a0d6c23d0072102c0e1914b035911a61208598885711242238cda871f08fc109914e835f06bc1c78ea287ff1944256438f8dce0e3c7fe82fd06160fa48d1938a853f2c9416d8b18835f0ffc1c783ed07fe11a41c78e5b0dce3ff402881af060a0c2c91b829f0b16163c74b82c91c4a0aec63a429f88560a7c048806b00de223c3e5876b1bb6377c1068b3088d30e3c1f087c087ff0ffc23486ed1a7111a61c78e5b0b1e0ffc373838f114a08dc72d86ed1c8a38942c4821900b2166474843ff871e396c2c783ff071e396c37387610aee394443b85891aca395475984688aef0e3c72d87610b1215dc10c875c8aef0e3c2bc86e7035e1a0c34081b5041e15dc59c4761861e0c146968d290b1209c45b58d4a8ebb0ffc3738e311c6a21dc2348d608af71d7445243ff8dce0e3c45285bb061e0bf412983ff1cb615ec0d786ed0b12163c3b080c311291dae218842f1b451d8669c8d2d1a9634a42d5842f04be46dc8b2475d8186442a1ffc3ff0dce0e3c45282371cb616242c78ebb1c5a3934210c059041e16621ffc38f084216ec37388a509d6136426483ff247510862dd838f0dce229427584d922160ffe0618426871f1bb443e83ff1cc600d4040876b084206bc3418681036a15b44488e8d0aba101c1c787610f861d7411b91c31d2216242ab89431d3a19d41f8475d87fe398c3b588911d1a101c43e8035035e15741c7875d0bfe15b437386830d0206d48c480170aae162c2c78e970422389243ec76b08420ffc18782fd036a15b43768e631a72227c4488e8d04a6101c4538e9119b603c443e48a78d061a042c489690aad22462108d8290fb10cc6ca47dd841e016490f90e08ed70ffc3768e8287ff10842b68da50ada1dac1ff86830d0206d43ee85570b1e38a41068e488fbb1b9c00b91890ed61f741ff830f05fa094c72486e7003e0c3c1828219041a34f471480f104ea4c5a3eec6830b1219fc2fb476b8d0619fc97e876a8f971a0c18783050cfe17dc2fe859504dd1dae3e5876b084206bc3418681036a360c76284070ada25a44488cc88f9710843b5842f0d061a040da856d0f9615b421786830cfa163c2ed887d061e0c1413887dc90fb101c66d47dd9c62394412f8c068ed71084341867d0ada1dac2ed8e708ed7399c4538e75085e229c73a857f0ed6399c21081af19b61f7420587cf1ad21db41dc805b10f9229e3b585bb0ada1b9c341830f0d020bf40da85890aae005c0ed82530dce1f4471083ff1c82083c43ec0f11a651f762b681b51c821f742bd85890b1e39d471085ab23651f7634186810f9725ec2ab476b9cce06bc6c884310fba1dac3e58e408fbb0184341867f077247642bd85f71ce91f2e341867f0f96229c97e8e7487ff0ffc0d786e7036a15b43ee8e670d061a0443e85570b1239d42178b308fbb15b437386830d0206d42bbc88911210ffe21081af0dce1a0c34081b507fe15b46c684071b322cba1ffc4210d0619f42bb83ff1d4d15de2108b0d0fba15dc341867d0bb63ad23eecaad02222c348078421075a06bc3738b35162e11b459983f11b061f72586caad08422c343398b35162e15842368d830fba351a59ac1110dce0bf426c809f0812062c59f811d13a92c3621081af0dce371437381af166a11145864b358992131c59b4b0d89922cc2556c421035e1b9c26c84e7161a48f468f84851b122ab42048dc4955b36243738b0d247a139c26c8d1f090a10845564b178dce3b2443b8d7a955b119c373923d075a37245568d571a8e21dc2b08ec8955b06bc37384e1060a19fc18584e707de484c59d91e10cda12dc03582cb166a066c58b8aad0c8237ea6a3c1af0dce355c43b8dc11a8d37260d786e7080e37162648b2e9b131b9c586923d1a3e119c21081af1d5a15846c48d3d1b83016c01a92269a3f347c6c64da58d0619f42ed4d99910222426c6cea30cea3ac26c4cd830dce013418782fd231203dc1294d838d0619f41ff4d1f961a1084341867d1a3e101c204856d1b06176c3eec56d035e1b9c3418681036a39446c485570b1e162471887dd1d89362643e83ef1d69360e02686e7231215b40d786830d0206d46ab88771a8e00d490e8ec50b12155c01480bf0269355e2b686830cfa176c6b94d1f8dce108444081af165e1a0c34081b50ada2242586c4211b822c346e28d1f0ce2375268fcdc10dce1a0c34082fd061606d415581dd002e010c02485571a3e355c23485891b992c3637382fd09b219f418584e70ae615dc8a68dc91ba212342038b3f168a185c5864211842246d26a1cccb0bde3362448c59d0aad06be0d786ed079e224491b8d4288431b9c27584d9084621dc2104891835e1bb44488d43a12619d495b4891912206bc37691a31187) (ReplayFast.packedGroup 6 0x34f628b8d398efe2b9a69bc1750a0242f2699c35906dd21b607f886c9a5b0ca41b74d29817e431a68fc67f1fe1346e92b928708e5331e1ad865522352dae13d8269844e035c1344b3f86fe0dec28080c108452cee31d9228966f03046954b358516273a599c17308a6331c9c34b3186f60e0427e9372964b1404060818a96330dec1c09334962f0cec0c54b0f86524a8a586c4ff0abd273e314833505552636145835f21f125c61bf837b0bb2030c86f49638cfa05d428190bc92af419c2068f4892a30d4c16348f5888a49ea478c1c90559238e07f811d1319220605584c512a225c44124871868a1c52418c13d0c7612ca40dc81b107a232c4184235839207b411a481586be39823e0c13d2139077611081dc8a130e4c1bf83810f8219f427a85090d761d0444087c309de14140d481a511c6169440a899b10e220f44a0890906864e5240ac8e7102a23c4170892c91cf212c1708852902b0d444738821102a0b7c40248e7a72a23f2471c85712ae238c4a3882511570d449ca488189c614a2284c4f50cfa0dfc1c085088ffb24dc16f88fc8d6713d428386b30a511fce0ba84f70f851f061c989ad0ffa069441c47598a0a12b2284c1770a111b464b485c51165154e8248fff04863cba295c35522b10e4e1bd85530f820e4c10f852b205608843688759040a2cc4837452b86f60e4c3e0855304421b4410f820506fa0f4401e903300ce4ed4031866f210a420c29591688a131424277439386fa154c3e08393043e40ba3e6c0f71e7d0e4e1be837b20ba1f3480987c1040a154c839904701ee0e4c2048f3e8f9b1f0411085528f83154c1e7801f002e02423b2c20d20651d6682683d120811b461be837b0f9a40622e4c0f704a1158611e8f4a8abb45e4238438f8aba00f411f85c9071d06fe28581be8aa70df41bd85531e0e3c2c1e88f0e8aa70df41bd855307aa0f5c82e455386fa0dec83083d320e5070e27992e881ff03fc0e180ab8aa60df41bf83810156257c293851f0a460f4474c8e9d09dd02ae1be837b0da202ac2b046d186fa0dec486456186fa0dec58b93b48aa70df41bf837b0702154c9da85250a42243405584ee8aa70dec293851f0a4639fc73d90bc8a571d6491541c3910203fc1be8b0d03860f5c45383d10aa62c64110821f07a215843b2852b0da11d961be867520951b461be8675206115861be90988a570f4407a80f7040a0df433a8f750a563d0a2a9cb0d01fe070c1e888a707ae2204102837d06f63c2c110821f0f9a40bc823839381ee03d479f852b1ee5070e586888101fe0df40e1839320e60f4c7878221043e4064819904d01ea1d840688f76872703fc1c980f70aa60f4c592455386fa11ae33a9076872703fc014801f002e0dec0128393070a258c21285bb10f90e4e44080ff0a9e15242a0837d0aa61f041c987050fe61f7c3cf85bb081a22ac79e83d304a2088476f43938f8222042a785490a82154c3d488cd022222ac57389cf11e9070e10280ff06fa0dec28e87ad0dfe42bc23587a9119248143ef8037013e15842dd842507261d9436881c320322b9c47381c911420904110903e961b0dec5868b3306f60df45874b339102081407f837b07aa2ccc78480f7043e03d479d902d20863dc42c384311f2d2cce07f88810cea0f54102837d06f64ed47838221043e1f3481590411663019c1bd866f00c641ac836856322d21c848849215110b03dc79c488181fe0f3c00f8017012203fc44088851e1e2c9633a8f12910b0df444283d11e162c6633a8f0c910b0dec78486751e0d220607f837d06f6221444087ad0a3a0f5c1ea8b0fa0be19d482e488181fe0dec37f90af161e23243ef809f0b7610940418880910b03fc0418884961f0dec556846b161b419c33a9060939f0cc40e490bf060e0a9a448c8910f51264e9c488cc930f42bc3ef85bb214d2596302873f8e7e34da236c1b103661cea07fc96501fe11b43fe8971130e05f40148017026a04747d9497188da03fc3fe8987023a11b44b2817d0052005c09a86751f711ff64b287fd12bf149c28f85231d5e3ac485e47fd92ca257c7518e9f0ffa421a4afc9650a4a421a43ece8b0fbd1ff629090bc88db253423684c510f911b607f8b18876b0a2c39743718c2203b20dfc37d070206fa07fc9650a3603fc1b8837b24bd03fe07f83b50f5a11ae37f90af119210343ef43b592ca146a1b8c9650a3a03fc4a6837b0f5a11b44e7895e81ff25944c9854f0a9215042a98d6d12ca0dec1b880ff24be146a1b8c965129a0dec4e791a481ff0df44b2837b20b6419c0b8867906e2146c3d587ad0dfe42bc3d488c9240a1f7c01b855b161a028c2de84050eea03fc3028b0f08d61cf422b89710ffa14e41da86ce961f124c832866b20c1273e26489ce93270dec8338e671cca2c5a4b2c94d064e2c3c4b28b250986132c2648993130e114c7e4811d165f1c043c88470964b2c945569154964b45541bd86ff1192027c85787df0b76109458787b5165d25964a68b0f114e2c944b287c10a321eb485787df06f61bfc464809f0b761094597c4c912bd259658784c5165e257a3e0c98712ca13e43e04b25929a153c2a485410aa611b43d68b250a3235b2592c4cb161f2c3c1bd837d07e22c645928b2f89e61f02592c17d0052005c43e81350d0a153c2a0837b0bb625a44c588a7023a))) (q (q (ReplayFast.packedGroup 6 0x2ae074836121e10286014819d002e13ec7104029814237b40508017003e06ac2848029110102860508017097a005c00f850903562c6409780ab12122502055c0ab0142228428489a106fa14443e1c7ab0a31144685587f5213a20c495740ab803e14240d58017163204bc47340a18f8a028400b85111342131405588568a23005c00f80a110a6144c0d58b3105c2212a050c017003e03fc3e189750f8a20e44d081ab0a2205d427e90bd01420c1418780cf01ae09d44684839898a02ac4a347c38f8a005c3e184c713411f0e28c87ab21564e1c3e147c5803e14244d081ab0a22258c6bc47c3803e2504429854112591ab61a785238bde3daa00bc0ff002e1f1428485270a46147c3e183030d591f160df8016805303fc6028de4802f00a400b87c50a12069429385230a3e04d445c8839023a262a45ccdd51ba642f23e2c01f0f8a24da434c36124d51f164d98869003e235c0d58963134214643d590ab0fea144445c801f03560cec28187c491af26840ce88391316222618d88b290d322844d08869033a14643d686ff111220e2434c9a111ae26cc4348519272e1eac938891a91af388446b819d1285255e18e917c92870d044d989ad10d20c7448fcd4522fa09847b548fd8a0e1a9a46cc0f7084522e61be92af0c7612cc09e909d10d122ce6b0851890db25fc43689b6914324dc00fc01f13660d640d1891f1c41007e0cf886906a206a44d088b3003e03fc28d87ab21561fd40ca80cf22e2228446b48b3803e06a44d089d9034625c471048a18f9225ea436c7c911b121661a892e10e6920361a9922890033db499390588fd70d5486b47dd817e0932368c1110305153e35a91308a93152480182191df115269cf82131e0915061a8873486ff0cbc980401f803e22ca01ac82b107a1f24406401f803e00d404f81a91342068c41c8533272102869af899a806b0dfc1bd842311fa1092012c3231f91007e0d489a1003e250c00f85490a82169c1bd80250a9e418c01a9019007a15941be90750142087c788904f07a6016c57e8d1f1e8d0286012854f06f6418c01a90190aca081407f908906fa41d481a80670da2413c12f87eb0e4244249278f4701e23de413980a08da3088c01ac0ff004a153c844837d20ea15fc1bd9063043a227c82790351e22097c1e980350fb9153e2a785410bbd0e4e1099018804b16ec00f86d10d7a4e643398392803f153c2a085df190e007c01286d120fd0096643801f06f60df41f8889f2032153c2a085df0d7a00920c8c243047a413a012c01706f6009495c908b019a255c4508f48803f007c0d18190803f0fbc2a785410bbe321c00f86d12115007e00f8025065e2cfc1b7819f06aa03ba0c8c3ef190e06a44d08b3f033e033c28e87ab0f5a42ac37f81910d6a200441e896f119a22e20c8c54f0a82177c368886d1e2205a40c8484384263c02400cc6d10b2200446688429a3f03cc59fc017004a2cfc07c4c87835227644d04b3f83460332450c2431141265e1878dde92b705c41794945867e0dba4a1c94312b611244a24943888a111c4a149699e3610247c3495f86523f124a6c23f1e592426170890890ef0d2c57d402f847e00ba3f9cc8724f9070e369868a81ff0dfc1bd81c3134221dc07f84ff26aa108c2ec809f01821fcc41c40ff81fe21dc59f883890ef070c4d089d912bd1fce28c87ad0dfe061419188b283873d6c3f981c310ee20e20e1c4f303864d843e148779a6e3d6c68f8969132e253426387f306f6262c7aa811d070a36ec43b499790d21fcc014801f098a12fc7aa898b02ba265c08e81451b5221da68fcf5b1a3e34da47ec54f0a8223f42ef4e21907203fe07f89ac8da31b444d64ded8fe606fa6f4c0bf0315257e7ad895f037d379627a87c292bf257c69b4d1f8a46347a6efc1af049d37361a88f6a9b8f044404f81809b2b0cd495a4d89864609040c24d338d6a0cbc69949b7936e03fc41e41bf837e268269bc509134206fc7ad491f865e1ad41b748fd89fe17721c9c39312991ff6014801706f60e047aa86f3026506fe0df819f0ff9238e0b58f8a9113238c84f47fd926e06fc68f83650a1e05dc33f8549003e373432792cf135a146418e8d950f5a34dc27e90af13161a2434592ad0c221b4447e90b722360a2c6e34235863a44da0dfcddf046a247c2a785490052007c1af864f037e09dc354815d0bf64b2c3fe8888837f247c35881bf1af326b46ca8b3f13b236220dfc675037d08d648f8513046a0ccc0d54235923e37946e6867f0a9e15242a08029003e005c012835f0c9e263488d828b02ba06fc25e867105560aa46bc9011046a3e426f2c91f1bca0d7c6e64de58052007c13b815d131a377e48f8dcc9ba345cc0d54dcd926e0b6c48d4d8990d224dc6c48996923f0d6435c8d2d034620e435c835906de0cbc014801f04ee05746e080ff123d372635c8dc586b234b26e0c3590c9e0b2c17b8d989b4b0c6c3ea4da3863a1f526ccc6b91f89365607f88389a530cdc69448d9901a03fc46c466ba28a19ac6984d478cea351a6c8c6b10a6136361a193429b134b849c34d83828a4d0a6bdc27f22ad35b6222851a9a3f05dc68f4d698636145c6b0c77f1f91355e37f8fc892ff20ac07f897e920703fc84f811b12052cc60978b309a970d9413b486d90da20026a3c66d0dc9247e48f82d71205) (ReplayFast.packedGroup 6 0x8a4878897f84de431c284824c92f71bfc85792bc92eb04449d64971891235fc242496f8a064ae445185912675258e28285288c1b0b84612449f8dfe42bc3d490b90d11082e33f83130c1a1ac435541e98246346a054c145093d01663c8870a806700cc1058059015207a2123c24704920c4a4acc4f1274214a426e8d7f0911166e2c5859a857b0af415c9026928f3f6c15d8fce92871a4c26984db0d56432427645478a8a0a2c2a3853b03f12506452934d084924de15688a50851164619c931b200243942e785568277164487285af02751e163278784925b16248cb491ba12a0aec81d490d88a61272484c505240115d6025841f075615d434b4017802e4a32481c0171fed239e00b8d4e8c67005c31948d7802e37d2468c0171acd230e00b8d9a8c3b005c30e48c1802e468206fc01701bd22e600b91ba9143005c693462b802e18aa075c01701d51e8600b87a08edf005c3b74881802e35f2436c0171c3d196e00b865a8133005c04c44ed802e13b20f3c01703cd215e00b8d58877b005c1de41f9802e07e2429c01716d1212e00b92ee907b005c8794839802e4aa2296c0170a5920c600b8f5e9057005c8b54825802e457a09dc0170275155e00b85568057005c01546a78a161934353482190423df4218907a904310bc2198f728fdf01c48ff47cb809a405a0eec04303b90a0e15d828289b306bc70b829b1dad128e08291f685070af46ed406b98c22e1c2e28c4080a7014c26c86750d02014c3e5866f035e1a0c18782fd094601ac2b3824f1c9a06bc1828e0d05062ba414d8ebc860b06bc182406b8d021a0c251806b0a96169a182c21304323492035c0170d021a0c251926725be155c461858f061e0c14138867f00d63aea251c017268a128a3e5c1af05fa0c2c3d3c66f05511c4e0d78e030536395a14ec1af0e26385414e8db08e270a6c3f744eb8ace177210bc1af042e380c6b282431ca11366187830509b213ac2c7821f1b3e03d43e5827489d7014c26c8305061613ac33482c889d7005c03686830d021c4c3d380910b3e168c0d084eb0aad1e9e0d091848e271a0c340867d0cfe1c4c8c2819f0d811c4e00b806d0122167c2d186c10aae067c275c02702b51366029867509b101be037821f23c113660298669060a0c2c16584d909cf163c10f8e4a89b303d427384e1096206bc26c80ad0426082470e44d989c2139c25881af01ee02b41e384d90ad6159c38944d9878e13ac18782fd035e093434184d90cfa177421388950e27243427084eb061e0c1413784d90cfe139c3e5806b1caa42048868d77035a3b12251c59f23b90a0e11f8eb4842f06bc14182171c210a0e11f823d1ae5085e1208d5c842333d460785ef1a1901ae6a18bf280a73b0c029866d1db5014e00b828300a606bc70c806b1aa2085c01986830616139c3398ed924561c4c2ff82111c7a06dc2c78f5f04010a0e1418825002e0a0c0db806b035e3864341830f0d020bf4185858f0aae15a42b5856726b23b649198ecf1cba093c14d823f16f90a0e15981af1c3201ac6a8821700660c141858e3d05920b1c8f687a680a706bc70c806b1aa2085c01983050616014c1598283094638f4163807b0f4f3a748d38721221248ac3328ed88947014c341868103e201f40fe8e9d12b206bc70c806b1aa2085c17e830b0ad215ac9ac8ed924660a6c5854283860a0c2c16480790595014e0358d5100a601e43d3405380a63b6c1418e9d09463b0a141ce3d0b0e014c76d81af1c3201ac6a8821700661a0433f8ec30cce3b6491587130bfe23049088dfd00e6129c6d3866104ca164476a40539c7a014c0d78e1900d6354410b803322d21c8439291090eda48ac76c882100e601ec6d38e9d0506481c758482180d635443d3c1691bf90a0e919919b1d8501ae18784e1060a0c2c2738e5d050601ac037807100da369c1378e3d1d3a37f4163825d0572208476d84b709322f82141c1af1c32397410982fd060a136418584e71d8620ac3d3866d0ce60b2416582a90506087c16791e1007e3754246818b0af120ae0d78e19053619cc76c47a79d8606bc70c8e5d04260bf426c830b09ce19cc76c82a9105647843d38dd51cfe12348eb482b802e19b476d86830616139c10f8f5f16ca38f2412d0f51d3920860318bd89037116425c8484901304740c0480584521bac1ad83130f46000c03985bb090e093a3fec01706b608a414590b71b4205ec17d924900564d0494e47c5860e0be41534599802e02d49a745798b3215e2288c27f1755142600b85731ab1121e00b81e7000d10ae0099182881b10ac6644381802e195c693437d88921114665437b9e2205ac7da41bf837e0dec7a284071e710dee205840d20c106fe83f8f4b081241a207fc111213d02863e490a9227900d631d90ba80530d1411a401f9e9e1eb200bc8a1005206844d0819d002e06fc24384c9097a00d407480ff06c243c400f85190f5a1bfc050837b0702427c088848d0c5e189c481401f803e03fc4158821107a20944048345088e14743d587b70fea1b6c40d915704fe4b544024035802e121c2648029034226840ce81bf06fa20ac01a88250ff6111c93c437d805206844d092e706f9121e0508029033a005c1bd83810ffa121a1bec029034226840ce8017014206fc1bd838110da189c246851902221eb437f909f1141)) (q (ReplayFast.packedGroup 6 0x6dc305824b11be211c47f834323560aec09e814511ba4484476424ba60a092a1e5c30b098e1304265854d0c1a00742a583cb0a8600541d48555004e119409c84f50cfa06d40d2851f035206840ae86130b9603dc07a80ad000e13bc1f9860b02e21a9447688df108e114c7e581450dfa36ac3ba46a5a4ae1c04170829b0f224b44495460b8c162042309c11d023e2042306c8e103520b8449245cb8b9618347d783d71f4d18361e983d51f51172e7728ee307a23b9a2a6c30b098e1a94474430b834a0c2c00a80270266172c2a6860d0c261a960d482e11251184e35d84f50352258c091818d003a009c0ae8f8b028a0b84495460d8c1a0c2a2a6c6bb09ea1532306c1a90c170b8440e45cb8b960c2a2a6c6270a99172e0d082e10352213a2acd35112150c2e18581a5036e06ec2dc8655059238cc2ac88468b73237415b832f0575156618581a505ea0cfc30586fd2156172c0db9121027a064a185c55911d206dc00e802711da068442385b90616069c19f815d057602a495988dc8b7320442ac88e90d76211c2dc860b0dfa42ac0a488dd0f0a1504482460b90221564474867d037206ec15283131f96237c1a985cb856e23722dcc2f5062a0cbc46f83430b72355c38445b9836e06ec0a481931c1223722acc015004e4b5c09985588adf189c88745598d7613d431384c70a9b4c3c24443578a164bfa15bc02709d2007415b815b033e0aee16b82db11bd0ade013801509d204cc15281b7037206ec15b854d06260cfc16b82db11be0d541ab8359117a211c4828143227e3e0c38782bb0ff63e1412f86a08a9b36d415c8dac856f0b5c15284e9056e153415d82b90a96155440882db023a237c47483570ab2432425e867f0cc237ea2a6c1b7037206ec16b82db02ce237c6ed835706250ade0b384e9054a06dc0dc81bb036a0adc6ed8fc306260a6419f8847102204747e9854d11d10ade16b82b709d20a94423881105b6047446f88e90a9a15660dc81bb1be60c4c1b58fec8a9b12f426388ed1b0623ca152c1b7002a0074013817702ea13a409982a502b615342ac88470286376415d8df90cda37ba2acc027003a05dc152815b036e06d42ac82991bae0ae46ff45599b660ae46d4454d804e0a9400a817509d204cc18181b5102e237408d8daf05c20a6c4858dcf1b8619c41b742a5860605dc0db801d004e06ec15244e9802a009c0dd81b505520a9c3178134861705d433e833b21910c264a789530ab22492152c2c705434cb4164424b91fe0b8449c41e783da446a023c17902f600ac5f892f080630d54194836f0062011c184866f0555011e0f380c306160d54114824b2146074c0f38da1009202643d085e5008e42dc0cf82a1054a11145668ced238231e2152ccfb18f6470456742a184520c2c0f38355065243246d0803101ee03cc41c826f00f20a84777816b1f110a860b381691dcd092e0f3835504520ca46a9803104960ab42b780f304eb09d442b826e808f0d54194836f0d7a079c1aa830b216a42dc19490c91b4208a41b782a1214615340e98049013217943d086bf0cd219d40cf80f3107209bc02380790966344456a8e0515660b7453a42a183ce030c01881e704960ab42b783550bb603cc37641e7861642dc1aa90b504520ca485f824d03a2079c46b80e322fd079e194822906aa354c0f380e712fd079e8b880750fd500c6114830b06520d5401887a505f60c4a023c07700fa09ba018c355045216e4851832906160a8418981e71f2a0a9426d84e9008e36840c380f304de04d403c8031090a0d54194867506dd00c62e580311a8116e62b38355061616ec00182290652354c0238da1013216bc41280f30a550c2e1aa832906de0c2c0d787a6877b0a2c3fe8681035e265c1de82a8847319e43a4420b868209ec86041898e121bfc7e54103846216e2006c1a318de06240068c831a561832006c1a5191e31ec28c87ab2156082c4cd8be3034631bc0d28c8f0a321eb4857800d19224ab461283331c4e184c30893230b760c7433c87ab2156062448b817306864b6c0c9917d019e017409f810305ca05a45c78b1f0f3e090411c8c790e8e2c9405b828911861c8404381ef03ca3b72006c1a318de06946478c7b0a321eac855819d156a0d0c96d913d270e0b840678be3191230940c4833b0a06062c0d28c8f034631bc48b91731d8e4be4649800d1ed631e42f285d30b9a02dc2ab88c303f609ca0c4c1a5191e02fc5c780c118f20624239c51b088a31ea0c4c1a318de06240d287ad215e1e7c1708c91184a003497c43698b8a0da209dc13b0d551186230814f0961104e010801b12050f6622383af07b10da618e929706d1040e863860117c609f458f40c78676140c09680c680b34b4402c8734807745e4239400d8b76323c63d844507ea146c3d587ad21561de4209840f0076040c18c800c820716ec222851b0f5a1de420983f5081e00ec3d590ab020600365c7800d17c6082e89e899a8207027c222819d156a1f54170827f184a2c7c6958c83070a169463a400d8b76146c3d690af264632443d590ab02fa246448a82370baa082c305836306c2324c55a867b18da05cc84e80d50eea024c081800c8c1743c40ce80cf267e2ad2105c229067619f40ba89170bca4db4649836311420c4c30586930d4a082a4cdc19d156925fe114897e9317) (q (ReplayFast.packedGroup 6 0x6d408b936521460ce419b82bd036a4d9419b881d067224e40dc90a3219a1eb41258519125d045e0788261037206d4499811705ea093407b88d504fa4d1444341178b76000c0dc81bb022e0aee33e9318822f06d40dc833d015e0cc4170827081e303c413081b7037206d4499832b06e214aa078c261036a06e419e80f105ca1362078c1b503720cf417e8367036e005400e802703764d140478053065a0aec09986eb100a0f2c8bb8339058e03c408b866502ba129c245845904a212a41f1889489b30b84196887888cb0d8c189437181e6093219ec3370fb90986011887304860b9444d40b198da098493e40af8aa2150c0dc81b5049a02c49b24039807202bc8a742d586361c0a138c27111bd0af61708271858e09c441a8367036a23cc47f82d50a321eac3d690ab0fea1bfc857909f1c4e0444308837111da4e1c423835d08ca241415e90cd067911960db81bb255e18ec164437186e2116425e910f0caa211c26987c109610b561b382ba858f20d416382a50a66427a163c271106a268c4799305130909c616384c1135220d412584e906620a5c13882e500460b52138c835058e092c27482f5066213641b3824b0d6e09c423244d99326092c28281b504ee1364277827f00461e0c43f44d98f061362184c6110611147e95f852889b325ac4c988b488cb06d427789ae85ab21e4439833109b10b1e16386b70a0e092c00a8027036a119417a86ab0a3e131c09a82d48a3f1adc2838015004e06d429484f1026a1994156446589d2092a16ac667055907a622981e8858f092c2748331058e0b94011888a858f0b1c12584e9066220d401182e503420b6c41f846510f509c60db81b905aa4c1c13844efa1664d8c308875312ea0ab2163c24b09d20bd40db801d004e06ec16d82c7124113660dd81b509470aa444782a688cb0d1418d81b703763b4423282f50c7639da232c1b7037606d416682c9027a0bd40c982a70e12044492942c7858e06840ae432d866213a218ac29900d50af60bb82bc8617141425c852886130444858426584ca098481142fd836e06e41b0832c857b19fc1b290c8854b184c27788e8842f1d448ab40638a062c5a011d345048606dc0dc802305aa03d4137827306c64c1a011c243060a008c334934501ea018c23281b7037206ec37582c906e20d7c4d788d510ca02844bb4063836e0b3415e8916804716949a28243036e06e40da80f5042e008c16a826f0dd64ddc15d4023a68a169410b80f5048615442a181b7002a009c0dd81b5004617742ef88a309fe1a4c6ca82f5057604cc1648655015a1a3c47c4023a68a169410b80f7048606dc00a801d004e06d401180630cda0a9417e82bb12060ab43708135234612f42128465078e147c15e8fd90aa6423424c891085770aec18a42fd8cda06dc00a8027037606d416482cd05ea0d749bb84650d22092c98e81ab02722c9447c851f0d1e400a152c1b7037606d444d84a305c20b249bb889280c74d142d2821701ea03dc1218677054a018c44e42a58cee16949a28543002a0a9444a83a909f2109c26f82fd060b245c16d893285fb4b4c31d85a522a2018c18442a5a68a06ec0da842520a60a9428f86e10616228c18281ab1c6602b414d88f8842f03d407b82430aa2150c0db8015037206ec339866505fa085c27486290c5e0bd42ee83a904de0b2421282d50946147c82944a391360b6c44b4217803a001c12181b70376092c0d582170cfa128c17a82c9060b16e415d8304894706e40dd831306ba0adc48b42178aa2090c2a185dd067a22c400e8007037206ec10b82bb06260d7418a42fd81ea03dc12181b70372007401381bb034a067417e82f5066609bc16482d502b60af418ac8dd060b0b8448542fd85fa090c47c82e112650bf62a885430c52177458088b1135226744a48967089249ea16ac8d5116209ec499424384860d4c17a82d503460ada15ec2bd128d0b561218353122d0a860db81b520524022141c5e51002098412f8f6684870a8412182fd06de15442a1867d0bba014c0db8015037619bc33485a505920b5410b8315060a21e443d829d09b2128c14143158e2623e2182c0f706090b56449887305aa225a150c24305fa06ec0da87a706dd090e0dc81bb04860cbc18984db000616ec994424391620a8412183148a3f26a42e28966862b06e400e81bb10160c4a121c36d05420c5407b81b50486253479b8243836a090c1209008854b0a94121824120090a96794823f1e690a861528329268a0a8428f42a586de06e40dd836d054a0c4a18ac003062a4322196c0e904dd0a86171819f05420b7446e4315865a0ca418a854d0c2223e441a89a90db21a1a2aac6d90fbd153641a85510a86177447c8015004e06d4099811b1f7a0a6c7cc451f865a200c1948879033e20fc57386fd215644fc150887a89df046c4164465836e007401381bb02ba44b40b043cb836e06ec7ab42a1836e007401381bb06a60a840db81bb12a10dc60db81bb06ba055c32a82d08497092c0d481a50c16046c47c424b834a06a430581a5035206841258027002a04cc1e5837105c224e4494884f0f5213c437e90ab08ca1adc076893d0c220d4488793951255119626384650ab224ac3c2873506a224f2232c4f112c50dc61e588e911be211c47f84f10f521bf4855938711da0dc4887424b8796) (ReplayFast.packedGroup 6 0x4e1a3f7c2db10311fb60d287fe89ef035c27b479785c2241a3b5c09f1bce241a0bfc1a102fe219a36bc85d0b2f0dcc1bc8239823a2cbc7e541a7851638ca076c39501da184464b84d70b761dac8a1417f8472069c0bf84cb0d66200a11cc17f09961acc11c44f786ea0ddc36b819484730d0c0d3817f09ea132c11c873513321414270c6bb0a5108e60d381a5107605fc38486ff1f96263c35d875b120e046c84f41a7899605fc0d384f50a5214140d481a51b2a08e440f84d185c2204a11cc3510cf605cc1bc83770eea20b437e814515ce23ba0d3c6bb02ff13440bf881d099626ac0d384f10a52141c4cc81450cf220b41a18802834f19e40b9837906ee069c11c8983105e1fb43da423982e60de41bb82390f2d069e33c84f7034e14a42838999127e05141a1882c82ff13444d5867902e60de41bb8831028a05fc4c187750dfa1ed43f7417f89a220c40a181451226207426589ab02e613c429489730b2e233c3f784e309c219e41bc8377064e1dd437e8ae702fe23bc4b090b7119a22a2418c351135619e441644d1903a132c282852909ee13541858505135619e4265817306f20ddc418877509a21bf4388913f106a1954258813d2432263c3da883a906b20643da890e906314144d58679103a132c13b864d067e12c409e882d82e60de41bb84d10e22064a40ec9ab0d6e20740d28836904b262409788fa903b19e40b9837906ee0c9c3ba87490dfa1fa438487a915ce1a2489f8611103a059c90c8193068624fa40ec11102ce48644838b0f12451e5e3cb8736902f0d0c29b85350ff21c243e391c50325200e0d4893e8ffb141c35b85288fdf0694417473786f20dd40a2849c8b2f0ddc0b9859706f208e22cbc7092279058e19a862902c50b062cb87ee80670b040194703830e4c9409c46d98c2242bc71346d38b1e008a058d0ab0fea02c2076c4f901da481408887f11d02432a352c5cd0045196e36992ac83234d740c8463397522dfc4f5930517590826104821320450bf62cf81c921460bf4363822d0c3e008a315d2e30f691876117809c8c13013493b459981d209ca2c8c6b711f9079612e805f03c9155e10d8702802b00544014551802a1a922a5c0150db104ee00a813a8a8f00542c84543802a25ba296c0150a8d13b600a87fc883700542cc4381802a0e0200bc015002d0dae00a8632861f00544614305802a1872163c0151181037e00a80de854b005418742a1802a2282138c0150c5503ae00a80ea84d30054436424b802a196a121c01509d907e600a81f88377005442941b9802a1cda0dbc015109506d600a883c815f005441c4055802a14b2015c0151061009e00a8608804700542ab401d805600561348055036e06ec00a82c9060a090c35e80ae802b06dc0da80550cde09a400e802705ea4ddc1258271060a0d741af82cd02ba06ac0dc81b5067a092c01180550cde08142a8854b0a86005401385a70d821e142ef8b251d9a04e2138c36b00a909a6334805481e317bc1344055804606dc0da8055041a084c7fd40558542008e416882501e2221c01185510a8606dc00a81b9003a009c0dd81b500aa06ac40b90bf04a2093409982f5067209c411185a501ea176c163866f0cd21b0415282c9089a0ea420d910f02c10b1e0da8d231f490a9644381b90046205c85f882d00aa06d4126833904e20054013813301e219d4337848b054a0b1c7d189390c2e24a240bc81d110d015644381b7036a015440b482d910e008c0dc81b50679209612588870372008c85f881d836e06d402a40f1910e008c11b80f0903719346984235868208d240bc1b9036a47441214039812600e2402c7f5215620140c9481186623e42405d0ab0fea4864402d29b0f8d12e622c84b90961200e30e84fd107a443a400c4ff0d2d1fae35d8f508fbb074446b47d580ba024c87f47cb85224b0a3e0c07d0ab11e9e3248293059505fe26f84dd228605fc8f747a588b24bd23c2c33b26dd1c86009800f02c11c0e02191e88db305e441c82fa8d5714cc57343bd86b64bc4114826f03ee1aac36c870305f60ef2389c16703051c0e1ad92f1045209bc0fb86ab0db220e40bc83bd86260cac87883bd0dd62cac1708b128db30d6c340867f21e21a0c114826f21a62092355c35b05ee0a44149883913151a961ad822904de07dc33e83390d4a20e40bc92988d4b0ce433e835b04520bec88f898a877b0cc41de468f863644da343c0bf1a55184e1ad8307052609d20c8c1911e61032e06587e50bb2430c91e8250881b0d7c8c74247835e091a1bec37d081918360d787ca8c1705dc71b42c385fe0b0a2dcc1af246915be0d78aea8ab306bc80b430b89e20c2a2a7c4fb0add153625c890888c3143423044138026104a295c353223513be278881a80df0fbc03744e989fe475215bc301056d13660d791e68953003451044a78d6e1e120eec56d03b90f2e2e88d1c86e30c9c95e41f986b607e2196c33726610c3e1ad88b885fb159c72742bd8672383a15bc30f110104ee197835902750a0e149860e82771ad409d854e84c31ac4064411786b21ae413b40f184c215442a581b7037206ec0da80f1022e0cac9b2824d0b76000c15e80af057617e41a9836b056e03cc1418f8104ba40f215bc32b037206d445f833d056d0af60dc81bb0cfe0d6418940af865602ba08bc2610372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x141f2817f10a21eb437f8423213d0f761f2817f10a21b5c00242ef85de008a0bfc4fd000a0de41bb817f0a5e19e426b417f800a13f40b8837906ee14d40bf847b1f2505fe29a86b5000a13f40b8817f06f20dd41bb8f93096a3b0474d83dd022e133229ac3e50a2a067c437452f87ca067c43543e589fa00141f2851905e20bb43d693430dfe1c4a23dc4fb06e61ad41f58e7d08f63b0228ac4fd000a0de41bb867b09af05c47c944d18caa203225dc62f1d9912963178b0e879b43b41e68077089911fe3288647004511be2cb8004884704442a7440f8dce46c21f5c32f0d6a1a4a1f0d225058d0bbe22f8d7085d734c422c850f089a12ec258414b866e37a2042c50d036e066a005c33b0d621a9c06f85af0a8500261ca84d7084500161f0883709a213f400281a3001219ec1f2876b06f20dcc28c87ad0f1e11bc308867b0aba04443f183e505b6067442488031099002633d83e50ed60de41bb867b1f260bac28c87ad215e1a2417787150a6e14d429782e105b646e430c400589a213f433d83e1000a15dc1f2885e800b20dc0d184d109fa19ec002893b07ca0b84435890105b6069c48e400589a213f441b83e107d604442528005001215744c4837308fe3b344bc844712950026004846705c22092004c51d02221eb43c7898906e60de42384005822219ec1b9837906ee001400485150f561eb43ba8779081e16ec95c8785071a19c4734400582220014004c55d12ba04bc17088e4800b112433d83e50a6e002c00480050a6a146443887af05b60b9437d86430fc21ba437a8085029605b2252c4d109fa19ec371883687d720dc19d8b2509a213f441b867b06e60de41ba83770a9e0fac7c98e691cbe36e425281671bc11b8e1f2876a8abb0dcc1bc855d0a3113f60bf899e825f116427e86e30c6a43bc0978d2b237a123225dc4b709764912371c50308b218d409784bb091115de0ce883689a320dc1f08577135605fc4cf84d1033a219a2bbc5770dc61ac4388896d13320cec39b898f22561e5a39bc17f134e0dcc1bc85190f5a1e3c238811116491b8e4d889950dc64ae2388c6bd0d6224fa2bbc5770d6226c22bbc4010676140c0bf92b9114603242bb89b10dc612d44c846e384ee1a9c1b1816e8aeb035c6a240e181ca038400e44d182e60ddc1bc84418cf23e4a1f2c37906ee05cc7c943e1888205141f086e3088205141f087ff028e206409e83e506ba15d441d898d09a115d617088711676204a1f0c19d07c112d61b9837906ee39f473c8f9287c30f8422081a3028e051442e8851109a0b84231884888ff11fc24193b30d1a41ba220c3e506ea0de43b8849c827713ec09d43eb8676140c2ba8063009e0e341d585710f090f861f083e582fe1c44430819d10650f862208467092205fc1b983750e6e0f847348e5f099a0f941f58d2e87c3110439b8467092205fc1ba83e1099a3a1425a83eb1a7d0f86220873706ea0f841f5c51906e60de41ba87ab0f5a1e543c7849d02ca11c21f0c3e11d0a0fac69a43e187ba0f8469f44b580e24e0c25a476b833a214239bc67b09370de41bb8f9288831c440bf837906ea0ddc39b883310761ffc24d85190c761eac69890e90f2a179424e813d089a033c22088288e6f1cdc3b5877710de05fc4d3837906ea1f8c24d8519120e18ec3d58795093a04f40a3872712451dde0bf837906ea067443087e30a3221243d58795093a04f40a3898d1099126e1bc837509361dc687185188ed705fc1bc837506ee26944da886b0a321eac8748795093a126c09e863b089a34c406785e5088225f239bc737033a21ba39bc6b122f6219a388c37906ee05cc0a287370f361b54388819305e21e220bfc17f035224d2219d27d086631b23a5c3f900451b8e40f819f0ffd14c6705843a861342bc37f87a90612481225cc50509710f6e1458e0682ff06940d0853102fe1ff41ed417f82fe13c4279895d0b2e209a298c4c1098e14c441c43db87b626c2364c6bb06150f6e0d283db106114c636489830b2e20ba1edc531034a1b8c18586bb106e0f6c4d546e38d922652298c1a110cd0f6e0b9867b06f20ddc3ba83db0dfa3f2a27bc6bb0a6105fe0d2817f0d6e20c4278817f0a0e1fb4294417f82fe1aec41a817f0eb60b8447d43db863a0ddc1bc867b02e61d2c3f88689068a1d2438485370a5e1cd417088170fb218620bfc1a102fe0dcc1bc837707b6255443789b5130205cc1a181a50cf2110c27b86e30f0e20ec46d87050ef6233457388c9081e1dac45b43db82fe19ec1a287ef0dfa0f6c42a882d034a208c208c167213d0f6e3f787e90dfa0f6c221897d034a0c7471788c910510f6e3f787770ee21bf41b98377081e10442dd809f034a0f6c0b881730ffd0f6e33d837906ee1d2c3a487fb0e120f6c3ff885b119a0b843e488411092482442243db98da033c1b9837501f202041ed47ef8cf60de41bb881d0cf60de41bb81a50eea05c43ff47e386e60de495686170fc51fb626087ed0fde266436481a110dd20be364882e8fdf131c293850722a206943f7859705b6243a41cc6d70ffd20d60d28831906220da40ec1730ee91fb6263881d034221742cb87ec9063165c4c4481d898e13043648173068a19ec1b9837906ee260c2cb8775105a20bc3c6814305c211bc238891311de1844088880386664a8a364c7370d92) (ReplayFast.packedGroup 6 0x312244dcd6d0f561eb4874869505c2224c43d889785b63092449c2db0951222e16d8a2290f70cc416d86e9192120ae16d89f8904b35a45dd479995ce20aa2a7c19d0a9d1a861a0888a8a9f207428b850d0a9e2ff4350879913d628fc2208a488f331e6466f8897174d1e6618d83410a3644e43d5827b0fea1f245d746a18f32146c3d587f50f9233b22a7c81d0a2e1a8443d88251ada1eb437f854f05c227dc16d81a713f1153e466909f1f9604442a78b6e90f721ec44989ed14a6225e18c827b26e9224e105851b0f5a1bfc84f8fcb0222153c5d8487b86820f946b687ad0f6e1bfc36d887b13ea222e13d915690f7082c84f8fcb0222153c5dd46a18a2e143435087989077222462248259402146c3d686ff213e3f2c088854f18051e6652782e10e7f146c3d68c490dfe20947e58cf08d43207428b8d6d0f5a1bfc3508a05213e3f2c088854f18191a866b687ad0dfe0f9417086a1142e069c36fc2db14491a8684f8fcb0222153c681460585c2310228bc19d19562fb436f86051452328c28b8d3d0f561eb461487f50dfe1ea43da8111193a12f4317848b10f612f422c850d0c9a206c41a84ad07be47f2302c3f50a1a124428b87ab0fea43a4443883b08b212f43508a3508ce0fd430246a1869e17bc350843b0c764aaa302cd3d02e2145c3d690af0dfe1eac3fa87c9198a19e43d487990fbe3e4c08986050ab61cfa41dc8870a2e1eb437f87ab0fea1f2441d48878a2e1eac87483f50a1a193440d85e508760eb444384592605221e28b88818f5a1bfc41e487fa6d628ca436c365017602cc07980848d2b143434a901b0bca21b243dc7c919491b7e6508bed103a32ac43d86df198621dc63746dfa036033c36f843e90f717bc6614879823a30aa439c5bf0a7121be9bd87c890db033c21f41df9d8e18b4011404983be0134024806290d715ac24642eb82ae197417546e9a15e1ba2433c04300821f1472943ab808a0eaa374d2810dd1219643285fa806716140194865845a362a430c56724d9217e1df858b09651d963b2904c900746c4401485d8a161a5242dcb630e5e278a42bc1691fc9200e40185fa895f01b403884ae8cb31964011407f878201fa42ac2530ae6176a3e5c1510f95214e93f8252841b4d6c10c820c87ff135426983fe90a348c4256484f86422852426c22906564a1486e484b9d8e1f5a424c35504520cac86e85730dda176a38ec1790e39211e9308250908b07246ba90be90833e840b38fd6841b083477d41659f663c3c0b28fe4907f04f4268457384a615cc126415983ee0564890483d946232cc3da8cc0907732dc51a87b5198920e631489cf244a451a41bc76b0dc120d622c84ad00f6464a412c4bd1d8e116487788250ed60efc1ff45d78bae3532419c3450682302a418c4ff06d510f61fa8445087920be766888f23e520b628586b122a120ae7e48c5090531164413c4bd25e9209625e845909f60ce4313854f2266430c803447f897a4cbc25e865108fd208e6328d0524ae299a40fc5ef145520763588d4a90332a6c55f865b1589205e0bc915c8b6b19342da469786721674337876b0d2d0ae615c903290270fc42b583aa900708b412944658cfe08a423247ffa1ea40ca3f8c25304a2013441545b5896634c4922844c813716d404d47ef82b2054400e47e38fa21f8a3c0c3450f021eaa3f6c4d524191f8e14582d08baf175c2e880228fc318a486146638cc60aaa3ecc1af1d1d1f5e2ce85a100451f5616d82e1184d1eee7fe9097090911fe22c830508fe0e749ce460f82aa06640db882b1e55117e22f860e8f3b0c749ba479b8c7646fc1394797839242fc128868d1ae904e600d800f02711e2e2c482728f1305d41148703020e0aea3c3c395098a0fc23bdc2db05c2308a3bbc3390191108e211826e8487090c931477185220072325c6b12002151c98d82a10c96498a322c64505411dae2ea85cf00451d0e3148ba08e6f0c7c0c247178e8619da389d0ab227a32a2388c39908491bd61fb85388bd717ac29c46e98dfe3522371c66f05591b5e30c87d70ce11b3e340911e8d9b0d141a18ada8d8b180c321879d0ce1001600287d48b8f00142e346c3800a1b3a353c0050d8514e600285388d3700143dd4671800a1e2a323c0050d8917ae00286cc8b2f08ac163458385b632222bbcc0f0abb44f467a45438692050c29bc11d235514d62648c968a5f0b941708b1081d717ac34d8583087502de6db833305164a8c8f28413061e03ac05b45159b4242dc0b044fd98aa2b9c52c44d78ece322a25aca1f15ce308a251c1111749126e93887aa88f720349c2852a86eb0cd42dd868d06e911be19881c90516128a211c10b084511061a283190f9209ec850442380f205821f2c4450bde4db21eec28b0e2d0f361a1827b215a44f20bfc32905161cbc0bf43778dfa1fa46c487de86eb0abc0de824486e70c0470042bd85ea38020bfc7090ff21f1c90c80178c7604f44064005800a14544d84005800a2624237817f1269001600b89ab0cf2001427e81710935005e1bb837306ea1ac496984fb002e45143728d4b057a16bc32585df0ae20f3482f43798dfa1eac3f488c91c5e146a1bbc00507ca13f40b8837906ee108c42f83dd088221aa211c00507ca05fc42884fd06f20dd428c87ab0f5a1e5437f841109390f7627e83dd0a32)) (q (ReplayFast.packedGroup 6 0x1d9c5278317176a0c6448f43178a06209418b8c491d8e1a5c6ca4825980e33ec419891e8ecf0b8410582db18922ed463d82e50ecd1f6e222882d0f3b2b3c362d39718f5171e2e386c505111cfe16d8c1e8d8b0b8462081a70d370b6c63c4643863a0c6c52345e7868a148a2e3c0eb0512111444e4411958a4e5c63842eba5b244f2144c0eb02af3284097c445195503ae075849102ae0bac439812f08221cfc28d87ab0f5a42ac857913f05c21e749b693ab0afa0a245e988bb17964c8c71385c38b7a16fc3624289a7564db42be851b0f5642ac89f87ad215e1244895828917fe23145fc93231c4e16ac30a86030b8e40e2144d3ab26da15f433d83430a361eac8558193027e0b8489f87ad215e05cc2488c15063a4c8c71385bd0b7e180c32187db05121a6c0d8874686d315f433d877902e60fd406985e70e92181c32183690fb64a3c2e1869a8f3b146c17087ab215644fc3d690af18022f9c5ea8c19051649ec7138b770c220b945488b048e7f2a3c54b851b24f61eb453e90af017e4c8c17085bb15160b9470d8a6a88231cfc1a1851b0f561eb485586ff215e064c1708411140e27fc4fb882b24f6389c14582e513ca184454889cc8e7f2a3c54b89bb24f60b8428d8a7d151622dc3d6412f90e60bac0ab873f0f3a0b845e883430a361eac8558193027e4cfc02e87ad0a0604bc97c85bb182e4db49d58c0717fa15f433d877902e60fd4069928f0bce234c60687490c0e0da23cec0eb1f8d1cfe17580eb152917ae9028603071323243ef80a5014616f42df85ea85d720941a080eb07121cfc9d5851b0c761eac3db90ab0db61a8417282e1116a02c489f81930f3a369409e84a9178a298c5af8c612452072417548b58a360b843d690af116922de19886ff1f96427c16d81110dd22adc951862f15a522d65708aa5150a22dc53b473f871220940ab80eb0e7d22c653389e313ea289450b8e2703920a2c1988eca91370b9453d473f86822b8c99f851b01ae1eac3d687b721561bfc85786db03261a84172841114ca2ed41708c63017e34545b093230b76386a1c4c82502ae03ac1c4933f0a36035c3d587b721561b6c89f86a105ca0b8439f80b11b4a12a46248bb50ecf1d0c5a4473f904a03ac0ab83890a361eac85587b70db60b8417286a1227e4cfc06b8c4d176a2d2c3a18c7e8717278c4fa874314490e26571936d0bde2b3a1b4c38b071217aa0abc87306d20d0c39f889b0a361eac3d690ab215e064c09e876705c222c418e93230d1216ec30882e502ae2f6c4c68bca82af0b84458927b02ae26345e8415782ae2d9c3008af891632f944c68bd291371cfc43983690a361edc1a182e10f5642ac3b38193027a193499f80d702e631ec1af898d18c219e46d1831d04b21d34446c28705951cfe43983690686146c3d587ad21561bfc0c9813d0ece0b8439f882d06ae2f245ef91731f9627e239fc87306d2146c3db86db0d424cfc06b82e10f5642ac3b3882d171e20b4285873f184245cc50e436981d62b340758a9510e603ac446834111362b841b48a849137226c570851b226a446244dc27d15c229dc18e851b0f5a42bc991868905c216ec30886011549223643980eb111a20b444d8d6d0f6e1b6c35082db14fd223643980eb1119226e16d8ab0911b0b9417086b104ee0bfc53b8aa50c522a42439c82517d9219609e898c905331c43cf8b8c904b03ac28d87ab21561cf456147a5827e001239ed13d19551a560e4911b03e62192315c2d71535153e5cf8a351326329228bc8cd15ce2dea175c301067903ae2a7851701d60bac31582e105b62f2c0d38bda8c5718ac66f8cdd0f3a09f413d851b167a2e9c3d690af2646389c17085bb0c22180461c462b8c56146c3d587b70fea1b6c3e486a1175d18ae28d87ab0f5a1fd43e482e505c233bc5a38c43033a07248668a4885d703ac2a785170c562ffc16d8bdb05d62fe432d81a7179518ae075854f0a2e18ac39e831d0d291cf61a08bad063209ec89c4695868244e413d8baa8c5703ac2a78517033a21b428d87ad215e0b941708ceb264616ec6208e1b214e27521b4c27b06d103ae28b854f033a03aa0abc2e105b62f22075c4910d2a055c31588b51ada1eb485780eb140e1e7c4f240eb9ada1eb485786ff0f5643a43fa83f5119a427c7e58b7716ea2234089936d27564bb407593230bce181c39e88728c5718ac3d28a5114a627b413d879c8f4b082c5da462b868227cc1f2913904f627d416d8825097a1e945c841578d2a20a40ab8c090c5628020abc89b141220ac9d582e106ba055c31d922913ed226e6b687ad215e1bfc3d583f5092205c484f8fcb15ce044c4588bd305b6069c5f24829913620a45288a530f3a09f428d89d70f5a42bc9918e2705c216ec3088601142120a617088b90c5718ac28d82e10f5a42bc99182db0b76429c6228829184122e662581a705b631f244dc3f507ca35b43d587ad215e0b94170889b14ce278c50b88b7a64636f4713489b85c242bc37f849102e2427c7e5811305b6226c458c6792646389c3ba85bf12c9226e63281a719291a5644d88b10d2a22d65b68c091326280234acd6d0f561eb487486ff0d2a20ac46682db16cd22c64f988b1176a082c52748b1868235b489c87ab04f643a434a88a985b62e3a44dc89b1139228616d8bdc913b0b8416d8c7b034e) (ReplayFast.packedGroup 6 0x2b9c254484f814e06740cf837d103a221c655483385ae30ba224c4510ee90df6053801701d2406c224837d0f4b22a4449877f8a6623323b8c2db192116c62d885de86fb0d84074910502aa053c80d822921e202bc8bf85e5217e0df4074901b04520d84882814f02aa02bc8bf90bf033a1dfa224c0a7033e04bc00b80a7089206740cf851b0f5a1bfc3b888cd14611dc60cf8b9a88930d84074910502aa053c0ce819f203608a487880af22fe179485f8771089203e40478c988ee3406c3b88cc28f130b6c649437da6da112407c808f06f91dfe16d8a2518fe309c69c8d6c8ef31eb46b6477190ee146c50c8d3918351c1e54285c515c104061ad9162814f040405383690e0d17ae19b80bf218e0cf42ed4415954e0b940e48a7886d30b6c006433d866e08a405f8572825b08a419e40a78a3204043d690af014e1c1c00b8655025a140c06282e1154a18a414582bb83ce48ba096c655025a1e7c1708aa705ca079c53c412d82ea2a1413488370bd5040605381011585049e0968127032b038c073801c814f1c1c08080a7032a35b400682db1955065605387070f5642ac89f800c828342fc59040a78a32029c1a18707002e1eac3db90ab0db642740ca82e1027a033c3b386552596483c0a082e515d105068ab813f84fe2c4a053c1011066005c383877f018a0404416833b0a06095c2488157014e330c3d687ab0fea42ac159921918da49f43e38141027e32ac4988cb306d22e6a053c7ad0ef21eac8558459097a189c89984850b760e0c9478415195e2e5449380a724321e9463640c5818a0cec33e835b02ea02fc85b878900c503161ad81750452154415d80c501c6039c3b8477f8e0e040400b88330f5a42bc0ab8cc10efe0d6c0ba8337045202fc36790c70ae616ec13a868b019e0ba499e4837866e08a405f80c5067a431c2b992830bb616bc98448339ada32aa415c15719821dfe93d8b9a8ecf0d6c0ba8337045202fc69486cf0ae609d2383cfc70203068c0804651959e2a1447a8ae08bd72a94570865b15a1089657388cd17110406112801702020d543b3835515c21af469685190f5a1bfc239cae71549040608b810106aa345435e932b1a5a17aa080c355020219441148a6326561c1c28c4101822e0d543bf86bd265634b43e190ab0e1a44fc114810108e51dfe1aa877f21561c3489f83071c0232423bfc6fd15ce2334630803117891d9e1bf89c882031eb498581008e0f1eac3d690ab0dfe44fc4604225802e08944e381170e0e1d9c855913f095249c453247678fd21e7c4f84707822e0d541148a650ca31c343d58d6d149d08964c98225150a0cac86787ad044a0de66b68ace844b0c9c4c9811706aa19445e383790e1a08941838e01171d0de619383788ca3045c19590cf24de1eb46b68cfa82031eac3d690ab0dfe44fc5738b8b02022de22f6ca4f11ea27c225bcd9509a613547639275065e20dc696865105fe20e42c684b68bd7318c16b8c9287ff112438340eb8a321dfc012401787fe005c075851d822e33b21ffc01717fa005c07583ff033e2b321ffc0170142336a1dfcbcb15ce27fa15fc3bf07fd005e00b84450ece03ac67c844522aa2ab4419426595ca1e7c544405d97a22b9c5024017802e03ac02e819f1529005e075805d022e305c075805d0346063400b410186a63f1417b8e0080bb01740758117033e21ca02ec84f01d6045c3b3805d03460ca40c6851d0f5a4e5c45b8c910dd212a202ec1a300ba09949cb88bc80bb0d3499e935300ba05cc28e87ad215e1bfc8228f6b105617b40d982bf020232442f584a891771cbc4e5487395c614743d587f50f922b3a432ccf90f3e2ed2427c0eb06a6067c08b81a310e520ae28e87ab0cf63dac1318747104a318469e8a62904b0c9c4274265a72e289212fc82b04ca3da412f8f628f831eac8558a77227a2d2231bc5951b3d075631b813103a91e7604580f88ecf03ac93a87670f821e742248825199e2fcc0cf81a30a3241141a78ac914761eb431d93972686047437f8c75027a41544068c348f3b14743d590ab01d61f040cf81a310ca005c3ce82b3117522de28e87ad0dfe22dc9cb88c1895223345c748bf944a23345c848bd9a7a309a412c44919b1005e28e87ab0fea42ac5028a95104a34f490c87c7002e2f4245dc51d0f561fd43e48c7b06a621ca45cca89119a272a45bc51b0f5a1bfc44eca85119a271a3b3c7c101d61d9c26186bd088a33ec60385190f56067c44e90569067068c52747678f8203ac3b3932b0a361eac3fa90ab10651e7628d87ab0fea1f243ce48b5989234f4527489d8fea2272432c865182d22763e480b1159d21ce28e87ab0fea42ac43287c9149e2b3c69e8e0105163122432cae3227a33ea419c79d104a44f43e48ae29057414481b825d1ef5209654a87d9a72e2f8a3e0c11701d51d9e0cf80ea803f059c00f400989f2002221fc445087d0a8e15187d88e731ce43e041e786b6079a296c35b0a591a5e193897a8b8f1ac44a140478606011a276c33109d90df617082db18390a261708c4e81d703ac1be828919b60a242e38acd05d62ff218bc0d725b50a2614485c701d60c5c34b8343088a301c67c831d0ece247c67d4767888a1d9a3edc2e118911d9e1a1879d05c24d0c4328c488d2f1114567431781d611142e382890fb620cc5678cfb180e))) (q (q (ReplayFast.packedGroup 6 0x5c43780ff046e100c28c87ab0f5a1edc85586ff215e1b6c9c388b9082627d43cf86a114ce282433e858305160cd468b822f05ca278c31483e10f45160e1708a16882703fc43782370a321eb437f80ff119a2f1a034c5190f5a42bc71386790f6e1b6c3a787ab068244640b5816700d1100e52e877f178108de11b87d50dbe100c28c87ad0dfe0b9416d862911ae2c8a201c5190f5a0b9416d86e919290e2e16d8c8c846f078c14582b3046e0b94201838b0a321eb437f84128807146417287ad215e0a5c11b88b10a321eb437f8331213e044415381c910b50ede1728b5685db10ec7c9825b87660ec422a838883c70b8463140698c321f4c32386dd0d4e0bcc1db81e304b201a20e5c2e118b103fe43781cb10e2190407f825b0806003412d886f01fe072c201833302ea14643db86db0f5a42bc438863b0dae0d1414585830d42455c3cf827f0b86140c176835b03ce46a4152922e85db19f454a862905da4be22e1c5c303ce067453c458384b621bc07f81cb08061b5c0ce8a84880714643d686ff10e2190446085190f6e1b6c3d686ff10e218ec1a284030d42455c4668a0504fe079c4ef4403851614643d686ff10e218ec36b82e515ea27c444e8403213e0d745dc8111059218bc10e82ac87cb1b2c33841cb81fe21bc00b858304b621bc00b81cb082a096c43780170516176c607887107ca18ec28181e70c5248ba1bac27b044e0dd21f2c5190f5a42bc438863b068a18040f383e522ae1e7c13f8b548c0323745b845db8d422ef20e5c1cb082a0d1443885190c761eb437f88df03ce176c4f78d7b13b5176e46683e585ca2bc20e5c3e50396105639187568827427c0888b3483971a845d940ff84b621bc00b81cb01fe160c43886410a321eb437f82e5163e12a431488d6851335b467a40ff8396096c437801705121b5c07f819d05ca1d0c53b40ff85ca14643d686ff0e862cd407f89de85130b943a18b528397096c43780170396160c4388641001a1fc20e5c25b051621bc198801705121b5c438863b039602fc2098dcb1ce6211c1988297035e105468b85978b2e1c9a0e5c6010a321eb437f88710c761b5c145833105ca298c5708b5f063606140bb835d1b96027c6ee85db0395180628c87ad215e0c740e18e2705ca16ec30890a70c02277a144c289017e342c209c5190f5a42bc438863b08250a2617282888fe30b9428c87ad0dfe21c432086e914462c8420188d70c5e3212374d0af063a389c34586110b76180485389d08b87067454b441386620c74713868b0c2216ec951841304a61fc4180920300f248a2144d155215e1bfc14583310512072415482a70c220444713909f14b50a261988b550dd2276a12dc86f002e170c17088eb0dae096c552819d0a321eb437f8b87119a285212dc6d704b60674552425b84b60c6c50a425b942a0d1489b82e510e23dac2f285190f6e1eb436b8403154a2c4c055828902e2190431d825b17921bfc2f2930900b9096e19c91330cf6096c612874d06ba0a1c164916d03e61daa475c2e118a9170e4378367002e144c2e188710c7a18fc17086c118c2146417087ad215e21c431d8513063a070c34488f70b7a16fc30882e50c8e19dc58987d30b4a3c9c30c480f836206cc4ad880e8b87170c22282e1188d170e9d5851b26da15f43d690af05c223ac62b831d05b61a2c2e1868885db345c2d991031ae90a1623882ed0509100e3c786ff08a6047440492ed080611c2474d275189d072e1298251060e08ac0e582c70595237e5b888cd140521be43788df11c3068c66148df91be21bc00b819d11c11e6e0f6879b266d23960fb80870445238656186d71971237e0d1886e91bb1e7c60848db97c244fc54948d38f3e2ef2437c86f11a6330a46bc1c9108a371c15648d58cfa0cc40bb835d0516345c6ee822b0c52372c91281bb058e48a2469c01714ca067c28c87ad0dfe2b9c46688d318c600c45e348d39a1a2b8c1bb8c1690df005c28988d3035632e428c87ab0fea232c6378a310a321eb437f88cd15ce21bc0748c2f17360cc42a890cf198121be5f6886f1955234e0cf88d30dae14643d587f511962ad436b89c70a321eb437f86d715ce1bfc44e8aa506561ba49958ae091a7067c467819f11a6067c4368ad691a72b5c607851926a641143d6813d0c761bfc40684fc8a2b466428a48cf99124e5c56b48c59a1629644c98bbc9187270c5738aa090df111443748bd833a2b0245bccbb24f611146544887995a1e7c5ca481f95364c8455f47c3811203e239fc34f103e3daa36bc3511b05147631f86d686ef0d346c143118ea20ddc8ab40a784d20c442764017814e1f0c28e801706d204ac302415985c21cfa095c65506b605d4199852d05163b1c90781592352008c0a882a5229a04ac00e82a9045e0a8a436c49b0a31213e9cb8c668f8714743e1801701d2406c053869a803f0d0c28c801f26851476053851d194120765738c2881d728a45c980eb19391f0e28e8fc68e1b1af46ca451d833e029c28e80a7159a005c05387c306aa42ac386913f060e380463c437d983e2b9c50d412f937e2b9c54e40a786fa029c00b80e92036067c2228c7b05b604ba1bec37d014e005c074901b109e207443682db10ef2e3c93d8c9090db03a4226815520360d84114886d22fe42fc16d887398f635b43d686ff184a) (ReplayFast.packedGroup 6 0x2f1445783f50cf24c8c3a485bf0b7a01a20a0c5ed14c5029637f88cd088a2ab45db405d802e03fc01a805d014a14643d587ad0f1e1bfc17086b10eee42ac9c3814106ca104c6278fcb142905064e3828515a103161b28423089902960628365259e104c3bd405d806a03fc33f801702ae14643d587ad21561bfc9c3805d03fa0cc4052822903ae345c445822926ce027c16d82e50281075e11489c926ce0b9404f90bf14ed029619881d706ca0294172889313c2193c34a8d30814b14643d6878f0dfe1eac1428d010c5e029443d41fd8a321eb437f823680bb14643d590ab270e1eb48578e270c2201740fe8331044a02948678892844b433c4e341fd8a320b6c3d590ab270e07f4439864f1a62179411282e11429089628c87ad215e4c8c33c86ff0f5643a40b88aad213e4d9c57388b50226101447b82ec83a3096c21d405d8a321eb48578e270c22089402e80a510f6224a052c177102207446ba405d8a321eb485793230b7a389c2ad831d05b619e43c786ff0e9e1eac02e834105c2203c6248a1507ea05c4142909f26ce02940518f93022601a2112c5190f5a42bc713861105b61eac855938703fa2ad41728a9505162a443e041d78a321eac85593870f5a1e3c37f89c905ca0a1484f8ae714f22b4c0888aa70c5e23c20e5c163006901a622a806882c70d9c7e3415799ea35b43d686ff215e0b946858e27264613f46de8b528193074486640c594b2007c56b4035818a03fc00b815702c6072c0eb819d0a321eb437f87ab0f2a089419a82a7119a4b3c50c81470d620324372803514590a9e11283350a321eb43c786ff0f56279c1428261172d089628c87ad215e1bfc11288cd0f3e28ca112c5190f5a42bc37f87ab0f2a43a444c89e7173a05c433c87df0f522324556840502263e4c4438455044a0a9c29884a0854f0ecc1d88388844b04f424a844d019e10f20ebcb99033a28bc20188cc839703fc0e5815722e6058c7e341cb82c6055c06280ff002e3f1c19981d70a321eb485781cb051626343278815085601e48ba91c903ce0ffc3cf8b9a83af22dc5cc416382ae372407f415782ae067407f80c502ae068c0b185190f5a1e3c0eb833b002e1ac406488a32572184431285df0b5e44940af881f1b06051419f8fed0cce1aa20ebc0c502ae068c41541cb882220a43cf93971501058e0ab81a3002e32e20abc0c501fe055c0cf81630a321eb437f851714164b3c16b8a1882af144c0ab81aa82c714643d686ff215e145c43f4157818a03fc699801701fe055c0fe83771b0614643d686ff215e01ac50287ab21564bec06782f1272e05cc8748a4f07ea11143ba88770d72178432791251b824cdc2f2842b0bc6075c21d84932042423418a8fc080d70894573806b0fbd055e46286b5118a0cbc7e281ca818b03140b182a702ae067400b80bf02ea03fc65c9173065608a41b1833d0bd642fc3d085451aa90cae19593971585055e0628163054e03fc00b8fc7197214643d590e918de051c0ab836502ee19fc1ac822901d214521acc33104060e2c0e4835888270cc433f86b10c521b8480085cf0b8d0e2e63782dd1655055e22680cf02ae32ac7f2843f0bca19aa1acce2b04450a9e07f835906620dbc35c80fe82c703140b182a7033a31bc9cb862a86572f5c1bb8aaa854f14643d686ff0715058e062816303460a9c07f8d33033e14643d686ff0f5642ac0fe8d83272e4bec17480cf1092027c0c284a8854f005c0cf81a3039714643d587ad21561bfc25a913f1185058e0d180c5002e058c0e5819f03f908de6308ae714c507f628c87ad0dfe0caa0e5c3770fb1058e0d18519033e1eac3d690ab0dfe236c0e5913d1185031607f867f0a2603141458163006242dc30581750355058e062816307c203fc1af867f06620a2c0ba8313045608dc4c68815054e367c0fe830e846f0f8405f835f0cfe0cc41458175062608ac6ee81d3049648a488d8d9f03fa16541878d970d5d058e11b80c5002e32e407f81630a321eb437f83310cfe0edc68b81d1045620f41458413054d10561bb8ac283a307240e84413826204a416380e10899074633f83311a2e08ac1af828b02ee37740e981d104960b1c69887e308990ffe5f78377158909960f9911a818b09941ff81a3082614643d590ab018a1d9c41b80cf01d24bec40c4413802e30b40628cbb106e196c65844038dfe1de4654426581fe005c1ff81a3033a0edc0d1826487ff14643d686ff071608de11b80fe876f2b0c1bb8bec84cb2fac45e82650e261eaa1c5cc2f15ce28c2142c17108a63f24404811d05090cae23989c684cb35b46548237865636620e5ca4b15ce311a07fc23701fe21bc00b81cb071614643d590ab270e067416d8ab8839708dc07f886f002e0edc0e5840307fe14643d587ad215642bc9c3828b02ea0d6c19991a9033a099428182a525f2486c91743ff85162f040ce84150d9a2b6c8ab827f16ae1e8c2d2813d07fe3342201c3b71a1a14643d587b721561b6c9c384128397005c43780ff046e100c0e54413833a2a243508a98876f0edc28c87ab21564e1c2c184128b870a2c0e482a722a62a422c1c3e1033a226a209c3b7080714643d590ab270e0b840ce8aa8876f0b8462c83b707c302fc0e490bf0f8a08ac187808703e24a9a11bc0ff10de08dc1f085190f5a1bfc16d88be87c3)) (q (ReplayFast.packedGroup 6 0xa2c0fe8cff05160d4c0d1819f14be2b740128e010df90a265e1800b197e0a241b3cc8f0346067c52f8add227e1c2437f802524ea33fa1acc00b197e0cbe62d86bd065e3f1416b8c8e8513002c65f834b1a22067c56e92c705110d2e0058d33197d0cf6313832b897a11644b843158992002216fc65503da4cdc07a8222842f4354434400b80160caa06fc59f0045002e06f821700160aec169c2e516b1002e56e80df1a22085c0058ce909fe0cf402c40df801633a406f8217842e33dc6888c1308822f0a10bc217191e002c67484ff05a6157c62d42179786304c10b8cf70882344210bc217259e2b7210bcbc318260c541a082171b0e304a15dc0e903da1bac99b8599046308c486c4243850e0dd211bc425084e0e7c1fd801c820718a414581bb0575037e1b186b11c4608dc06f82f704860a84081802284871ac430d912e846f15142fa82428417174c418400b86562f0c0058a5f0802082c16f8d11068a05dc46686fd0fea19f41ae82e118b60cd4314828b1a2e2cd49128237228e499491442dfa59e0caa105cbc314be233437e90ab06ce2b741a187351a0e0d2c688820b227e4864647813d0caa483c9658c5b05be2d621a5c82d0655002e005819d15b9002e19583430016344419d85031786016431492f905160cf42dd82a9182606f418a8245844e1a84395824480b30b8462d400b86761004358917304c24ae44518c5b19fe1b9c0058611023e0164683433d851618a41ed922e86570b6c64742d18e620b42024c33b0a064aec024431584f62f0a178c79108e90bb617f82e9860e0b9e1478274854f1a3489142899826028467b4285860e0dca105cbc30416297a04cc3390452093c86383630cfe36840e980990bea17cc3d084db06d5096e1af931283670d7c88d92290c6e1aba0d8c1b103661d1a105cc13041632fa123c1730cf6112443a422589e212220e8c327093d072e0e490bf108a223c3e240b1868a1bf437f80b11b7d03c613d80f082c716341f8415982ea0cdc23241578c9a1642064c13d097100d609780c9006a0b6c65040c9806a032463c412f81d6372405140eb81d606740ab40eb81d6032401a81a302b204ba09dc147028a2aba097c84f157503ae06480350a321eb437f812f272e0df2064c0eb033a0322075c035159a03ac09d80a3006a005c4c6813d02c6360c1a18ca082c7363464f413b802e00d40648163034614643d590ab048d03ae0d180c98146032496780c90a2603ac0d580a30d6a257a075c0c9014600d40758a0f05c228a419786b51f8903ae01a801701d604ec28c87ab0f5a42ac37f8ae7044904ee64f801f159503ae06480a306be19fc01a80170d6a0cbc07585190f561eb485586ff025e2b9c6c1837725f60ba41df80cf1f9230ec09d84fb09c60fac96086210c62154430986e70edd03ae3558c3c819300d452280350146074428c87b70db6096c07580c919460b945a2864f03ae079c0e540c98f5a032465087b70db62eac3508bfd0c9e0b9413fc1e7168503ae01a85190f5a1bfc075425b83a23f1a123cacd270e3282112cc29270e04ba0ebc64f1a6220542ca828b02ee0d7c33f82e683a300d40ab828b065214643d68ceb0e5e29120abc0350a321eb437f8a4501d72b9c62040a3806a33b411280a3006a005c0758c7902830d2c320871481d7055c64f40a3814607440ce803503ad028e0e88225028219f401a81d702ee0d7405183350516345c46a823701d620e459d8870814700d428c87ad0dfe18140514237a1de18d42d982a9048e440a0fec4fb0c6a48ba0a0c1fd033a005c01a81fd19ca14643d587f511961eb41128ceb18f242bc6508a450c860b840a08e2718822eac308805c844b067c0fec03503a2075e36b8acc83a300d400b8ce482c730f4170816283972eb43508bfe831749c45fd405788a614643d6878f08e21ebc37d87ab0f2a1fd482287c90c7618fc9148539027a1db4486805702d9058e0d18c9e82af0b6c63b4141868a44dc28c81c30f5a1bfc6c441198aae03e207fc67b069e41143a6863d0c7e0f92051c81d145101ae0a38145155501a632080a880bb0cc40bb835d05164a8c91282a91bba372c15181bb0b2d00d600b803500ba01a40ce806a80d301740ce801701fe00d402e8069014614643d590ab270e19448b982e11549028e14487ad215e234c68580a30d62228c30d86250542449446740a385c2028c8b98b830d422f3a051cbbf0d423042034c05d033a017419b803501fe005c05f806900c6140c8b986b10eee044432586930c22028c28c87ab0f5a42ac3c7938725a22b42051c2890f560b848558bcf188e44f4550406b8ea21d5c855874f05124e1c1bc406980d214643d590ab270e05f417282e111262a941f08a7680d302fc19b82890f561eb485590af00d6303c2f590c70be616ec99180a30cfe0d7c327876701ce01a2035c2890f5642ac03540a5950a09fc53b40a389ae2b62035c55d15ad01a689484d304520cdc05f812d01c6062c026871d0039017607f806900ba00d40e592cf0f4901a602e814100ba00d407f8017118a058c28c87ad0dfe4d9c051909f022604644f982db1f962b9c46690af0f5643a40b880a500d201ac5c78b73102a193c0f68d310bca055c1728af682af1bfc9b388cd215e05c433c9323080a2ed445781d10e9101a616d90af10ca) (q (ReplayFast.packedGroup 6 0x2c940928db70a321eac9cb8be317da0b9460b8b0306a207c20b7c0e1152a14643d590ab0fb2263409e909d17d903ae19186d08197030c2ec8e1b0195038607580e1033e2fb207fc4ff0e1903860cf80e101d630ba07ec16b02d23e3a072cef502ce3bb2070c0fd01d603840eb816f033e0e2a070c19d006a067c287840301c2263440a80e504b606cc0a6819903e6106c0e485fb0c5e16dc1588f2b058d03860cf8403033a00d40db80ff039218bc15880e1198232e45188519204a1eac3d686ff0f52128c0b88679027a1e546378cab173632641a38227075e1d1c15a84a081ff067c201819d006a0724660862f033a067c518851901fe1eb2070c44d1e4203820e4c8810a3106de2018203006a206c16981b7039208d46a385b4846b05dc326850f103619fc1d8819d02aa053c20d91fd046a05dc326850f103619fc1d88d4b0dc648dc6fb8d47095908d68a38041039a088a0e4c19f0806072463882dd165907260cf81770c9a143c40d819d006a19fc1d88a310dde32ca0e1c1cf269505be0e4816f05f906ce32781b2823317bc65540fd81d603f40cf819d0e7e28d202bc34f1ed617a4822863d0c221854951811100ad03f607580fd033e1ab466140ffa15e1bfc19388c90f521a2c04f81110b7624da07ec0eb01fa00d427f8d950d7a32aa07ec0a301d603fc0cf8119033e18bc65681851952050407e8c6900ba2e520c2c4f90469046665686ef194d03fe0cf8cae81fb0d3c33d8227064605c428c8f6b208a070c3d587ad0f6e17a432085c10e8e1bfc23680ff01fa060a075c0eb02322f42075c11901d604640c28237259e225a11bc2370232067450a423782320a2463082370682315462485190d1e1eb43d8827b0dfe42bc3b98b87213e389c99180c3022205ac30885bb174a10a419e8c34851304640c28289046e0efa144c50f0cfe05dc22c911107f2193440d84bd0bf6164c25642378dde313a0c2c185023208dc0ce8a16846f1ab40ce8a10830b028c18d8119046e06141b28c630c4e430c1be418585120c6c62485e718ca316428c87ad0f621bfc8578773030a427c7139323013e04440b586110b76363c2148c37067b0e0c1ec4237863605f408c8237067a0d9641d85e70a661e6219ec50d0cfa05dc88883f909fe0cf423f4237823208dc144c2890bce31943778c508513312c3778c44846f116411b85e7104e0b6c613423789f2312c11ac69722a90396072924283fb1bfc8578374823300d411a8119033a281208cc23506ca04640fe850f0c5e0dcc4c688150c9e096c1bc81530b2a06cc20d85fb056216dc20982c6823304640fec5190f5a1bfc7e58c0c823318bc1b9805d051605dc08c867d066a43bc2748b3503fa345c15485cd1c7e06ec306920282330dcc18d862f0a321eb437f90af030a427c04f8111174a0ab41bc823706f213e41ae8119264616ec6f1828902a6066a08ccc1910e218ec08c911a846f0c6c28c87ad0dfe061404f90af09f2033c072840f046e16ec991440f8a321eb437f909f0f561e546048bf518220ebc2238167093a133c3be437385b62f8a1b2c1a7046a14643d686ff213e044419782db023a2f7a121c729048508d61b9823506ca08d4201c3350c521ac4348914522ce103a11ac035080610ec11a81d7112508d60eb80c3039608d413e8eb68877075c3b84403806a100c1a0819d13e644dc208c27b13e1100e20884030c5e0d04347851904f609f43d682db15ea1bfc1588b8f26ce26341da814d058e027c17c841381c23caa208c2bf06821a3a15fc27b178906de40d864d09861184208844d02aa106c2128399036e0fec7958233084e0afc2fd441181ca038420d871088070c6c1a086ef226e09ec5dc43bf911234021d8d111097612f441a91fd238d0e264c387ac86f30534790437386e60de43f0803486f30e241bc819d14c90de618d8379178d0e261be819d13e21104527437d871211041be438986822ed413d868e86e70e241d883bf033a299c28c82db0f5a0dcc51243bf87620e241df84030c5e01743c444038dde340a1ffc22b1e550fae2eb8022879718bc22e812926d247aa1dfc8891a0a18bc02e82db19290ec61d8819d0682148c52743b1806a0e241df83310682030c2fe83cb07d60ec47b543eb8682148c3778cf1065e11fc09481310c1d0efe1a0852319f10ec62f782110a3205043d683b518f50e260ce89f306f22f1c1bec3411ed617bc5da437984f60d0489b43759b124c8a1b2c36508250dce36c805c865f18bc8c8430189fe3652178c1ed0c9e195c96485a305410b4e8d8853b21b507d6212911d073a1d2a0e4d1450cd234c2016c073222e00b205fc04f074d01a604680890039016608291608017002c0cf80be8017002c05f81a305a60164178875b039212dc6e28d2d067e323c16e8a7516ba2d340348b5083930ce40e4836f27361c641808623217e07d43b542f18d7a02fa0fac0f70b1e4a9a05fc2d3163a0164005862911e22a44422828d017e02ec09a875b21de18d43cb8a91015e0a3c043876b03ea4a9a169d32b001601643a182d3197d01661978058850b0bc4380405980b232fa0f8d0ab050a201463681f1019e106c795801c86d70cd46c0436781c64baa1acc81708350d2e5218a4d088628e2144c41b046d002e5e1800b197e0d9c1448359069634440058cbf1786) (ReplayFast.packedGroup 6 0x3a40aa9289038105561b0817723520aac15482a3045e055400e41cd81d20a2c1bc91e5038308d400e41a7854e0b9c434419986c218bc074813102ee19f419a875b21de098427481a705d2076c189822f003a357c2cf9100826313e41cf813103aa0a140cc848d08b609d2042c4bd040602120d3c28d079506661cf8131230e10a20aacd5f0b3e17da0a7c36104de1bac226821b04aa0ab209ac6b9056100be0178034817b43f48fa40b789aa4a52017c135005e0a5c00b80e9089a0d846b59145054238ec6a58721033a451c7098245018a467c17c922c805f0a5c00b802f051602dc3d18199039902de09a8513052e005c0bb802f016e067c29681a704d20c040a780bd099a169c3168716817b03a40d3817704d2055405e83ef1ec202b205ec0e901f248e405e80b50cda0b1c90741559ab6227c07c414f969e277c28c90251ac102de145836102ee0ccc05b80fda3520a9202fc673055900be14b8017048a0a5c00b813500be144c2d2859f029e133401786770cc203f410e8d75042d03f686a8598805f144c2d284cd0b460a5c00b80e9026a0814180840106c2187c0f580fd0512139c10e81550f72070482b901f211e00bc8374155817a1e720a7c297002e03a41b0910502aa053c042841b0f3902160748361220a05540a78085046b106c11a405f833a017a07ec27304de162415b40e581fa039202fc297002e091409a8301052e005c1b080e900be0c640cd910509a60a9c13c82e7860e0be4173431986321c848a3832e863303a41b08155029e106c11a808522fe0a1618382f92449017e14b801701d204d40cf830106c2095c30886650ce6063402f819b09a6137c1428e6f0706236202fc05f00f2123a02fc05f01ee46747dd4285850a0c641728a30863340948aa86ff215e3f2490282e519690a164ef8b4f204a3f2408e828484f309e418c8201001e1d14197d18905590b9e9ac8d6e854f162499c92691eb217dc33b83e9213505860b58fb8826b0a5c00b851301d2067c1228135051647940b0850f131a205412d814d03da17cc206841b054a3cac16380f91282391a147c2e513bd058614582450d820cd427f92f905760a9a09ac161052e005c0748135161a09141b086ed09d5058614b8017026a3464074844d033a0cbc334866f0b3e168c1738023051e3b1c6b8872102c24dc494482aa865f0a5c00b80e9026a1134122819d06c2467c17c83070cde489491643198b3a49a42c7827885fb33c408e8a4e826b0a5c00b8513033e1b0427f836125f2174c07482e90b9a18a419a8245033a0a9c4e79225026a0b9e334859f061a008a0edc1db054e35d417341cd839a4a82021c04324810b567f2849920e50b4e9998fe8839b07b43758153029a08bc0e6801c84fb43ac13e8272818b0c1c14580c4839b073491087c4856b0c1c21142b186524932144c0e906c243ac2cc827d84de43548698593056d0916074836102ee08a419880ab0186354c4bf41eb8dda478a02fcf7f1e9a425481d891b0126017c2c2918b03d5090e1148331170108de7bf907d0862421a11ac22f1e55080e22c8b288197238c77840578f561e5485d8ad0802f005c0978377019603840978017040608d4145803501fe0ca42488057094a118c23d863b0a322b8482288bb0f59015e11a828b06a600d407f83290922146457087ad0e5e015c4e3828b1b960d4c19481750fca37740dd847a80af2b4457185190f5a42bc4318a8500ae4e4a11ac3291b31080e06580e1002e37240decab502822b8a0dbc3331649032e00b812f01c206dc0658415037a0ddc28c89c707122b820dec68706ee0cc428c87ad0f1e0b945688a7705b6170c00640cb836e038428981ab019600d20dbc017025e03840db837702de14643db86db150e2b0a0dbc0e10a2606ac00b812f06ee140c0db862925f216ec19a8017025e03840b7820305160aa40de8ac3048a2a12101c0e106d22aac0a08ac6836f03842898dd0802f0384097801715ae0d3496d80d719e906ce53280a1149d005e0db8017036507ce0c9913f027a13446484017825e068c08b8017069a4b6c28c80d70f561eb4362832906a60a2c700872f14a5005e0f980d719f203fc00b41f3869a4b6a0f8cacf0bde2b8a0d9c1b7025e03840d941d782220cba0d9c01701fe2b840d180170366271a0e4c34f1ed617bc55e41b7825e03840db8cb915ae00d40e48d0b063a0d049cb9343123e322409e898d1a1907260b98341066a18a427f87e1161a20043498bbd1a1a09ec11383190d4219ec3a887530e8e1ca4143836a836f005c070812f036e07240eb8575003e293a0ebc0e1025e06dc0e481d703e20c741a08d452686247c06b813d19f626341b441f18aea33e20ebc12f0fc2075c6a2827b24b5075e6a2917d01ae0c645da41c9836e07244e381d715c206ce56786ef15a2116425e84f90366074457187f90f91075e18d817106820cd431484ff0fc22c34400869302de2a14571915705aa089c33d87530222090c39d41c9836e0d040e48ae1063a44dc0b7827d05b629dc1f08ab483931f845868a8515c6110456741b795860d3418b8caa8367142c32684bb08b212f441a9107095905be561827b150904be5e880e102de04bc07f8dc9152a068c60a85190fb21eb43d5832906a60a2c1da8e01141105be0708fc7006a03840b78a950666))))) (q (q (q (ReplayFast.packedGroup 6 0x189c18a80d280770674659849101c2006400a80a3002e00ec36b8611158a1e1419d85d30b9a2c9417181bb027229bc8ba92ca81c3005447040c5825a06bc0a54017825e005c07082e1018a044c00b80e10d5627ea089c017033e044c00b80e1018a14643d587ad0fea1bfc3e48ae705c228aa097c19f002d00ee08f803a8227005c0cf818e818b067400bc0c5002e04bc08986ab1375044e0628017025e068c1708a8c802f031400b8113036e1aac0898135018a1ab44e041358226031400b8135036f1ab454f41358346044c06282e10391044e0628017002a2aa428c87ad0dfe2b9c17089cb03462b1a062c0c5025e1aac0628a05034604bc28c82e10f5642ac09a40c582e60d340eb81b7038e0c9c0ed81831ed614649cb904525b6044c3d587ad04c603120edc1c703ae0c9c0ed41b783ae005c0db832703b6078a0dbc015036e29920f1c01518c5075e0e381d7002e02843558c4883b7046c0c141d7838e00540eb8d15002a007c93a8cc283af005c175801519e6048c62641c7838e00540d941c7838e028400b87db034604646e641c783460d3400b8015038e0b8496d80d71899071e1a68015062e32ba0dbc1a3031f005c00a81e3002a330a08bc7ef0961005600c8015022e225c00a818f022e0bc49d74117802a045c617418f802a038400b8aa5002e0054097818f068205cc0db801f18c219e418e837705b63154254864d06be14644ab8d4526861d3c12c813d111a0bca0dbc017031e005409781b7170e0f3462441b79b2200d20c7c015022e005c61740158d560b8400a811714610056170801482970cdc0a582290e3a063a01dc51908a600ea00ac035038e06dc326850b02ea19fc22c9111097a12b41fc83fb106a00540da8593268e2c920dbc117036e073632d8cb2836f045c66081c7052e045c41681b6838f067408b8cb9022e0edc561939718de0bc40a4c2e31655049e0a581270ecd045e69980190292076c0eb819f006a045c35c81a3154a285462a88251b061bbc1a48c4f0306309427c81111b32071c892864f05ee13742f982710399076e0a4801918c107363df886b03f1052628c81a3022e075c0cf87ab0f5a42ac37f8ae714b2271c0a481cd0951075e00b81d701c204bc08b8c5506ee2a920ebc1a303ae076c08b8a5883b7067c08b8ae70dfa42ac0eb857715ad075e0cf81a30d5628141bb89c683ab1bfc39b406d80da05720e8c0f5015904061938679028a05c4229811d1f9246ac37e90ab0f2a4b3408092fa839b0bc417189de83870bdc9c741c190f206f608d811f145906de419800c834f030c2ec8339218d066e287825a81ab07c454a40d39956111c64c4005800a10dc06a80d30eea1b0c24b860708ad026633f83630332368404c81950b76175417680032169066605d8242802f0a5c00b40b981720ffa0c7c703026d048e18f8123030506160c28f330482358a0c2d01d0ac2414a0bfc5c5198105be2d685f107ee1f3a0acc3510cf605c457d851b267a1eac3d68437089207420a7c6fd0dfe053c8d241558dfa1fa41b8414fa1561fd421941358e7a2fb2098c16f152904a62088a04824b0af41da41038a32126c28c8781095104060c784350939015e33f83631b420cc4061810105f6119200cc057003219fc14b801706c6368401a810302b204061988229018602d412182530ae6040400e40198a260a5c00b8057006200d400c81ab17ee015c01a8297002e0cc411480c304a6174485f80b50a2600c43f086c1020614043f2832d024a0c3c38b84cd01ce3b1c1f581fb0f15040e14b801700ae144c018810281b73dac38a92db01b64d0a092c0b5036e030418780e70f85040e00c81aa818b15f485792050c0642bc33c83270fbe481423687470ab616ac1f24057806a03140db812500ae36dc199817502fa0a5c00b939709520d6c14591a9054a00bc117801d03ee446c1c381ba81ff4e5c2544057818a0ccc0ba8019052e005c07f8b37036e04445618ad102062b5c28c82db0f5a00343c7835b05164b44308802f045e0c3c0fb92b1223604f431d80568207006414b801702560b6c55a40ff8346031600c8513018a06aa071c64f03cd031614b8017003204d419480c501c603fc081812914ca14649cb87ad076a324a094c6d714b205fc9cb8c888207342c36b8d1481ff2b844e38ad70a320f740de40e3852e005c09a80c501c6345453286ef030a340a071c019018a038c1a880ff02064e5c9a1883f0951040e00c80e302fe06143779397190503fe5318bc503e61c2437f802526fe075c68040e395c2271c377818515a1031601a84ff018a0a5c00b83350c5220042e6810301fe038c0949397001904a600c83691585038e07f80191f8d02d611780e307f602d404e410181ce0ba2062c53b0a7a082a042c16b1f3d00be1458101035e0aa200cc035052e005c1228035052e005c017808501d218bc1b08513026207340aa844d018a00640cc8129228a35ac15081c31c264a2488a41298a1e19fc1b0862f01d204c40428177033600741e5845d02520be4988814f01f1066e9448d5f03860a84351916c83330a5c00b82e7233d060e299818282ab0d8431780e9026207340cc808509f2067c36081a702aa0c1c14682b504de066c0f784df003a106c04e415586c218bc074813102aa04a45d282ad05560be4893826e82ab) (ReplayFast.packedGroup 6 0x176145835d02ee0cc402e8ddd1b96187c0dd826511cd04061458751024a1d4a04ac095042e2a1204ac101177a069c0b9817d13e2086c5cd8343028a4e1c0f487090e1e006437f90af0ff61d047e58bc5177219e48d588c909e218bc0888489091611443a488a9012a069c3a08bc5068622bc253828b178e0ab44528e070d3a1a7c90287df16e618f431f85ad0ab6101405086f48437069c35f817d03d200641948945034e05f40f480190e822f145de814513e204040c691ab01e204445dc84a50c5e057c156889f019504065de81a7098e2ee410b8a85020227c40bec1a5034d04060d3817d03d200643a08bc502022ed210bc1a1034d07a64f882170982131c5de8bb903d2185c9ca82e1178a0cfc1bf8b9a842f27c410b8bb924ae1bf4855821b177a492c2a08b8f094e2f1a10dc21b260a2f1210dc5050181085e4f8811b052e085c5de821b178e0d4410e91ab0d922f1210ec13d028612e432a8b8e8437116428284f10d6e19340ab827706ae15342c9830312e24bcc1824217842e2f1c25382d7171d085e0a289f102360d448d58bc524ea0b845cd41e386aa0ca414580fd0551073e0e78f8d02d63bca0e7c16902ce3baa0dbc707159904860a281471569028e00581a3014604840f185bb006215540ed4119839e0bba081c331062623443ee80bb01fd007e08c801f020503fe17b8ea881d704d489e813881c30fb402283a8803306dc00c81a1154900660708a15036e085c6178343003203fc62a86bb18c203ac62780f1828a14da075c1b70032085c35d8c610d6e318c07080ff18aa30bc1a18a1511ee119c0a287351c0a1c2438790af0ff61f7c90292af0b56180c2ad851c8033038450a8217185e0d0c0db801901d6315439a87090dfe3f2c2638c4e81d706dc2608019836e085c61780e1142a00646278fcb0dfa42ac9c38c550a0a03ac6319219227e04f461286550a3d03ae10b8c2f01c2285400c8c4f1f961bf4855938718aa450489f8c24803306dc00c830b18a900660db84f101c2285410b8c2f06861cd4384870f0dfe42bc3fd821d18c6086c5c388cd188214a462484dd01e20064630862701d647aa10ec1b70a0e14a210dc77718c24abc92e8e26842f06a40db4005800a0d2a105c0051d25002e002800a840700147fc41fd800a47e20fdc005089507e60028d0e83e7001422741f1800a341a0f5c0051a11078e00289c483b7001455141d7800a2b720eac005197d07360028b848393001461f41c7800a314a0dbc00518b506d60028c5c8363001462f41a7800a2f0a0c7c00516a1060e0028af282e3001453a416f800a2d6a0acc00514c105560028a38829f0014509414b800a2d720a4c00513b905060028b40827f00145ac4139800a33da09ac005182504be0028ce8825b001452f4127800a33fa091c005191d04860028ade8233001466a4117800a344208ac0051a25044e0028cd28207001461940c986a20c243fc87090f8e064c31d80c881ff001462d8505142a30bc35d86b70982318463180ff189e13c422c887502a903fe50a831b05b61ed461286fd01620b944058bd103da2c4a070c005034a316a06dc229262a431a069c65d022d031e04e8068818b159c8fd40c189ea138204bc6810d06008a031c1a1034a129c03184cb0ffa13c40d48097015603041728c6f1462150c65940c199220b6466040ab956a0b6456140978b4a129c03184cb0ffa13c453b8b1f16be277c2a18b4e80c7132c359403b8d6e00ec024401589ea0052024c363248d00ee32292c4806b0bd47f940298ada08842d3401f800a28e49828ccc80330d1433d81710622264c85587f5243231b43e3927d0c7e125c3ba8097086e05ba00bc6490505005635d8546801b04645f640058032007c0cf80490076003400f8005002e30bc9bc85e5015600a45c3400d803e067c00b801f01d20d8401d8035000a00346178c61063613fc4598c4f0c4e005462a832b220900560028017006a31840d38b87003e00ec0248c2f068a00540a0868f184a0aec09f401f800a2a94024803b006a001436b801f0dde315462784f9105e312461a8447097a056200fc049003e00ec01a8005002e31840d38b87064631240a78fc911d1012600281e2803f0014552803b000a007c617403b801a001450a40298a3200a40fe87ac800b1aac002800d00c6067c4e340058076012407f8173002e095c18f81230306146409081150f561eb400281d480771aac01d40058fea42ac33d835118da486493e87c70362001201dc0630076067c00689c68147030c86e403b80760122031c2e1001a28c2024c6ab002a2994006c19d001a00640f18049001a00640be801702062a92024c01903460034617403b90da005a006c2e1034600ec19086850a321eac3d690ab215e1a24308804901460304006913f00c5030628980150d824c7465c40a381c21b5c031c19d158501260e6803b80760b5c637403b833a00ec00a80a3002e012466080c1016a0cec06384e900c6189c89981b50b9a06ec3df8023197212f43f783c3239d012600b835b007600540518501003203140698ac51582012416f811281a703841a8801701b607b40a4403b81c20b5c01d819d0dae2aaa01dc19d0076038400a80a30a02006400b80b50182049c0698ac50092018c0da88e502270b8c53740d3802a028c42c8cc10182)) (q (ReplayFast.packedGroup 6 0x4663108d20822b215c78740d581aa051410840cb822a032a06dc00b0e821aec3bb81a5026e13dc023833921ca03049499001002a167c0d481190b1a1994339859d0b1e068404c811b24e603dc0e8824d2406057c0be88410426036a08dc11f0b9504669c6841f07563d740d08011001e4a7c07c41179586051465c411582ce05a47744113875e0262081c55302063c9411f8f40820708f412090148203068400240838106026207ec385013303ac04c8c9881d706a400240a18fde4b7204cc0990142336204cc099022502860508cd701d6044a050c11301fa2b2416d8c7505ca2ce4170801907b602845f940fd8342044a075c2e10e820062054c4c70915028605081a5015211bc5d181010d4103a626a930e81b715e406d80e914da051c53940e9828a050c58d40e385c60b7460d40db92d23e22055c7eb001502a60aa80a90352289a054c0a9147a0b6c63a8155034228dc4de80a105c227f41728a0d07b6274a054c15501330b6c2538c7480bb01dc618405780ae02641b181990cfe36840ca90f10be617ac114833102ee017400f8005035202a44498a30815300140cc867f06c636840ca82290132015c19890f101b6027c05480ab1bd502a60548099000a06a466083630452066433f8da1032a015c198817700ba007c87880db013e4d9c37e90ab227e3242055c5bb049e074c01d40a9800a06a402b833101320d8c0cc867f1b420654114826f02ee017403c844d03de29dc00f80aa80bb152c081400580ba001416b812280bb006402e8329261a045c07181250346067c09681d7064e4864054870881c70014091814301d502a609290af0d161bfc464800502460d240b986790e5e0a1c39d823b130e069a02ec00502460b6c0ea4005800a017409680a9033a075a02ec05d0152075a02ec11503aa017409a80e9068a038c08b40e9822a0754145805d026a03f407480e381c60462074c0e903aa045c3cd811985ca04fa02ec11503aa0a2c1a080fd00ba18ec32792af022d017612b835d0e4e446c0a9931706ba446c0f0872702a6053408a81d50682049408c81a7062209ec113872d04ce17940cd805c823302bc0e540fd824a1fe43fa811a80bb002c08a86c1022e095c0ea8139041617f42208ed500ba069a054c115031a06ac08a81d50686118c09380fd03e24e1c05490ab05ca18ec3a8813f07c2079c0d386a1026903f607e8117025604d4050813881fb0ccc0ba828b06be3e4432e885d24060b2c2ca80fd0b6e01e40ff81df02320aa208dc72f06220cc40d3411580160452075c19f03ad001600c813b03ae046c0d18005025a2b9c37e90ab01d5046e08d8018827700640cf811b85c2075208ac19f0346075c096800505160ca40fc872f0e1203aa05ec0bd04f9028e0a28147156101360c4813b18ed00160d48004800f09bc1188272800b001c0cf804d0146001431d864f0caa04540e381b11d4a150208ac1a305c605240a588ab031d028e0ed82e302e101360cf81d7009a07b41aa81a3000a001c963815903622b9c37e86490ca6195485581eb25f6033c13785a3056d01360f690a4808f13d400540058352001400392c9040500161ad8007000a0dbc0d482f7059207b4101403188be0c340ae400581fa007c1b68004805f04bc57a85c516bd007e1ad928a800b06a400580fd0346001c0178013008e028c018800503da0b8c08a40058352002c2f0800706b6068c01880fd04de03d40a082230cde1624441804d03fa0dec2d2867523020014245811b0b96007a0a0c5e1022a49640fe8efe822b05bc0c181491326050207ec26b2405028e05186eb0352001c10140a3805e004c20d80470352002c00380f504da028c1119339084a0e641d092668147220c99c8424808f06a4005819f0bca0d6c0d180070452152c05786cf218e09342b9897f0b7614241c091fb019e028c8e6812d045e0452017c1a3000e00bc1838293052204cc00e8195016a0b0c3758047015e2132023c1a90016011c07b8091013a0ff43eb40478bc207f40e74031836a07340a78993039100be02381a9033e17941ad81a3000e0b24165826b027a178c189867f005e19bc14e402f83b638140d8400780620ca44af80fd048a14ac003826b0cde00ba003c2450a5607dc0cf80fd08f62034145832906b60d9c3f79249009a001c0f1402f83da07dc14582a9100e00ba122c66912bd090e32a917481fb0ca44af828b0cc60ca414582ab1e460d6c29581f7090e03f20e0c35b05a106f60e081bd1415047e00c811b023d08e67f081691e1508d62e986a4845f15540d840c18a0a1304060422b88a608e210ec24b0591086e5818b490bde2d8210bc06324aa16420ddc47d00b1065e21582ce831304ec0a18aca82fb0a7c17282dd18cd035e5618cab19860d3406b81970bde390a0bbc22b016602741fe8854825f04bc0bb81a9194105de0dd812f02ee2b340be812f0982131c6728ce303124e1a0ddccdb037633b4097821703422b3410e81a5148a030467580c9043508760978505043733949c3870f0ff60b6c05082e1255e31e41728bfd003218ec13f421799c6336c0dd8ced025e0694522821703422b3210bc3451f961bf4855913d227e064c2a08bfd18f204f46728655241e07a61708018837704bc253869a82fb06945224177834204ba08fc019023e295a092c00b03f1) (ReplayFast.packedGroup 6 0xe9c21581ef00663c6201fd223006603cc0d2810101d600a401d8f0b1e1e3c5c21781fb070632ac67a8a4f159e08ac0a28cf11de201cc8ba815d05c211740c6403b8b1207ec014856b019e09ac21383f90bed00ce91181a5020200a401f814d006640cc03a811502d603447d9403381e600fc0a6803b0eba4064014856b034a04040f0859b210a00cc039805102d63eca028c05904c645d2019c1b102ca00cc8058563210500ee014803f029a413402880f31e8a016c080910b224e07ec819808320fe109c01d846907f2039c8d79080810700fc0a68029246e442c74f8ea3082e063c04183e30b021174141408383fa421a01dd127206600a488581fb1e8a41342b5907f084e073c23483f901de420401d92fc80a33a7c10a820f203240cc03a85b8807f41cc01f81a901e63cfc82380290ad60694080808300a2404c11e80cf20f61c7c8178075047205ac7d880d180b245d40458262819f16242d787e7004608741058259049e14fa028d073007e06a47448e87020200a48859237082e063c11c816b00e645d47d8403f81e63cfc8239073005215ac2dd840b048204bc0fd842707f200fc0289127205e108483d858902fa17da01fc5bb208e41cc79f840b025e02dc6f181fb040619a40f9824104a2025201cc22703f60e92014c029007203d47e68298807300a401c8f6f1eee053c7704039a446052a014c1031f9a040c067802901a200fc13d8039201a417410384310b0e3e5c442403984f6040c067802901a200fc0a4813b040e00e43e640cf81a200fc0f080cf0b1a16241398f651042301a068c03f03c2033c826825d01a216342c4907304e6420421c818481a341348308103007e00a480c819101a241ca0c8cfcd020506162cf876515fd03463b080d08207033c081814b01f20a3412d8187220d040e0659231029500fe01f87ff007e040c0a78fcd039100e62b2823d0071040e01f90f5205500fe0a5827b0322040c81591270b1e087c7fa900d0b4e465c075803f10c210940e681bf030a0a4c5c985110359040e0c8814b04f6052481791270b1e087c7fa85a7232e03ac01f80410ad2218421281bf020607520c8c14b04f6418481991270b1e087c7fa813b0b4e465c075803f008206442b48861084a06fc0eac48b03aa14445c942999ede3dcc0a48f7685273d1479c81491e7d0a361e2814a84b7099c337825a85171d14065428981fa2aba143cfdf02923fa2142c101085607ba01cc40900710a0e8ef816482272084089907284ff04040cb414b829609fc78381491e1509fe0a5814d029e41720cdc29b033509f680c82991f6509e60fd817b218909a613c82c104d109ee823904d0292410209dd0190292404a002c13b0009073e0e780048093012400241a1834200120d3c1a7000906ae0d5800484f34e8c002417d82fa0012054c0a9000909de3de8004831f063c002412382460012112c225000909c6948800481d303a400240c18182001210bc217000900ee01d8004819303240024015802a0012135c7fd000909a625c800484cf0c2c0024265894e0012131c54d000909864ac800484b713bc00242598d66001212ad1950009094e97b8004849f1e0c002424ba5260012122d0e70009090e2828004847f131c002423b898a0012118c4c1000908be25f8004844f13c400242238996001210ec5070009082e35b8004840714a400241ff8a4a00120fec521000907ee2798004813304bc04c8caa83f30014282830b0cd204b20b7c42f0afe05ba0fac00509e21eea0f9c759000906960d2800483e3149c002407180e230c20bbc787000902e605c817683df19d406541eb9fde19d47f540038b76000c2b382ed04e603e426c82ae83cf219c05d80f883c73c0c0a6904683bf03dc0fa416f82de054a0edd23b04a215c48fd41a3830a06fc319419f8346067a0ebd271062104ee27983ed07de14a407b84df21cd04e66e5813a81c704e407141d595da03f457741d38ebe44244f48156839f13cc87d41cda0fe41a40a49078809316242d392690fee0e1c02441cb883a0d620cfc19f20cd052e8308f0f029641ca024c8fd009236120e4d0f51df9071e560814318d506d617282db163506ce33484ac835306a478a41b19fc23f940a68ef08357132c1f841a9829a41e20d3c6bb25a5068e0d18149029a3c220d1cf0d029e417a0bfcb9b02fe04ba0d0c4d309aa1304952419f9e26052c83b41598afe10bc0ac419d85aa42120cdc2991f6d06660a18ad081c7038c58a82d7161106568a4815482b305640a9418f8a0a44420acd15b02b105be8ad816e830f061c3a2418d8ed200620c4c9870e11060e193832513e105f68b787fc82eb0cc41294171832a18720b7c3cf03f505661e781f282af0f3c1c84155879e0eea0a9c3cf077102662218098829f0f5c04c414d87aa02620a5c3d3013105261e8809882830d7c10e40d38a16034a08cc4fb023103862b580e0827f011c9be400b8e82002a09dc09711cd04e617282e105b62c1a05fc56b017d04d600284c10d6e142c294800502ae1304285864d09aa1fb4256807b23fa018e0318004825b464c22c88508257480c88d82c905ee214a093c6bb001504962b688ac824713cc213408b820a090c0ad4087816e378c21384b107f2196200ec08b010e0072048c19504e5006e009801b0121046e50281b3138d))) (q (q (ReplayFast.packedGroup 6 0x32c31c84ab0ced007611481010b12005400b8003003e006c02080c50b42025c2d2866903fe07f400e80f904a200d402e920900ee026c3e88609102e04ac0ad81ee803b08a40d28017000616942c480bb016603cc00e9277026e1d540f7807b233e1fbc876401d81e602ec0fe866f0cd208a40d28017000616842d285890d8e1ce413782ff2692451c9b884b10041006e2c48015018a005c00180630b4a023407b858904a200740ee801b0bf1007e2c48015018a005c00185a5044e007c01583ed011a1bcc0fa85c88057007c2c48015018a005c015803b048606cc133403b802e000c2c48015018a007c01581ab0736040411385a1012e018c02686690cde017c8e980230bfa13b40af81fd007637bc979405f844a089c0d2813302f20c3401181fd25e5013600b8fbb002e000c2c48063044e080c27185fd002a031400f802b0356168404b838d009a42dc7ac8676809b005c0d28261002e39ba015c227002e000c03185a50b120f7c379848504ee1824182866f0eaa08b402980bd0bf9007e00b80030202162400a80c500c616842d284e501d2116422e845b0cd2008c116804d00ba03cc057801f00f600ac03e81150bfa070401d81eb025e101c7ee401f89ca005c22e804d08b204040d584790bfa032c00f815e80bb03e4128817500ba3ff40d5404d81ee03d4063404b81ee0234022c17100d1010600b81ab102602ec0ed402b8096485a010d0ed00e20a2a00ec251241249da00dc22d02e9005e1188223078a19d403980170202006c0cb819e803719d400b823104460f14039819f00420404039823100da03dc086810b048a0fe401540178446010411886750cda19cc010807301d608fc0d28101009a091421284e507f2159c07a801709ce00740058d71004617742cf858903ce006c10b809107920f1403a816701aa3efa00ec045003a038a00bc2cd002e1b4a026c0f7008308c411183c50cea01cc0cf403b824232240a18ad68043088c11880208067092c8ed80aa80430f140398223007619d403a86750cda19cc0398223046208fc0d28033033e013409b805f0e8a478402083c90442167c0108179020e0c349bb81390bc2033404a90711e760904821404d82ce3eb2019c101046202740d280830cea19b4339803b00e6088c11f804d04ca0b340e18271013200cc03780fd1482339c7e586fd0162062a037cce114aa33f4453819f00de0b4a026c04d01fa0664640409d844608fc0a28147013a04041448ad0813b0514041866d007601cc1668101013319d4111823f15a203f4172819f043e29c2041c10101d608c408b405f847e002c1298136807701cc11181f1033e08c4080815f027a088c07a827f00da3c7c085803b0442017a01dc0f7034a07c404182210102099403980eb044608fc339866d043e4cdc1649203023e0bd4126816d007609c409886f70df2026485586ff025248643d488228107088411880ad0ce6066c00c4073820208fc8d180e103e201cc0724075850e3f8a039c2310856088c11f935680a7090c117820280930aac1568331113d01160d28136803b168c12284e507f60fe400e810f052a037a01dcf9b02923e72019c31d0636296a014c2910281009e1938e0524fa059c6c940079eb20d6c00340038066000c2c48029112a07ec135910101c243540ef4003805200cc44a8101004e000c78f81fb078e01147fa826b007601241398073042203ac029909080e700cc01480451fea009c01d804904e60f1c03940538cd20b34029811311422fa2029cbe105b62faa024c0f5006500ee01980f500a5000e019802901c2225400184dd23d6012403a821d03f6009c1e380451fea19bc07580f50ed200ec0898f65179a0b845f44075805200cc0228ff501ea09ca024c589005200cc44a8003043a137c0fd91012275000e00180330052225412780f7009215ac33480270202038422e806d08b611dc272804501ea03ac7fa82cd055a038c00e809d0466037a001c0330052225407b8049016e009c070847701ea0f1c44f822103ba0924496800300a6303c039c113180d014e0198029008a3fd47b24049805200cc070889523d619bc1274027806600a4121889501c2040425784590372014c0c78049025a4e041fc80268093090c257804504f209a43f790f6807311649b84033805200cc07c804b00724d5a01fc07b019500e60fc83c5005200cc07c804b18e60e7401f803904d604040398589009243542fe82b70dd6057c09081b080e700fc01981f9078a01cc03a802901f2012c639839d237a069c061809f034a04040758113010609cc2c785a703da057c05181b0810704c409493870e121bfc46482bf181101d60758cab007e00cc01480f9007209ac0fc810101d615ac1e280750b3e044c86a85fd056e045c375815f036101d6014856b006603ac07c857b0092169c089858f1dee2c9a01fc029006603e48de81a7007209ac0fc809f034a0404075803f197a33045178ac106a2232437e90ab022e064a01fc1f90066040401480f9007209ac36681a5009631cc06180eb237a069c01f8ad705b6025452c8d0d1a16075c644407383c6413201fc211012a303c67a8ad716d632e2013c58b004d00ee1089090806703cc0d2802900663c3c9118f0b0ad600fc1d183a90076013c78b8ee9085e0bf201fc1f9007e00a405f81010ad6) (ReplayFast.packedGroup 6 0x10040d28101270e114c0a287090e161b5424e83ad076600040b78431085a1d2433d8eb91be236740af802d23be299468c826d0051008e00381a50202271a00dc007034a293a007c1a501d6001c518400d816a00440028397073200343f780f310be025c00d400d83f643ec21387ef010e197c96e4007802200141cc838303f603ac003802b023a00346f1842721f602dc1f98cab004a008c65c800f01d6040456190ab048e44fc66180d318dd00960758101158604743c6879321561c1489e802520aa2fb45cd92090031008e2298470801f03ac37e87b500450036002800700560474007809f03021bf43fa90ab01e600441cb80eb02022b0c6618541227e486465c8c6f027a217c04b927d00360032007c00f002100ae0758007002200141ca8cb280470304660401b8486004407b8419039607dc03f40078636004400283950706040417282db0026006c568822b1f961bfc3a98101003a29cc53d8a6d0caa444c00380a48043040400e8a768037004c16d82e105ca00440028395003200740058b4f16be2c7c5b08fcb004e1bf4938821a80270044002800f872e0e640be4007802200141cc81fb0186048c87d80a0800b07ec84d8011000e212c008842501ee0014007825525ca061c03d81ee800f0014008842501ee003c0d28137003a001c009803f25c9004e00883c10f96106a003c0eb01c5001600882550cde14d2000c005000200bc00380111e1e413407a80f71eee3d1403080930036004c819401b80223c3c1f6906101ee3d1407a8f77012601840468089011e41340118559262e406412b856501ba1bc4884924e8027161c0104007805e004c82681150062006c00280f501ee001c0328011057240cc7bb8f45006a161c04987b2800f00bc009904d0062006c000802b000a00447a98fd100c210e42c38a831fce1c943b681550922067435180072359004e018801b005e001401980130022022482690331f66161c033810101ea03dc7bb8f451506097404980370e4a03643b680fb1d2a0552009c101002202340449175034a022c0094033800200bc7874031805e00040088031011e3c3a018c03100f2163c00d802f0002008c008931704020b14080803908564e142b78f0f07da4064080825700224134750906104fa3ecc2b2803d038a00cc38d87330ec603d43b08281118e055c1de8a6916662bc201cc02f0002471c0a88f0f00960042018c011005e0454047801b000200ac33484b3033a2d4a00dc01b006200e40d78205005e0004011800f022a08347fe80790b1e48fa01cc001005600c400d80230022022404684d903ba03d407b8331007200ec12f804100d21f74021866f0091010e000802b0cd20694017810500260674607404181b602e201dc589100500e6198827300ae1f9c863403180360814000802b002240644218089020203d407b80ff04a2218433480390452093417a827522fe1e9c33780308073081498b8208803703ac017803905ca006a01cc115209a227c1c9401b820200e434c8001005600bc011813d0076035c5f6820500360b8c109866906b6006480c911b09b222940074039800200ac1728038807700bc82640398416330a01ac587032900ce2b281d2805f00040f8802b80063c4a011c01102f605e40348d3a800305a40408001001e008c0f8801e8047004411d822f020206940f8842b228e0582000c16901020004102820d00460b1403c8101034a014410c8084804708647ea400182d20204000801f03e20452000c16b01020694011800103763ee2011c1a5020205ac040801103e207f40ff8fb31d463a7c2b5804f0bc60164241847902ee12048418467052e3a7c82680230cd247c4842826320fe180c0af8055270a156c30c82b31eee40cc3e985ff03c9008e06d85b1027d001623590728007005c00280028043054c12e91ca800b0f9c001800501ea023c07580230056421c2048237004100ae07b8f4c8047000c1f6906e80432cf41728c9a8003003c0d280031e32421c83e805b02b242447378fbb00b205dc000401f802e3fb200ec0170b4a000a00dc2e505ba31ba00ac06b038d004600b8002801f0fc40a54001800200548ed8017000603ac2d085a50b121a1402381270016030401981a70c364ae40ec813700463eec2d483ed03a2007c0078fa5071e3eb2007c57905ca06f2000c1a5002a006c0008101036d000600a91db0002006c00e80170006018c2d085a50b12040400f866f03fe07f4010800f07da023492880f7002200ac2728109008a17f2015d2f3090a008c18683c8802700e40f94011802e02a415681a2801f040400b80030b4a152492c9189024a0044009800f00860a14065815b0fa2331c0774021937229e4538899314d1007e00b908e803b005c3348101036e423a00dc01523b6005c00180eb00c616942f2801b034a0074172802f211d00760bf801d1981006e00b80030b4a018c07580150bfa476c2f28669003e069400d82e5005d006e00d80211c0a04f425981691f9a3c52010c2e516c1006e00d8d0d270e1c2417290af16c61f7c4f1401f8bca05fc66081a5003b060c3f9854e8037381409e8145036a483c2974015802e000c03185fd002e000c2c48015003e006c02080c5034a007401080bb1f76451c73740218452162400a80170006018c2d085a504a20174904860921aa)) (q (ReplayFast.packedGroup 4 0x44400580f11965002e113823b0ed100260048007800a001a004c00903e207f40028003000203ac0978cab1972330c1fa82470dfa23345cd80db198203243da8cb28013001400180eb002232e4661805304ce0d440238cb3198204742a191ab18de04f40d0400781d6040409a8265041600540af801e800b001416d82e5003a2d841328b1e800b00140608699000204bc00182e105b6006400e800713260b940138af5163e029c10d4007803a4e9a002c001025e000c1a18005270e4e5438480190dfe002c00e88cd012a06249d34005803a0b945a9400380060b940104003820203ac56140018012001c0758003198200042dd8005112204746594005800e03ac0018cc10012004411d80ec8007005c00281a50005002600380eb034a28c2003c007034a04044e380010b7607ec00b826b14ca002452c80c114c64c8c08d82db0fd249c42544009a70e0b843848019215e002c9918a62800f001c00581e8800f007400085bb0022001c11d8008800f0b94003400985ca00042dd801116be03b4003cb4f10fa2d7a001c00b024e04dc0018fba800b0004008823b072a046411a8163000603dc34680088003005c0d28011000a0e540038a570002003c0098007034a040408d800d1125000600381a514b2006c007802302e6001c0088005072e) (q (ReplayFast.packedGroup 1 0x3ac518801d051d00060018173000203ac008800500120514003812f1956330c1fa867b06a215049ca870900321bfc3a488cd08a22e6c06d8cc12356) (ReplayFast.packedGroup 0 0x1034a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31168 : (runProg 6 (evenMask 217) (s31168,get4 s31168 0) p31168).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h44 h46 h47 h56 h64 h72 h76 h80 h88 h103 h104 h116 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31168 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4124,(R (R Z7505 u44 44) u88 88),(R u1 Z3 1)⟩,⟨Z986,(R Z5107 u103 103),Z986,Z986⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨Z2893,(R Z6354 u88 88),Z2893,Z2893⟩⟩,⟨⟨Z141,Z4280,(R (R Z7799 u44 44) u104 104),Z141⟩,⟨(R Z1222 u8 8),Z5211,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2180,Z5687,Z2180,Z2180⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6570 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z420 1),Z4463,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1490 93),Z5334,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3454,(R (R Z6821 u88 88) u104 104),Z3454,Z3454⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4647 u103 103),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5436,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),Z6102,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3689,(R Z7169 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4148,(R Z7566 u64 64),(R u65 Z28 65)⟩,⟨(R u116 Z1031 116),(R (R Z5134 u56 56) u120 120),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R Z1971 u104 104),(R Z5590 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2978,Z6412,Z2978,Z2978⟩⟩,⟨⟨Z255,Z4336,Z255,Z255⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨(R (R Z2214 u44 44) u47 47),(R (R Z5721 u56 56) u120 120),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R Z3237 u47 47),(R (R Z6603 u44 44) u104 104),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z476,Z4510,Z476,Z476⟩,⟨(R u29 Z1507 29),Z5361,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u80 Z2471 80),Z5966,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3500,Z6946,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4696 u56 56) u120 120),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1757,Z5464,Z1757,Z1757⟩,⟨(R u124 (R u116 Z2668 116) 124),Z6154,(R u124 (R u116 Z2668 116) 124),(R u124 (R u116 Z2668 116) 124)⟩,⟨Z3737,(R (R Z7231 u44 44) u88 88),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4195,(R (R Z7645 u44 44) u88 88),(R u65 Z63 65)⟩,⟨Z1111,Z5159,Z1111,Z1111⟩,⟨(R Z2003 u47 47),(R (R Z5621 u56 56) u120 120),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z3018,(R Z6456 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u72 Z288 72),Z4382,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1380,Z5262,Z1380,Z1380⟩,⟨(R u124 Z2274 124),(R (R Z5748 u56 56) u120 120),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3314 u120 120),(R (R Z6651 u44 44) u64 64),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4552,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u29 Z1555 29),Z5385,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),(R Z6002 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3581,Z7004,Z3581,Z3581⟩⟩,⟨⟨Z905,(R Z5065 u103 103),Z905,Z905⟩,⟨Z1800,Z5498,Z1800,Z1800⟩,⟨Z2752,(R Z6204 u104 104),Z2752,Z2752⟩,⟨Z3811,(R Z7292 u64 64),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4235,(R (R Z7741 u44 44) u104 104),(R u1 Z101 1)⟩,⟨Z1158,Z5186,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R (R Z5648 u56 56) u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3051,Z6534,Z3051,Z3051⟩⟩,⟨⟨(R u72 Z328 72),Z4430,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5308 u56 56) u120 120),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2320 109),Z5796,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3351,(R Z6741 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R Z562 u76 76),Z4599,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1593 93),(R (R Z5414 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z6052,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3635,(R Z7094 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z936,Z5086,Z936,Z936⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨(R Z2784 u120 120),Z6253,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3857,(R Z7363 u44 44),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4132,(R (R Z7511 u64 64) u88 88),(R u1 Z11 1)⟩,⟨(R u28 Z991 28),Z5114,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1937,(R Z5564 u103 103),Z1937,Z1937⟩,⟨(R u113 Z2921 113),Z6368,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z174 72),(R (R Z4300 u56 56) u120 120),(R Z7808 u104 104),(R u72 Z174 72)⟩,⟨Z1278,Z5221,Z1278,Z1278⟩,⟨Z2185,(R (R Z5694 u56 56) u120 120),Z2185,Z2185⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z6576 u44 44),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4468,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z5341,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z5856,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3462,(R Z6847 u64 64),Z3462,Z3462⟩⟩,⟨⟨(R u80 Z712 80),(R (R Z4659 u56 56) u120 120),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1729,Z5441,Z1729,Z1729⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6120,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3704,(R Z7180 u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u103 103),(R (R Z7577 u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R u93 Z1070 93),Z5139,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z5599,Z1975,Z1975⟩,⟨(R u124 Z2985 124),(R Z6420 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z267,Z4347,Z267,Z267⟩,⟨(R Z1355 u92 92),Z5246,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2234,(R Z5726 u103 103),Z2234,Z2234⟩,⟨Z3259,(R Z6614 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z495,Z4526,Z495,Z495⟩,⟨(R u93 Z1527 93),Z5368,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),Z5980,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3528,Z6956,Z3528,Z3528⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4714 u56 56) u120 120),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1762,Z5474,Z1762,Z1762⟩,⟨Z2681,Z6170,Z2681,Z2681⟩,⟨Z3756,(R Z7249 u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4203,(R Z7655 u88 88),(R u65 Z67 65)⟩,⟨Z1139,Z5164,Z1139,Z1139⟩,⟨Z2041,(R (R (R Z5628 u56 56) u103 103) u120 120),Z2041,Z2041⟩,⟨(R u124 Z3029 124),(R (R Z6464 u88 88) u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z292,Z4388,Z292,Z292⟩,⟨(R Z1408 u92 92),(R (R Z5273 u56 56) u120 120),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u124 Z2282 124),(R (R Z5757 u56 56) u120 120),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3320,Z6680,Z3320,Z3320⟩⟩,⟨⟨Z531,(R (R Z4574 u56 56) u120 120),Z531,Z531⟩,⟨(R u29 Z1565 29),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6014,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3591,(R (R Z7015 u64 64) u104 104),Z3591,Z3591⟩⟩,⟨⟨Z920,Z5071,Z920,Z920⟩,⟨(R Z1814 u103 103),Z5509,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2756 u56 56),Z6216,(R Z2756 u56 56),(R Z2756 u56 56)⟩,⟨Z3818,Z7311,Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z113,(R (R Z4240 u56 56) u120 120),(R Z7749 u44 44),Z113⟩,⟨Z1172,Z5193,Z1172,Z1172⟩,⟨Z2145,(R Z5655 u103 103),Z2145,Z2145⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z6541 u44 44),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩⟩,⟨⟨(R u72 Z334 72),Z4442,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1468 29),Z5314,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2324 109),(R (R Z5807 u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3359,(R Z6757 u44 44),Z3359,Z3359⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R (R Z4608 u56 56) u120 120),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5421,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6064,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3644,(R (R Z7110 u88 88) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z960,Z5092,Z960,Z960⟩,⟨(R u116 Z1858 116),(R Z5534 u103 103),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2802,Z6260,Z2802,Z2802⟩,⟨Z3873,(R (R Z7376 u64 64) u104 104),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4138,(R Z7530 u64 64),(R u65 Z20 65)⟩,⟨(R u28 Z997 28),(R Z5119 u103 103),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R Z1946 u46 46),Z5575,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2946,Z6384,Z2946,Z2946⟩⟩,⟨⟨(R Z191 u76 76),Z4316,(R (R Z7829 u44 44) u64 64),(R Z191 u76 76)⟩,⟨(R u93 Z1292 93),(R Z5227 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,(R (R Z5703 u56 56) u120 120),Z2189,Z2189⟩,⟨Z3206,Z6588,Z3206,Z3206⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨(R u93 Z1498 93),Z5346,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2433 u103 103),(R (R Z5865 u56 56) u120 120),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3467,(R Z6858 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4675,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1736,Z5453,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z6132,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3710,Z7202,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4168,(R Z7604 u64 64),(R u1 Z37 1)⟩,⟨(R u93 Z1083 93),(R (R Z5144 u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1984,(R Z5609 u103 103),Z1984,Z1984⟩,⟨Z2989,Z6432,Z2989,Z2989⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4354 u56 56) u120 120),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1359 u92 92),(R Z5250 u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2238,Z5732,Z2238,Z2238⟩,⟨(R u124 Z3291 124),(R (R Z6628 u64 64) u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z505,(R (R Z4537 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1531 93),(R Z5374 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2494 49),Z5990,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3545,(R (R Z6974 u88 88) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4719 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z5481 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2713 113),Z6180,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3761,(R Z7258 u44 44),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R (R Z7663 u88 88) u104 104),(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),(R Z5170 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2083,Z5637,Z2083,Z2083⟩,⟨(R u124 Z3033 124),(R Z6476 u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z314,Z4400,Z314,Z314⟩,⟨Z1412,(R (R Z5294 u56 56) u120 120),Z1412,Z1412⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),Z5778,(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3328,Z6690,Z3328,Z3328⟩⟩,⟨⟨Z554,Z4584,Z554,Z554⟩,⟨(R u29 Z1569 29),Z5403,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),(R Z6028 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,Z7054,Z3614,Z3614⟩⟩,⟨⟨Z926,Z5076,Z926,Z926⟩,⟨Z1819,(R (R Z5517 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2770,Z6224,Z2770,Z2770⟩,⟨Z3830,(R Z7324 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4252,(R Z7762 u64 64),(R u65 Z118 65)⟩,⟨(R Z1196 u88 88),Z5199,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5661,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨(R u124 Z3090 124),Z6552,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u72 Z380 72),Z4448,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1476 29),Z5321,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2356 109),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3384,(R Z6772 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4624 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1659,Z5425,Z1659,Z1659⟩,⟨(R u113 Z2554 113),Z6082,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3652,(R Z7136 u64 64),Z3652,Z3652⟩⟩,⟨⟨Z970,(R (R Z5098 u56 56) u120 120),Z970,Z970⟩,⟨(R Z1866 u104 104),(R Z5543 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2810 u56 56),(R Z6267 u44 44),(R Z2810 u56 56),(R Z2810 u56 56)⟩,⟨Z3878,(R Z7489 u88 88),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4143,(R (R Z7539 u44 44) u104 104),(R u65 Z24 65)⟩,⟨(R u28 Z1006 28),Z5127,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1957,Z5586,Z1957,Z1957⟩,⟨(R Z2970 u60 60),(R Z6400 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z4325,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u28 Z1321 28),Z5234,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2209,(R (R Z5713 u56 56) u120 120),Z2209,Z2209⟩,⟨Z3211,(R Z6598 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z4499 u56 56) u120 120),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1502 29),Z5354,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),Z5954,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3493,(R (R Z6868 u44 44) u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u80 Z755 80),Z4691,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1751,Z5458,Z1751,Z1751⟩,⟨(R u113 Z2616 113),(R Z6140 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3719,Z7210,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4176 u56 56) u120 120),(R Z7614 u44 44),(R u1 Z41 1)⟩,⟨Z1099,Z5152,Z1099,Z1099⟩,⟨Z1996,(R Z5617 u103 103),Z1996,Z1996⟩,⟨Z2997,Z6444,Z2997,Z2997⟩⟩,⟨⟨Z283,Z4368,Z283,Z283⟩,⟨(R u28 Z1368 28),Z5257,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨Z2269,(R (R Z5739 u56 56) u120 120),Z2269,Z2269⟩,⟨(R u124 Z3297 124),(R Z6639 u44 44),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4546,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1535 93),(R (R Z5378 u56 56) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),Z5996,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3551,(R Z6994 u44 44),Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5057,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1788,(R (R Z5490 u56 56) u120 120),Z1788,Z1788⟩,⟨Z2731,Z6193,Z2731,Z2731⟩,⟨Z3765,(R (R Z7271 u64 64) u104 104),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4220,(R (R Z7684 u64 64) u88 88),(R u1 Z91 1)⟩,⟨Z1151,(R (R Z5179 u56 56) u120 120),Z1151,Z1151⟩,⟨(R u109 Z2110 109),Z5642,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3041,(R Z6488 u88 88),Z3041,Z3041⟩⟩,⟨⟨(R Z321 u8 8),Z4416,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 Z1418 28),Z5301,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2316 109),(R (R Z5785 u56 56) u120 120),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3337,(R Z6708 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z558,(R Z4590 u103 103),Z558,Z558⟩,⟨(R u93 Z1583 93),(R (R Z5408 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,Z6038,Z2522,Z2522⟩,⟨Z3619,Z7085,Z3619,Z3619⟩⟩,⟨⟨Z931,Z5081,Z931,Z931⟩,⟨(R Z1840 u44 44),Z5522,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2780,Z6242,Z2780,Z2780⟩,⟨Z3850,(R Z7338 u88 88),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4262,(R Z7777 u44 44),(R u65 Z128 65)⟩,⟨Z1200,Z5206,Z1200,Z1200⟩,⟨Z2171,(R (R Z5676 u56 56) u120 120),Z2171,Z2171⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6565 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4454 u56 56) u120 120),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1486 93),Z5328,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3433,Z6801,Z3433,Z3433⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4635 u56 56) u103 103) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5431,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2558 113),Z6090,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3672,(R Z7147 u104 104),Z3672,Z3672⟩⟩,⟨⟨Z980,Z5103,Z980,Z980⟩,⟨(R u109 Z1905 109),Z5552,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2835 u120 120),Z6286,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3882,Z7496,Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4126,(R Z7507 u88 88),(R u1 Z4 1)⟩,⟨Z988,Z5109,Z988,Z988⟩,⟨Z1931,(R Z5559 u103 103),Z1931,Z1931⟩,⟨(R u49 Z2895 49),(R Z6356 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z161 12),(R Z4284 u103 103),(R (R Z7800 u44 44) u104 104),(R u12 Z161 12)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5213,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2182,(R (R Z5689 u56 56) u120 120),Z2182,Z2182⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6572 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u1 Z421 1),Z4464,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1491 93),(R (R Z5336 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),(R (R Z5849 u56 56) u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3456,(R (R Z6822 u44 44) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4651,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1712,Z5437,Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z6108,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3690,Z7175,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4151,(R (R Z7570 u88 88) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z5136,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R Z1972 u104 104),Z5592,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2979,Z6414,Z2979,Z2979⟩⟩,⟨⟨Z256,(R Z4338 u103 103),Z256,Z256⟩,⟨Z1350,Z5242,Z1350,Z1350⟩,⟨Z2223,Z5723,Z2223,Z2223⟩,⟨Z3242,(R (R Z6604 u44 44) u104 104),Z3242,Z3242⟩⟩,⟨⟨Z478,Z4511,Z478,Z478⟩,⟨(R u29 Z1508 29),Z5362,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2474 80),Z5974,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3501,(R Z6947 u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4702,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1759,(R Z5465 u103 103),Z1759,Z1759⟩,⟨(R u124 (R u116 Z2669 116) 124),Z6156,(R u124 (R u116 Z2669 116) 124),(R u124 (R u116 Z2669 116) 124)⟩,⟨Z3738,(R Z7235 u88 88),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4196,(R (R Z7651 u64 64) u88 88),(R u65 Z64 65)⟩,⟨Z1114,Z5160,Z1114,Z1114⟩,⟨Z2031,Z5624,Z2031,Z2031⟩,⟨(R Z3023 u60 60),(R Z6458 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z289 72),Z4384,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1400,(R (R Z5264 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u124 Z2276 124),(R (R Z5749 u56 56) u120 120),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3317,(R (R Z6652 u44 44) u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z518 12),Z4556,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1556 29),(R (R Z5386 u56 56) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),(R Z6004 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3582,(R Z7008 u64 64),Z3582,Z3582⟩⟩,⟨⟨Z906,Z5067,Z906,Z906⟩,⟨Z1811,(R (R Z5499 u56 56) u120 120),Z1811,Z1811⟩,⟨Z2753,(R Z6206 u44 44),Z2753,Z2753⟩,⟨Z3813,Z7307,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4237 u56 56) u120 120),(R Z7743 u104 104),(R u1 Z102 1)⟩,⟨Z1164,(R (R Z5188 u56 56) u120 120),Z1164,Z1164⟩,⟨(R u109 Z2128 109),(R (R Z5649 u56 56) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3079 124),Z6536,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4432,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R (R Z5309 u56 56) u120 120),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2321 109),(R (R Z5798 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3352,Z6754,Z3352,Z3352⟩⟩,⟨⟨(R Z563 u76 76),Z4602,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1594 93),Z5417,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2531 49),(R Z6054 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3639,(R Z7099 u104 104),Z3639,Z3639⟩⟩,⟨⟨Z955,Z5087,Z955,Z955⟩,⟨(R u116 Z1852 116),(R (R Z5528 u56 56) u120 120),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2786 u120 120),Z6254,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3861,(R Z7369 u64 64),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,Z7522,(R u1 Z16 1)⟩,⟨Z992,Z5116,Z992,Z992⟩,⟨Z1940,(R Z5565 u103 103),Z1940,Z1940⟩,⟨(R u113 Z2928 113),(R Z6374 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u72 Z179 72),Z4306,(R (R Z7811 u64 64) u104 104),(R u72 Z179 72)⟩,⟨(R u93 Z1281 93),Z5222,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2186,Z5696,Z2186,Z2186⟩,⟨(R (R Z3182 u46 46) u64 64),Z6582,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4470,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),Z5342,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2420 109),(R (R Z5858 u56 56) u120 120),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3463,(R Z6849 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z722,(R (R Z4660 u56 56) u120 120),Z722,Z722⟩,⟨Z1730,Z5442,Z1730,Z1730⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z6122 u88 88),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3706,(R Z7181 u44 44),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4160 u103 103),(R Z7590 u44 44),(R u65 Z34 65)⟩,⟨(R u93 Z1076 93),(R Z5140 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),Z5601,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u124 Z2986 124),(R Z6422 u44 44),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z268 u8 8),Z4350,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1356 u92 92),Z5247,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2235,(R (R (R Z5728 u56 56) u103 103) u120 120),Z2235,Z2235⟩,⟨Z3260,(R Z6616 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z502,Z4530,Z502,Z502⟩,⟨(R u93 Z1528 93),(R (R Z5369 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2490 49),(R Z5982 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3531,Z6957,Z3531,Z3531⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4715 u56 56) u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1763,(R (R Z5477 u56 56) u120 120),Z1763,Z1763⟩,⟨(R u49 Z2682 49),Z6171,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3758,Z7252,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4204,(R (R Z7659 u64 64) u88 88),(R u65 Z68 65)⟩,⟨Z1140,(R Z5166 u103 103),Z1140,Z1140⟩,⟨(R Z2052 u8 8),(R Z5630 u103 103),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u124 Z3030 124),(R (R Z6466 u44 44) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z293,(R Z4390 u103 103),Z293,Z293⟩,⟨(R Z1409 u92 92),Z5279,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u124 Z2285 124),(R (R (R Z5764 u56 56) u103 103) u120 120),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3321,Z6682,Z3321,Z3321⟩⟩,⟨⟨Z538,(R (R Z4575 u56 56) u120 120),Z538,Z538⟩,⟨(R u29 Z1566 29),(R Z5396 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2514 113),Z6016,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3595,(R Z7017 u44 44),Z3595,Z3595⟩⟩,⟨⟨Z921,Z5072,Z921,Z921⟩,⟨Z1815,Z5512,Z1815,Z1815⟩,⟨(R Z2757 u56 56),Z6218,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3821,(R Z7313 u44 44),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4247,(R Z7751 u44 44),(R u65 Z115 65)⟩,⟨Z1187,Z5194,Z1187,Z1187⟩,⟨Z2146,Z5657,Z2146,Z2146⟩,⟨(R u124 Z3084 124),(R Z6542 u44 44),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z340,Z4445,Z340,Z340⟩,⟨(R u29 Z1471 29),Z5317,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2325 109),(R (R Z5812 u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3373,Z6759,Z3373,Z3373⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4618,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u80 Z1642 80),Z5422,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6066,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3645,(R (R Z7111 u44 44) u88 88),Z3645,Z3645⟩⟩,⟨⟨Z962,Z5093,Z962,Z962⟩,⟨Z1859,Z5536,Z1859,Z1859⟩,⟨Z2804,(R Z6262 u104 104),Z2804,Z2804⟩,⟨Z3874,(R Z7378 u44 44),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R Z7532 u44 44),(R u65 Z21 65)⟩,⟨(R u28 Z1000 28),Z5122,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1948 u46 46),(R (R Z5577 u56 56) u120 120),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2952,Z6386,Z2952,Z2952⟩⟩,⟨⟨(R u1 Z195 1),Z4318,(R (R Z7831 u44 44) u64 64),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),Z5229,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,(R (R Z5704 u56 56) u120 120),Z2203,Z2203⟩,⟨Z3207,Z6590,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z460 12),Z4491,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1499 93),(R (R Z5348 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3488,(R (R Z6862 u64 64) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4676,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1737,Z5455,Z1737,Z1737⟩,⟨(R u113 Z2613 113),Z6134,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3715,(R Z7203 u88 88),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4171,(R (R Z7605 u44 44) u104 104),(R u1 Z38 1)⟩,⟨(R u93 Z1088 93),Z5146,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1987,Z5612,Z1987,Z1987⟩,⟨Z2990,Z6434,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4356 u56 56) u120 120),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1360,Z5253,Z1360,Z1360⟩,⟨Z2239,(R (R Z5734 u56 56) u120 120),Z2239,Z2239⟩,⟨Z3293,(R Z6634 u44 44),Z3293,Z3293⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4538 u56 56) u120 120),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),Z5375,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2496 49),Z5992,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3546,(R (R Z6975 u44 44) u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4720 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1783,(R Z5482 u103 103),Z1783,Z1783⟩,⟨(R u113 Z2714 113),Z6182,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3762,(R (R Z7265 u44 44) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4212,(R (R Z7668 u44 44) u88 88),Z88⟩,⟨(R Z1145 u88 88),(R Z5171 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z2084 45),Z5638,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3034 124),(R Z6478 u88 88),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z315,(R (R Z4405 u56 56) u120 120),Z315,Z315⟩,⟨(R u28 Z1414 28),Z5296,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2313 109),(R (R Z5779 u56 56) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3331,Z6696,Z3331,Z3331⟩⟩,⟨⟨Z555,Z4586,Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z5404 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6030,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R Z7060 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z927,Z5078,Z927,Z927⟩,⟨Z1822,Z5519,Z1822,Z1822⟩,⟨Z2777,(R Z6230 u64 64),Z2777,Z2777⟩,⟨Z3842,(R Z7325 u44 44),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4254,(R (R Z7769 u44 44) u104 104),(R u65 Z125 65)⟩,⟨(R Z1197 u88 88),Z5202,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5664 u103 103),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 (R u116 Z3092 116) 124),Z6554,(R u124 (R u116 Z3092 116) 124),(R u124 (R u116 Z3092 116) 124)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4450,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 Z1483 29),Z5322,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2357 109),(R Z5822 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,Z6774,Z3385,Z3385⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4627 u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5427 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2555 113),Z6084,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3656,(R Z7138 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z971,Z5100,Z971,Z971⟩,⟨Z1871,(R (R Z5547 u56 56) u120 120),Z1871,Z1871⟩,⟨Z2828,(R Z6268 u44 44),Z2828,Z2828⟩,⟨Z3879,Z7491,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4144,(R (R Z7545 u64 64) u104 104),(R u65 Z25 65)⟩,⟨Z1018,Z5129,Z1018,Z1018⟩,⟨Z1967,Z5587,Z1967,Z1967⟩,⟨(R u124 Z2973 124),(R Z6402 u88 88),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1322 28),Z5236,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z5717 u103 103),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6599 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4500 u56 56) u120 120),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1503 29),Z5357,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),Z5958,(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3495,Z6901,Z3495,Z3495⟩⟩,⟨⟨Z776,Z4692,Z776,Z776⟩,⟨Z1753,(R (R Z5460 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R Z6142 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3724,(R Z7228 u88 88),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4187,(R (R Z7617 u44 44) u64 64),(R u1 Z42 1)⟩,⟨Z1105,(R (R Z5153 u56 56) u120 120),Z1105,Z1105⟩,⟨(R Z1998 u47 47),Z5618,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2999,(R Z6446 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u72 Z285 72),Z4369,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1369 28),Z5259,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2270,Z5741,Z2270,Z2270⟩,⟨(R u124 Z3302 124),(R Z6640 u44 44),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4547,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1536 93),Z5381,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),(R Z5998 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3553,(R Z7000 u64 64),Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5059,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1789,Z5493,Z1789,Z1789⟩,⟨Z2734,Z6194,Z2734,Z2734⟩,⟨Z3767,(R (R Z7277 u44 44) u64 64),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4223 u103 103),(R Z7733 u104 104),(R u1 Z92 1)⟩,⟨Z1152,Z5181,Z1152,Z1152⟩,⟨(R u109 Z2115 109),(R (R Z5643 u56 56) u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3043,(R (R Z6490 u64 64) u88 88),Z3043,Z3043⟩⟩,⟨⟨(R Z322 u8 8),Z4419,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5302,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u109 Z2317 109),(R (R (R Z5792 u56 56) u103 103) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3339,(R Z6712 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z559 u76 76),(R Z4592 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1590 93),Z5410,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2527 49),Z6046,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3620,Z7086,Z3620,Z3620⟩⟩,⟨⟨Z932,Z5082,Z932,Z932⟩,⟨(R Z1841 u52 52),Z5523,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2781 u120 120),Z6244,(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3852,(R Z7341 u88 88),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4266,(R Z7778 u44 44),(R u65 Z129 65)⟩,⟨Z1203,Z5207,Z1203,Z1203⟩,⟨Z2176,(R (R (R Z5683 u56 56) u103 103) u120 120),Z2176,Z2176⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6566 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z406,(R (R Z4455 u56 56) u120 120),Z406,Z406⟩,⟨(R u93 Z1487 93),Z5330,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z5834 u56 56) u103 103) u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3434,(R Z6810 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4636 u56 56) u103 103) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5432,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2575,Z6092,Z2575,Z2575⟩,⟨Z3675,(R Z7148 u104 104),Z3675,Z3675⟩⟩,⟨⟨Z981,Z5104,Z981,Z981⟩,⟨(R u109 Z1906 109),Z5553,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6288,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,⟨Z3885,(R Z7500 u64 64),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4128,(R Z7509 u88 88),(R u1 Z7 1)⟩,⟨Z989,(R (R Z5111 u56 56) u120 120),Z989,Z989⟩,⟨Z1934,(R Z5560 u103 103),Z1934,Z1934⟩,⟨(R u49 Z2901 49),Z6362,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z164 u8 8),Z4296,(R (R Z7801 u44 44) u104 104),(R Z164 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z5218 u56 56) u120 120),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2183,Z5691,Z2183,Z2183⟩,⟨Z3158,(R Z6573 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z434 65),Z4466,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z5339,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2409 109),Z5852,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3458,(R Z6824 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4654,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1723,Z5438,Z1723,Z1723⟩,⟨(R u49 Z2590 49),Z6114,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3691,(R Z7176 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4152,(R (R Z7571 u44 44) u88 88),(R u65 Z30 65)⟩,⟨Z1042,Z5137,Z1042,Z1042⟩,⟨(R Z1973 u104 104),(R (R Z5594 u56 56) u120 120),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u124 Z2983 124),Z6416,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z265,(R Z4340 u103 103),Z265,Z265⟩,⟨Z1353,(R (R Z5243 u56 56) u120 120),Z1353,Z1353⟩,⟨Z2224,Z5724,Z2224,Z2224⟩,⟨Z3245,(R Z6610 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z491,Z4514,Z491,Z491⟩,⟨(R u29 Z1509 29),Z5364,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2477 80),Z5976,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3505,Z6950,Z3505,Z3505⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4703,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1760,Z5466,Z1760,Z1760⟩,⟨(R u124 (R u116 Z2674 116) 124),Z6164,(R u124 (R u116 Z2674 116) 124),(R u124 (R u116 Z2674 116) 124)⟩,⟨Z3739,(R (R Z7237 u64 64) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4199,(R (R Z7652 u88 88) u104 104),(R u65 Z65 65)⟩,⟨Z1117,(R (R Z5161 u56 56) u120 120),Z1117,Z1117⟩,⟨Z2032,(R Z5625 u103 103),Z2032,Z2032⟩,⟨(R u124 Z3026 124),(R Z6460 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z290,Z4385,Z290,Z290⟩,⟨Z1406,Z5266,Z1406,Z1406⟩,⟨Z2279,Z5752,Z2279,Z2279⟩,⟨Z3318,Z6676,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z519 12),(R Z4560 u103 103),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1557 29),Z5388,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z6010,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,(R (R Z7009 u44 44) u104 104),Z3585,Z3585⟩⟩,⟨⟨Z907,Z5068,Z907,Z907⟩,⟨(R Z1812 u103 103),(R (R Z5504 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2754,(R Z6208 u44 44),Z2754,Z2754⟩,⟨Z3816,(R Z7308 u88 88),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4238 u56 56) u120 120),(R Z7746 u104 104),(R u1 Z103 1)⟩,⟨Z1167,(R (R Z5189 u56 56) u120 120),Z1167,Z1167⟩,⟨Z2133,Z5652,Z2133,Z2133⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z6538 u104 104),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩⟩,⟨⟨(R u72 Z331 72),Z4435,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5312,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2322 109),(R (R Z5803 u56 56) u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3353,Z6755,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z567 12),Z4604,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1595 93),Z5418,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2532 49),(R Z6056 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3641,(R Z7100 u44 44),Z3641,Z3641⟩⟩,⟨⟨Z957,Z5088,Z957,Z957⟩,⟨Z1853,Z5530,Z1853,Z1853⟩,⟨Z2787,Z6256,Z2787,Z2787⟩,⟨Z3866,(R (R Z7370 u44 44) u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4136,(R Z7524 u44 44),(R u1 Z18 1)⟩,⟨(R u28 Z994 28),Z5117,(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1943,(R (R Z5568 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z6376 u44 44),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u72 Z180 72),Z4313,(R Z7825 u44 44),(R u72 Z180 72)⟩,⟨(R u93 Z1286 93),Z5224,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2187,Z5697,Z2187,Z2187⟩,⟨Z3195,Z6584,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z447 65),Z4476,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),Z5343,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2421 109),(R (R Z5859 u56 56) u120 120),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3464,(R Z6855 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z724,Z4668,Z724,Z724⟩,⟨Z1734,Z5443,Z1734,Z1734⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z6124 u88 88),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3707,Z7183,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,Z4162,(R Z7596 u64 64),Z35⟩,⟨(R u93 Z1077 93),Z5141,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1978,Z5602,Z1978,Z1978⟩,⟨(R u124 Z2987 124),(R Z6424 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z269 u8 8),Z4352,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1357 u92 92),Z5248,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2236,(R Z5730 u103 103),Z2236,Z2236⟩,⟨Z3261,(R Z6620 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z503,Z4532,Z503,Z503⟩,⟨(R u93 Z1529 93),Z5371,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2491 49),(R Z5984 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3536,(R Z6958 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4716 u56 56) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5479,Z1765,Z1765⟩,⟨(R u49 Z2693 49),Z6172,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3759,(R Z7256 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4207,(R (R (R Z7660 u44 44) u88 88) u104 104),(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),(R Z5167 u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5631 u103 103),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u124 Z3031 124),(R (R Z6468 u44 44) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z298,(R Z4392 u103 103),Z298,Z298⟩,⟨(R Z1410 u92 92),(R (R Z5281 u56 56) u120 120),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2290 u76 76),Z5769,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3325,(R Z6686 u64 64),Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R Z4576 u56 56) u120 120),Z550,Z550⟩,⟨(R u29 Z1567 29),Z5398,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6022,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3596,(R (R Z7021 u44 44) u64 64),Z3596,Z3596⟩⟩,⟨⟨Z923,Z5074,Z923,Z923⟩,⟨(R Z1817 u103 103),(R Z5513 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2768,Z6220,Z2768,Z2768⟩,⟨Z3823,(R Z7319 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4248,(R Z7752 u44 44),(R u65 Z116 65)⟩,⟨Z1193,Z5196,Z1193,Z1193⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨(R u124 (R u116 Z3086 116) 124),(R Z6544 u44 44),(R u124 (R u116 Z3086 116) 124),(R u124 (R u116 Z3086 116) 124)⟩⟩,⟨⟨Z343,Z4446,Z343,Z343⟩,⟨(R u29 Z1472 29),Z5318,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2326 109),(R (R Z5813 u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3375,(R Z6763 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4619,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u80 Z1648 80),(R Z5423 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6070 u104 104),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3649,(R (R Z7117 u64 64) u88 88),Z3649,Z3649⟩⟩,⟨⟨Z967,(R Z5094 u103 103),Z967,Z967⟩,⟨(R u116 Z1860 116),(R (R Z5538 u56 56) u120 120),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2805,(R Z6264 u104 104),Z2805,Z2805⟩,⟨Z3875,(R (R Z7382 u44 44) u64 64),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4140,Z7534,(R u65 Z22 65)⟩,⟨Z1001,(R (R Z5123 u56 56) u120 120),Z1001,Z1001⟩,⟨(R Z1950 u46 46),(R (R Z5582 u56 56) u120 120),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2963,Z6392,Z2963,Z2963⟩⟩,⟨⟨(R u1 Z201 1),Z4319,(R (R Z7832 u44 44) u64 64),(R u1 Z201 1)⟩,⟨(R u93 Z1299 93),(R (R Z5231 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2204,Z5707,Z2204,Z2204⟩,⟨Z3208,Z6594,Z3208,Z3208⟩⟩,⟨⟨Z465,(R (R Z4497 u56 56) u120 120),Z465,Z465⟩,⟨Z1500,Z5352,Z1500,Z1500⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R Z5871 u56 56) u120 120),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3489,(R Z6864 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4679 u56 56) u120 120),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1749,(R Z5456 u103 103),Z1749,Z1749⟩,⟨(R u113 Z2614 113),Z6136,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3716,Z7206,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4174 u56 56) u120 120),(R Z7607 u104 104),(R u1 Z39 1)⟩,⟨Z1091,Z5147,Z1091,Z1091⟩,⟨Z1990,(R (R Z5613 u56 56) u120 120),Z1990,Z1990⟩,⟨Z2991,Z6436,Z2991,Z2991⟩⟩,⟨⟨(R u72 Z277 72),Z4366,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1364 28),(R (R Z5254 u56 56) u120 120),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨Z2240,Z5736,Z2240,Z2240⟩,⟨Z3294,(R Z6636 u44 44),Z3294,Z3294⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4539 u56 56) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1533 93),Z5376,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2497 49),Z5993,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3547,(R Z6979 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4731,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1784,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1784,Z1784⟩,⟨(R u113 Z2719 113),Z6184,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3763,(R Z7267 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4215,(R (R Z7669 u44 44) u88 88),(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5172,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2095 45),(R (R Z5639 u56 56) u120 120),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z3035 124),(R Z6480 u88 88),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z318,(R (R Z4406 u56 56) u120 120),Z318,Z318⟩,⟨(R u28 Z1415 28),Z5298,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2314 109),Z5781,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3333,(R Z6700 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z556,Z4587,Z556,Z556⟩,⟨(R u93 Z1581 93),Z5406,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6034,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3617,Z7082,Z3617,Z3617⟩⟩,⟨⟨Z929,Z5079,Z929,Z929⟩,⟨Z1825,Z5520,Z1825,Z1825⟩,⟨Z2778,(R Z6232 u64 64),Z2778,Z2778⟩,⟨Z3843,(R (R Z7335 u88 88) u104 104),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4256,(R Z7771 u104 104),(R u65 Z126 65)⟩,⟨(R Z1198 u88 88),Z5203,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5668 u56 56) u120 120),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u124 (R u116 Z3095 116) 124),Z6556,(R u124 (R u116 Z3095 116) 124),(R u124 (R u116 Z3095 116) 124)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4452,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5323 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2358 109),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3430,(R Z6778 u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4628 u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5429,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2556 113),Z6086,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3668,(R Z7144 u64 64),Z3668,Z3668⟩⟩,⟨⟨Z972,Z5101,Z972,Z972⟩,⟨(R u45 Z1873 45),Z5549,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2831,Z6274,Z2831,Z2831⟩,⟨Z3880,Z7492,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R Z7547 u44 44),(R u65 Z26 65)⟩,⟨(R u116 Z1019 116),(R Z5130 u103 103),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1968,Z5588,Z1968,Z1968⟩,⟨(R u124 Z2975 124),(R Z6404 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z244,Z4330,Z244,Z244⟩,⟨(R u28 Z1323 28),Z5238,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R (R Z2211 u44 44) u47 47),Z5718,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6600 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z472 12),Z4507,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1504 29),Z5358,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5962,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3496,Z6907,Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4694 u56 56) u120 120),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1755,Z5462,Z1755,Z1755⟩,⟨(R u124 (R u116 Z2662 116) 124),(R Z6143 u44 44),(R u124 (R u116 Z2662 116) 124),(R u124 (R u116 Z2662 116) 124)⟩,⟨Z3733,(R Z7229 u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4188,(R Z7629 u64 64),(R u1 Z45 1)⟩,⟨Z1107,Z5156,Z1107,Z1107⟩,⟨(R Z1999 u47 47),Z5619,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3011,(R Z6448 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u72 Z286 72),Z4370,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1370 28),(R Z5260 u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u124 Z2271 124),Z5742,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 Z3303 124),(R Z6644 u44 44),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨Z512,Z4550,Z512,Z512⟩,⟨Z1552,(R Z5382 u103 103),Z1552,Z1552⟩,⟨(R u113 Z2507 113),(R Z6000 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3555,(R Z7001 u104 104),Z3555,Z3555⟩⟩,⟨⟨Z883,Z5063,Z883,Z883⟩,⟨Z1791,(R (R Z5495 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2742,Z6198,Z2742,Z2742⟩,⟨Z3771,Z7284,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4227,(R Z7734 u44 44),(R u1 Z99 1)⟩,⟨Z1154,Z5182,Z1154,Z1154⟩,⟨(R u109 Z2116 109),Z5645,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3044,(R (R Z6492 u64 64) u88 88),Z3044,Z3044⟩⟩,⟨⟨(R Z323 u8 8),Z4422,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5303 u56 56) u120 120),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2318 109),(R Z5794 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3340,Z6718,Z3340,Z3340⟩⟩,⟨⟨(R Z560 u76 76),Z4595,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1591 93),Z5411,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),Z6048,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3632,(R Z7088 u44 44),Z3632,Z3632⟩⟩,⟨⟨Z933,Z5083,Z933,Z933⟩,⟨Z1846,(R Z5524 u103 103),Z1846,Z1846⟩,⟨(R Z2782 u120 120),(R Z6246 u88 88),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3854,(R Z7355 u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4276,(R (R Z7781 u44 44) u64 64),(R u65 Z130 65)⟩,⟨Z1206,Z5208,Z1206,Z1206⟩,⟨Z2177,(R Z5685 u103 103),Z2177,Z2177⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6567 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4456 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1488 93),Z5331,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2362 109),Z5841,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3451,(R Z6811 u44 44),Z3451,Z3451⟩⟩,⟨⟨Z671,(R Z4643 u103 103),Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5433,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2586 49),Z6094,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3680,(R Z7154 u44 44),Z3680,Z3680⟩⟩,⟨⟨Z982,Z5105,Z982,Z982⟩,⟨(R u109 Z1917 109),(R (R Z5555 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6292 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,⟨Z3946,(R Z7502 u88 88),Z3946,Z3946⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4130,(R Z7510 u88 88),(R u1 Z8 1)⟩,⟨Z990,Z5113,Z990,Z990⟩,⟨Z1936,(R (R (R Z5562 u56 56) u103 103) u120 120),Z1936,Z1936⟩,⟨(R u49 Z2907 49),Z6366,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u72 Z173 72),(R (R Z4298 u56 56) u120 120),(R (R (R Z7802 u44 44) u64 64) u104 104),(R u72 Z173 72)⟩,⟨Z1254,Z5220,Z1254,Z1254⟩,⟨Z2184,Z5693,Z2184,Z2184⟩,⟨(R Z3180 u64 64),(R Z6574 u44 44),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4467,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),Z5340,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),(R (R Z5853 u56 56) u120 120),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3460,(R Z6841 u44 44),Z3460,Z3460⟩⟩,⟨⟨(R u80 Z708 80),Z4656,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1727,(R (R Z5439 u56 56) u120 120),Z1727,Z1727⟩,⟨(R u49 Z2591 49),Z6118,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3697,Z7178,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4155,(R Z7576 u88 88),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z5138,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1974 u104 104),Z5597,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u124 Z2984 124),(R Z6418 u104 104),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z266,Z4342,Z266,Z266⟩,⟨(R Z1354 u92 92),Z5245,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2225,(R Z5725 u103 103),Z2225,Z2225⟩,⟨Z3258,(R Z6612 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z492,(R Z4521 u103 103),Z492,Z492⟩,⟨(R u29 Z1510 29),(R Z5365 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2480 80),Z5978,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3506,(R Z6952 u44 44),Z3506,Z3506⟩⟩,⟨⟨(R u80 Z819 80),Z4707,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1761,(R Z5473 u103 103),Z1761,Z1761⟩,⟨(R (R u116 Z2677 116) u120 120),(R Z6168 u64 64),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩,⟨Z3741,Z7248,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4202,(R (R Z7653 u44 44) u88 88),(R u65 Z66 65)⟩,⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z2035,(R Z5626 u103 103),Z2035,Z2035⟩,⟨(R u124 Z3028 124),(R (R Z6462 u88 88) u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z291,Z4386,Z291,Z291⟩,⟨(R Z1407 u92 92),Z5267,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u124 Z2280 124),(R Z5753 u103 103),(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3319,Z6678,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z522 12),Z4568,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1564 29),Z5389,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6012,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,(R Z7011 u104 104),Z3589,Z3589⟩⟩,⟨⟨Z908,(R (R Z5069 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1813 u103 103),(R (R Z5505 u56 56) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2755 u56 56),Z6214,(R Z2755 u56 56),(R Z2755 u56 56)⟩,⟨Z3817,Z7310,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4239 u56 56) u120 120),(R (R Z7747 u64 64) u104 104),(R u1 Z104 1)⟩,⟨Z1170,Z5192,Z1170,Z1170⟩,⟨Z2136,Z5654,Z2136,Z2136⟩,⟨(R u124 Z3081 124),(R Z6540 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R u72 Z332 72),Z4436,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R u28 Z1435 28) u60 60),Z5313,(R (R u28 Z1435 28) u60 60),(R (R u28 Z1435 28) u60 60)⟩,⟨(R u109 Z2323 109),Z5806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3357,(R Z6756 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z4606 u56 56) u120 120),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1606,Z5419,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6062,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3642,(R Z7106 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z959,Z5091,Z959,Z959⟩,⟨(R u116 Z1854 116),Z5531,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2801,Z6258,Z2801,Z2801⟩,⟨Z3868,(R Z7373 u104 104),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4137,Z7529,(R u65 Z19 65)⟩,⟨Z995,Z5118,Z995,Z995⟩,⟨(R Z1945 u46 46),(R (R Z5573 u56 56) u120 120),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2942,Z6382,Z2942,Z2942⟩⟩,⟨⟨(R u72 Z186 72),Z4314,(R (R Z7826 u44 44) u64 64),(R u72 Z186 72)⟩,⟨(R u93 Z1287 93),Z5226,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2188,(R (R Z5698 u56 56) u120 120),Z2188,Z2188⟩,⟨Z3205,Z6586,Z3205,Z3205⟩⟩,⟨⟨Z455,Z4487,Z455,Z455⟩,⟨(R u93 Z1497 93),Z5345,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2424 109),(R (R Z5864 u56 56) u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3465,(R (R Z6856 u44 44) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z741,Z4671,Z741,Z741⟩,⟨Z1735,(R (R Z5450 u56 56) u120 120),Z1735,Z1735⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6130,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3708,(R Z7187 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4167,(R Z7598 u44 44),(R u1 Z36 1)⟩,⟨(R u93 Z1082 93),Z5142,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1983,(R (R Z5604 u56 56) u120 120),Z1983,Z1983⟩,⟨(R u124 Z2988 124),Z6430,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4353 u56 56) u120 120),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1358,Z5249,Z1358,Z1358⟩,⟨Z2237,(R Z5731 u103 103),Z2237,Z2237⟩,⟨Z3263,(R (R Z6626 u64 64) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z504,Z4534,Z504,Z504⟩,⟨(R u93 Z1530 93),Z5373,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),Z5989,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3542,(R Z6973 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4718 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,Z5480,Z1770,Z1770⟩,⟨(R u113 Z2708 113),Z6178,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3760,(R Z7257 u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R (R Z7662 u88 88) u104 104),(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5168 u56 56) u103 103) u120 120),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),(R (R Z5634 u56 56) u120 120),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u124 Z3032 124),(R Z6474 u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z300,Z4399,Z300,Z300⟩,⟨(R Z1411 u92 92),(R (R (R Z5288 u56 56) u103 103) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),(R (R Z5770 u56 56) u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3327,(R Z6688 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z551,Z4582,Z551,Z551⟩,⟨(R u29 Z1568 29),(R (R Z5399 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2516 113),(R Z6026 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,Z7039,Z3613,Z3613⟩⟩,⟨⟨Z924,Z5075,Z924,Z924⟩,⟨Z1818,Z5515,Z1818,Z1818⟩,⟨Z2769,Z6222,Z2769,Z2769⟩,⟨Z3824,(R Z7320 u88 88),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4251,(R (R Z7753 u44 44) u64 64),(R u65 Z117 65)⟩,⟨(R Z1195 u88 88),Z5197,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5659 u56 56) u120 120),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 (R u116 Z3089 116) 124),Z6550,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩⟩,⟨⟨(R Z352 u103 103),Z4447,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1475 29),Z5320,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2328 109),Z5816,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3378,(R Z6771 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R (R Z1654 u88 88) u92 92),Z5424,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2553 113),(R Z6074 u44 44),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3651,(R Z7130 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z968,Z5096,Z968,Z968⟩,⟨(R u116 Z1864 116),Z5540,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2807,(R Z6266 u44 44),Z2807,Z2807⟩,⟨Z3876,(R Z7391 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R Z7538 u64 64),(R u65 Z23 65)⟩,⟨(R u28 Z1003 28),Z5126,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1956,(R (R Z5583 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2965,Z6396,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z207 1),Z4322,(R Z7848 u64 64),(R u1 Z207 1)⟩,⟨Z1307,Z5233,Z1307,Z1307⟩,⟨Z2205,(R Z5709 u103 103),Z2205,Z2205⟩,⟨Z3209,Z6596,Z3209,Z3209⟩⟩,⟨⟨Z466,(R (R Z4498 u56 56) u120 120),Z466,Z466⟩,⟨(R u29 Z1501 29),Z5353,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),Z5875,(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3491,(R Z6865 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R Z750 u47 47),(R (R Z4680 u56 56) u120 120),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1750,Z5457,Z1750,Z1750⟩,⟨(R u113 Z2615 113),(R Z6138 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3718,(R Z7208 u44 44),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4175 u56 56) u120 120),(R Z7608 u104 104),(R u1 Z40 1)⟩,⟨Z1095,(R Z5149 u103 103),Z1095,Z1095⟩,⟨Z1993,Z5616,Z1993,Z1993⟩,⟨Z2992,Z6438,Z2992,Z2992⟩⟩,⟨⟨Z282,Z4367,Z282,Z282⟩,⟨(R u28 Z1365 28),Z5256,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨Z2241,Z5737,Z2241,Z2241⟩,⟨(R u124 Z3296 124),(R Z6638 u44 44),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4540 u56 56) u120 120),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1534 93),Z5377,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2502 49),Z5994,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3550,(R (R Z6981 u64 64) u88 88),Z3550,Z3550⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4732,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1785,(R Z5486 u103 103),Z1785,Z1785⟩,⟨(R u113 Z2720 113),(R Z6186 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3764,(R Z7269 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4216,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u1 Z90 1)⟩,⟨Z1148,(R (R Z5174 u56 56) u120 120),Z1148,Z1148⟩,⟨Z2107,Z5641,Z2107,Z2107⟩,⟨Z3038,(R Z6484 u88 88),Z3038,Z3038⟩⟩,⟨⟨Z320,(R (R Z4408 u56 56) u120 120),Z320,Z320⟩,⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5299 u56 56) u120 120),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u109 Z2315 109),(R (R Z5784 u56 56) u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3335,Z6704,Z3335,Z3335⟩⟩,⟨⟨Z557,Z4588,Z557,Z557⟩,⟨(R u93 Z1582 93),Z5407,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6036,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3618,(R Z7083 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z930,(R Z5080 u103 103),Z930,Z930⟩,⟨Z1831,Z5521,Z1831,Z1831⟩,⟨Z2779,Z6238,Z2779,Z2779⟩,⟨Z3847,(R (R Z7336 u44 44) u88 88),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R (R Z7775 u64 64) u104 104),(R u65 Z127 65)⟩,⟨(R Z1199 u88 88),(R (R Z5204 u56 56) u120 120),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2170,Z5674,Z2170,Z2170⟩,⟨(R u124 (R Z3101 u92 92) 124),Z6562,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4453 u56 56) u120 120),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1485 93),Z5325,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2359 109),(R (R (R Z5828 u56 56) u103 103) u120 120),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3432,(R Z6799 u44 44),Z3432,Z3432⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4634 u56 56) u103 103) u120 120),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5430,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2557 113),Z6088,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3671,(R (R Z7145 u44 44) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z979,Z5102,Z979,Z979⟩,⟨Z1894,(R Z5551 u103 103),Z1894,Z1894⟩,⟨(R (R Z2834 u103 103) u120 120),Z6278,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,⟨Z3881,(R Z7494 u44 44),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4147,(R (R Z7551 u44 44) u64 64),(R u65 Z27 65)⟩,⟨(R u116 Z1025 116),Z5132,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1969,Z5589,Z1969,Z1969⟩,⟨(R u124 Z2976 124),Z6410,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z247,Z4334,Z247,Z247⟩,⟨Z1327,(R Z5239 u103 103),Z1327,Z1327⟩,⟨(R (R Z2212 u44 44) u47 47),Z5719,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6602 u44 44) u104 104),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),Z4508,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1506 29),(R (R Z5359 u56 56) u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2468 80),Z5964,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3498,Z6918,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4695 u56 56) u120 120),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1756,Z5463,Z1756,Z1756⟩,⟨(R u124 (R u116 Z2663 116) 124),Z6150,(R u124 (R u116 Z2663 116) 124),(R u124 (R u116 Z2663 116) 124)⟩,⟨Z3735,(R (R Z7230 u88 88) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4190,(R (R Z7644 u88 88) u104 104),(R u65 Z62 65)⟩,⟨Z1108,(R Z5157 u103 103),Z1108,Z1108⟩,⟨(R Z2001 u47 47),Z5620,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3016,(R Z6454 u88 88),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z287 72),Z4374,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1376,Z5261,Z1376,Z1376⟩,⟨Z2273,(R (R Z5743 u56 56) u120 120),Z2273,Z2273⟩,⟨(R u124 Z3309 124),(R (R Z6650 u44 44) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4551,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1553,Z5383,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6001 u44 44),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R Z7002 u44 44),Z3559,Z3559⟩⟩,⟨⟨Z904,Z5064,Z904,Z904⟩,⟨Z1799,Z5497,Z1799,Z1799⟩,⟨Z2751,(R Z6202 u104 104),Z2751,Z2751⟩,⟨Z3773,(R Z7289 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4231,(R Z7740 u64 64),(R u1 Z100 1)⟩,⟨Z1155,(R (R Z5183 u56 56) u120 120),Z1155,Z1155⟩,⟨(R u109 Z2121 109),Z5646,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3045,Z6533,Z3045,Z3045⟩⟩,⟨⟨(R Z325 u8 8),Z4426,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R u28 Z1424 28),Z5305,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2319 109),(R Z5795 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3341,(R Z6723 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z561 u76 76),Z4596,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1592 93),(R (R Z5413 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2529 49),Z6050,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3633,Z7091,Z3633,Z3633⟩⟩,⟨⟨Z934,(R (R Z5084 u56 56) u120 120),Z934,Z934⟩,⟨(R u116 Z1847 116),Z5525,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2783 u120 120),(R Z6248 u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3855,(R Z7361 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z139,Z4278,(R (R Z7798 u44 44) u104 104),Z139⟩,⟨Z1212,Z5210,Z1212,Z1212⟩,⟨Z2178,(R Z5686 u103 103),Z2178,Z2178⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6568 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u1 Z415 1),Z4462,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1489 93),(R Z5332 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3452,Z6813,Z3452,Z3452⟩⟩,⟨⟨(R Z692 u16 16),(R Z4644 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5434,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R Z6098 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3684,(R (R Z7157 u44 44) u64 64),Z3684,Z3684⟩⟩,⟨⟨Z985,Z5106,Z985,Z985⟩,⟨(R Z1920 u103 103),Z5557,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z6350,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,⟨Z4123,(R Z7503 u88 88),Z4123,Z4123⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31168 ok31168)
