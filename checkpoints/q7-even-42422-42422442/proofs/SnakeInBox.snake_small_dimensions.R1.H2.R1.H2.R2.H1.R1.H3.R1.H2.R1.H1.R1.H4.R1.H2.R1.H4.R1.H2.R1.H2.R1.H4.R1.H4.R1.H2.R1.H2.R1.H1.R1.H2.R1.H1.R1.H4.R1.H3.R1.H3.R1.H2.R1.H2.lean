import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s36937 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 15973843052) (lf 77978150488493595035746308)) (node (lf 122606218043535) (lf 6715317487938654404632) (lf 122606218043535) (lf 122606218043535)) (node (lf 2072765) (lf 9298167914032467279916) (lf 2072765) (lf 2072765)) (node (lf 16980353181) (lf 134156391768180) (lf 16980353181) (lf 16980353181))) (node (node (lf 4899151881) (lf 3440987) (lf 1044949475108126776) (lf 4899151881)) (node (lf 128104447402121) (lf 9298167903037351002136) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 9298113888429124780108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638257863) (lf 1044909887320686600) (lf 15638257863) (lf 15638257863))) (node (node (lf 149534520999944) (lf 1008889885857439768) (lf 130857453813848) (lf 149534520999944)) (node (lf 1466419) (lf 9298167905236374257692) (lf 1466419) (lf 1466419)) (node (lf 8707800064226900869260) (lf 140747891441684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 135249460641806) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 878301994438541356) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 6641611585233067819048) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 1130512369261789222) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9445872513900345131228) (lf 1044917583902081046) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 872488965) (lf 3391797) (lf 7305739405685070168100) (lf 872488965)) (node (lf 55528894341157) (lf 8264852997332330070040) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564831) (lf 9298077843139431333934) (lf 1564831) (lf 1564831)) (node (lf 1153045214564942032) (lf 8559964864919107715080) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812294652502148) (lf 3342701) (lf 9003074058645175894072) (lf 900812294652502148)) (node (lf 11745468587) (lf 7379454319987958022172) (lf 11745468587) (lf 11745468587)) (node (lf 99135754527523827993837576) (lf 1130494775062216712) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 128108474212521) (lf 9076473701182937939980) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509587) (lf 900827138327379996) (lf 1153055660864077932) (lf 46731190509587)) (node (lf 93089501971846011145191444) (lf 7822194193255813709854) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 12349300792) (lf 7718215763) (lf 7718215763)) (node (lf 134705544077493) (lf 140747018534926) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48929945346057) (lf 900818886352986164) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639449) (lf 9297978760649094119464) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 1130533261190987832) (lf 5973385289) (lf 5973385289)) (node (lf 3260675) (lf 127554489745446) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13221601413) (lf 3293509) (lf 9076843009546522525732) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 7527046284777389129752) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 9298059832039456702516) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 738665111585325064) (lf 1990851) (lf 1990851))) (node (node (lf 3020136461) (lf 3506553) (lf 1098992671441977412) (lf 3020136461)) (node (lf 11611234445) (lf 6715398554930970476572) (lf 11611234445) (lf 11611234445)) (node (lf 1044949476249731208) (lf 1130538755527983112) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315693613) (lf 1071957875779633164) (lf 7315693613) (lf 7315693613))) (node (node (lf 117108525703317) (lf 774706001822973982) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702859460757) (lf 7896017198347805163550) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762974708232082422267924) (lf 16846258284) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 135805928128694) (lf 134150351650836) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101165338640532) (lf 918844288233209928) (lf 101165338640532) (lf 101165338640532)) (node (lf 499755) (lf 7379481350381815316524) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 1107993270875504708) (lf 2056413) (lf 2056413)) (node (lf 3408145) (lf 13154058308) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 1044926379995103270) (lf 10134560903)) (node (lf 57727112241189) (lf 7527091320773662916632) (lf 57727112241189) (lf 57727112241189)) (node (lf 117111478853765) (lf 8265060179407863906358) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443613413) (lf 1071957875511197704) (lf 16443613413) (lf 16443613413))) (node (node (lf 1171471) (lf 3506559) (lf 140750776631366) (lf 1171471)) (node (lf 1360121175480778766) (lf 8264961085922410414108) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 12249124504285601103884) (lf 1044920335231418382) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9298226494919463764140) (lf 1153049057351761932) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 30238650343447) (lf 1134993975838007326) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407855638) (lf 8265060166213724373022) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 1130511269615927332) (lf 65426915254343) (lf 65426915254343)) (node (lf 1693418338862694456) (lf 10067050518) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10478164998020038606860) (lf 963886874261880899) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1466523) (lf 7896026213243641315372) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 138004547862616) (lf 6510321693) (lf 6510321693)) (node (lf 3473693) (lf 15839395948) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 16510730358) (lf 1335429)) (node (lf 999903581552459918) (lf 7895909108658213191704) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12684992669) (lf 9297969756748374245422) (lf 12684992669) (lf 12684992669)) (node (lf 123160269340830) (lf 1130538762775740532) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 92919001325703) (lf 3318163) (lf 1107999869891428408) (lf 92919001325703)) (node (lf 101716168319113) (lf 6641539521041959993372) (lf 101716168319113) (lf 101716168319113)) (node (lf 1646665) (lf 8265105231896812109908) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 140746615881736) (lf 16040911015) (lf 16040911015))) (node (node (lf 18253725704) (lf 734173611149213724) (lf 1099008059235991640) (lf 18253725704)) (node (lf 16308936883) (lf 6715371534432717832222) (lf 16308936883) (lf 16308936883)) (node (lf 22414966854) (lf 1130512368188047382) (lf 22414966854) (lf 22414966854)) (node (lf 2007157) (lf 8560117990604973473806) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 1008900880973979692) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 8264925063722461151272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130531060959739942) (lf 53332287348821) (lf 53332287348821)) (node (lf 9335178535360133824700) (lf 108862657576996) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1071957877390245924) (lf 1409392645)) (node (lf 99517413531813) (lf 6641584554839210524696) (lf 99517413531813) (lf 99517413531813)) (node (lf 1564857) (lf 8265105211006091182126) (lf 1564857) (lf 1564857)) (node (lf 1892581) (lf 107761266884616) (lf 1892581) (lf 1892581))) (node (node (lf 9597722763) (lf 3457393) (lf 9076897063737167347768) (lf 9597722763)) (node (lf 15772016811) (lf 8264898035527627112476) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 1130511267736879112) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 129751768203276) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46732801155093) (lf 954870333855924252) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593222676) (lf 6641611579735509680158) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14295916691) (lf 16845930564) (lf 14295916691) (lf 14295916691)) (node (lf 1103514964915290292) (lf 1153049057485979662) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 48932092846101) (lf 1008905279020367907) (lf 48932092846101) (lf 48932092846101)) (node (lf 101717107974313) (lf 9298059825442386935848) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287234073) (lf 1130537659237564472) (lf 53332287234073) (lf 53332287234073)) (node (lf 3416479) (lf 107764488110136) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 1153055656032239652) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 9297933715856727310360) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 9298077846437966217268) (lf 1728707) (lf 1728707)) (node (lf 7852597349) (lf 1153011673687425032) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 3375485) (lf 1107993268392230980) (lf 95118293049483)) (node (lf 11611185293) (lf 8264925057125391384604) (lf 11611185293) (lf 11611185293)) (node (lf 15772262603) (lf 85221547114508) (lf 15772262603) (lf 15772262603)) (node (lf 68726792233005) (lf 9076689873965052117004) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626117) (lf 819741998096760862) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759956) (lf 7527091324072197799966) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 16375832692) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986913385) (lf 9002839851673342902292) (lf 7986913385) (lf 7986913385))) (node (node (lf 237595) (lf 1008916274136809539) (lf 237595) (lf 237595)) (node (lf 516123) (lf 8264925065921484406828) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 138001997561926) (lf 2056415) (lf 2056415)) (node (lf 3522835) (lf 134153572876356) (lf 3522835) (lf 3522835)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 9076843010646034153510) (lf 11208351879)) (node (lf 31338833158153) (lf 7822320290746845429784) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 9298113876334496874550) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 882780299661443080) (lf 16443547813) (lf 16443547813))) (node (node (lf 385039) (lf 878287699444989976) (lf 1153049061244076102) (lf 385039)) (node (lf 12819226791) (lf 7896107269240841109532) (lf 12819226791) (lf 12819226791)) (node (lf 112713566560397) (lf 140747891392526) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407344877742) (lf 82472901722126) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 84023517546404981246148614) (lf 819747502097350696) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107957911) (lf 9298113863140357341214) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426780905495) (lf 137999715860516) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056435) (lf 17181098006) (lf 2056435) (lf 2056435))) (node (node (lf 846763051944411276) (lf 1008923970718318659) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 2056347) (lf 7896107278036934131756) (lf 2056347) (lf 2056347)) (node (lf 8389369933) (lf 138005219033176) (lf 8389369933) (lf 8389369933)) (node (lf 3408159) (lf 2097360) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 17181884534) (lf 1335431)) (node (lf 352291) (lf 6346391613663047041048) (lf 352291) (lf 352291)) (node (lf 4228309039) (lf 8264961095818015064110) (lf 4228309039) (lf 4228309039)) (node (lf 193520556802136) (lf 5534662808028219293704) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110511187370117) (lf 3473761) (lf 130854232457272) (lf 110511187370117)) (node (lf 15637881001) (lf 7822131141761518780444) (lf 15637881001) (lf 15637881001)) (node (lf 57730333745223) (lf 698134917183275016) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 1153049057083326472) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10134659219) (lf 756694358065217564) (lf 1108019656671527000) (lf 10134659219)) (node (lf 1482805) (lf 7895963155152276619294) (lf 1482805) (lf 1482805)) (node (lf 22414934030) (lf 1130531059885998102) (lf 22414934030) (lf 22414934030)) (node (lf 7852433461) (lf 1153022669206519822) (lf 7852433461) (lf 7852433461))) (node (node (lf 7896026202252887867526) (lf 878300895061114926) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1515577) (lf 7822230227550390878248) (lf 1515577) (lf 1515577)) (node (lf 6510288983) (lf 1130537658029604902) (lf 6510288983) (lf 6510288983)) (node (lf 3129406) (lf 129753378816036) (lf 3129406) (lf 3129406)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 891802892078989348) (lf 4630683653)) (node (lf 125906229436549) (lf 7822176175558769311768) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248526521) (lf 7822239241346715402292) (lf 17248526521) (lf 17248526521)) (node (lf 1876131) (lf 127552476479496) (lf 1876131) (lf 1876131))) (node (node (lf 13624270987) (lf 3391859) (lf 8560181070686570725444) (lf 13624270987)) (node (lf 59926403964965) (lf 6715389547731715719196) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035269) (lf 137997836812296) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 17181016076) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657363) (lf 1008892084880957468) (lf 86321931657363) (lf 86321931657363)) (node (lf 99517816152213) (lf 7822203200455068467230) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 1703963) (lf 1744981) (lf 1744981)) (node (lf 974935) (lf 140753461428238) (lf 974935) (lf 974935))) (node (node (lf 10330573028832560988168) (lf 900819985864613942) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107875993) (lf 7896161319033439420456) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 1130512371275055172) (lf 761939) (lf 761939)) (node (lf 3547567) (lf 127555697705016) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3375437) (lf 8560118003799113007142) (lf 2617319431)) (node (lf 6715398561535624495238) (lf 7822203197156533583896) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943860034904130) (lf 8265105214304626065460) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 8560036922513145774088) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 3473789) (lf 1153051260133146692) (lf 112710479093893)) (node (lf 130303739076749) (lf 7527082315773431414812) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 1107970729880502284) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1062926485121859596) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 6641530511650192507012) (lf 918841536971112478) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1499191) (lf 9297978755151535980574) (lf 1499191) (lf 1499191)) (node (lf 134704470204565) (lf 16846340214) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 1044916484390453268) (lf 7986815033) (lf 7986815033))) (node (node (lf 1286299) (lf 954875276826345539) (lf 1286299) (lf 1286299)) (node (lf 1548467) (lf 7527082324569524437036) (lf 1548467) (lf 1548467)) (node (lf 1728667) (lf 1130537660177088582) (lf 1728667) (lf 1728667)) (node (lf 3277079) (lf 13288276038) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 936856486981173304) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 7896125281440327368728) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 8412670172895966150788) (lf 7822338331533634011208) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7986815079) (lf 936857583271591944) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911367) (lf 878297595049787416) (lf 15973613656) (lf 96217938911367)) (node (lf 16040452239) (lf 7896125283639350624284) (lf 16040452239) (lf 16040452239)) (node (lf 114912724033677) (lf 747682760227078164) (lf 114912724033677) (lf 114912724033677)) (node (lf 3014764) (lf 107761669537806) (lf 3014764) (lf 3014764))) (node (node (lf 87421443301511) (lf 1008898681950724136) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505339063) (lf 6641602578033813061672) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419007622332438) (lf 138004682539044) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1711436585663037500) (lf 6789149499130388987926) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 8117414155484147122316) (lf 1135030262339436640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094074909) (lf 7896125292435443646508) (lf 4094074909) (lf 4094074909)) (node (lf 15101305037) (lf 138004683096168) (lf 15101305037) (lf 15101305037)) (node (lf 3522847) (lf 16375513176) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3408175) (lf 8560036937906308562980) (lf 1597579)) (node (lf 1400995) (lf 7379409281792660979736) (lf 1400995) (lf 1400995)) (node (lf 516143) (lf 9298059828740921819182) (lf 516143) (lf 516143)) (node (lf 141302345474257) (lf 82472499068936) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 900803497552822404) (lf 3162467) (lf 1071984267011883064) (lf 900803497552822404)) (node (lf 1400875) (lf 6346436651858344083484) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 10402988040) (lf 48933166948361) (lf 48933166948361)) (node (lf 860233) (lf 8707529812508821061644) (lf 860233) (lf 860233))) (node (node (lf 14161207443) (lf 878297595318222876) (lf 140753462165608) (lf 14161207443)) (node (lf 31339638464533) (lf 6641602572536254922782) (lf 31339638464533) (lf 31339638464533)) (node (lf 15034097868) (lf 16845668388) (lf 15034097868) (lf 15034097868)) (node (lf 134706483601589) (lf 1044913185855569934) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 13745439023113) (lf 1008901984982138926) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655849) (lf 7527091329569755938856) (lf 3825655849) (lf 3825655849)) (node (lf 5973401625) (lf 138002669436984) (lf 5973401625) (lf 5973401625)) (node (lf 3162371) (lf 101166210285606) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 140748494929956) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 6420241640352802766872) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 7527172400960118521908) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 135249057988616) (lf 1892515) (lf 1892515))) (node (node (lf 1946263563) (lf 3375481) (lf 1153030369411907652) (lf 1946263563)) (node (lf 11068532857727317475340) (lf 7895981168451274506268) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747652) (lf 138004682309640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 936849886958518284) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 1135014318951071772) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916265447573) (lf 6715425577628246376478) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327135043605) (lf 2056280) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805995245751) (lf 9932832788) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 101715094462601) (lf 963877534855512118) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416524441) (lf 9298122875837170237480) (lf 12416524441) (lf 12416524441)) (node (lf 1558296054108602394) (lf 1130531062973005892) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3293449) (lf 135252279214136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 7305793449980110340134) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 7379508360984463310872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747322053) (lf 7896107283534492270646) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906709733) (lf 936849886690082824) (lf 15906709733) (lf 15906709733))) (node (node (lf 918820095354028164) (lf 3383707) (lf 1044943972181147718) (lf 918820095354028164)) (node (lf 11142112669538808283150) (lf 9297969746852769595420) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12249124504285601153092) (lf 828747553117241358) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1135037413930598604) (lf 140746884317196) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 8265042151815214858270) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098995421161226388) (lf 1130494776941264932) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 7852466233) (lf 91269531746326) (lf 7852466233) (lf 7852466233))) (node (node (lf 1286173) (lf 1008918473160097859) (lf 1286173) (lf 1286173)) (node (lf 1564851) (lf 9297969755648862617644) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 138005085552756) (lf 1810525) (lf 1810525)) (node (lf 3522841) (lf 135253218738246) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2751537159) (lf 3490135) (lf 8560181064089500958776) (lf 2751537159)) (node (lf 12416524455) (lf 8265096191712208519192) (lf 12416524455) (lf 12416524455)) (node (lf 127008023060679) (lf 9298122893429356281928) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798631) (lf 9076689871766028861448) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 918817891968114712) (lf 1062977069367787624) (lf 95668115988618)) (node (lf 1433773) (lf 8265096193911231774748) (lf 1433773) (lf 1433773)) (node (lf 121509793800333) (lf 1130531059751780372) (lf 121509793800333) (lf 121509793800333)) (node (lf 13651122103080490516530) (lf 127552879132686) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 118207768879239) (lf 783720896249823267) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 7822194198753371848744) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 828753601303609382) (lf 135804653068487) (lf 135804653068487)) (node (lf 141304224719085) (lf 8560181045397803286550) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1288063580369010710) (lf 6198808653873847435288) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8389107741) (lf 8265096202707324796972) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 140754334580840) (lf 16980353237) (lf 16980353237)) (node (lf 3326245) (lf 15973810280) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1106053) (lf 3326247) (lf 134156257230956) (lf 1106053)) (node (lf 855771350710796430) (lf 7379400274593406222360) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 7822230230848925761582) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 138005085798516) (lf 15101321431) (lf 15101321431))) (node (node (lf 4899282953) (lf 3473755) (lf 1062963873617641528) (lf 4899282953)) (node (lf 12416524453) (lf 6198817663272125448220) (lf 12416524453) (lf 12416524453)) (node (lf 1035937878814244998) (lf 8265105227498765598796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15638257831) (lf 130851011231752) (lf 15638257831) (lf 15638257831))) (node (node (lf 149534520999944) (lf 1008889885857701912) (lf 1099005860212703320) (lf 149534520999944)) (node (lf 3691421747) (lf 6346436652957855711262) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 10403102742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 17181032462) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 7379481348182792060968) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 91269867700262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9445872513900345131196) (lf 9076843001849941131286) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3424565) (lf 828752497295687716) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 9297870665461944008728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 7896161322331974303790) (lf 12819292335) (lf 12819292335)) (node (lf 140752589668560) (lf 90169080578056) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1138699) (lf 3285391) (lf 1153051259327840312) (lf 1138699)) (node (lf 11611234443) (lf 7527028272577902870556) (lf 11611234443) (lf 11611234443)) (node (lf 12101532535098123517960) (lf 828747552714588168) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 128108541542600) (lf 101164465455116) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 46732801122323) (lf 918820090991370268) (lf 140753999085686) (lf 46732801122323)) (node (lf 93091568025198314593337380) (lf 7895981169550786134046) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 16845832248) (lf 5704933395) (lf 5704933395)) (node (lf 1135041812513980628) (lf 1071984264193310734) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48932092846103) (lf 954862082686738484) (lf 48932092846103) (lf 48932092846103)) (node (lf 3825541145) (lf 7527172394363048755240) (lf 3825541145) (lf 3825541145)) (node (lf 48933972287513) (lf 130854232195099) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293443) (lf 15973269542) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074183301) (lf 3342661) (lf 1153049058962374692) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7822194189957278826520) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1614019) (lf 7822338320538517733428) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 8560027915313891016712) (lf 1990819) (lf 1990819))) (node (node (lf 5167620109) (lf 3539321) (lf 1044942872669519940) (lf 5167620109)) (node (lf 15906218155) (lf 7379481341585722294300) (lf 15906218155) (lf 15906218155)) (node (lf 1663051) (lf 140754333794312) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 9002839847275296391180) (lf 8389501005) (lf 8389501005))) (node (node (lf 99516071190661) (lf 783715955963707422) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322458773) (lf 8264952079822667284510) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726246480931749908) (lf 1949723) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1112522164304265398) (lf 135249863294996) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 101165338640520) (lf 954873077803057219) (lf 101165338640520) (lf 101165338640520)) (node (lf 499739) (lf 7527055302971760164908) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 1130538759554515012) (lf 1810587) (lf 1810587)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 8707908129171172032550) (lf 11208302727)) (node (lf 31338833174537) (lf 7896026202248525037592) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377247941) (lf 9298077847537477845046) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676933) (lf 1153022668803866632) (lf 15906676933) (lf 15906676933))) (node (node (lf 2080497675) (lf 3539327) (lf 1071984267951407174) (lf 2080497675)) (node (lf 11745452199) (lf 9297978754052024352796) (lf 11745452199) (lf 11745452199)) (node (lf 114912724082885) (lf 130852286742542) (lf 114912724082885) (lf 114912724082885)) (node (lf 1135037413527748780) (lf 9003074034455920082956) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 47830836387863) (lf 1135014319085289502) (lf 47830836387863) (lf 47830836387863)) (node (lf 93696104703966975552176150) (lf 9298077834343338311710) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 48934106488855) (lf 891802896575283236) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693418338057388088) (lf 127553416003606) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 85837127663780156267462668) (lf 1008922871206674499) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056371) (lf 8264961094718503436332) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 15973179480) (lf 6241820749) (lf 6241820749)) (node (lf 3490077) (lf 1949904) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 2097390) (lf 1597573)) (node (lf 8191210140077751713934) (lf 8264843990133075312664) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 7379517380278345973806) (lf 16980091053) (lf 16980091053)) (node (lf 1843297) (lf 140754334679156) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3375457) (lf 140751448506424) (lf 110511187370119)) (node (lf 128105521160357) (lf 6715326497336932417564) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933166964805) (lf 9298122900026426048596) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781959) (lf 8707908112678497615880) (lf 16577781959) (lf 16577781959))) (node (node (lf 18253709320) (lf 711654507528044572) (lf 140753326932056) (lf 18253709320)) (node (lf 12282388627) (lf 7379454321087469649950) (lf 12282388627) (lf 12282388627)) (node (lf 183623408467982) (lf 85222218203158) (lf 183623408467982) (lf 183623408467982)) (node (lf 8389566579) (lf 1071957875913850894) (lf 8389566579) (lf 8389566579))) (node (node (lf 6715326495144419672198) (lf 1008913530458210348) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 9297942731852075089960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 1130533259983028262) (lf 48934106603593) (lf 48934106603593)) (node (lf 3129462) (lf 13959987236) (lf 3129462) (lf 3129462)))) (node (node (node (lf 2483134469) (lf 3522871) (lf 9002839860469435924516) (lf 2483134469)) (node (lf 99517145063557) (lf 6715371531134182948888) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248542905) (lf 9298122879135705120814) (lf 17248542905) (lf 17248542905)) (node (lf 1925349) (lf 108860778528776) (lf 1925349) (lf 1925349))) (node (node (lf 11476770955) (lf 3482023) (lf 1153056756886061112) (lf 11476770955)) (node (lf 15771984011) (lf 9297915703657241051164) (lf 15771984011) (lf 15771984011)) (node (lf 128107132035271) (lf 891797947497889800) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541313192) (lf 15973056524) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 29139004465157) (lf 963856087935901724) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 6715398556030482104350) (lf 101716973740197) (lf 101716973740197)) (node (lf 16309215443) (lf 13288128539) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 9003074035555431710734) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 48932092846089) (lf 1008905279020490804) (lf 48932092846089) (lf 48932092846089)) (node (lf 101717107974297) (lf 7896125290236420390952) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288921) (lf 1130538758749208632) (lf 6510288921) (lf 6510288921)) (node (lf 3449251) (lf 108863999754296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3342663) (lf 7305739406784581795878) (lf 1105927)) (node (lf 127005875364007) (lf 6641611576436974796824) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 7896161325630509187124) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 6789149491433807593480) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479093899) (lf 3391869) (lf 140750642413636) (lf 112710479093899)) (node (lf 15906218149) (lf 9297942725255005323292) (lf 15906218149) (lf 15906218149)) (node (lf 13758980235) (lf 137998105247756) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 1153030365653811212) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 117108525670533) (lf 900806791725080606) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 7822239229252087496734) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 16846323828) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986913369) (lf 891794095985967124) (lf 7986913369) (lf 7986913369))) (node (node (lf 253979) (lf 1008916280780783688) (lf 253979) (lf 253979)) (node (lf 417835) (lf 9297942734051098345516) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 1044943975603830854) (lf 1826971) (lf 1826971)) (node (lf 3178773) (lf 135253084520516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 1153049059096592422) (lf 13355835527)) (node (lf 57728185999397) (lf 7896107267041817853976) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 8265105215404137693238) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 8560172030501967134728) (lf 15369543845) (lf 15369543845))) (node (node (lf 3154239499) (lf 711652308504789016) (lf 9003074066341757288518) (lf 3154239499)) (node (lf 11745419407) (lf 8265042150715703230492) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871693) (lf 10403086356) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040935598) (lf 6789077437138304417806) (lf 16040935598) (lf 16040935598))) (node (node (lf 87421443301523) (lf 878301994170105896) (lf 87421443301523) (lf 87421443301523)) (node (lf 135802102669491) (lf 8265105202209998159902) (lf 135802102669491) (lf 135802102669491)) (node (lf 12618104419557713788998) (lf 1044925283906158628) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2056427) (lf 6125057705276382412822) (lf 2056427) (lf 2056427))) (node (node (lf 990878240020267148) (lf 1008923977362178134) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227824150015983770) (lf 8265042159511796252716) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241755165) (lf 17181925464) (lf 6241755165) (lf 6241755165)) (node (lf 3440927) (lf 15570108504) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3506477) (lf 6789149506826970382372) (lf 1597575)) (node (lf 417827) (lf 6420178589958019465240) (lf 417827) (lf 417827)) (node (lf 4228309023) (lf 9297978763947629002798) (lf 4228309023) (lf 4228309023)) (node (lf 23623114844) (lf 78074452492296) (lf 23623114844) (lf 23623114844))) (node (node (lf 110512261111941) (lf 3490145) (lf 1098979471933505592) (lf 110512261111941)) (node (lf 15637749897) (lf 7895918118056491204636) (lf 15637749897) (lf 15637749897)) (node (lf 48933166964745) (lf 698136016694919176) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 81373255860236) (lf 1908841) (lf 1908841))) (node (node (lf 12013707411) (lf 774708756574732316) (lf 9003074085033454960744) (lf 12013707411)) (node (lf 31339638579237) (lf 8264898036627138740254) (lf 31339638579237) (lf 31339638579237)) (node (lf 183623408467982) (lf 1130537656955863062) (lf 183623408467982) (lf 183623408467982)) (node (lf 68727329169461) (lf 1044949472289554446) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551489900678) (lf 819750793317302307) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 31339772813337) (lf 7896017203845363302440) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348761) (lf 1130538757541249062) (lf 53332287348761) (lf 53332287348761)) (node (lf 25636552766) (lf 15973253156) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 4630814725) (lf 3506491) (lf 8560181053094384680996) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 7895963151853741735960) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 2105533) (lf 7896026217641687826484) (lf 2105533) (lf 2105533)) (node (lf 1925351) (lf 129751499767816) (lf 1925351) (lf 1925351))) (node (node (lf 13624500363) (lf 3424627) (lf 1071965576119238724) (lf 13624500363)) (node (lf 59926403915789) (lf 7379472334386467536924) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455598217) (lf 1044920334828765192) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 6789140486433576091660) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516071190675) (lf 1008913529384468508) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 7895990176750040891422) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610181) (lf 1704091) (lf 64327403610181) (lf 64327403610181)) (node (lf 974903) (lf 1153055654555844622) (lf 974903) (lf 974903))) (node (node (lf 10330573028832560971784) (lf 918841538581725238) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416622761) (lf 8265096200508301541416) (lf 12416622761) (lf 12416622761)) (node (lf 761931) (lf 107762542116932) (lf 761931) (lf 761931)) (node (lf 3383707) (lf 129754720993336) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3391821) (lf 8707691956389057855526) (lf 4764803079)) (node (lf 8486322024707362447522) (lf 7895990173451506008088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 9298122882434240004148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564549) (lf 8707610875103090622472) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 3506557) (lf 114362497564742) (lf 112711552835717)) (node (lf 8707709974640019669132) (lf 7822230220953321111580) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710789) (lf 698139315632504846) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 130851279667212) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772796967) (lf 7527172388865490616350) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098999269653364932) (lf 2097307) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986683961) (lf 1098959680724205588) (lf 7986683961) (lf 7986683961))) (node (node (lf 1302683) (lf 954875284275494988) (lf 1302683) (lf 1302683)) (node (lf 1548459) (lf 7822230229749414133804) (lf 1548459) (lf 1548459)) (node (lf 2056395) (lf 1130538759688732742) (lf 2056395) (lf 2056395)) (node (lf 3408153) (lf 127556637229126) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 882806687940509752) (lf 7305658333200028598407)) (node (lf 11342766245) (lf 8265060162915189489688) (lf 11342766245) (lf 11342766245)) (node (lf 1630279) (lf 9298077857433082495048) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 891787498916200456) (lf 7047274567) (lf 7047274567))) (node (node (lf 783713206178758790) (lf 819738699561877528) (lf 134154378182744) (lf 783713206178758790)) (node (lf 96218744414351) (lf 8265060165114212745244) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960662733) (lf 1130504671472320532) (lf 130306960662733) (lf 130306960662733)) (node (lf 3014760) (lf 108861181181966) (lf 3014760) (lf 3014760))) (node (node (lf 100615985504407) (lf 1008913530189774888) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 6715389554328785485864) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164807) (lf 1130537657895387172) (lf 135804116164807) (lf 135804116164807)) (node (lf 1711436585662906428) (lf 8560036930209727168534) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 1302559) (lf 1135030259721961539) (lf 1302559) (lf 1302559)) (node (lf 8389107765) (lf 8265060173910305767468) (lf 8389107765) (lf 8389107765)) (node (lf 16980386013) (lf 1130537662458789992) (lf 16980386013) (lf 16980386013)) (node (lf 3178789) (lf 16509747288) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597587) (lf 3457327) (lf 8707610890496253411364) (lf 1597587)) (node (lf 1466531) (lf 7526983234382605828120) (lf 1466531) (lf 1466531)) (node (lf 516127) (lf 7822338317239982850094) (lf 516127) (lf 516127)) (node (lf 1153045214564942032) (lf 6051207670890045292552) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900812293645844612) (lf 3228003) (lf 9003056044246666379320) (lf 900812293645844612)) (node (lf 3154485291) (lf 6420223628153316507676) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 16845438984) (lf 57729259970569) (lf 57729259970569)) (node (lf 860201) (lf 82472767504396) (lf 860201) (lf 860201))) (node (node (lf 14161436819) (lf 819740898585133084) (lf 9076897090125446414440) (lf 14161436819)) (node (lf 64325255864357) (lf 6715389548831227346974) (lf 64325255864357) (lf 64325255864357)) (node (lf 15034097864) (lf 11141341222) (lf 15034097864) (lf 15034097864)) (node (lf 139104664461525) (lf 130851413884942) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301653) (lf 1008901980485607470) (lf 31337759301653) (lf 31337759301653)) (node (lf 3825655833) (lf 7822239234749645635624) (lf 3825655833) (lf 3825655833)) (node (lf 53332287332425) (lf 138001058037816) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 108862791794726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3178821) (lf 8707908128071660404772) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 6641602569237720039448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 7822320306140008218676) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 17180983304) (lf 1990891) (lf 1990891))) (node (node (lf 3020005387) (lf 3408249) (lf 114362363347012) (lf 3020005387)) (node (lf 11068532865973856059404) (lf 8264916049926136627228) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 936859236700815496) (lf 1098963530357309448) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8389501035) (lf 828739303156154380) (lf 8389501035) (lf 8389501035))) (node (node (lf 117110136283283) (lf 756694358199435294) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973625493) (lf 7379508364282998194206) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632900) (lf 15570526312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805189939383) (lf 127553281785876) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094446217) (lf 1008906378532118582) (lf 101715094446217) (lf 101715094446217)) (node (lf 833265998702641304) (lf 9298167911833444024360) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 138004682801220) (lf 1827037) (lf 1827037)) (node (lf 3326217) (lf 17181376568) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3539277) (lf 8560181054193896308774) (lf 4764917767)) (node (lf 1384489) (lf 7527082313574408159256) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 8265042165009354391606) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 828737104132898824) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3408255) (lf 130855171981382) (lf 918828891447050372)) (node (lf 1360121175480811558) (lf 7379517370382741323804) (lf 1360121175480811558) (lf 1360121175480811558)) (node (lf 12249052438445024641036) (lf 882790748645785614) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1135037413930598572) (lf 8707908114877520871436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7822230220957885309060) (lf 1008893184392585246) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 9298059819944828796958) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002017000365523092) (lf 828752501791981604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7047159865) (lf 101165136543766) (lf 7047159865) (lf 7047159865))) (node (node (lf 10478020865789331144716) (lf 1135019264605519939) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564843) (lf 7379517379178834346028) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 138005219770486) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 17181491270) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4899020807) (lf 3211609) (lf 1071965575313932344) (lf 4899020807)) (node (lf 11342766217) (lf 9298113859841822457880) (lf 11342766217) (lf 11342766217)) (node (lf 118210990497927) (lf 9298167929425630068808) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 114358336815112) (lf 6912794663) (lf 6912794663))) (node (node (lf 95668115988614) (lf 954846689523949592) (lf 1099005866386817128) (lf 95668115988614)) (node (lf 1433769) (lf 9298113862040845713436) (lf 1433769) (lf 1433769)) (node (lf 130305886822541) (lf 138004682407956) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 129751902421006) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782161559) (lf 783720904101576748) (lf 118209782161559) (lf 118209782161559)) (node (lf 135801968418983) (lf 7895981175048344272936) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116066455) (lf 1130504672680280102) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 1044949472826425366) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1288063580369010702) (lf 6346382606463792283672) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1548469) (lf 9298113870836938735660) (lf 1548469) (lf 1548469)) (node (lf 14832803997) (lf 138004683128940) (lf 14832803997) (lf 14832803997)) (node (lf 3162407) (lf 134155988795496) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1138821) (lf 3375401) (lf 135255768875116) (lf 1138821)) (node (lf 999886538786652302) (lf 7526974227183351070744) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 7896017207143898185774) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 135255903395958) (lf 15101321375) (lf 15101321375))) (node (node (lf 40134926082057) (lf 3490139) (lf 130855843856440) (lf 40134926082057)) (node (lf 11342749833) (lf 6346391615862070296604) (lf 11342749833) (lf 11342749833)) (node (lf 8486466154191170060422) (lf 9298122895628379537484) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577847527) (lf 1098953083654438920) (lf 16577847527) (lf 16577847527))) (node (node (lf 149534520999944) (lf 1008913529116033048) (lf 1108013059601662040) (lf 149534520999944)) (node (lf 12282405043) (lf 6420223629252828135454) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 16845553686) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16309182643) (lf 936849887092736014) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 963864884028997667) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 7822203205952626606120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 137999850078246) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9445872513900345000124) (lf 91270471270436) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 2483101701) (lf 3522869) (lf 8560118002699601379364) (lf 2483101701)) (node (lf 88255274414891845003001860) (lf 6346436649659320827928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292319) (lf 8265096203806836424750) (lf 12819292319) (lf 12819292319)) (node (lf 140752589652176) (lf 91268592222216) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 1006739467) (lf 3375473) (lf 1108016362565845048) (lf 1006739467)) (node (lf 15772000427) (lf 7822176177757792567324) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614661) (lf 1130504670667014152) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 13959790604) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 29139004497941) (lf 918841536836894748) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 8264916051025648255006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 13153894427) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980596) (lf 9003056021156922195982) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 31337759285257) (lf 954870335466537012) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511025036863824265240) (lf 7822320299542938452008) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 5973385241) (lf 130854233006136) (lf 5973385241) (lf 5973385241)) (node (lf 3326211) (lf 135251071254566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3162439) (lf 1153051257985663012) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 7895981166252251250712) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1630403) (lf 7896125296833490157620) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5167751181) (lf 3187075) (lf 1062957271447437380) (lf 5167751181)) (node (lf 95119232770189) (lf 7822203199355556839452) (lf 95119232770189) (lf 95119232770189)) (node (lf 630859) (lf 10403020812) (lf 630859) (lf 630859)) (node (lf 8389500973) (lf 1153022669072302092) (lf 8389500973) (lf 8389500973))) (node (node (lf 117108257235077) (lf 878297595452440606) (lf 117108257235077) (lf 117108257235077)) (node (lf 6936804533563976614036) (lf 9297969747952281223198) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726248130400518164) (lf 1949851) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 135805122822326) (lf 17181081620) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 101165338624136) (lf 954873085252239432) (lf 101165338624136) (lf 101165338624136)) (node (lf 516147) (lf 7822203208151649861676) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 138002669551686) (lf 1827027) (lf 1827027)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 1071984265803923494) (lf 13355786375)) (node (lf 57728185999399) (lf 8264961083723387158552) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111747289221) (lf 7896161326730020814902) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676901) (lf 7305793433487435923464) (lf 15906676901) (lf 15906676901))) (node (node (lf 3154370575) (lf 116561319460899) (lf 9003056051943247773766) (lf 3154370575)) (node (lf 11745452175) (lf 7527172387765978988572) (lf 11745452175) (lf 11745452175)) (node (lf 114912724082829) (lf 138004682358798) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040935654) (lf 1153051256375050252) (lf 16040935654) (lf 16040935654))) (node (node (lf 47832447000599) (lf 774711505823563816) (lf 47832447000599) (lf 47832447000599)) (node (lf 93696104730989123407757334) (lf 7896161313535881281566) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 65426915254295) (lf 1130512369127571492) (lf 65426915254295) (lf 65426915254295)) (node (lf 1693417238545760312) (lf 15973138454) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 103914386137229) (lf 1008922877850550356) (lf 103914386137229) (lf 103914386137229)) (node (lf 1400987) (lf 7527172396562072010796) (lf 1400987) (lf 1400987)) (node (lf 8389369941) (lf 16846274648) (lf 8389369941) (lf 8389369941)) (node (lf 3522845) (lf 16376266868) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 135256305746036) (lf 1138823)) (node (lf 303139) (lf 9297861658262689251352) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 7822239238048180518958) (lf 16980091037) (lf 16980091037)) (node (lf 193520556802136) (lf 5460866824533992112136) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 110512261111943) (lf 3408225) (lf 1044936275599753272) (lf 110512261111943)) (node (lf 128104447385737) (lf 7379409283991684235292) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259987013) (lf 9298167936022699835476) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 1071984263790657544) (lf 16577781927) (lf 16577781927))) (node (node (lf 1543675923) (lf 878288799225069596) (lf 135255903092824) (lf 1543675923)) (node (lf 16308953267) (lf 7527028273677414498334) (lf 16308953267) (lf 16308953267)) (node (lf 183623408467982) (lf 137998776336406) (lf 183623408467982) (lf 183623408467982)) (node (lf 8389566549) (lf 9002839848374808018958) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 1135001675037114412) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 6715425583125804515368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 130853025046566) (lf 5973401685) (lf 5973401685)) (node (lf 25636552766) (lf 11006574628) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 1153022670682914852) (lf 4630618117)) (node (lf 99517413499013) (lf 7379454317788934766616) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105535) (lf 9298167915131978907694) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 13959757832) (lf 1990885) (lf 1990885))) (node (node (lf 13624254603) (lf 3506545) (lf 936857587298123844) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 6420241642551826022428) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912455614601) (lf 1130512367248523272) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108407095464) (lf 134149814779916) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 46732801187861) (lf 963856087936163868) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 7379481342685233922078) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 13288824902) (lf 14430134419) (lf 14430134419)) (node (lf 1135041811574325428) (lf 1099009160492515342) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330573011789929414664) (lf 1008913530995081268) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639145) (lf 8265060171711282511912) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 140754334187576) (lf 5973286937) (lf 5973286937)) (node (lf 3482023) (lf 13960151096) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3457353) (lf 936849888703348774) (lf 1006706695)) (node (lf 127005338427527) (lf 6715398552731947221016) (lf 127005338427527) (lf 127005338427527)) (node (lf 46734412161093) (lf 8265096207105371308084) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 936839991085285384) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552835723) (lf 3416479) (lf 9076843027138708570180) (lf 112711552835723)) (node (lf 12684992653) (lf 6715425576528734748700) (lf 12684992653) (lf 12684992653)) (node (lf 15772246155) (lf 1044920335097200652) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1062963870664851468) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 117110136348821) (lf 900827138461597726) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 7896026205547059920926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134705007206597) (lf 16509747227) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986913337) (lf 1044949472692207636) (lf 7986913337) (lf 7986913337))) (node (node (lf 221203) (lf 1135017065582231619) (lf 221203) (lf 221203)) (node (lf 11584834534455200006170) (lf 6715425585324827770924) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1728715) (lf 1130531063107223622) (lf 1728715) (lf 1728715)) (node (lf 3277077) (lf 17181474884) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 9003074048749571244070) (lf 11208417415)) (node (lf 57727112224777) (lf 8265042148516679974936) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 9298122883533751631926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074085041038983332) (lf 1071964472581062664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 878288798956634136) (lf 127557308317784) (lf 3154370575)) (node (lf 16040452263) (lf 9298059818845317169180) (lf 16040452263) (lf 16040452263)) (node (lf 121510062301381) (lf 16845537300) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040902830) (lf 8559964868217642598414) (lf 16040902830) (lf 16040902830))) (node (node (lf 100615582834835) (lf 963862685005930536) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091751) (lf 9298122870339612098590) (lf 105015777091751) (lf 105015777091751)) (node (lf 12617969311018801217558) (lf 1130533259848810532) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 2072701) (lf 6789140491931134230550) (lf 2072701) (lf 2072701))) (node (node (lf 990895282651873428) (lf 1135024762163740739) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548349) (lf 9298059827641410191404) (lf 1548349) (lf 1548349)) (node (lf 8389369885) (lf 1130533264412213352) (lf 8389369885) (lf 8389369885)) (node (lf 3473695) (lf 15838576728) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3522861) (lf 7305658340891777351716) (lf 1204363)) (node (lf 1351843) (lf 6641539518842936737816) (lf 1351843) (lf 1351843)) (node (lf 516151) (lf 7527172397661583638574) (lf 516151) (lf 516151)) (node (lf 23623114840) (lf 81372987424776) (lf 23623114840) (lf 23623114840))) (node (node (lf 110512261243017) (lf 3514795) (lf 1107986671322464312) (lf 110512261243017)) (node (lf 128105521160329) (lf 8264852999531353325596) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 698139315229851656) (lf 57729259986953) (lf 57729259986953)) (node (lf 860263) (lf 6789068428839538032652) (lf 860263) (lf 860263))) (node (node (lf 14161191059) (lf 878296495806578716) (lf 1153051262549065832) (lf 14161191059)) (node (lf 29140480991253) (lf 9297915704756752678942) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085556937) (lf 1107970730551590934) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104664576213) (lf 130855843512334) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7896026205551422750854) (lf 819750800632234030) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655861) (lf 8264952085320225423400) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 140754334040102) (lf 5973401673) (lf 5973401673)) (node (lf 17249050849) (lf 135250937036836) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9463472261) (lf 3522875) (lf 1044925280483475492) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 8264898033328603856920) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 2105529) (lf 8264961099116549947444) (lf 2105529) (lf 2105529)) (node (lf 1990887) (lf 15973023752) (lf 1990887) (lf 1990887))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 9002902928456405270596) (lf 7453250302387237781643)) (node (lf 11068316684945203691532) (lf 7527046286976412385308) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1130531058946473992) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 1071946880663191564) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108257235091) (lf 1134996726765027356) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 8264925058224903012382) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972254741) (lf 2056400) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 82473304375316) (lf 7986667575) (lf 7986667575))) (node (node (lf 84122774184073) (lf 954863182198366262) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9298113868637915480104) (lf 12416622745) (lf 12416622745)) (node (lf 761883) (lf 138001863344196) (lf 761883) (lf 761883)) (node (lf 3178761) (lf 15973417016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3440973) (lf 9002839861568947552294) (lf 1543626759)) (node (lf 8486285992611741450374) (lf 8264925054926368129048) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9298167918430513791028) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 9076545756577952743432) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 3539325) (lf 1044949476047650886) (lf 112711552966797)) (node (lf 1433647) (lf 7896017197248293535772) (lf 1433647) (lf 1433647)) (node (lf 59928551710733) (lf 10403037198) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 1098955282677694476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7822230220957885309074) (lf 963857187447529502) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 34638441930791) (lf 7822320294045380313118) (lf 34638441930791) (lf 34638441930791)) (node (lf 990909030104334484) (lf 2097403) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7852597337) (lf 9003056024455457079316) (lf 7852597337) (lf 7852597337))) (node (node (lf 1269907) (lf 963882476215304259) (lf 1269907) (lf 1269907)) (node (lf 1548443) (lf 7896017206044386557996) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 16846028888) (lf 1663131) (lf 1663131)) (node (lf 3424537) (lf 15973531718) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3424599) (lf 936857586492817464) (lf 1122313)) (node (lf 101716168335525) (lf 9298077831044803428376) (lf 101716168335525) (lf 101716168335525)) (node (lf 5839069255) (lf 9298113886230101524552) (lf 5839069255) (lf 5839069255)) (node (lf 7047274535) (lf 8560181037701221892104) (lf 7047274535) (lf 7047274535))) (node (node (lf 86871016292486) (lf 878301993096364056) (lf 135253889826904) (lf 86871016292486)) (node (lf 8781505959233624260750) (lf 9298077833243826683932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 137998642118676) (lf 130306155323533) (lf 130306155323533)) (node (lf 24696946792) (lf 13959806990) (lf 24696946792) (lf 24696946792))) (node (node (lf 118208171548823) (lf 1134999473395925027) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7379472340983537303592) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 1130538757407031332) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585126035516) (lf 7305739397988488773654) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 34636696838159) (lf 1135030264486920288) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094009373) (lf 9298077842039919706156) (lf 4094009373) (lf 4094009373)) (node (lf 15101304989) (lf 1108013062084804712) (lf 15101304989) (lf 15101304989)) (node (lf 3195173) (lf 2097240) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506479) (lf 9002758795676143108132) (lf 7158066364012550996100)) (node (lf 1351717) (lf 7822131139562495524888) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 7896125293534955274286) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 6124994647185017716744) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 9076843020541638803512) (lf 7379454317793297612932)) (node (lf 3020251147) (lf 6641584557038233780252) (lf 3020251147) (lf 3020251147)) (node (lf 57730333745161) (lf 738675560167014408) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047028777) (lf 7305586270103599759372) (lf 7047028777) (lf 7047028777))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 1153055660595642472) (lf 7748434236364146507923)) (node (lf 64325255864341) (lf 7379472335485979164702) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 16845684774) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 1098956382189322254) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346069) (lf 1008913530592428078) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 7896026211044618059816) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510288981) (lf 1044936279022436408) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 13960003622) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3195205) (lf 1071984265669705764) (lf 10000375941)) (node (lf 1368103) (lf 6715389545532692463640) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 7896107282434980642868) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 6125057697579801018376) (lf 1925315) (lf 1925315))) (node (node (lf 24740957888523) (lf 3424633) (lf 1044949475913433156) (lf 24740957888523)) (node (lf 11068532865973856010252) (lf 9297933718055750565916) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044945627757707400) (lf 1130537656016338952) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315742765) (lf 8560117989505461846028) (lf 7315742765) (lf 7315742765))) (node (node (lf 86321931657349) (lf 878294296917508126) (lf 86321931657349) (lf 86321931657349)) (node (lf 134702591025317) (lf 7527082316872943042590) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762089264516544363790356) (lf 16846225512) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259798) (lf 129752305074196) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 828746454143238280) (lf 918844280247222307) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 6641611587432091074604) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 1098986071620747332) (lf 1810643) (lf 1810643)) (node (lf 3358987) (lf 108864805060676) (lf 3358987) (lf 3358987)))) (node (node (node (lf 4765048839) (lf 3359055) (lf 1044949473900167206) (lf 4765048839)) (node (lf 31338833174565) (lf 8264952076524132401176) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 9298059833138968330294) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828892453707914) (lf 3441023) (lf 1098987168514900038) (lf 918828892453707914)) (node (lf 1360112928808026126) (lf 7822239228152575868956) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12249124496039062568972) (lf 1130512367651176462) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1067481769849749676) (lf 1071984264059093004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1237015) (lf 1008913529518686238) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 7822338308443889827870) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653250196) (lf 1130504672546062372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1693418338862825560) (lf 108861718052886) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 10478164980977407000588) (lf 1135019269370642508) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056383) (lf 7527091331768779194412) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 127553751547992) (lf 6510321741) (lf 6510321741)) (node (lf 3391773) (lf 1704024) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1677795333) (lf 3359067) (lf 9002902921859335503928) (lf 1677795333)) (node (lf 15637749927) (lf 8265105198911463276568) (lf 15637749927) (lf 15637749927)) (node (lf 127007083520135) (lf 7896161338824648720460) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040927463) (lf 1044949471886901256) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206178758790) (lf 963853888912908312) (lf 1108013065641574504) (lf 783713206178758790)) (node (lf 1417385) (lf 8265105201110486532124) (lf 1417385) (lf 1417385)) (node (lf 8707854109071898132676) (lf 1130537656821645332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 15973072910) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 878297596391964716) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418967) (lf 8264916056523206393896) (lf 135801968418967) (lf 135801968418967)) (node (lf 1108007568553951430) (lf 882796796832153638) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141304224653533) (lf 1107999867609726998) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551816850382935736334) (lf 6420169582758764707864) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548461) (lf 8265105209906579554348) (lf 1548461) (lf 1548461)) (node (lf 16980353229) (lf 1130537662727225452) (lf 16980353229) (lf 16980353229)) (node (lf 3211559) (lf 135255500439656) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 1204357) (lf 3408169) (lf 17181802604) (lf 1204357)) (node (lf 999903581552459926) (lf 7822122132363240767512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980091061) (lf 8264952088618760306734) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 138005220016246) (lf 14967038111) (lf 14967038111))) (node (node (lf 79791760605869319544422404) (lf 3539291) (lf 1098992670636671032) (lf 79791760605869319544422404)) (node (lf 15637749925) (lf 6420178592157042720796) (lf 15637749925) (lf 15637749925)) (node (lf 1035945575395639430) (lf 9298167931624653324364) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911047) (lf 1107960283043397640) (lf 16040911047) (lf 16040911047))) (node (node (lf 18253725708) (lf 1134990677303123992) (lf 140753058463832) (lf 18253725708)) (node (lf 12148170899) (lf 6641584558137745408030) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 1130493676490096662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224480056519836713138) (lf 828740402667782158) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 963864884029186092) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7895990182247599030312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 1044926383417786406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 101166076067876) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 8707691955289546227748) (lf 4630585349)) (node (lf 88255274414894044026257412) (lf 6420223625954293252120) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 101164197019656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 80396297311661228071944203) (lf 3408241) (lf 140753461772344) (lf 80396297311661228071944203)) (node (lf 11745452171) (lf 7895963154052764991516) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 882790748243132424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 9395961868) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 46731190542357) (lf 954848888547205148) (lf 46731190542357) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 9297933719155262193694) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16309199059) (lf 13154607172) (lf 16309199059) (lf 16309199059)) (node (lf 1135041812513849524) (lf 9076842997451894620174) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 48929945329673) (lf 963869282075697204) (lf 48929945329673) (lf 48929945329673)) (node (lf 12416639157) (lf 8265042157312772997160) (lf 12416639157) (lf 12416639157)) (node (lf 6510288969) (lf 138004682702904) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 17181229094) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3211591) (lf 140753461608484) (lf 13221798021)) (node (lf 100616656707719) (lf 8264916047727113371672) (lf 100616656707719) (lf 100616656707719)) (node (lf 1663171) (lf 8265060178308352278580) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 9076536749378697986056) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3219847) (lf 130855037763652) (lf 42334217805837)) (node (lf 12684992677) (lf 7895990175650529263644) (lf 12684992677) (lf 12684992677)) (node (lf 614411) (lf 828747552983023628) (lf 614411) (lf 614411)) (node (lf 7315497005) (lf 891789697939456012) (lf 7315497005) (lf 7315497005))) (node (node (lf 117110136316053) (lf 810734798842003486) (lf 117110136316053) (lf 117110136316053)) (node (lf 9002857885867424759972) (lf 7379517371482252951582) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 2056430) (lf 134704470319301) (lf 134704470319301)) (node (lf 1112522164304265398) (lf 7305739396888977145876) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1269787) (lf 963880277192015939) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 7895990184446622285868) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 108862053744710) (lf 1827019) (lf 1827019)) (node (lf 3522833) (lf 15973515332) (lf 3522833) (lf 3522833)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 9003056034351061729318) (lf 10134610055)) (node (lf 57727112241161) (lf 9297978751853001097240) (lf 57727112241161) (lf 57727112241161)) (node (lf 125907840311429) (lf 8265096208204882935862) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443547845) (lf 936856483759947784) (lf 16443547845) (lf 16443547845))) (node (node (lf 253967) (lf 702645109250031640) (lf 9076843028238220197958) (lf 253967)) (node (lf 16040452267) (lf 7822320292945868685340) (lf 16040452267) (lf 16040452267)) (node (lf 130305886871749) (lf 1098963530759962638) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1153056753933271052) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 47832447049751) (lf 878297596123529256) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957927) (lf 8265096195010743402526) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426781003847) (lf 90170356072484) (lf 65426781003847) (lf 65426781003847)) (node (lf 2072827) (lf 135249997512726) (lf 2072827) (lf 2072827))) (node (node (lf 121506572181645) (lf 1135023662652096579) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056363) (lf 7822320301741961707564) (lf 2056363) (lf 2056363)) (node (lf 6241820701) (lf 138005084799064) (lf 6241820701) (lf 6241820701)) (node (lf 3359007) (lf 16510484598) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 17181868148) (lf 1204359)) (node (lf 319523) (lf 6198817661073102192664) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 7896026214343152943150) (lf 1564735) (lf 1564735)) (node (lf 193520556802136) (lf 76974940848136) (lf 193520556802136) (lf 193520556802136))) (node (node (lf 92919001325701) (lf 3440993) (lf 1062950674377670712) (lf 92919001325701)) (node (lf 12416524425) (lf 7526983236581629083676) (lf 12416524425) (lf 12416524425)) (node (lf 40136939708425) (lf 9298167937122211463254) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 9076842994153359736840) (lf 15503777959) (lf 15503777959))) (node (node (lf 82814444134824463330082835) (lf 756690501989851164) (lf 17181818968) (lf 82814444134824463330082835)) (node (lf 8929043885775664726162) (lf 7822176178857304195102) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 22414966798) (lf 1044920335768289302) (lf 22414966798) (lf 22414966798)) (node (lf 8389566517) (lf 9076626824669780443150) (lf 8389566517) (lf 8389566517))) (node (node (lf 7896026205551489900690) (lf 1135014320024813612) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 7527082322370501181480) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106603545) (lf 138004682555430) (lf 48934106603545) (lf 48934106603545)) (node (lf 25636552766) (lf 127554355527716) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 7305793448880598712356) (lf 2483200005)) (node (lf 125906229502117) (lf 7527028270378879615000) (lf 125906229502117) (lf 125906229502117)) (node (lf 1548473) (lf 7379517383576880857140) (lf 1548473) (lf 1548473)) (node (lf 1876163) (lf 9127526408) (lf 1876163) (lf 1876163))) (node (node (lf 11476787339) (lf 3539313) (lf 891820484265033796) (lf 11476787339)) (node (lf 1417261) (lf 6641602571436743295004) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 85221278679048) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040960235) (lf 135249326424076) (lf 16040960235) (lf 16040960235))) (node (node (lf 83418980840614172431630340) (lf 963877533110681628) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025331) (lf 7527055295275178770462) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929188018558074372242) (lf 16845946950) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 1108016359747272718) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 900819991971561526) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12416639129) (lf 9298077839840896450600) (lf 12416639129) (lf 12416639129)) (node (lf 103971162662587912732344344) (lf 891820488761327684) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3514795) (lf 12348751928) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3490121) (lf 828753596807315494) (lf 1543577607)) (node (lf 127005875298439) (lf 7527055291976643887128) (lf 127005875298439) (lf 127005875298439)) (node (lf 55531042086981) (lf 9298113875234985246772) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 747672310840082440) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 3441021) (lf 1153049061109858372) (lf 95118293049477)) (node (lf 15906218125) (lf 7379508363183486566428) (lf 15906218125) (lf 15906218125)) (node (lf 1053954476615417994) (lf 1130533258238197772) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1044912086343942156) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117110136283269) (lf 918821190502998046) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424645268) (lf 8264961087021922041886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510330671253) (lf 16510050422) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986815065) (lf 140751448211476) (lf 7986815065) (lf 7986815065))) (node (node (lf 221195) (lf 1135017070347386952) (lf 221195) (lf 221195)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 2056403) (lf 138004682817606) (lf 2056403) (lf 2056403)) (node (lf 3211543) (lf 13960265798) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 7305793459875714990136) (lf 13355901063)) (node (lf 57728185999369) (lf 9298059816646293913624) (lf 57728185999369) (lf 57728185999369)) (node (lf 8412670170696942895236) (lf 9298167919530025418806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455))) (node (node (lf 96217938911371) (lf 878296495538143256) (lf 129756331606104) (lf 96217938911371)) (node (lf 16040583343) (lf 7822338307344378200092) (lf 16040583343) (lf 16040583343)) (node (lf 130306155323589) (lf 738675560972320788) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 101164599672846) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 118207768879251) (lf 963877533915988008) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015777091735) (lf 9298167906335885885470) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788950) (lf 130852890828836) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1711436585663037532) (lf 8560027923010472411158) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 990895282651873420) (lf 1135024766928781398) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094074925) (lf 7822338316140471222316) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 130857454231656) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 1949784) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3359023) (lf 747687704002871332) (lf 1335435)) (node (lf 1368227) (lf 6715326495137909162008) (lf 1368227) (lf 1368227)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490641) (lf 9002677715489687502856) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 756688309476966532) (lf 3539297) (lf 8707908139066776682552) (lf 756688309476966532)) (node (lf 8560118005452542083208) (lf 9297870667660967264284) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57730333745221) (lf 698140414741495816) (lf 57730333745221) (lf 57730333745221)) (node (lf 860261) (lf 8559955859918876213260) (lf 860261) (lf 860261))) (node (node (lf 12013723795) (lf 783715955829489692) (lf 1108016365787070568) (lf 12013723795)) (node (lf 33538930286629) (lf 6420241643651337650206) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027423944) (lf 11007123492) (lf 14027423944) (lf 14027423944)) (node (lf 139104664576181) (lf 140751448162318) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1253401) (lf 1008901980485435427) (lf 1253401) (lf 1253401)) (node (lf 31339772715033) (lf 9297969753449839362088) (lf 31339772715033) (lf 31339772715033)) (node (lf 48934106505241) (lf 1130512370469748792) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249042656) (lf 17181212708) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 1107975676206186532) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 9297915701458217795608) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750240579768) (lf 9297978767246163886132) (lf 140750240579768) (lf 140750240579768)) (node (lf 1892547) (lf 134149546344456) (lf 1892547) (lf 1892547))) (node (node (lf 1155085) (lf 3252619) (lf 9076689904751377694788) (lf 1155085)) (node (lf 11068532865973856059428) (lf 7822194192156302082076) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107132035209) (lf 130852286693384) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 1153011673955860492) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 1134992876326379548) (lf 99516339626131) (lf 99516339626131)) (node (lf 103916265447589) (lf 9297942726354516951070) (lf 103916265447589) (lf 103916265447589)) (node (lf 64327403610133) (lf 1269848) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 101165002326036) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462613) (lf 963870381587324982) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973658265) (lf 8265105207707556298792) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 1044942876092203076) (lf 680011) (lf 680011)) (node (lf 3211529) (lf 134152767569976) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 1153022670817132582) (lf 4764852231)) (node (lf 8486322021408760414342) (lf 9297942723055982067736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 7527172402059630149686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6778560549) (lf 1153012773199069192) (lf 6778560549) (lf 6778560549))) (node (node (lf 774704907278172292) (lf 3359103) (lf 1098992671576195142) (lf 774704907278172292)) (node (lf 34637770711055) (lf 8264952078723155656732) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 16845488142) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 1107962482066653196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7822230218758660702340) (lf 963857187447791646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 7896107270340352737310) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364884) (lf 747687708499165220) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852597305) (lf 1153055654958497812) (lf 7852597305) (lf 7852597305))) (node (node (lf 1269899) (lf 963882483530252364) (lf 1269899) (lf 1269899)) (node (lf 2056381) (lf 8264952087519248678956) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 138004280246376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3473689) (lf 134153707094086) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1677795335) (lf 3473751) (lf 891813887195267128) (lf 1677795335)) (node (lf 92919941079177) (lf 7896161310237346398232) (lf 92919941079177) (lf 92919941079177)) (node (lf 98531217821732469624815622) (lf 8265105225299742343240) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1071965572092706824) (lf 7986798663) (lf 7986798663))) (node (node (lf 95667109314694) (lf 900803493190197272) (lf 17181573208) (lf 95667109314694)) (node (lf 11745468585) (lf 7896161312436369653788) (lf 11745468585) (lf 11745468585)) (node (lf 130306960629957) (lf 1044920335634071572) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 9530179598) (lf 1990771) (lf 1990771))) (node (node (lf 100615582834823) (lf 1134999476013858856) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 7527046293573482151976) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116164759) (lf 140754334023716) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020088509751603462204) (lf 8560117995003019984918) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1288046537603203086) (lf 5829873772398985314328) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8389107757) (lf 7896161321232462676012) (lf 8389107757) (lf 8389107757)) (node (lf 14832804045) (lf 1130538761970434152) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 129757942218856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1153012775078117412) (lf 1089541)) (node (lf 29140078370853) (lf 7895918115857467949080) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564847) (lf 8265060175009817395246) (lf 1564847) (lf 1564847)) (node (lf 140752589668572) (lf 675614716802023432) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 900812294652502150) (lf 3244397) (lf 1153049060304551992) (lf 900812294652502150)) (node (lf 7181033515) (lf 6715371533333206204444) (lf 7181033515) (lf 7181033515)) (node (lf 12101460469257547055112) (lf 747682759421771784) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 128108608430249) (lf 675616915825278988) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1220629) (lf 900805692213452828) (lf 140753462198380) (lf 1220629)) (node (lf 64324987297813) (lf 7527046288075924013086) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 12348489755) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 1107963581578280974) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 31337759301641) (lf 878301994975412276) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 8264961092519480180776) (lf 3825639465) (lf 3825639465)) (node (lf 53332287332377) (lf 1130531062167699512) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 11140792358) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 9003056033251550101540) (lf 11074117765)) (node (lf 30239724216359) (lf 7379472332187444281368) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 8265042163909842763828) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283))) (node (node (lf 1946263557) (lf 3449251) (lf 130855843954756) (lf 1946263557)) (node (lf 11611234469) (lf 6641611578635998052380) (lf 11611234469) (lf 11611234469)) (node (lf 1044949476249747592) (lf 1107970729612066824) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 59930564993069) (lf 8707691942095406694412) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516339658901) (lf 774708756708950046) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025301) (lf 7822230222052832739358) (lf 134702591025301) (lf 134702591025301)) (node (lf 102762974726248130400632852) (lf 15838961772) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928259766) (lf 15973122068) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 84122707067016) (lf 918844280247222339) (lf 84122707067016) (lf 84122707067016)) (node (lf 499763) (lf 6715398563727063498796) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 1130537660042870852) (lf 1810635) (lf 1810635)) (node (lf 3375377) (lf 13960249412) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 140751448358950) (lf 9597689991)) (node (lf 22542605918217) (lf 9297969744653746339864) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377215173) (lf 7896125297933001785398) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445))) (node (node (lf 918828892453707908) (lf 3473791) (lf 1107994367903858758) (lf 918828892453707908)) (node (lf 1360121175480811534) (lf 7896026204447548293148) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 12249124504285601153036) (lf 85221681332238) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1135037413930401964) (lf 9003056020057410568204) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 30238247673875) (lf 1134996726899245086) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730989123407855654) (lf 7896125284738862252062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367)) (node (lf 1693418338862825528) (lf 13959872534) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 10478164998020038606868) (lf 963886874261880867) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466539) (lf 7822239236948668891180) (lf 1466539) (lf 1466539)) (node (lf 8389402717) (lf 138004279394392) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 15570960488) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2751668233) (lf 3391835) (lf 114361558040632) (lf 2751668233)) (node (lf 128105521160359) (lf 9298122867041077215256) (lf 128105521160359) (lf 128105521160359)) (node (lf 1035945575462789314) (lf 8265096220299510841420) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577798375) (lf 130855843463176) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739465) (lf 963877532842246168) (lf 140753864622196) (lf 1006739465)) (node (lf 11678351528) (lf 9298122869240100470812) (lf 11678351528) (lf 11678351528)) (node (lf 8117504253868195217548) (lf 1107970730417373204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 134149948997646) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 810742501865848876) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 9297933724652820332584) (lf 105015642742935) (lf 105015642742935)) (node (lf 999917328870719638) (lf 891803996086911014) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664527037) (lf 140751448227862) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 105014031999119) (lf 6641530511643681980440) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548445) (lf 9298122878036193493036) (lf 1548445) (lf 1548445)) (node (lf 14832738461) (lf 140754334613612) (lf 14832738461) (lf 14832738461)) (node (lf 3260711) (lf 17181769832) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p36937 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x94203dd2351fa6085c91c82591f560e0c3a88fd880f3013c028804d0096111403c8d031dd23d64175868f01f6121c8fa8607084a081a03cc051009a012c03c8ef51f3a0bac347923523ea48e47ef838321ea3eb203cc07900ee01ec028804d009648943479239245248ec91a923d1df148a6347923905d648a491ecef70eb63bba91cc217247148a610b868f05d63be4255827d245248b291dd1f50d1e111407d8187090d48e613c837304ad48a691482568a9b12ac35545478a8e15342eb52378d06095a91ac2170d0609f412a52338cb61a92918c30d07d548be2fb8502a45b11142558681090948ae1828386a11348ac83f90810e9e4222915d0f521da1d4c87e50f58eb61d4487a4f27802a063278fc11103213c3e9138f271e3e1d6c787522982f628b2913d2271e321d4478352278ea61d3c784482d914620b2912cf9f009648647d08445244e121c3459224a44f012c90c8fa10af648963a78fa4a44713bc28c52218a4a175a90fc4a7242d339633184f708e1338e6728ce30bad4876335804708d921064448840a437231c3fa52198956485e340920e8ff3044c1f547a78f4e1fe205ac1d70169485617482e307d5484e05880f489031114240520f888a120a902c445241d457619986690dfe1caa3d8c7f10c261ec444b47e7a40a1f9a431d15d10c5484635786e4a41f1a3c241520d8d1a095a905c11703154826088818aa40f145430e51338bea44ca902c8d91115480e0a581390039480609a8145003947fe31d872483db17ec0f651fd8bee15528fdc445090d47e68b78612a3ef11143478486970707445c151f5842e1a3c12c51f38be2145427f51f18a4a156a458c1d11161217646c885c916f20fc3e6c8a30f99227e45b889ea3df1bec39151ed8be213fa412c7b1104947ae3b38786a3d3231c41e51e78d1e095a438c8d910e147963ee888c8f5b1eb443151e3919a203a8b7d147111921e644a8878a26b1eac43a479b83a21e6a5c1c5ff11630ffc0f7489d908222243fb48998bfa141243dc83d118e21ea40dc5ff22691fee41188bf0fbd1ece0ba81c28f3718043fd46f783a6075c07a42f78a2a185c21682f70be21e54375879b09a21064074879111ae236c46f87b30f521eb445288c91162206c43186f30de20b7c288850f0d361a5434b83c1053e16cc2db86f70ee61d5c3aa843521211e6e60c879b22722f0489a8ac3086a0bf45c186ab0d3647248b790988ff710340f7479b81c203a4073820916591bde21e82e105be083c02e83cb05361b2c44e879b0ff6211444c824508ee189c1a887330abe1bdc37c87410eaa44328f0c70f07e61dca8efc733239147768e586f0a3b7208c45f88cea3b319fc3514b758c521cfa17bc2f70f2a14542f882fb086a10cc17c86ab16ea3ec47f591d78ea6473a5bad1d70eb61a6c69b8aa117522dd40f786c509ea3fb28ebcd210d362a845d48b7503de1b1427a8fb28d5b1ab43aa87571f5d1ab67d887591fd51aae35586290d59472634d91cea38b3edc7f8875b1ff522b61cf821f1f0d0bde3ca851505ee22b417d843505f2472434d839f1f6a47147d851d58c6a18ec37251d38c5218ac372518ba262234a456cc41237e0be45e747af8d0a1cfa17bc5150f2a1ebc1de83f907ea2fb417b879117521f1646b869b0f66229437947af8a2a10b43ca843505f60be48e4869b239e1ebc8d291d28f5f1cbc5f687310e6603043798c7918ba22b418287af07121f140c3918b020d474e8bc88cb0f52229c37951d191961b143d488a70de9473e3c591cd8de6472e46b88d9114947265d491bf16e9471e3d988d70f21471633e86aaa387106c5a351c185f22c728dfd1870d8a46f646886f111531eb4454518787ea461a8ddc415072a45ea8dcc78f236f44f446451b591b646ce8a3919787e2465a8d8c38f235f0f7c17a51ada2ce2a328d5c0d103dd46a610c821b07d5469e3fd88c5107546963a6874b1f5d468e26585d6a3431d9c20586d70f11467e34d86f2a33b017c04d800501e9466e03380f4a3331ecc4138360a32f17b43878772a32b1eb43e181068fbb23343ee51938232081a410c8cd1041464622384490bad463e1818324a31b163428f853ea293452437a518b81ce2d6a8c4c6c50575461e2f686c50ee9461618291838542100c1f55181839217b40ef513987ee1b1437888a5114e1ecc3d4885d119644e28bfc405027e44a28bec1ef03d610140ab517b86060d828bcc5ed0ee545de0a381c4a2eb16647d7517383a605cc10351718cb61a8a8b7c5ed07f21d443a686f322921dca8b6c66708dd45ae3f99169918a1fea376c0b7020d1bae37586330dd9459e073914081f303e400680faa2cb1ecc46b9160a2c71ccc3c651618e661e2a8afc79b1132189a8aec8ab11bd456e0bb81c2a2b31e448abc2df22ab237c8a9c8ab1035454616f88a5102f236440b514f82220072104c1d3041145362928556a2971bc43ba9149914e451e46688caa28b017c07a514391b21f9a8a0c1cb08361e440fd913f91c21fbe44a87eea27b236446b513b91ae237c3d987ad1192218c89cc775226f16cc287513583a20354899c40903dd44c63d787e2a25f072406081e1225b041c3e0c7dd119a1f02895c63b0c561034300912903da1e2409f872883db07440a081eca25307440f65127812a0712892c4c909f9) (ReplayFast.packedGroup 6 0x17fc37152f5842e4bd29a2c53b26872234434c8cd10d14b4621d864b25a14ce621e9338a683492c2eb81190a5d4cfe1759298a3ef01c48fb52a7822a175a377c6ef0e79153e2a792a688ab10ec22a4245841e091298bc20f0cea4c5a983c6b3260d4cf620383ea84b301b410b838304b14bbe33092eea3cf085c8f3533b8046069c04353398ac611da43ac5b910ea22fc44051e786e6479a99bc0ad0bad4bd634692f4a66b1a3439e53338d62175a998c7790db14cbe41e80868ae715e42b9532d888a01bc2bd8484a6570a4c3534483888a01942415329802a03f2417c8d9105e0f3297bc68125ed1aa633f86a90c5a1cfa993c10d033a14d4018812ea64b0d5c97153238df61cfa990c4450d0212bc2415237842e479a04ec1b50139157610b92368ab315642de855ca6270174989446f888611ba98fc67b00ba10f41cd859925c64b7423b531d8cb64c0298dc5cd2633171c2be531786ae0912984c44300824c2298ac2e507d50ce619c832d07d54c4e33b92dd0cf3083c33c531185d648d2987c6370c720072986c2d501ed4b7696e8848a617005400380d6a61313ec23644f989f213a42eb52f78cba4bda2b9c5730bad4c1e17282c3015e0ab2982c0530ced49361bd838107d51dfe36c86dd0efe4932981c65904b64c0633f86a4a5ff085c12b52fd8d02129c32e86a8a5f702ac00e5277841e014433cc67924ed4be635786dca5ef129c35152f586ea095a979c43b004e115278fc1b71e3d1ba633e86e8a5e34b5c36c52ef8df61de439152ed8fba1fa2463c2a907d520f6463883ca5d7009c2c252e98df61cf2973c68325cb09f435252e3841e19ec12240798d0601e233bc43d0cee158423b52e18abe1d02166c2cd05820faa96fd1e9108d4b764448800a5b7171c27e52d98d0a1ebc377c63b0ddd4b5e31d87228b0b10ec329853308a9160e2c185c50b0948160389204a5ab14942c052d38df6199c32252d18a6a11528b6c44322d94b3e01e8015015649ec1f552cd810e1ee644487b8871b1a2c032848487170e2c1ec838ca59700d494b52c98e460c2439348a3841e228a963c0070006062a962c00303194b0e1078263048649ac04348a38cea0164122447f888a11fa3e8c8a30fa10d3e035848286970d3c1e8834aa58317bc95fc6030c39479e03891e6a57b05042fd8556a577145439652b9806a025c00680da8327064c79b81a71f5d064e0d281ab1e71063e0c9800f031d4ad695a92b71f1e09a47d852b784da09bc7c352b59c62389c1358e22a567085401f823283374acc79c8faf03363d82959d2b31e6e068c79a52b3835206747ad52b182220542396c5ef0c391c9e396862d0e4d1b8e00a80cb22f91b7e371862b0dbd4abe28a85f10a0d4ab646888119156204240ac83910294aae14d82dea55319ac11d52a78a92175a952c6af0dcd4a8e05480d69e4b1bec39243718df6199c392436b86e20dac1f54f0788460e1276acf251e0d3b0e088818c9d773b5475d8ec31d793c2631586e69e0f3c1c78487551e193c96792875b0eae3c72792cf190eb23c92950c853119a217a94fc0e91e294a562ce8a06a1f703145794edf866a0542407d295101d3b5676f8ed50eae3b3a76fc75b0eb23b7a761c7551d85421e84390fb21da1d648404223841a00ac1598222a10f421c879875720fd421e3ad8755210d4a7637d87aea53704440ab5299815203da94bc0a901b51d162e483ea8e831d0431a8744a52b233446d519383a6464c2eb529382724a2a12cc68d04b14a4607b82a301520b4a312c4430bde17c423846238c4a16ec311528f91c620d61e6883910694a3646e8829917e20a2945c5fb22514a2639f873d070615fa943c3770afd07be0e881eea50b107c37352838c0a1872940c0a901b149fe0eb81d101b149f605480f4a4f70cb40a8527984320a8c00e527786b20912888c0110c8942a617686890dd1425685487570eaa4252854d0a90eb6444293ac6870dc949ce21e805d08ed49c618283eaa4df1d343a5908ca4db01140a9526ba2d21ed21eac3d50bad1fd63fa88c7918e1eda422c845118a1ed246bc8d711b2219a934c00f002a03d2933c53b119e21ae45f886aa4cb1c141f552638c8a1da438085d6a4c319f435248cb841a227411347a991961ea492fc88d0c2122f646787610f571eac45e525d8bbe1dba229c43b08a5496e4628844a4b30834111525780c2026292ac3f30ee1494e33e86a2a4971da49255251865e0faa927cd4f1a6e1d3c69d524d85860faa925c6fd0bad492615080af01e5491e38f878481bf04440a940dd81ba001406f5173884a45ca922c5f708b213fa921c1cb082605840fc52418396105c07681faa47f1c6c38a8644a47b1cc43c544e187ee1b243ba420783a6081a26ec4dd0b66138291dc5e90d86452a3c3d1350fd50a262fe878682b71d9c3c287870df61984322415582aa001c0ad40a1842a00e4334833d051208e204fc0a10006027a914c04508d54896296801b001e16042bf868b090543d600a800f0c0e03d23cfc7b70f3b00043cf879c9f3702b427280da81f701bc07d4f598c263bce3c88ee9a27a222a3eac88f090f22fc3ea40fb888a15ec345848680f719742344079842e0dcc13f8256809f013c0288053009a012c03c8ef31eba3e6c1758217246a3f4c03d868d1fb21d447d5827906e6)) (q (ReplayFast.packedGroup 6 0xd9c17a543780a2124c33d8087108a11daa1ac1b51d8550ce32f9431807208da8c4c4af231150be01e815903a2079c2eb514f80ce453aa16c67b04854cf63948723060a4cf22a1c7c910ce150aa15c113061d4ca603393290329013e0278086a853009c0d59427a65e16129bdc53926f550963d68830a847197c93054218cb64982a0fc3110449507631d8728a8370bf411d5419905e203415d5417804612649e05415807e08daa09c42d07d54fbe25593eea7f719ac9fd428b8cbe0a2c93054118fea08929f9c04327e5503e3038208a81b1bfc187540b80da0dcc97f5409808619a41a18238a80f21cc2b55405808211aaa01c66b008e11c2a00c63b0c561ca29ffc2eb05fd4ff6141833d04714fee023846ea7f3197425888b2a64b011499248b3808222ca9fbc4df27eb215c41853f38516197c9f8c33b0471487e038921ea7d70c6c9f553ef80de485a9f6c65708a54f7e34093dea7d7195411253e989621a9a9f3c4c90d6d4f961828388a7c7122435553e184b61aaa9efc4ab069d4f763478254a7b70afc1f54a2b86ae28aa9ecc031063208929ebc05906ae09129eac66904714f4e2dd8580a7a318a490753cf8c5208da9e6c14722994f2e0b7811ca793197c11b53c78bde15549e2c5c50c394f0e42187a704494f0629a8454a77f195c92c889d08a94ef63358238a7774a3c3c653b9807612cc04d53b78cd608da9dac2c9046d4ece03081b9012d4ec601c8232a75f00c421d810d238a4c9a9d6d21b072a0892990c06526414eae01d84b501354ea609f84050bfe44a29d3c2f101ed4ce633a82670485141e02882672675140628085bf0a0d4c3633d805d22d24c34121405b80b64ce27b6c5631ed94e6e359939aa74b0c141a253a38d1a09529d0c2a90c894e7e2a88470a73b18cc36c539b81560ab29ccc5c50aa94e5e8e99260a72b19f49c653938bfe4de29c8c5631ed54e3e16a82fea71b1964352538b86d2064298bc059262d4e2619f8552a70f00d404b5385883e10da9c1c68723f54e062f78554a6ff17c427e537d827604729bdc65308a94d860319360a6f30ffc89453778842080a140c28100c6026a9bac67f25d14dce185811ca5bf4b7c23b53718aaa173427f536f8b8e18729b4c27b00c6491a3f8c7f10b714d06052879ca06340cc818875b20414c962a8916ca63f0194240518980ca4622972c4cb01694b4e6b18d650bad46c621191b08f471e8c40052d18b2216ac53552cfa5ba4b8a961c6590d454a268e99252a3ab47549a7527b884a49be3028208a48f0bb43448254a38b1f3400051ab8d1e12128c4c68109091dfe330877ea2fb46449a0512f83ae4b3a895c68d2511095e13c82569dbf014496148d983a245f2466c3f5225d1bbe34286ee918b16b498f48bf8ed644aa45ac3f723111ab635691c49167110c9b448ab80be4d7244dc67d2655225632c92e49127110c969488980ba4c92443c11324f522160898ede91071d2493748818ece491a0efc1c903bd07ee0e581fa844f17fc8d5420d841a089a112c20d044907860e481e083c707240f141db8392076a0eec1c903b9114621d845088af10ec22b41fd839607f20fcc1cb03f107de0e581f68483083c1204477887a11da121c20f048520e624b92d0821f20e4087482b907220aa3f8c8390fe11f9641c87e48fb320e43ec47c790721f1a3dec8950f79219644a889290b32254432484f912a216241bc895109d1e9641b87a48f7720dc3dd47a391121e8a424c8891091215e4558856909b22ac426480b9156202a3e1c8ab0f8521fe45f887e904722fc4114809917e20223d0c8cd0f410f3646683cc90a7233442947c991b21f22053c8d9014d209e46c88268f3323143cc46f9916a1be243fc8b30df1189e44d86268b73221c2dc487d910216e2418c8830b711f2643e85b88f7b22142dc47a190fe16e21e6c8310799043e3e4810e814f1ef405340018f4200023ccc79900011e8e3d180008f4b1e94000536d8c761b6a9b5c68708fd4b8e02e92e2871b11141c6530589264c121a7c445069d4aa610a92a88447194411142898ece0a22914c443245133962218ce480f7110c03d523980da48e2899c1d1226504760ea811c8e0f1da438342ad84320ab212ac21704a9094e10b8252899f111c26741e983a207a20f5c1d103d507c60e881f08477085411d4239842a08e211ac215046908de10a823684a3085c128446b888611aa238c44308e11ade3b586b68f0b1d9c3c247838ece1e0a3c0c7670f0112162228484861f086c187452f889214ba119c215046508160e982048417074c105420383a6080a3c4c7670f1145e61fc917888db110c2364469888611a2906c06d24194cb6345932c80f301b403c530784324c1a988c069262147d603891f4a43b110c90e51a18bfa46829b4c4f108d94d9e00e863704a94d96292857ca6c705ac00e536184f6026a9afc33507d54d761478096906716e41e6883311094b4601892d0a6b705449acc01501ad4d5e343920ea6ab018c13d8096a613198c9845185884646123f1c7e3079a20ce44a8832900720dc401531784ca4c5a9a9c5bd0af94d46265850286cf0d9c1f5534980be4d229a7c6850e794d361a892e0a69701840c88007012d4d2604b800501ed483610b838324194d1e10b83750d1a094a12bc21704ae09541b392148dc7) (q (ReplayFast.packedGroup 6 0x580603580f4abff075c0e9806901f957f62f683f90ee936ce24d849d1b654f7603893dc9bdf35bc1368deeabf7458489f9242a69b45a492d92e3269a11da8e2d1c5025d57e60d08563286d57deafc95f7091a125c6e355f99b5e36dc2488db2abef57dc6e555d98cc600ec25995d8abef122c6ee46e98d5e1ba2afac1d503ae110c01d801cabe7085401c801cabe31a0c352427f8d0609fa8ffd1ff0db557be30995eda9ca222a13fc27f0d4956fe02195beabd7096c35255e58cc65792af4c6872421579e02292b0abcb13bc97c55e380a611daaf0c1d503a2010c0a955df86860562aeec443088a12f29c4c1d503a2170c2e8815327120542aedc6632bb313bc23655d780a609a4ae955d584c6574e0d58086a61f07540eb930e809f013c11155d19566030c5f2404f8fee1ee40274ca7994e011c01d8c9c994f329c01c8d5eab9f1a0c12a41f782c607da440c5f9080e2202ae6c33d0469031e06381e0ab97198c3308552ab9317ec05880a90bae0f5c0f755c78bc2521aae2c79b007a55aa0c2c17f030a0072ae1c1c90bc21e82ae0c5250aa956fe1a19580ab7b110c22384fcab771c5c38e8644ab7345847748610ab6f01fc08555b5853603a4ad155b3884a181c0c38206ab6318d43148728ab5f130425d868123f556b62f0958aab5710940b98202ab53181c0ba8204ab4f1cc423a856b0a161eb443b55a58c0e05d410355a388324562ad0c4250306080aacfc5e12b3b562cacdd1e50c2156662f0958b2b2f4794309559581ce07ec3f38614ab27185408388978f8e225aac8c0830215563e333932508de03440f8558d83f60af63f3861085730af41e082b8ab170fd406081e0ab13091c1c55587881a1e12ac2c51f0b1e14faa88c6012a2155ae300956aab074b241a251db9c8a40ec133901a8653476c19455818cd208eaab7c6012add5506202954089c317743d484e0aaff1b1489d557d85ee145aabdc72f070d55e60bc81c2aaef1cc4a84557590e655ce8a39476aae317d48bf556f827e55aaab6c7110bc653b2ab5c40d22515496206879b09ea0a22411c70f07ee1b143b888cf11a2208c4089524a8bb17b4a2e54d38606039ca6955698e1e1c4463a555381ca554aab3c827103d54ee2f9953aa2af455c3c955658d1a094aab1c5df23c15586296811caabf105c14d80e52a99557620f82feaab7087c1cf869b086a409289dc41b01ce44eaaacc4010f2a50f2aabc40123d5555634d8ba8aaa7106caa6c2df22a65532aa8c3fb076a10daaa7c06904a1553646f94e2aa971a6c88c55498e1e1d82a7fd4ff119d551e0a1801caa8b20943b2554387de087c1cf8328a27744ec3c85541827e07a2a9fc665046d52e608f94b8aa7b1e543c291eb283b1984a0e86dcaa771e548f555398bd21dd29ddc733277554de381942a917b22f48bc55358ec251bc3c75533905e203415b5531816e17640f7552f8cca08d2a96c7ef103954ae1fd943caa5346dca3f55278bde5192945c3ff2515549610f82b706470f2c191552387fe10daa90c3c70f21547e34286e6aa3b176c2ce860caa3708d4a8cc6690cca1e22a8bc2fb161554562ce853eaa270a6c15d5511881a47aaa87c5e909c1543620681ecaa0b478c4109504aa170f1419255098a3e16342b755078c061882a82c2bb07960c92a81c66125f1540689e94c8904b209446154ff90d614faa7ec2491e0d53ee45c8762a9f32354a3b54f7870a0e1c0bd86eea9eb21e42b754f385fa2c2aa78d165111553be3998760a9db147c46bc58d0e6214fc46b878ea9d744f4a74c41b2991539e46494e5a27a538e20d8790a9c30c141a454cd8e5e5332a6fc66308dd53763de88d2a9b7209443754d9848e0e12a6bc7132985516e2f2876128b61dca427c84f09b14a3639b8361251a1e3aa6ac69b0ec544ce2fa9133225200f406481310039530e1f994c2a9a7104c0b3873503fa0d8441487eaa9a31a2412954cf8e661e3ca37875ea99b05ec2c054cb8fca21baa64c7310f1d531e46491e0a98b199411c54c3864a208c4678772a9831a6c37a54bf877202240e154bd8f36180416791eaa97714942bf54b98e120d22a5bc23f06bd52d6398873318b152ce262850ea9634dbc28154af828e0d22a56c69b0ebd5136316944ca957145c31154a9873e1c4434d909aa94f1c343878c3aa94b219430654a38e6651c48b054a187361ccc8b0870d0b4a51c2a4fcaed293b17948f0549b867e1c9aa4cc06f2411525e36191dda3ba1e42a4ac60522e5524e39b93bb86064eeaa48c41908362cb2a47c5910c29523620d878f227e07eaa45c68b08fd52262629482a3731cc48dc5487824a077aa42d14723c1520e3c888630a1d520635a84cea8ff17943868772a8fb2344a3dc85728f3131426f54778e1a45e2a3ac14d2251448e3999122a8e746dc3b954718ec251be3d588dca8db21ac29d546b8bea4de2a34c7370f1d519e2e28552a8cb180c30f5463a7ea1362a30c12d03c5517e2f7861ea8bb105439991b923c1516e3d588ce90f321e447054598d16120aa2bc72f0f1d213e42788d2a8ab19a411a5453919e1eac3b25451899e175aa27c6610e4a513631d86d8a897010c119544982ba1cbc1c454479d7e3b443ac8ee2a88b197c11a54438bea22c2a20c5f503dd50fe0378480a87b10741d78436a8771f0c3f654398846) (ReplayFast.packedGroup 6 0x4f6aaeac04108e1573600a8190ab9317fc7f484f503dd563e28c8fe8ab0f13d428c553b80c60942a9cc3cb05b554ce22c84fcaa2b02bc15649859f9a26147cb54cf88b21562a5ec32b07d552e619582d29b6717ec6d95487854a4f9aa3ad179023e1c242ac546981c20822a1ac0e703f550ce21283eaa76b00fc9da51c5880a4712a16c16703f14fb6361914927b14fa62e684fc829b100c0a680d503e14f663619538a7af1a6c7ff53c18bda562a9dfc6c5200d4ede10e82b8a75f1014894539f818a56da9c5c41923b94e2620a94ce87ab17f41ea4365891a0d92097c02f025d32ee33d8cbaa6f70744ae4533f80a25752027c4932bad00ae015804ea673176ca8a46e3800a1b8a6abc6671aad4c0e20c879090470e7c41152f5881652f2978c3f1290d141e24e8506a5d719749f452d180664efa018c0312781073e08b938a839b169c968410f839a043a053c1cf014d23161d188c4818f0fd406352df882a51a266dc3f919b54b76034933ea59b00cc9f652a58d0a4a92954c05d2859496633495cca49f126497551f980624dea8f3c061286947162fd9474a12b10849375093a12a1d243a8874f2125089e0e88226a3870ffc0f642d18cca0b42668c33519a133263338cc8a357011c9db5133880254ea888c6012b0d0a3614694329c0b01c48d54e01808e4aa21eac76709de138c1ea91ea9bdf106c8a1913d1bdd37d621095a49bdf361c0fc872f02ba16026f1c5dd0c250c8e19182b4818f17ac0634dc18c0a187a6dec5e107e216ac30891e52b8d36de0f795c501b536ce89481ef0152480a6c3c41b0f1d360e1fc85ed0fba451c0ef94b922f135e62f2812707f2077a6adc407028e1c7c1a44d5788d217fcac74d2d8bce562a669c5eb19a5345620491329a1f17843084d0b83f650ec08440a5814a00a48e24cff82c607e267bc5930c2933be20a91c299cf1844774878e99c313142f185b899bf05cc212838499b717b40f04cd58dae0a22669c0c303c113de01c82851af90b4601f82d10475139e27384f70bad0d96013864b0ce60d9404387b70f6a47a492d84550b1a578a1b2c673004e192c2d2859925be11521b1c365078a0d8a097c537063e04ba668c113281933360289338999301149cf4cc78066195c22a4cbf80c204440da81909977016c96e93d6996f16b42d5859918ed22de0ea81d7116d329e33092f0992f331407f8cd4992b0a0c1a440fd80ce03f2649cd271a6e122c69649858cae00cc4c24c918066195c92c49df802644424c2c453113a49624aac4b12bb524ae49581a5259a1fda495c65727b122de10a803f00391f2e00186f686e7192c2294213a3f21dd2108c03f19dd071e69f81c72606096c9ca82130422196412d8d8d2712378c702826305963694ae6874b1c01084e32c86832bd50846675825b272a32da0fac0471af9071e69f8ceb04b6331c6ab8665059657340e381f5196632bc3aa8cba83eb34ec1338d1a838f34fc6ab866504b60b2c11a8311198e57346be804700861564001803f043a33ac2e585d106e657fc97a85810f9608440e38ce119be334c6738cdb1b6607d497542119a1e342c3a78d14838f071c07f8cc8838f071c2b28df51b8233fc325941703eb22dc99341c7838e07440e989df0422084c4c2892b12aa0fd40fa953293bf324467f89df19a13246648874f19ed32464ef874f1999277e02680a5275e36dc3aa8dbc8f97172c2e88581003e329c6578c951922325c6498cbf08764c9c29a810d014a01542b287cb13be1e626abcd5719d632626abcceb1ad635e46f74cd9859e13d406e437383aa172c2e881d300da48341b991e70afa0652663cceb198e33646c18d8699b3328c9278cb2998f33ac64f825b1afa0b2c01f93ff1932336466380ff1999331e13780ff198d327e6ad8cb3193e09946514cd999c209bc66c4c9d9aae327464f825d194554fe17c80f8a713363412f8d6e9ad735aca9f8cb29af31a2417692a49ab74e24b074d579ab609a41318d569ab735e412f8d5a9b0f36741368d5a9b0709bc6c14d6bac22361c12f8d6aac23099c1368d56ac1f36741338d78aa7f327c1308c9ca71309bc1318d86a49f09ac1378c9c9b0732cc1348d6a9aff05ec0e04d67836a025a699d39505e933be33282d1046d33ae6778ceb112a346a675cceb1a42096c12e8d3299df33ac12d8d211a7609ac6994ceb84b633bc67592f5249e225634188949ac712a404d4ceb99de33ac12d8d630cb21aac048930f0d4933be12d806319de358e12d8cf11a6734cc68b4cefa72a3512675c25b1a6633ac0ea81d31a0601840c6818b06ee0dcc68b8cef19e134ce01c8d7c99df1aac2e585d1095e15f2675ccef04b6027c01b803b19d612b46994d5f886a354a675c5cb0ba205742bf85c30aaa34b469b8d272c1e33aa677ccef1a6533c668d82611a7533beaec825b013e025c25b84ad00c64e246788d7d0ba2170c2aa85cb02ba15fc6778d5f1ac6583c6b382611bb9358e6e582611ac5357e6af82611b6d33be67b826119dd35f6165953e99e317442e185550b9605742bf8d831afe35f4678960f8ac614d40ce8a76a677019c37b483d907a4cea9fec66927f9577e2a895deac1b197c14386a6a2d745ac92c560b807a035ab04c2930d55581e01a80d8ac0b0bc407c55ff85d657faaf9c1d503ae57cab01c33b0aad)))) (q (q (ReplayFast.packedGroup 6 0x553c128953b0d0601b41ad4ef9880610dc15283d9083a5b04aa7970f2bc65924b1f8ef8854b0a9421095a529ee2e245db96e108321cc446f91530dd640243a083052b56337c070823d05c153dead294f72c9e31ac3a087310dd64022b27c305072e337aa7bd5a506a21d0439983991f711a26201871d0daa1e0a152d6e32e8210b4b7c96ff060a5b743b3840322ce2574a7b869b25ce3fe469d8689054a1b9aa7bc3052e3a53dc0bb816d1a8a596a973d64f25cd5d06b718403287a5be2b87c6832e1d5cfea688fb4ae7b0f6421b56e386a25b8cb9dc35107325ce6399869b1f723ec4b6fc67f2dbe1cfab95c0c303b95b76b6e841f2e555cde073948cacf759ec3ed57358b8e032405a573387f2334a0d8c1b10fd55cc6398948cae5f0fe48c0572badba10a4b95572d966a57ec52a572badba107421096f905fa5b8c21683991f755ca62e4820aae4f1f14a7157258f8a1e42b91d71d02ba59b620d966d29c55c860738108ae3f1cc46355619a2ce2c4a8a0cb4f2c324502b6ec2f92db95c761828384ae372c4c51a95fb173d06c624381b0accb0fe42f69664ada302dcb685719840e019c10457178b3238bab8ac097270e00dc0f45713919244f496f5711a532080ab87c6a52c9f100cb27570d80c2062ab85c30107995c26399948c845f08bc9805707806a0262b82c0e51c255ad6b5a8e56ae0710d46a984351f4e35549ed8f9704c2097c7ff8e3b0d5612dc7f4414d8bf60532b75c73320164b6480856ddadba10d4b4e564f845e196c1a34397860a0e5c1c482031c231a340348254872f074c182840302e6060cb579235256a0afc1f58c9b1a4609bc69e435b86b62954608807f072e389a1add6eb06b6039451083971f690d6e708964f06b63c02b7fcb892d922c4ab60d6c118222d3c53280e500fe0e8c7778e2700be5bfc04b56c187325b047cc823f14aa01fc0b08e271eb6018490596aeae0319fc39f54f987f246043f294f8adff001407956c1ad822cd2b7ec05f25315bee34c86f2addf5bbcb7cd6eb18215bbeb778a55166a01fcb7bc39702c23d6c71396f5a58e018404b56efadde10447cc8397227e2882b79c52f0bad5bc612f8f86addf08fcb7556ed88364b7c0b3966cadd75b245a756e9adce0afc1f58c9b04c63472b73d6e704d2098c7c256e79c4a097471156e5adca09941318e30adcb3e841378e24adc72e245cf8b13082244fab70c41929915b7e31686a4ad8308fcb6056dd88065b6e3cb8436adb31bac7da4eed860e0faa775d349040538467088eeb04de3bb2b6bc7ef11c21e4ab57c40300c25abc04b56cd88325b32b6ad0571cae09a480f56d384d63e12b68d13119b55b3e20193552d5f08b4b5756cd8f1a237c8a996b2ad9701840c8436390520d8a3e3c1090de61f1c45756c9882e44fab2dc40307d6596c0a19278a493348477783eb00ce49223e9c8690fa55b1e0038190ad8b018c9d156c380c64bfab60c3991f315afe2108403086d5af600680d8a27f583c89f94e2a9b3060ca6c56bb8b4606cab5cc18707115ade04085ad036547d6ab291f504a201b42c156b59c92098474856b381d20b82b58c0e71a155abe01b8344ad5b0644b55c30702220d12b54c307068d5a9e592960f1791515e3998c109ab70c146ad93b72c1e515cb5156a58e5e361ab51cb251a5a2d9ab50d5b515755a7e0f085e70f1e1ccc633569d8dd6402ab4dc7510de55a660ba81c0ac4b01d4b125697828e0d2ab4ac3ab1afd5a4ea1a80e72cb10d76072835cad2308ac1a242b78d721de415b821d068d5a3e28c8facad0f100cb43568d97c634b463353b7880e2f240608d2d03b6309408f871f0f120d2c35c93b6ad1702545f55469a8d2041ab44c29f05bd5a1e169877906955a161ed82d2ad07050c1a256818b7a15fab3fc05f00ce06fab3ecb25237e2a52b3dd143286959e634c86f4acef46fc5705675854e0faab39d16117c559c60bc966f88f6160ab36d13f03f159ae6c3944903f159a62de85cd0a09599e10e834aaccb1dd48c58cdaacc71c248bc916115c10a963b582a507d5515e212817328ae0e221aec1cb2286205c1ae882ea6c705c49b1566180be026ab2fcbc9237e2b22b0fc0d52c3d597654a80e51591596e20183eb068a08b493c5659a32a1fb2b2bcb2527822a52b2acbc927822b22b23d64717c5594e23a850aaca307140e0806101354af629292bcac6317b41fc964d03bd417e07896309eff417c7bf83572115516e38685a528b5593e777954f1f3159368c59178ac9720443f0564981f2578c7775647a7822b82b22c2090152575ab21cd830fd159060368254ac7f1d6c77b563d8e460d220a4c13702920072a99c5f72a6558ee00c80f4ac73132caeb5637a2864902b1ac29907d558ce1ef83d3068d58c6077801ca327081c8c98190ac5f3ffc3ad8ff4ac5b0d1c1a4962b808608dab14c6c517e5589e183801cac4317dc22c93e90aa50d7616c835d03f91b262f486c92c4158960708100ac470fdc2f693c123161dd2b10c0c528fa543ab0fc5ff03e1587609b801cac37132426582acac2b44a4b0a81eea74346a49d083eaac33039c5a75617807e4f22b0ac03d01b5584e0f79129007a4a5ab08c30907d5583e07281faabd70fac8d482a50c89578e07480e71669576e5d68cd31551575e103820900ce03da9edc4030656) (q (ReplayFast.packedGroup 6 0x59aab2fc3450cd20d223bbc3f705764ab43bb54d9884a5362a19c3052865592e2f486c30eed553620c829b2a9958d61a386652c5954b61fb947ea87702dc5c153b780fe2eea9cdc5c70afd20be072948c901b4e6c1f5477d883650d2080d43b0201029e053882e8ef700dc0a940a783921dec20380a70efa4edc1fa80c105362034b33952ca76f1dec117877d080e029c9db87890d724e2a952c73307363ee49528fb4a76f17f406e8bf301861bac755477d8ef608bc5e4964b014e101c060965f2d161df49db88db0ece5a840e984212c6a0c148b08c10a76f08bc5e483f50fba478c9db5635ac6a54b2b50d16716695a7e47087ef19fd5a2e3c485fd2ce70374754565f8d721b1c3c485fd183d592e1178bc901821dec20380a711021e0c3c28c250d7217642fe8d2d28f6307aa7cc23d070d456655d8b01214f59543628d5b914a1bc23bdc77b105f2b2411796a08ef70724053822f07f6456441791592c9645641fd80a72cbe08bc3bd8a4722b259dc1cd8d5b0612429a855c0670315429e3cb8733214e1ebc8554d5b87f6360c46d92d8905f300472583f5053654b4180880d1ab6300414d8411105d20361fa87db101a076ca7c82b4aa5b0fd41a38349043a047ca96566786021064417565f860a597c1a45663874601fc0d9565f87f2047c8c087db2cab44f4981564b85360304af1d3c10fc2204445a552dac96076aa7cc11f2ccd515e02f8096a2b30fec053822f185a2f24b2a83f701821f6c3f0913d102254b4210916118220c141a3821d056a0f1ca64878f18521cbcb5c478d8c0e082a3bdc22f0f2e1decaf184212aa11deeb2f8c2c86bb000c95142df883203a416f40a7845e029c55d8ac9053610648ac80e91591029e3bd871f06ba08bc05380e90f1a471e14d95a2a27f106416f478d948e2fe420c878d2c7e0f048ac499791be4c0a3c6d1c70fb5029e3bd878d0842074c38e87170e3e1d9c1ae8709045e0c444cb899b14aa2f2461285e7024e34b42d287db0fbe44f4243886b227e181ca7c820b01c2029c14c83c7267a515c3c754f982ba061c0d7839b1821534621082088f3317dc27e40a781820fd42f381271a5a16943f087df0f862044435810105760ad429f802500fe01dc36082250b6e148c3f980a70f31356e1828c6e902f049ca7c477b8e1208bc3bd8b0115760fdc36291bd0ee11deeb6e877b0536030420c8d5b05be205cb074d5b81d25b7246bc607030e082a40cc68b0e7d1dee1178c0108321c248bc91c711910d761fd8709045e0d7438f94d1084237d421b877b05fe235cb31829b01d2106440c881d95fa0b7c8aa923c903303041fa829b045e0b7c40c881d22a61f748f187ef11be356cb4f5663959230946148d2d2af71f6c89e923c91af2aec5e48bf917fa179c28f858d0e625b8420c88d711ba047c89a87ab0ade1d740ae86992d1606f2a68c35d0f1b598cb39829b0e3e08bc20c94d1060a1074b648a952d461f6c89e881705b61e3411e957aa9a35b2454a96a329a22d3ab39d6630e3e30945648d2d0fb6450c59a841b2d9d598e1179657964a5b245e4564d8e6a147c2c681670add0d761fd835d08425b6ab1bd13111c1583e3df81068f3f1e7c04355e3845e5b24b3e4e51ad922c921aec3fb0e125b7420c95e306ba0c1420e96370536583cb218e5116dd583e20c8a951ca35c8cb07823d1ca1590eb2693c0ac6f08bc6008abb2c865a9a1aed6dd0e1208bc20c96372bc659ccb78835d2cae2a521aec3f705360d74b0788c90fde2384b3156f1ae122dbab25d64b056959ceb5387ef11c259cab6ec709045e5b72b3bd67717c559f6b3e8b6eadbb30b4564964d2ca938467088388acaf5934b2b552d845e5b72728d52d05b1392e60080c1160138f67258e3d04d63942b77cb2501822a52b74c5cf0b821552b6ecb3508365b72b1bcc6f2c8e2d3cb1b87daadc75b947138f9904ce3ec2b6ecc2d166a59543ed91432d9f578c0fd56c1867e55aaa3dd47b0fc15afe26f85b70a7d5af63e180e9020d5abe34982968f831f04085563f8bce58fab43d387006a5af2b2dc6012ad60cfc3c4564f8c021e6c1678788ac93104c685563f824e077aaffc2611f31093eadd801d049e060cb8e5565816a16fc3c4468982ee53f2117c2fd05f208bc21a8689171208bc1d38b9f076a28d4b6e8403110233545d98bad0bc64bd4554812701860774a68c7db25cf44f496cc41122c51a2611783a72dba10d434492d929a257c434d8ff8a5b308bc2149702a27f29546128ac91852049cac2422f85f208ba77cc6370c7a1b92152d48d0e664502117c2a52dba1d9c201822f171228d420c913f1626074c21092d9060a56cc16683eb1df22edc3cd82bf023e5324554834711b61c2438f88691766179cac252d9973e1ccc1cd8eeb9f724b647da4397884210da117c2a52dba1d9c201822f03a610849738eeb2aca0c141cb83eb2dd23e6415f96f11c4d55961ad95651c4e01fc532823f2e7e3e62775ceeb2d5e01841ef9387012e08b401b9686aacb5cec60852e7ad7e08ba77cc40307d60afc1a2435b87320e8c532422f854a5b743b384031df210b41ad8305045e5b3c97392b5057e0b241f595ff2493325c64c422f860a100c1c3971d2d5e08bc69092491c4e0b3407f8ea2845f5b9c11796e4a9ef5c8c59a435badde08f412994d12aca) (ReplayFast.packedGroup 6 0xc142fe97830e3e1d9c2038423066646a446383eb242a0b941c3971d2f02001c001977f0e76063410485c70a06141422e851a9d5b029c17d822f014e4edc3b3840703620c142118333287a5ca469685fd2f061de475681d703aa175466285052dde110c8d59723068a085c12495469d5b4edc11781b1060a17f4bc180a7080e5ca42118767242a0e1cb8e817b2dee4dd4b7196189a5b06c411780a7276e1d9c203830508460cccb6e8cc507d60b9c75543338666035cb4181d71e090cce01f803d06890a9606e8eb083634edc15280a70362109c1998435276e029c0d88427054a101cab796a10f3655ac30081d32d1e3eb427a91410f110cce20396c1086d0a966968435014e4edc69681b1084e0ccc0e984070ece0a9419797689a5b029c69696a1066608bc75182fb2ebe0304b7c91c9155134b605381b1084e0ccc11795a5076a0becbb787411a5a3a8c7dc80c12df134b69db80a70362109cad2874105f60ccc11797731a5a3abc38f874d1d590cce1998435045e4edc06e8407051213d47f44333814e4edc20381b1084e55ecb50822f01ba17f426881d30ece0c4417d96a31e0a5d7c71394d91f5a13d4278851b0f123ecc7d4848906661b040138f8708a6210cb3b87a7256e0892b50c2fb2e8955ee05393b70362109c11795a5076a0bec3a0957b1a5a3ee4b46c7332e3d34b6bb78d2d2d4155ee38f81472ef65dd2696cd2d2d1a55ec6355163a27a1e2a696c41522c6236c3ee8d2d07322ecab2cc5191d4945062038767066a0fac1738fb483635e2c8a081b1086a0a9611793b70f36101c3c285fd2a5106c6bc59141065e08bc9db80a7054a0ecc3cd871f086a0cf43848391080e1d9c0d88d532d723e5c90a80c11f4e5c6c5708261271145069db978b0f36029c152822f05f65d14ba08ea32dde030420d8ae114165be4b6b42a5845e4edc05382fb076a5e2cab79141054a3a8cb2c839916255e2e05382fb016e4504b2c91df162550560ca81be9e0b59d4a0a4eb99d72396407f8f04992b32541a657898b4a06bab63d7792d8e036abc3c00302a55e161de878eaf07101cb1a8788920b24141d18972af03037cba1577f880e002cadd977d8692010c1a35415ac165052bbdc21106955de6006800301b50a96b7780e705495a4600c800b01ad5a0eb4880d703ae0faa115c22b2d055dde20d81f8aee75a840609772aeeb101c38f85f90f115dce5f1839916f95dc634d9388aeb7106c0fd56a195520e6457041b1964a2f8c52394f717f2490c0b085a503614ede9db975b074e0ecc63791df177559de39991ceaa530374b6e96b8a76f5d6c05393b7084e08bc1fd83a7076a0ecc3cb976f07ee59dc8e2974f2a5238ec03f86c52d4159debb796770e6640443a086070412038489c576f97c6477c5be575188ca053c8fe574f884e5d42a94d74f2a5229e2bb6d74f2c6e282abb5c5f70a0a17342ad576987d65d9e173900aaecb56ac1758cdeaec71b148ee576180761402a4bd49727815d7e5be94f70d36389c7d8809f096e3eb2ba8d71501e25d42b50d6a117655d460308202adef06d4b3ed74300720d129dbc3fb014e107c9db83a72db54edeb3e8b6f18de5bdc1da83b3276e5922b7bd67d18de029c1178c0105f62eecb7b83992ea24ea464386df0d8e3ecaba8d67d18de2dbc1178e4b2cb15bde5dd8c6f16de2a049db96f6acfb0fecb3e83a7014e108cb6d567daeb610d4bad822f2cfa5d441fd86c5200e572436f5751845e0ecc1da94f72ea15d7631a86a4aeb7029c1fd841f2db559f611791672cf95ca60e9842302e6337c17597292429395e1328e56aeb316c42b75757882a4772baac2a701964b92ba6c0b72e995d4e070878caaff0fdcabf5751964a59245f1574fa2c22992b24c0e72c915d3608f81f08eef1b143bb574b8a4a5d2622c91fcae8f20ac461423184620d2a3a1c68d0e855b5eb6b9242a55b0fdc36288b5255a1dc2ba2c35b173e0e6c51a5743868a597c11b5741948e2c94afd8be2ae7f199436d48c78ed6231a457c815115d5cee29297038bee11642a9565981ce5964b81572d8cb21a94b87c6330db55c260c1817d00395c0e2099434ac6f58dc9e056118ed25842b48c3df054e035c01e9690adf31ccc57052fba5f62eea910c5f7244138967188e2504c2388ab78c00301ed0d761ae9298adbb43ec55d80c317e55b3e0028096ad835b0488856bd800a575ab5cc4351d614ede9db8a80ad474e1c01a800d01ad029e11780a707660bfaa7bca4700fe2df2a6cca6500fe2e7aa4bd1650fb532262d28c88a1f7030487d52fbac862aa2728c6fb16ea1c8a43cc8790ad5029e72880a7292e18043b3840503a208bc8bf84212ad647143cd95c5026e0bfca6c95b52352262c5238bf90b4a53dc97d8be2a9b346a44ce8a55184a1694a7b8c1125f70c14a6c92fb07d553de1cd8fae9ca308bca7b95b51ca15876363938aa9ef029ca4b860122fe1d9c20281d1045e26644ce972d18220c1420e94f707d655ac3cd95c5026e02ac17f824700394ebe8e2840503a217fc9d482270dc64ebaa4bc0a72d4656d4a4b53afac3a4ebab53c6c51bf5525e1178c010832525c5f98b83016e1e44b5e88dead47029c8e2822f185a2f2461283f70d8a5a862f2914aa82b597ca0a8344ad173ee46fa8740accf106cb33566b919251fab33d143227a))) (q (ReplayFast.packedGroup 6 0x5a2e39a858d0ec122f645e83ea9143005400780f69007200c450567b88b2146ab2ec62b0e49595e3888c8c8ff71fec978562587f24adab0cc03d02a1347e382852d061d0c5668f82f90629583e1868386ac1712b404c4c839906030c57e55dbab4a1d02aa6c6390c7e1b92aa3c015000e0362a8fc01501b1347e68f951f2dfd4b9e0948af8a3170fcc9ec50f5a9ae462ca4e4d1faa3e551c5cf954d17761ccc0538b95072a0c0c3b38b8908322aa41f881c908420c541fe81d325b24b9c46d88dd0fb60f3441495db05320d848d08cd507d6057421a940d0406081c87a8d1eaa8f547cb0595471bea2edc37587311f6a473c3ad8feeaa8f029ca8f8b95146a0e84ad99547176d5536053951f172a55345cf8aa91712530c8cb554daa3e5534b05c4352b66402c5db86ef0e624042aa6d51f17122aa40538b952606236c96e96d8aa3f0bf418a4333825a0ccaa61d2e71191524e0b2928c86470c2c1c4422f8bda08ba18ac323062a0bec5be47a3887a1e8aa3dc4890a3507de07381f686470c54191947a91af1ae4a8f4323a9260c8cb0c47e381c25232191c7e32926029c5ca80c107ea072420088d70bfa530c5cf9161072a10549dd88db23ba0ac48f188210d720c8ca8fc7090f11530e0538b952b662edc91e88db11be1f743e181db020e049407095ab1469524e17d8314a8f70bec55454198e821a429e0c0c12d254a962f5947891af03041fa8bad2bb617ac363947a862b0c54b2b831529860c5405388d71686557c60351598ea21bd246bc8d7062a2cd40608eeaa25f04b487dc71106493bae20d96929b471a0432248d7853610649e0435d884a235a18ac7e3062a2df41ae8435075a5bac5f1435d814e2f5c1ae8be3072a1ccc775435d9792106455d80a717ae0fc4ad98bfd0e624c0c46d87dd19a6535c5f98bf90bfa347c1d08a4722e656ac2e386eb06ba3f8c8ee851b0d7211642824d1fa9263ed240ec6fb2b621cfa18ac31515521f8c200881d075a10d4b7c912f2022401ca94900b0d9a547a40ec31515920a6c0538ad707de1f8c40e8ae106060e546d190fb254a37d468f915915f94a962fe8ae10802282cb7c92a52831368e56484190802368c35c86c715e617f4b7c94199f6a1e2494e8fb89b470a6ca0c86eb1b45207618a8ac90536029c56b881d2a9a282a40ecac9083237d4074881caa9b56cc1d08afd2a8f3ed439894938dde3ee2897c6b90d8e0a245794315814e03048978b9517120a6c20c8314a25f1f8caa6912f08321054608512f8182100421087672c16524c1dc84352a8e29540928eb1225e3d12b05c0a72c15524e06080a72a8e3044a498733072a5a2aaa6c3ad0182029caa6960f0832301ab07c419292656ac375835d1d55524e52a81250742524aaa6c0a72a9a582eada8c06aa9b56cc1d680c107ea551c61494c911b6237c3ee87c303b6047c0928a5502e656acb1281bcaa8f0a6c9e0c0c1062b0c5446d9302a3031ae43638289188d38462008436862b0fd40e487dd23c60f340ed831505691f8e9e087e316de392c70894d923011e8e02e87a32551536607296a12c1d4f0670887e327820bec55d94c3952a2b24b2e954ca783384417d93c117921f8c59280a717ae46cc3f49240a7831f8c9e095472cf544be897960aa9273a8c79b935b807a4d6a96ec3f929b122f62948527061d1f8e70888bd25ba31bc5808e4b0fc54b761d68e4b0f2e1084a49943d2b5605cc1e8838525ba3ac2a49c0a718aa2a041d08fba8fc71f8c8c0c2fb18591f8e60080a718aa0fc40e4829b0fc637d464791598822524a3f1c41118020a6c62a830307e2072454081250fc6076a45ece11117a460417d9159159146068c093c10fca23548cb95fea92f0f2c18982b4a3035b740538abb17ae17b41f891e111a644c48c093b7023e05cc0e048bd917a384297dc51b1fc922f6b6e9497014e2f5c5f18303157617b4387839525f637d45fe8735117a530c2ca811f224e2faa946c4152519525e05394972dba450457083952dae5be4b4556d7adae0e841ca8a64adbb0e441dc83ad25f6029cb6e949795ae525c61a56dd87220ee41d696d725f547fe33091feadaf0fdcbb691412df22b8420a870f277a458297dc0a715762f8c5eb8a4707e24edc09283030e1e0cca708d2fb16f9337ead581731c22337ab5cc65f04715a868a1975aad070e7c5eb567b814e2f5c5a193c105c3106cb3d42dd85c20f1c16e51b9a372465aaffc0a715ae46fc5eb557b8cb61a9431a8724aa8f1f9446a9196845f08bc8cb54d98fba451c8c0831d22f14ede2f693b6a5f72eec0538b950e1e4beaa6bc3f10bce04b40ef542d8bda04b4a6b53bd8606236c46e882110521eac1928361033a1d829dbd2f12782291a9bac03702a14adeb99918b27b14726209942ca2831c3cb214f058c521c92756c117061d34b63ee81de920b011c9de48c78cb61c92199c7fb064908be469913125e106c6003800f012d04de256857e814f06c41d380a705f608bc9db8333014e04dc0d8424fabfe3ec209bd56b060a1804bc1840708461d9c0e883eb054e04dc46391a92b8a55bc90a91412e3a0c141c389052b760074127867f00c25b94b918b12866706c41d380a705f63ab411780a7276e1d9c20381b1060a108c19984371a5a17f4bc1871f0ef23c140ea85d50a0a46ac93683449e0b) (q (ReplayFast.packedGroup 6 0x224223fc68108fd5ffe7748614a7cf1b349f357fd8da61c6c3c457fb8d363ec2947c29b251e4c0abfcc5910c2153fea4e871329fd5fde1f881deafeb01a4ae74235846608d4001862925fd593e205964eae5717acb95436580a60d92027c025009d1b8e0e886e283fb104c0fe57f387fe0e5abf8c5ef1b8109fe32d827eab8f0fc4ae3553d8be654f2a82c3ef2a094eee20a93ba8427177c1094ef39de61842bcbc5ab2f2d5fbe1a3932506895fb61fb8772afd70fd40f05367842e4d9abf4c59d15214f2e09993ca925324a43868938afcf199c238558d81ca5632bf2c06d1d8512160378484afc7003400180d68fcf1f9c30957e18d1e191280cc6012ad60d0cbed44fb89f64062befd20d0af95f76136825f20b90aae15586b6af8b42bc73497c51d015f6e2038788afb30f641e78346afaf005400380daafab04540a957d38c021e22be8c5df0bba2ebabe7c0af07d55f36003830702765d0abe5c4d713814df6294937caf93126c85d543383a650ca861c149225142be85790c3091e4362be3d0af1cd25f162468e72a15f125424d90aeaf8717742ed8c1aa79714b49e557c182f65c726dbc6010f3602a46db52d7a3de0d1a370c66125ae1b82bdfd62d0c6a1c8abdec65b0cbe0d1abddc65d08dd596e203965aaf731ccc56f57b78bc2176c55257b5880e56ec3c456f3860e0f8c18496f2a5934b241a557b38aaa155c390846ca24f0edc0a39126af63030c542537d860e4df29e5c3072795093e1278f86af5f051c0a78096abd7100caf557ad8e32155abd5c5df0bc2176c57d55d5a1a643b424a8e7aab0733241a354bd9f0e0acc7d950518cc611a280cc6632ba9404e2019582869b00dc1a64ef59dea404c7524e3f8b5638fa809c0ff1c59393e032803901351f9e3f381f8857b0af40fc4e43818a03045474e3f8b22167453b4337866e52f271ece431c9e38fc130826d1c79393e721826f04ca38f271fce3f04ce404a721ce431c9e09741348e3c9c9f414412f8e5c9c87409480c82631c853906bd58e4104c209b47274e419c82099c80b57aba06a3a0412f9060af5305d42bf57a780ce01a4b8e57a5880a0744b13d1a92c4e0faabd1c6350c521c8abd0c5ab0b3a2872bcfc59d16d15e762ce8a30af37184c3f381faab1b105cac657998bbe17742ed8c80af2f1644522565f86921becb1ed65f2c795e564328614893f020424f55cd801a5732bc9c00f000605620fec16703f95e46320862f0e51203ea89880f2605559eab38324aeb35d648f05503a222540ca88578f8e224e22784d2610cfa3c22b6ec7112db95bfe38496feaf1b05dc124838aaf174acca2581e8acaf0dec90a4f298cd21c923c1c7832cae31523c1c70f0f0524ae013892a9e4317ec0f74f119e423ca43ad8f10aed35b5cbb48644aeff019c0c640f381e642aaba2c37d2e89385e389812d1c2d5b3e02f96cf01e95dee01a9280ade30014b785773800a000c07a576f8072025a079c015001e03cabb6c25d1f155da64ef801901e55d7ea2a952f0f015d3634d839f20495d1608b972d8e060c3a766c5191d995c8e07494b2a8c30fc4a30571f88364772a9cd56b02625c7cad554618bce5182a5bc23f073254e4a5b56f784a254ec03681bcaddf0384ad556838cc21caab23c5ff027a5c8a45ad1e3116951bea378762ac3f1c3c9c45155a2aa0b72affd713230d557639891ceaa531024b0f54f78d563ffa9dbc69b27d94b9e40d8c46a367030c3e08cd285130a2417c969ca303098473e4d0b81ca342a725c12525cd0c56a2a952f25663804a25976a85135bbc0538315172a0a2434d91b3014e2e5434d8bd718aa1b14803972d1ffd1e0e3868c4c8513029c5eb95ff15ae3154060840123020a247588cd91fd10a2614480dd1dc90c5618a96ef0f062df434d8e4b236754447ff93952015392e3c196ef16fa1a6c0538c010e1e403cabd8ffe8f075bbc3c183911c96544435c91110e1218041ff96f68f07029cb7783ff1c961e0c8d99385843e3e5a8d9c3ff072e5bbc9c297449c97029c725821f2e9a02dc0628b831046321a725cbbb0e1e1b1480791ff200d3846aae8436862b0c54b778e4b0d3646cc2008e1117c61ccc9db95291ffe404414486d326014ede05383152dde392cb418fba9c235bbc72591b308020c5434d8abb014e107470883af29ee291c09295291ffe38ec7a282890da600dc44a9301110e4ac41c74e11adde392c70891b3814e0c54b418abb18021c3c8d991971176234ca5691310e66591c9db83af1f75392e18a80a7043e392c2008f970f075154a9787829c970c5410f80a71f2e5d34a9793bf1c955d3675892b31f2d5d165c4955f16255d069598f86ae530bacad547718d8a1dc214ec6b923b902ee14e80bb05755c8e06881eaae3f571482f52638d16498ab8dc727201d58e62e39638ab0b04a4ac247718e1e1dc2b7fc11f06495a7e20d969f29915be630485d6adef0fbc8ee86f1078e0f1445391e310420aecba68324901b5444888840d0ece074421083970f3655ac1d68cd105f60bf440654f9a28e4f623f6c41d075a10da16cc7e90fda0f348a9830129f20b62b77c2fb2d395baeb148c870d8e3002b14c6c32c5133562058cd4acf7102c1f545038bee1414b3d8502adcb199c39456dd87e20ccca6b56d9819a0b4ab6bc017002203cab50c6950de5) (ReplayFast.packedGroup 6 0x16c6974585850612b4727437580b63714c2f8dd706ea016c6e2985f1bae11143b585d307d217242e082150cd2498cc1c984486eb37643aa8dd480b7016c69a402d805a61521b2c67f259d016e6548cf530b233742e785c10aa633d41ba858508e60284141836519f234445d284bd007237c43aa867319fa20e441d925b00b64ecc6894d118a6614d465e8df119f933e69828cf48c931d548fc43758b0a33e46dc8cdd08e6192425e80a10b821d9c2e78ca90aa637ccab487590a661d2c61d8d9f1bee0cec1ba4cf98c92337423987690b92173c3aa874f195232f4704826722563642324cca919ba16142e085cf0aa619246dc8df319f21d646cf4cf98a66194c23980a10b921d9c2e78df119f200c441f87cd1b1215fc6888563264e1c3c6454d8980720a0c9d9464999ba173c2e085530072028414186730c9236246df927700b6344c9d993059b1247e466e52778142211c8f4803119fa37c48fcc75b1b5137c614193049b131d5466eccdd24ee33d43ab8d9a99eb161469e43759b7233e48fc883b24b60dd43428df086eb1da439e873f0abe0dd49398d8899bb337423980a105061da42e485cf1b6a37a4c1c8de727a233d46fe86290e7a4a1c39f53d188e61da42e785c9225636148fc883b24b649cc2af91d51bc94c1601c833b037606c40ab52779bce32a63348ca899bb337493b874930c549dec1f8cdca1531dac8544dfd80864fc2686c2f70f2d33766ef858599ba197c141984f24c21a9433f85849a1337f46f0874b200933ee13192768b0b02841418dbb1bca37ec70380270c9e4c1442391e90b0a00c4701940919f5337666e84b72fc1337632f828319ba32f4352867f19621d2c6604cdd8cbe32a614187690ece5024b748722905b1dac3b386d88143614c05047ff8cfa1a9a1d2c7670f2d028669e8ca9014234bc24a8c9a814332a4141803901425ae448283a5308637321d2cca90506028448280392d720e942468d3c874b610c6dc40a189120a0c04f8ca9074a0284c298dcc81434f440308ca91a12018c6c0805f19ba0a0c2e483dd07c60284105839104ca0d5c1c280e716110e969e88197062201840319861092202846c28d0d06ae099498b87ff105a0e92050cca9091217042e79843308e4fec0509602b0c334f4c29c4892fc30a0c35553d180721224141809a8f47083c3d14ca989120a0c9e88e4f19514f46c30985f27a236e42e48445042a17043b585d307d219ac9318df72fc2362414189051bbe614c3a58df2b0a70c441419409067a33e46cf81a704c6614ac30d3d1093a36d4c308749307e618ec1c8de6b0c3172422282150b821dac2e983e90cd6498c6f44ca9a7a232a4c31983aa7a3617424d821527a21224c3087690ed6111432298638d0e32e2c30c2831c9d4f46c2e849b09124f44032985119716176c2e985f842a197c6d1585db0a237c2c2bd85730b736a43aa8d9aafc31dac3b484452fc10a0e139828287071da434683830e8d19be3b4933485070a0c33748198ed22062c2ccdbf0eaa36d2979c64b09364bcac20cdd10eaa3722c1cc7690ece60e2970c7b524b64b849395839867a3ca2967c7690e7a1cfc2af8351259d19be33782871a794b3e96792729b471dac3b484451b4519be3378d230ed21d9c3ad87571bce19a43918f2906865ba2997d32f25e519be6919839308219bcc2bc75b269b1d5c6f3466f8cde1544c2c466f8cde1d6c6c2466fb0ae1254029983b0cde096c3ad875119ea37a40118087269a1ed2c2cc66b0ed21d9c39158578356069467a58419a460a143ad8cb0abbf011caef58399a4660ecc1c8dcf0d0a6102c1cd83b0cd6110c3b585d307d217242e0821524c61a1cc1c585589ae114ac29d2770ffe20b41ac83a4b09f1dac3b3984eb0a31dac93a584f85965cfac26c731181d26e639889b8b097612c65484931b61612e245849919595c063b49700b09315fc3a058479b3612446cb58459bb61d446cc5833b06a60cc6cd5843b08612342488db4b087372424b8db0b0831d446e9583f8ea21d3c6cd583d8c521cf2c1dc76b0ed20854221866b0c8960e63a88e06b06f19cc33a8d80b06b1d6c3a78daab0671d446f446498c9619246df5831a7f61454a0155cb8802572ac05c5ef301560be333914cb05b054caa8815884271b0c109582b87fe07a27c2ce2504da099c7c258298bb61842c12c0e53049609e1fb86c5042560962ef979ab04718142108206adab009c327845488af195c22b4cbb84ba32ea04ec061006e02722bcc57929153926b6a826304ba39227abc31906363d5ac10c35122d24b8ac0fc05f0131606e143981ab03b0b248d5581b8592585ac0cc4b7265549ce33d92729f333e1c7cc825f1c4d0836019820cb02f17bc2a9581584ba3932c09c6131dd2361ac08c5cd0b7e154a890c6032975434686891209c8b60447228e5f04ba394ac08d81104d2098c80d5811a04e097c82948cb8bee154a22bc8cb08ad0a0601b8280af0f003cbc350d1a21614cc868580f87f65f6421b580d8d8e2dfac05c5530b8a187a15ec5ab0c2905860b084130579572e3ca8784a29b17bc8a654b988060f7ca5c5333ab961b643b59332b0135cbc97681f8b00f0c0ca4954af860a0eaca5744d38b3a1c342f4851f2a3a222c4468869228e14ec3b9876f0786134c3e458058c26600e37898019152))))) (q (q (q (ReplayFast.packedGroup 6 0x3d824f7c44508922716301857e8e171084a0744f38c7a18bc2798d66867b37146e6833d0e16372219ecdcf088611144e295f71b9a371419e84911b722794a3d433d8912373c6e68443088a36bc6d88dd5067927164e289ee9b9b371424b848b1b9e27bc2448445088637c4afb8dcd1baa43526f8c6370c5e4caa6e7cdcf1b8a27bc22182931be2122c24890ce9be3111422190b9092e43a26ecc5f50c3d375e2218449270137262228443215a124485e4dc593de110c6e78dc91bae0a4c6e24dd79b9e27bc1498dd708861114afb8dc9091237c42468dd89be3375c22184452bee12246ea91069bd7109cad24de58b7644a26edc5691d3d3766221851b13ca432a6ebc4450886610c6ef4dc9888a434c2228dc91b8e12248708dd593ca146a6e7c00b0026122404d89ee9b8b42ec24690ec93df110c22289ef0e1636ee8578493093a12648584d7b8916124473544578066115a4f7c443088a122431b862f13de5f1c3518e8093df18bc31b8489088a36ec2458d7a93af275c36189ee9b7718bc31b8489088639a42228e6509221a8c7354d89892e39d26bdc4970d4639d26b3c5f30db1249649c863d0c5e249436c86c320091f9e20987e69a931e5c7f449299252324a693c0132c75324e31e86370dca3f8a4a6cf0301ce25324e9c63d0c6e349a494c76d0872274c494863d0c6e324c693c6e51a8d324e31e86370dca279480549298c7a18bc00584430032074469389211252145406c89250db2331426b8d3e925307442e5862f0c821cb449487231a91274e22284431b8a359c64989d29acf1114697848d0e1634f24e9c9d313ca0cf6222870b0679279622384490c2e18642eb49d39b8a11147ed848b1fe910e621c844508861c2c4e98fbd1f8612447e049d388721c2c4e9848b091a3faa4e9c4390e1611147e984971fa127163178637303123960938f388e17122435dc6370c5e1a8a329c3ab2f81161620b982489ff17b442795fc887310e427f86531ace279227fc6bb0b0a13fc329962513a51aee320876d0ca618bc3918d7b1b121c347f846539b7610e46e7453987f60c141d38d82887317b43098dd5138a35ec221888d11221f748a3853911525cbc66d91792bfa047c05b802d0e12194c35c883b2ed61aec47284390e165a848af4dd59af6375444687dd228e336c26b95fc9bab17b430949c58bda184c6bd8443111a14e44e289d29af737146bd876d0f2d37166e28d7b0886185c30c8d291a4e46426e7c5ed0eda18bc32084431396029c87a91e10e4a279446985592262047cb974dc588863efa6d6c6370c821cf227fc51509fd359e87a89ca89ff17c427f49cb814e26b24e2c7dd228e51d4b9745858b0a272c2f68dc5138a36b46b38cf29b5b110c7e08dcf111a1f748a38dad19b657f42fb97ca9b9f16144e585ed0c2137162c289cb0bda110c6e28fc124be14e63ee91472e5e14e48bc4dc58b0a16744e545859b7627143868dbb138a1db43178641088645e446991312e5e1c8c2c28ff09b77110c22485ef1b7615546dfc709023e58c26ddc4430892605a6d6c44308921f748a3972f22f2047c384855a89ff111c22195bd09fe1ae46ccc0b72cc9362629985352c6135ee2218fcc9acf451c3ee844322f25cbc384811f0a6e15644e2436d896e1aaa1b3c36d06cd34d631486330db9344e0948125154934465c88a9d024e28a2686c71f295d33e61fb86c50bbe1dd267ac3ff1b653306a4a95da805b193c016433d867a3f72516ca2d1eba15947ec4a2d8ac615847b345858a6e14d47e445079fba3f9c3a98fac867b3f7c2488fce85071a6c34c8ba6814317ccae5405b8142375402d983b050624142c28d99067a37643aa874b0a0d16163a9875b0a0f376c33f8dd681430a0c02d8905145a0cf4660858501420e943558cf88143016c5168cc10506241419e94093076028425984b1094a141c02d84b10b0a33041d28cf499e7223430945858506028402d8905145a502419e8cc11a1a487425284b1096660ec283875b1a79141e6798d9f194a365cc1a868d1af6141c13385849a1b17242e08cfd85ee187a67ccdad19eb1d6c6fc4cc18142330467a82f71bd533d61418a2d00b6241419e983b243a12c46ef98330d0a3792660c3a51bd528b6141805b0cd617043b385cf145a37f42ab983119821e5c6f54cc18506016c516866b1bfa17042e7855730624fec2588d3d0ece1d543cb8e0a945b016c51693fb096232e6c2b8cf8945b016c51684b11972616c6cf4cb980b628b42588cb90eae19246f34cad998232c42b08cac997333d46f94ca1835634e2516c28300b624141eb83e30692051c050921d194233e467e98330506027c0508cb904de28b40d5934c9973016cc1d8685197133f63b38d0d1b59328602d8375307531662e485cf0afa32846608cad19620d642b08c5899f337cc6cf8cf58eb2377a66ec75b1b4132a66e78e070ac2379233ec7531bed16163da982125c10dd633e867f1c0e37943a98da680b70dd402d82830b0a373432f86a50cfa373a2c2d85d06eb016c1ba8db130a236ea1bac375195216125d2c0611acd16163b58ba50b0a49d465c4ca980b632a46e7802700b602843b590a91b0260dc66e8d970ea2374c34286e705aa3b7c0d58dc899bb016cc1c9840995332a4c1c98511c061d546f24ca9b0a237943ad8da6974b) (ReplayFast.packedGroup 6 0x181c2be463d8c2a18deb2a888a8c5f0e9c9154587867a0ab415e888b111a44f43ee93031321095639787310b0d006e17c8438802710e417c896f003618dc0098255125e18bc352893d0c7a10d49eb463d8c6e18f4320862f2ed21a9447f9226925f1cbc6fa892f1371006e17e8438803310647ac400b8872006c009800b00320bf49b3496f9b9a25bc31b86411bea1cf24b7c43905f218f431b862f0c825da447f8ef91df925164459143227a10e417c877d260625124b5c60d11df3ba491e474787ea58fa395c3a727c910e60098439001623bc04b8c930e5657743a34919ad6a097c136906a922b27047cb490d839e0faa477c439067a0ab417d890d0b5623bcada88f0921b3be47f74747867a146a21cc4391bea002c3178919046e0cf415686370026190448680e126ee56ac97f8747137225ac7ca8fa504ba097c7dc93b31c71243621c8df5001618bc48c823719260cf415686370c82243439e8915125e26e47ca8fa512d6097c1308e3930323ff24b5c96f12d653c4a47492f875e05cc1c549158c6e004cb9492fe921b37d431b80130c82006407b95ab0e8e26e478044478bbe57ba221c0c11d6110e648c8c93067a0ab4497890d0872107c2008915086e18dc31786a5055a10e4b48844708861ab43bc88990a3125f63999812922b24641d783b5086a18dc320873f001618bc11b8f9720221ccc4c044398872245248cc919125f24bc19e87971df2402a497d1c307fe324c00580190f361804ab780db09ea5e443c4491985f60cf415686370c8224346fa873d12fa24bc48c497d8bc225f2497cef908323d642f090090e6224ba734c419251d2436705890c931f47842c887a88873178421c9597131d2436486897d8c26222c446913d0fba56b4981897c9c171784486c9192d922432703c1b90b05380e46988652a3937c620d95949bdb0384ac94de191a621946ebc5df0c2537562d586109b9f106407494829b9b3be48044dc981ce5cc247fc0e901ce251247ad1b72a1d161e222844911ea23fc30381870b0d371620a8f588e9340447ff8749201d36e6c01861493731ccc4dc4dad88363bca4f5c3bd27b1267e34d8ee0927317844f54915922a609c49c4981933e25ac10f89809a870c14ba14d0b90ae22424c7d5ad131d264648c95c7132127d630689efa90a22324f5c60f23ca571a4e5c3a7086d267609281ae92cf105c685493d92ce5b2449e498b85364ab24b9c5e712bb1c448c64933a9ae532c29f42ad855a24cc4fa83f3139524ce49989eb1df236b43989008926725cc49989ef0c0e459c4ae42ad8512272c6dc898b1b9225cc499840d0ece0c44005862f0476074431e8637003210d42168dc505f6267415686e708324c0c14d83eb1a865c2c46d4dc993160c4431e862f0c821c9436d89f50d8a1c3c8014db992e624cc77c8db1903626b628c8fe292e725cc21a828892e736e46d889ad0c7a18dc31786e71b920bf44b986a5073e1a6c84c4dc99b72267431786370c7a10643738db1135a0fc40ec81c90016262c11d969101823b0475a8313251d3716317863712e61a9410f974c9b7336e417d89729b7336e412d863d0c6e18bc352869b0dca44626dccdb105f626b44b9839f0c5e002c11c86370d4a1a6c21a82f9204a087c4c54db18622272a6d7c11f26f1349e20681f093cb0fec4f24d09880e0d22671c731236a361a66ec6072f5132a62fc855493df1d9c0e886012321279618283a70691277618283a713af10741c249d3a3ca18524e7c4191de5270671d825f1f4d26967fa8fcd0a6a3d124c1c6930979258eb738f9892a322348a3949c929b172c30f49298d8e3aa2492ce351d5603fc77e491d81ce3bf2395c6370c5e1a9235dc6f7249113ce0628ea8867b18f431b86e5067a274c279433d888a110c35d84bb067a18bc31b82930d491aee35d833c8db3180c2be44f3a01635144f2433d923a18bc00d800b0c820cf431189250db2425430284212fe64a0430f84370be617bc27983fd07f660b4395892913ba24e44c780c30d8e511a494c62f001608ec4c1844321a241148518f5713491b6619e891d0db244cc20086b9086e103c8ee46d9924a006419e8013123a03d431e862f0db224a4788896301ce2542494d0a3222a1d6c8854925867a188c2f885150c3e25343028d26867b0cf422284430f2a249417b8928924b1e5419e844508862494494c4b919b924963ca863d0c5e1b6449289e503a634fc494896313b9249630c8617085a1e5431e862f0db22474222801300161904221801913de4254c1193a7124a12f407b82fb012e06d40ba8cc11bae1c8c6848ca913ad260e36186c51305249631e862f0db20cf44e789c10d86249266ec929139d27be31e862f0db218dc37289250032004c07a84470892258c4a880e719c5258e36189631367131420d80e7290524966f08cdd1bd9247648e8921886a188a48ec62f088a002c3208443003210d42178921097a14546d78075051e4ecc1da83af0376608c4f787411bae1ca4050892522522472492c9ef00ea00642fa891dac0e26cc48e8733124926ce6d880c312a259244d94db18c7a18bc36c84451dca275c7658ee70ac23b62490c33d0016253469386050c3e17cc2fa85f109e6273c940892113821b0c0618ee4929b0cf484a894c9b5f1114009800b08864d7425e4d67945a)) (q (ReplayFast.packedGroup 6 0x4a1620c96b2a2af10648ab433780b60cda115c3b704551c1e1868706a47f02dcb495123881a5724a884f07a91e3516a75888a82830504a944cf18bbe178455585db176a470c51b8cf1162a345e20d85ab2b2933c62ed85df176a25dcbe885e1155617648e183ff08424de44588a371ae602dc06586071a262ee42c986152b26222c070913d2b424b7c5d04cc5ab420eea4ccc5290aa92656185816d1e0d25a61ca896892fb1d9cb3d496986064a324acc63f0c724a124a1c25b0c7e18e437386310d4a552a48bc9690e7e448a3d8c7b124812426484923f122318fc31c841f0dce10b4805490992121d9c17c82fb0012005c06b8401083e46a431c8631042e085468b8cc512221a946784909a59e4eb448489992d922562484d2cf1a8a103c48b93a11211245e9678d45083a245cb6b80e5085a3c0a48bc943122e26542f0897c9a8b10043b3863f0c7246a43738d44a79b0fc466953af883e0bd29d6d54d0f2a402a967c1d30ece4b3a9d3c6992ced4e862f08f58a6cf085c10c821b1a363e9c68e9412a60b1c2498253638432086c6a28d4707d525362e1894ca6bb005caeb49338a3e24ca9a6c3471b7e0d12696c11f1a594cb639685ef28cd4cae2d595b8a64f05742b653138b56177c3085305823e4532693c6011a4d4b861fb8212a5a712cc2ac52cf884210048d446a78c7218c410b80090022085404d86a71c493e162f894b09c4b3e147128fa104be3e3a962c15d251949de7cb8fbb063249da947c6c5127d244e49a86c5122549e60738106a4ef0c6cb18527581025aea937c15d2eed49ae28a8622a4c7553417a523f83a21d9c20691a8a44f03a40738942a40703fc71d52019c3247e60d18e2ea36b0acc7c7491192ca030448851918e3e4f32884d109211e1d2c85051098e9a1d4c884518d8a32146c25885048213042444b86129ccb35ec732517b801a000c06c490d88421814b8c9823212a074c3b3840122661e5421b9307121945ae0b383950e6a104c8bd5163860a53f28a7c30507560d2288cc5e50f4144567dc8faf0e9e3ec2885c4db0b6e14f287ac42724dd43a623a851085530aa49f350e18e2253b2868c65b23dd430e2ed95eea173225c08450af87fe17d4a209025225135ce10497191ae542a62cf9828a1471c4429f505f8a5a05fc2c04d0f8b26343a812d8231d9642527ccc5db0f5252727aec5890a3e183c9a1853e9eaf155caf385529e23106cb584ef98c0a49bc00582069267179c09689329de7009412f805122d60912774c67f0e061912773c29327293b7e048808b00393b2e054803d00153ad610483cf03dd3a7e1a591ab2ed539d634291eb0d5e056a240c06b090139ae35786870c890296b9780a519b5382e30193649c13010427d84710cce1e22358c6b1015a133a005c00b229d33d60058cf49bcf002c8614dd1801657aa6e6c00b2f6936ce00596269b63002cbd24149801605226d4c00b2e11368e00593629b27002ca9c4d9180164eba6c2c00b20bd360600593a09ae7002c6d948b7801622da68ac00b1a29358600595f2830b002c0c24d5d8016480268cc00b2b75344e00592029a23002c93c4d07801648fa0adc00b02b519160058644803b002c00e46758cea014413480251a0e0914688839b010d344632693ad0f6d341e028864d04d200943fe880124361ee411283a1010d33ee3cb8288907b20f4a0b4cbd8bca53fa65dc03b08d532969d1838904a1316602d8d188707016c2af85610ac635d41c18d06985f1da42e485cf225660ca40cd179236e361a33bc5c90b9e2064c24436586ca26e433b4bd9a546140a4d7c7690b821d9c2e787250e4e199c2aa47f58e4e0dc42aa46779a721d6c69143659a7a58241b2437586ea1b143618bd086eb31243638bd886cb34f44dc83650d5632c4652805b0ed20f5c1ee876707c609f41ba8cbd118e45c41a2867f0d024c941c3984b18b10dd6658875919490d9669e89b90d5609f412d805b0cee35a43fa837506ca35ca3fac05b09263594c288d7086cb016c6ac80511aba174c2e485c10b9e50a46b0865d0fea4b4c98983651ae91fd602d8d591aba0f741f18d111b460e1c6ba8359135d19de69e89b90d5609f412d802519760dd433b8d1119f630bc6f48dab0fea364a617c0250cee344467d83e307ba0e1c02d83d7068e344c6cd8d8506360d646174d138ea6348a67dcda91bce3644704933f24d633ea688c3dd07c64cb41c297008cef34e469180250cee37446c087f5a7d61fd499f4677804a014c02787b70f6a486c92d93eb0cee36441b28e0886eb34f44dc837522e132ee65d8d39092634ba65dcd3d25ee34e424c8d289927122c65d49c18d8a2d424dcc4351aa926460738b1693031da44b7c67f0e79251601b8061036a026249ed569294e3102497c5250aa524ae09381dc91ff0f7c1e9834491e3087c15c48ed9a263442474c4fb2dca1e22395c0072589190637d960e8b0f15a47e844498b121cc421cc5db0037006c306433d8bc257ba156c70d0bca53b212ac2691255004e2e085c90c41002e0058ef908720cf46d8400b8016004c19e82ad04aa1784474801b0579095619e82ad0c26006e8b1888a8017006c005833d055a004c70582550b5625143084445883a1caa12ac8ed2d9223c2005c01300161ccc12a400b8036002c3978421088a11242c3862f1372) (q (ReplayFast.packedGroup 6 0x85c00481d3235217246ca8d77040e097c9d98cc2841f18fc31c8217042a1b9c10091a91b4a363412e8d6e840335c46d3825d1b1d07fe213897c83cf068c0cf8e2e83cb3c0c9018eb0825f46ac0218558821f48dcbef40eb8bfa1e22051c73129921664a37408786fe0de41f5405180de47ea018cde5040d00be3bc8ca68047008c7fe90111fe500b61859560805718ec36e4023804638e49f88fe68047008c7e5802f005a3ee40158fa500463f2c7f9900900623d0c028828b1f290146028865704be20f2018d0091fe600b47dc802b1f4a4fcc7ca8291010e00c49ca9004810f0a44a10403184be008c7e5865700a2009c6a78d51201a14cc927942725a220ec421819703420abc15991690f4e3d9c7578225022200f4188815102ae0bfc0f281e705aa0bbc173855304820fac2938351285500b60158fa500463f2c0138031005a20043dc94ae8063021c7ca80231f9612242478fd90d025832016c02b1f4a008c7e58027005a028c421402d80623f640168f6700de48647f3402d810e3e540158fa504c601440118fcb06ae090416a90090dd24014016981b1d5d00c60158fa500463f2c01380311096028e3dd94ae813b019c0ff80f2806300ac7d2826325c60d4c95482d51112021c7ca9273006240143749008806301440118fcb004e083c6a6864f2daa114c28f85e3098a00c443e87b7226a4cfc2b74031898a3d9c10a80231f9610ec6a6851f089e178c43e91350ade00c47a1810f00861e7405180eb00163c02043c02b1f4a098c0118fcb004e353432b8087013a1edc3da91e9243645a492d92cd198e324411293eb0bc60c4c18b8fe7025e4f7c7ec92a925c649cc14d83550a3e1314419412fa01a196c15780231f964b342688cc724b645a40158fa50cae083c21d8d4d1e02402497c9005005a0ac435f8eaf2ef248647ec867b255249cc8af82d70a3e20d437c410f8a46043c670409d80563e940118fcb010e009ca57408780463f2c017c4991fe500ae13e80231f9600ac7a194671c7200bc7ca93111e0201340438fb927c60952043c02f1f2a021ca338e3900563d0c03c822304fe3d9c41f8ff3201a04343e6812e805f519c71c9311005d021ea338e3900563d0c0d281991f7201e47b3402b9fce00ac34180231f96027471c808709563fcc7ec8a2d00a601e4b208fb90402505c919900c810f3fcc015855f1c0a1a0c51680872c810276015855f096e46247f9809d145900ae422802a8447008c7e5827f1fe6493c806402b8d5600ac7ec84ab1fcd00ae0158e391f721a0c23980872fea573cb2082531e023d9cad0819f0386160c52980ed143d08066a78d5104d23e5402193c92d720ba41989182810f0bb4804402b850212dc7f3402380563ff4011889b1c7100ae0118e39292e12cc7f3402380463e5413a930d1ff9008e13a8ffd00463f64253921f1f4a00aca42921680573c0413a80871ff9008e13a8ffd0046096c12f8fa50d064bac7f3402384ea3ff40118fa51fce09f43ff4023804609d47fe8ff30926116c012865d008a353c6a895f90cf63d9c7f393f9096225542718eaf08de40142a7865104460acc01587f31de6065c8b4835101fe4aa478082d5040203ca22dc02304ea3ff432e804508da12c47f3404f8caa0094027831b04d2504213ac02328ea3f9ca4b8489004613c42778ff31d5e401413a8f9504da00ac0cb81a1262e3d9a13ac4ed09e2525c22d84590cea3e9403a8023008a491c13a800f00da070c46c81528ceb211433a54759992521a98bc111008a116427884ed11b2037a33ad4970912008c7dc86751f2a4c5ca588eaf059256fca3a531780461ed48b493170eae3d9c8068111199256fc40d95dea963008424494afa67e3fca13ac2751bf9491e80492471f721d6c7f9549780464c94a43d00d0eaa3fcaa3dc4f10a2d514e3358dfca48f09e492340239fe6008c7fe90118eb63ee4422c435202107fe07b81ff2f9d008e32e8023108a38e244dc65d108b12d444d90088fff197425887ff2011008e0118f01010f03fc75793f91fcd00be780981b01fe3aba011cf43005e000c02f806b00d238e47ec8fa5004652147ca828727925ae47f994530926021c4229272805f00bc7ca930d9fce0a1c25886aa810f353c99f8fb908524b3a017cf43005e4c447d2402f805e3f649ef8fe6805f51ec71c802f1fce4fe47579487010e124c7f9408784be0144043802b0f6a4014986800512a9521e0d38ff2a90b51ec71c825f004a019c0358f671fb257e47f9547b80be0a4c9d554758eae4032a33d3692011514e033806b14591e6628a8798a88f0e8438794530ee1510620697d28f03196c32c8780a8530ebc3a0532f804e4cbaa13c0270932509aa0bc4992851503e00380030321343eae391e51a1d24ae2f3892a92e704b44b94d7b892635ea1c9c393300d3ba62f795068437086c7744ba5806e2e9282fc60720bd18be20e862e925f17bc4974d0d880e34329f8c29306d920b632c882ca7cf17f4bfe420d8cae0832358c65b1e4913ae27586b08da31b44a434d5980b635626b6c05b1ad9359602d8d649ae3016c6b84d6980b635a26bac05b1ae935de02d8d76a77b0e549de5193ae32464a208c411296d4f962ca95a6a7b71004a9e53d1ab9a5b1a6f3c4051bcd4eb61f096f28ee30fbc3b853a1877e525a967c05b27b5) (ReplayFast.packedGroup 6 0x16542d688fc9ae31a2c1a74d6f88761104a4e871324cd35b63888ff09abb244ca03449f887610f424f427f86a209fa6adc741004535467e08feb25ee3f4268cc03b00ca0262684c5ad0b4223ac0f6895284ff1d0413f4c918e8208044db4879888210f43988879299123663c888631a29213e21d843f0d86213c9ec450d88b22364384962130221ae46cc92448a17244c439856c89ff143468484ff0a16459c4b089278c0a30fa285cd0922ce142a27fc92703920fe464884fe99c317b421d844128ee1c3493344ff99c218143968c3f09fe2742670c5ed0392459c220843f19c2254ca6e947699c3459c220843f2582255c3de873111c21e2a493d1671a3217a42f289271216253c6708952924f19ec302872d124d346668c8d4f9226217c68a4d19878634644648d4d90ba345268cd1671a32242c8f0947f128e47144a94d198cf61814396947f124d345621e843f0a1113fe21d843f09fd342689986b9087a10fc284885d1ab514368b385150a1617cc3ca91330d7233d4286894e99eb1e542f98dc08a1b14340e48cf48a1b143421d843d087e22c405b8d0909b914368b38dc11215142e220843d087e142c4a789db0cf6248c28481c90bda5092285c43b087a10fc68990950a1a03842f580c309b6214442e850a9a2710ec21e843f12c217a436184d91a134a84284450d887610f421f867b212a24dc07085e90d86143495084d88ae3110421e87310ae1341e9fa84da99eb110421f85eb01864fda4bdc1cb088210fc2c7911912f533a6220843d0e6e15c23f8c1cb088210fc3f8497b90e625ea2a1c43b088210fc2f2870d0a85338640d8c3f0b8e14548e284592a6647fc9964a59a9c6296446f4cc78876110421f85e90f922144661c6c309b13246220843f0bca1f24b354c3f8be2481a3f8c7f103f129a62f685e9124520c60e58441087e20c452cc7ad087a10fc073850a93e31b0cafe49d3839621f44f044ff8d8613fa4bfc97f122126360e58909888210f421f87a1121121f62f2887c92ff44d446e94e890fb10ec220843f0e1a51b443e497b888210f40b1856c921321cc48449778c0e52ea4b2c07f073a06ca2a2c3fb24e115062a085b10a89257e32b8499265d0b1616283368e331c6418949598e121d924aac615112e56da4a1d09f1d22098c835493f860a342249dcbab0d8e2dea49ac0190b66373a48ccde323ca4f3248bc5e90c25244e21f84410f4124462d889098e6215aa46cc5f72c6245e408f88d32da24dc244dc6cd0625224e9f88e2e91131bcc8e594e28cf3097433c484b807a547c0a942ef80660bba422c8a910161f0c34d807f2b6e0e8ca6082b304e120fe6bc859f13a520f62068db6906b1b1cc024833814e30fa3ffc01d02a2055c0648f208fe710240f747cd87b246ba3dccfd50ac23fba3dbd1cd0f211ed63da87b7140604b453447b7824a04a457347b5959e29640938c3a8013002476547a780123b7a37cc0091cd51ba60048e748db7002477c46bf80124092353c0091ae519ee00490ae801700240054675801233d2327c0091bcd19160048dcc829300240a44643801236a231fc0091b4518e60048d928c6300246c845338012361222dc0092be906160048184889f00246ae4443801234621bfc0091a250d560048d1486a7002444943178012341a0adc00902b50c4e0048644803b002400e42ef998e195c9e142e98b76081a16bc5df0b4e27d2145c5f5257d09fe39a802284eb1cfc0114255a3b60954831825f1d15095613682611ca5094e14d913e8447392482b902d04be398a10cc25d20d5085e84f905704c240b210ac9192d6a407c1339042841f10642ef8f5884031ccc01141c78e62008a00bd47329d100461ca94a280130044484863f0c72085c00b89f1001225dc0e3898d05fe107c8b3895f03a61b94acc893507fe086410091a8838f0ff417c820e8013242400882fd05f6083c21983ff0011005e0088909002e071c0e883ff0bea083c17d841f05f225dc8d496150d4e1724903420f8c7e18e4373891126c5071e0088909038e354c6aa800907fa0bf412a91a8801324d40048017131a035c22141c78c7e18e421a8433085a4d9c0e382fb04fd071e31c8631042e08544bb86a50d36093c12e8f8e81eb1a6417b4011921200441fe83ff07f610cc21786310c7e1b6c10a90070d8a244c93b897e8023242431f86390c6209d400880f5038e46a4373820f0db6088cb53893e844717249ae420f84ea071c8d485c901ea004400b82fd2bae083a10cc4350445083e49d820f086a094a0e3c011121218fc31881d3043234fc0e386db05fa24ea10cc6430c6218fc07a863903a65da400882750d8a24fc17e8219086a489c674421983a6083c49d40f58022242431f863105f21b6c07a81d3251e34fa07ac9090c6218fc17c86db002209d410b91a90b9203d410c828b0d8a24fca6882f104010a2e6b68d8b04ba368210cc5c905f20bec49d896529a21b141788dfa81eb2424318863f05f21b6c17d843504a637fc362896480230a2c13a81f30022005c07a82170432498a145c2750c7e18e413fc6e726c509d632186310c7e108431c841f2ed22564216890904aa0bf436d8275127e1b1488f427584ea55fc4bd427581ca3cc212ac6430c72107c20e8959085a250c48b42538c7218c410b8d951aee09843528df88447)))) (q (q (ReplayFast.packedGroup 6 0x16e6022932529be510227dc5b9136e13ea289c513133513fe3d6899689f70f0c4f484fb09fe1f4c48183a110a91f4e8e183c3014e278c21d956b023e1f4c2a08d4d10cd1f4e1e189ab0e22278a27fc3c319f513ee1e184ff12b6072c21d87d31206470c3ec89f30f363f047d784fb086a54423ecc3c310fa278a3e9c3c309fe256c3ec89e30fa604a442a47d9a5160f0c08f84ff12b6106c1e194352d921fac4cd848705f6598c4b847d3878610ec3e980a7093e26aa3e9c3c310ce21bc8a187d90366490403f899b05f625c227fc3c30c0e21ac08f88371bea10844f984ff1206081c4f1815d10e61f4c0d74873887611042f2853c90db13eca20486b87861a9c4f1956b13e617946b78855814e26aa41bc6070e1610843cd956b0f7b002410346a78c0e13fa2dcc9b7125a236468a87ad0836237c2dc4513a606218c28945b98b72242cad98733123516e63c78d87082a242cad9891a8b170f0c2ef85e913b115c61e1857113c6178c4ec45718bb617744e84469839611a22b6c4270a66080a2b5c5df131d14ee21083ff03a2544440692f5260e0bfc1f581130a65142e398887489ff0ffc21086a689b310343008e091a4e011466484710cc65102250c643197d0ba621082e926f1127e0948d928787128421d84410786127c0e485e708d2219c26c84ff0b16142c2b8853d0a76057439b811f025a1c24c11894913ca251a27fc91310e6128427f894b304605742858ce90b1e26c4a4a88f689b30f0c250849f0bce072448987e908d21f6c3de84ff083633fc26c88f72392535c4d8952b1341136624f83c30942179c0e4858b1211127e1e184a109fe16e424f891f0b16263427f891f087e242c488909510ee03843d69652893f13642f885b907861ef425084ff0876110433d9379023e15b44a5858b0ad614f4475849f10d915b62dc883089b316e41e187bd094213fc26c856d106e26fc491858b0bea19ec2b5894f12f623e241bc5b90786128427f843b0882331c0e5883710a22154438886b122217d433d93791296047c2c5853c9223128427f8441087a247c485858b264e608a41bc43b087e330a2b6c43b087e276c49b94430cf602dc4b084db039611a442844d98786128429884ff0876110421f91330d72414426c858b137e3494a3144d981421c2489986b9094210ec220843d087e14ec433886d10e211a442b856d039613640ae9823129d16e61e18837087a10fc2dc88770f5a142241bc4a10bca178c3de84ff0b16188c4e6891f2a4a26fa2dcc3c3087a24421e1c7bd09420f0c2dc892d106e178c2f289d513da21e6a928622906f0f0c33d883112ad1ef625083c309fe1e544a088370f7a271a41bc9410f2a128427f8879123e24dc2c585e5106d21e625085e710f1250633d896d1282128429883c309fe271c4ab85a113a525b625089410bca21e24a0c795078613fc53489ec90f3163441bc909079221e22b5c4a10876110421e937907fe047ca1e853d10ce21c4234856b03961cdc4a447bd925a33844f64571888210f46ae44a1878613fc21d87bd0ae2271c4f091c3238a23f46b989a7074225044f6870f094225b417e8699288e261a250c43b087a021434e84a1106e1d924a0d4430f2a44cc98490ca8ae31ef42b884ff1a0e270c4a089529a0f13fc8e191c51a0e34242ca8441087a1cc46c2856b083621c4475894711720e84aa44d0992965a7c47b4d07a88613fc21d8a690f2a44cc9848fcc94d327344a089608f7b15c43de83c309fe247c496890b1283106c6c245718f7a0f0c84a98230cf603840ae892d0ae221dc3d683c3125a13fc48f843f2ca521d61d087608f7b13fc2dc87bd128229a443a49418392110421f85ed12121e842ca88db128129a62dc8731078613fc53495591ab5324634c875c94d326dc2ca859911ed26de3988441087a15ac486d13511ba1e2a43ac5b9039213fc21e89cd12c216544bf89088f7b16e40e4982302ba21d42f6909501c2181427f8441087e36549f289cc8b730f0c52c89570b72525464845b9878629644ab890d13da23f411789a70bda0724220843f0f421ef42dc88db11a61f948b091792e5e26dc384811f13c92506a74894a90eb110421f88750ae123060e48469888211a2427c79519a911a621f87c887870f0c33d86031b2a11a452c8d12878711a426886031a12230423486031b2a1344684843b088210fc49b8d99109e13641e193f4918310ec220843f0392341a276c4c9062511a6460860309fe10ec7fa8fcd0c3e549c31184ed08d248a44e886671e8a14dc80748c18f2a180c4608a6919fa1a644a085ad1aa2241c6d1cdf522ce25826a8cd5111ce36866fa9167121535460e485ed1a9d29a6460879509fe26fc4ed892314d21a644a084ff137e16842d689d11b42364420d87f111b605746c3872f1b1d250621d843d1aa12306301867b14b225044a74837906e2302683c0c31a0d36864a78df511f1366635c86c3226624da670c5a119c136562f987950c3d34262ec861f14d31e5453489370bd6276a4a0c5f10c3a187c33d8cfd103610ec4a0879528860ffc4b084f109ea342436290c48a17110421e850a9b271c442a04cfd8be233f430e4d91a28e1f74b97930522f1363e30192d49b1b113c00e84650aa935de3f48d769b170d942eb449f909a127a6c2c59510f135de3be88ea9ae7) (q (ReplayFast.packedGroup 6 0x83c27989071213459c5494907841e17c430290953046038489c8ab905f20ff4033842103a62b1caeb9645271602c405795cd0d724a44282805b05fa151448244f395e21b0c4838a9312122bc455c86df01ba13ca484d6c905f22b1a483d09501c21314a59948310be0ef4a7c48f98d8648ec37883c1077a4542286c5150a191f1e04086990f8d23ce8968cda916b23cc10788f922ce206ca2180b716461b148ee86f1078e22d445349038962154a47cd16711f123f60d08f6891f701fc34d8e3091f3083ca2180b716be215e36185e928f2214442b913d11a227ac3c848f38cf6083a460c70d294514e62f692f0841f083c67d443b887631aa27fc7271fe1111e27f9722841f23cc460844711e62304107853907fe1e5c17c82fb2e9e38ec03f982716f514e617c98270bbe2ae4bcb82bd045e56e44468bd50a722f8247bcb83044e4a4c06586430ad9128eacc8bf68897112c0408699094523ce46085df304e239c3098891115200648cf82fd170d23ae1178c4491d3184c44687dd00322b1cae38c0491cf00645e348c194fe24d461588e705f20af417d8bff11222ee43e188c091cf0be4431420f841e33ea46ccc8f014e31445fe882310fb0bec5db4873886a3e1a109c87d1851083e107821314fe111ec1382f91489084e10782f9041e084c439844717fe0bec5dc88c129ca1efa460d5b7273e02dc5c18c8490e70be4223886395fe56645ff48618b56567a109c20f16da0be442a420f90c6083c430881b106223046eb888b228644f4920977710e6361c60e815d0e5e084c22283f31809083e5b6820f1665218e46c883110ee177cb648ac73026184c397888b111a450c3ee977710e64bc40ae886291b32a4c5b685ed10e908ce1d3823291831614529487dad922daa43bd6c914a521d600c8b3290e749049218c0e90c71114602486190622154c1396c9178d2156c138b2290632db4b648c2a85b3106c0e5924101ca0a6ca46872f05b11fc63998b4c8fb316ac3e9c5df13e91f3e37590908f930bac1c547bd860a5d92353c30519bd179eaa7825100da4dda2c5c69b2a860e7caa24571aeaa00722a1c4452fca18ba289c42721ea081c0b5853289f755ac004879a88d3100c114830526991106bca88d2887f451c3b8443d9c0651fa119c3fb060a360c0f6412f84665154097412baeee04acbad443b8e8208021e1c3db2ccd04ae09c870f00aa08bc8cb963111a60434095913102d2336c9a087ce83db1fa446d8d872eee1cbc0ae844482eb1174ad7413982ea04e42f08441087e570c6794175878607b44f18139087617ac4ec81751206029c4d583f1024a0e8468a88d910be21843d683c51042121c46f83252d6e48f438489c92e7627a20bac3c3087a27a46fa8174887b1cc468a88630f1510ee09c81c91a9d07b61e181390bce07b43ed94d710a907b64608138829704941d0918e8273052c1e1813902eb29644ad413982960f0c21d89f3126213ec09c89e30b4a163448189e92ad605d4303813d026210f209cc3c3029624c421d89f3081a13ec0f689030b3216b44f48139139110ee0a583c3126213ec28989030b4a16644f189e908761a9c4ad443b82960f0c289893107fe0f0c0a5893109f6240c2d289e30bf6471494981ef135610ec2c58469298d10ee1e1814b126213ec48185a513c6471421d451382960f0c49884fb088210fc8e189e30b1a27a46fa895b0396150c88c811f11b64de48b08d870b7a16eca6689ba89b702dc08f8d2689b3108430387bd0e1510f621e820488770f0c0a589031262034406a89892b6a10ec17d899a887b0f0c21e843f01c214cc289443b878626244d5843d12e24acc03f821f1f120194711420b8c0e0614105414b829613ec2c8892d1b42052c27d85ab11cd052e27d87d90fa613ec3ec84db09f6052c3ec887309b2176c2b887c9087610f4ab5879b0262034423d8fbd09e23f3a3e4c5a71385136627d814b0fb221cc26c85b9087610f4ab5879b2b8a04c43e495a9015200740358fbc8f9320c43e444d989f6052c3ec8873081a180421d843d0f3655bc26c87f10f92337429588e91f791fc60e5841b0fe2244c0ae88db2d4a160a26cd56b026257143cd843b08f6007406880a909b256a43e480e71de121ce4f3859f0b12241c6d189ec90df19fc436c7eb0d4916e620685b91aae21b4693486782f2219a435c08b10cf1e6c068c0cb01a200723f5c65b0cb251023ecc14b09f61f642d591c3120d1f66a8684fb0b56169c0a587d911ee29644758139827255aa3ecc7d90b561644a8688fc8fb316444f647d38b561f623e4c59d12a5136e2c887c8829713ec0a5859109b51f262ce89e089b7177c220843f09b61f4c3e4888b1bad1f4e5c1843b1a4a13c469844db8bbe10ec220843d087e275448b888b111a1f244298d2b1a4a1f4c69884db11fa129405b91c3245260aa3e9c43b1a4a10f469585a9138e1294698414b8296177c3e981ed257a0fb43848de10ee51f4e27d859d0296177c220843f1bea254c0e5841b0fe21f243d0815d1192236c8f0878f22c2268c39784451369052e27d85ab0fa504e630385250272052c3f5937b030a007423d89768fd7181c29285fb03a208141048eb5030a0f7499b47d98b3a23ea3e9c7d32b6623cc2ef8dc48fa7177c220843f11d6072c3d08d7689f713ec30a8d4d1115) (ReplayFast.packedGroup 6 0x26ae38887648fa31f445fe49a7a3c64e8226ecd0b09b9268e71f8ff4934316745fb499b926a2b1a4cbd161186526362ed85dd18f9262650f94d914a5235e6f186150b5629c23e8d5b518511b06067801c84431b0411082b882d31a6ca6088d70ebd00060b487d1000120d62ee8834930f1c440949338922f031436382ba917b1c0408c852e8e8717842ee8af08dab1b5436783128e070c0c1ca96dc887b1ccc5ce4349a49a1c0c3a1423f884e0a8420484f3006215b4299863f2e6a0822018c16b026200c2107c43d069208fc5ff820f117a2bfc06089171dd62db248bc605292a31b420a967723ba1a643638c79187e321245ec349087a08fc5ff820f2ae2314c8e1867b07fe322c5b6955f18560bec5dc978b0e4e087c1cf87112056218e21a9048887b0d241b1cc8f047e218c1a4820f047e2ffc64795b51856470c64585db0c26222c8a183630efa2db21b1d1c31916176c4a98835190908fe17c8349041e10f4615823f2d922db211fd823292a0bf40ae8c6d17724b64399823f07320d8c46e482787e20782313c59d1ad910f617c8349191e10f440d8aff0bc20064615443d85f20d24642844718550d2621e88270c4e245c20f820f05f60d2445e9551130d22f62198435130e051c45e434985f60d244c3d16716462c444118b4092f718b49b6434985f6083c1fd83b5069125c62f886170a2a362a1a4c3490e1245e446991312e5e047c45ec1c52cfa0c144b84349917a234c898972f023e53841a48971860e07040e2896d80c206524adc03b038910f621e8827041e189c17c841f198252548df894b0045245e17c8827904e20c607c86eb126e3bf2413c43d1062189c1078605292a209c67e91bf274e2f8245ed477230e2fda413c20f087a20c43028c3f06ca608c0ae9495212a108431383fd05fa25b441394950c0a074c2f895d7016202bc45e85d6904f245c8bc88c911a2209c454895b181e301449691ba92b7467c4ad496d85fa181461f85f1212a10841da896d22ee5af4b30496d87fa10840e995d7016202bc4b0d3ad07d5256e5d88b9d298651da4abc0dd1217247475848318c4e242c21e8421041e3304a4a89570dbe20c4802938b1259255e21e820f0c4e4254070949507f20bf44ab923b183a317c494823f2d99255e5c388f91755242e1fc89572d92242a4abd23b16bd189e21e820f0c4e25b44ab895b1526039c4b0495ba38655c4a21881b016e245c4b88b2329ce256a4b8c6c5255a0f1c8ee49578c4e255c4b88af092ef0bec553497185f20bec55c8aa707ee4eda4abc43d0c4e083c4b685f52ae20ffc4ab82f92c25255e17d91c30e4e245c17c895701ce1b7c7998f2b086a0dd449d839f1e1925b633d909501c2258689c82f91571189e21e820f12da2584563930311be22a4ada8ab905fa189a4b0c961041d25b633d9095292a2b1c0708adf2f724b6446e88df1052454c2088253154e0bf455c4961a38655c439395712386245c07c89370dd63cb24abcb5f0d922c8a491c1450381245e387870d1895241e2b685c502624dca46cc3ff22e6248cad5485587720bfa3bac0d11705128e1dc8296887b245c21e82f911b110f617c88550bbe083c483861312ae566444683f90fba451c3b98775087a478466d972f0e121ae42518bd5016e047c1da82fb1d3d215617c896112da2e0c05b85df10aa184c44887c324f125b617c890692c3083c4a9890692b72fdca4e8bd492af609c55c49538bfe2e0cb239379019604c431f856c920f1464483494f93de184a4a5c73317c125263a097b90045251e34d839f0ec925064828504926f039c0748b32926309bc72b42c7857e0b1c1f5492d8e666132494c73318bd248e2dd9612923f0fdc21e491d923a03140618ab8923b2fc40608af0922f1e5cb4e49078dbe3f84418c6c30d8a2fc23e3c5191235188657e8019158d13ce09e80cf3055083e279820f120e188448b909501c229fc3e38c790a2a0bc47f1462189e620c4107890709e629fc84a80e10c0a17c448e86210a2a1f1c63c491da12a03843e382f712371bac7f1490789e6241c48bd16716d9244e06e86df1251241e2798c85041e19ec84a8aff01c217ac4668bff088e0be4615489f8ed248c2313d19f154d04e644f8626814b04e4052479f82721e7a000c13900011e9609c87a48c4f04e431348eb8272457a3cec1390f3921de1828c9489e7083c279887711d6241c50482f9237e2912483c67b143e206cabf8a4491d713cc53885e90d8623ac50480c328fa57f2475c4f3041e29c445ad443016e215a43bc4f3041e294c47588b510ee287a45ac8b51412181420c8907257629dca3b96551191241e53586990f6d23ae5298a71116a28244758a1f212a038447c48eb8186536245ac44714e2206cada8a4489e722d4279450da6b20632279c20f11d613cc483850c922316b434c8762920f241c8df82f922ce2c8a483c605187e425407091bf05f21f1c5f4450d91d613cc107890701f21bac489850d123a2442489c6eb123a2ccc5ab80e90f8d244640b8b64920f074c3028421212a608c07095d7000a02bcae686eb1a8e15149588f3f024a049c62592bb0f8e30f2475c4f311d658948df82f917e123ae279820f12165b2448381d30c0a108484a98232c8a1bacaeb8d471d5602bcae680c30a8a23aa485d6251839241eb128b5e89e7))) (q (ReplayFast.packedGroup 6 0x14b43f99129019e055a3f1c0652c151f56267863b0c661cfa3e8c3db2e3234420bfc607084e0824103817f0a651eee2ed85dd16b9104639984108c6f167431b47a982de007231bc5dd0e1a1b0c3d4925c882f1c4400840ed882e03b4a44462182de04c40e045b99a220faa29dc01d0f4e55e2283c0c9016a16fc3f9443ba2aa4c0a168c2f905a2182c109820f19aa146440642d185f210843058213041e3354018874308021884168843b2aa250f429d8612887700c43058213041e33543a186210b72220430587430a0e184c00c888d14a6308c3ee892a842700c410787950f7618dc5fe8afd01821f545fe80a718a210ec1d787d104260bec5db869b043e0e7c7d88f872c2e3a8a3e8c3af014e3144ad587d105e20bec3f18bb68fab083c3ca86370f762ff40188afd01820fd453e80a718a204940ed87e10f861f44adb887c8c6f1eec018863710e6178400c95990c261f545e348739292266c17d8aa712120ebcbb295ab060a0bc456a87e3873e3ed231bc0310f7618dc2f09599148a239c15e87d5912222a48cf82fb16f518de55c8a090c6e0af4448884512ed1eee17c820f0f2a00c43dd8c2908320bf4b928bb68f771eec3ea82fd0fc617841d786131116224489e88a90dd61e2cb4d8fb48fc72b1c55387c58f8a4c0a3eac7410faa2b7c56397b922c2237446f882922a60bf42088aa68f7710043f1841d0b720e9c3dd45b98b7218da3ddc6370bc20c1443987bb10e921ce2f0876728660afc47f811f0c2622343ee81df077a3d6231bcac70c6e28223f1c74112921f562f08023003224b23ddc37f0c2516e62f088e90032294a29dc88b111a44f43ee93cd132d141e64187430c42030c168c019183900c610782d10a7600c488886012aae470c8bf850722465072283c401287a180445880b70f7513ae0bb94fd2f1a0c3439e852f2b6213aca2042d1841e00c429d91c30c0245fc45887950a0e16e420e83af10e60becae282d12ad604c405b88d90fc603443ea8c51176e22b45fe47e382ee53f4bc6824907be0c34397934f0fc60bd23ead56b023e2634309888d1122214c43487c3021601d43ea8963256a092c43647d5931a2e4c5d8893b0b3a1c443ea48d996222c8c4568b4090e714ec2dc83af083a083c30088b12b8a45fc28382d10f2a55ac098811f016e470c01882ff11b2034443948d9811205dc123838507160a5c186896e90e7084c439898d29b2239c3098c05183a308c446889130261b1c38888a922b25412439c8750bb62d922dcc507041e180429d88b1016e45fc018840111b2107c2dc8872917f0e5434d978e8b7318048bf88b1016e2364ae282d1086a1d04011956b0262180445880d108020bec8bf91c303a21d9c45f95b119a2485421e869b12c606d443580650b7245c47e9824f1f423e3c7e18feb19263d8a45fd44109ea3eb43a68fe490e755ac30081d10ece1faeb0a80ab00570fac668942b288218b40154507841e14ecab581312b8a1804458917f238600c40e8876701920074439841d075e0be417e81772c9e0b3c16682c92b6222fc37f89df0e7a1fac1c58063256a141a439c20f0c0222c405b80310f770be446c453b90e614ec3dd820f08023844b6083bb05fe1804aab91110cc222c40e88767224620f4b0a92f9015650e2439c20f0f7614ec01884010fda0bec3a0802312961d0401187f12abe24b23ddc53b041e55ac3ca89890f7629f45db8bfd0746029ca25887318a11eee01889890a76459c3dd49bf873e21ce10f887293130bec10787950c0222c405b8031042626248b38b330c6f18dc15e48d98e82008c3f894d9125914ee10792f505fa083c30088b100621e5417c853b042513ae27596f891af003c00181568203490407281008a7702dc283853b01aa1eeca6c8a530b56255229dc8d70a762244a6c87c32b6e294a406c93701f23c5a3eacbab16f62ec406296be8f77287c5918b11057a211444846798faa259229dcb5f0bba21d2283cb112d922e1a1bfd66711150b46ac082d12881044e71f8c8914f900c610786010842571445884011376044c018837f12a6032c068863f297e0bfa1bfc20f022619ec3009379137622c441e97790a3223649bb87411e3e141a089c20f0ece180421093792b8a22c420089bf0196044c8e2837f0cf2203421b853b198919e608991c5041e57144dd89bf08024f9c11d86011162032c9bc837f252619e421a8fad123614cc2b682fb2b42018403687411fce258c7ce8359173919e608991c5041e57144dd89bf08024f9c11d86011162032c9bc837f252613443b384210cf6074428d84f509e2510438a86790a6615b4ad0806100de01b43a08cd1097a008c6c0869f0776258c21e46798912012c3758f931f8e3fbc21a82ff259a00cc7da825b011a210c71a87bb2ba5044e1078601116226fc065867b09a24de4ae2811302ae029c71f8fdd0a3613d42788489203219e2089c20f0c0222c49bc842103a210043b3800f0222044c9bb93152e2119e633d8601116202dc053864f2cb638fc0258faf2b263f047c680e1259a4ddcad0883b00da1d048b48f9f0cf2008a4dfc9bb041e1d9c3008421116219ec0e88401107a585428c937701564f4404383eb0a8a0da448d82fb25725e2c4b18bb7146624ec2d58db8937719ec40d89b78a320be448d49b58a2a116425d49b18b42) (q (ReplayFast.packedGroup 6 0x30ae8e28a5097fb169c2d58a1893db27b426742318e42053c1184be98d861b1c5244be18d861b1c5934b858276053c00e4afda9c62a1a4cec3a113391f1e30587c693e7106450949ed8d6a0faa0a5c3f1029527562c49828893f169424f486782de219a2a2c41d0a8909fe2af827e8f3311643cc42d1803e0b424d2c4a91a31261602f9386922b176c7ae44398b1210e2476c19711d920368b08a3c8557133415545b98476010c01f8d268ab71c7c2ad45859f0e38047d445378d0215f2229d0932205114621a8afc84b310744e540d382aa3d12066c03b08e102760aa8f4080af2e742aa8096805b177400c4021ae5a16e200fc2f913aa0bf401089ed19aa027406980f9003e206c048808b019a4f2c0b78057122a00b409a8fe90e4e4fc4356402d8a5a01d4ba5802d2f56184c393953b11221f0c08580b704b212b49f8857f042e16ec2e388ac84b33d3c87b908b1efe43fc18e85371861015e0dd8fe92e964fc49eb8584803f034c07c809d13aa0bf44f680210abe06c400f8fe91f764fc4b17401f89121344214881b1fd23c0c25684b327e23f6c7e68fff00ae192c3398477108e47a422884530a62269400f982c81a7027417e8df526921c2a04ec9d509120bf401089ed07fa02746fa80f904b207940e182c9059e034c40649159bea27ca12cc4d1055e0ebc7f481e523ea0b242788914813b275417e802113da335404e80f904b227cc71d81e51f7609a41648f9684b33354214881b1aa607946aa80d3059a221cba597ab04b23fd204ec9d509120bf401089ed09a20ff430584210e163fa421b84210c0e074c1fe82af2c8a355410395b32a9e02741dd94b9259e488c48ac91513092756305851b13a92a6e1b895c093df2f842c149ed8c1614644eac0211fd125de63e86a4913f107444f4899837206dc02487a880430be4010450584962fa2128c71116d100861288df517fa008417e860b0f2e27bc6fa80f90a3214148d084351132070c0e084ad011650242c193a3049d226628c817b02f205bc8fa80cd012230aa2c2ccf10c261614446859d228e3bdc0748a9a86a7113c0e242598b562e12128c02117fa0bf43058435085a27b412c80f92692181cb8c95b304a230ac3cb42598a3210b421a870b18d61bac3cb86d112ee4f7412c835300c64e8c2c14353a342160c346931d06a509669ee86d713aa0964069845d2cd24c6444c49778a32468461584b712ee093c00180612e3a4f52635c4350f2e47d428c86d7185612cc25684b72dea093c164966927362262615c5190bfa468436b89632dc60b242a6918d263a4c6a4f6c0210c16146440d83a5085a10d417e8c6b01c203e445096f103a6181caeb80b1244228cc0a9861510ea222c89e8193185525de25b976f049d224e7d78f9f13da098c44945058bfa468436b84ab09624c74b38931b0b0614140b78976970b1674bd087b114a12a6e54d8b8b28ee2e12518c9f9146e51dc5184c85ab722e6a641c525195128ce2d5979c80430bf451980f90c0e10846fa93492c8a081cad9954f086a29647168fad1d4a3e740108fdd0abe06aca1b87531f9e15ec0114c7d88f219fc2c14a3385fa28cc63e4c458b764b6a519c4351f5a28cc7f19369188928ce77a8e2d059228ca63ec2fd18d71c2c4f7c9ef181e206c6354c6d8b7a16ec2bf4c6b8bba459c58641dda5da077262fc4bf097619749304c4595fa508c619cf9d2eda3eb2615d303144d2dd63168b74981f17845ffd16715052ff6305851b12352fa639d838a97c314ac39f4bb98a4a15545ce809897631a2c9914bab854602d22aac03b006e15525cec06100ca52ea5c3c31708f21a7c25e46d58bf21b543c486b7062d2db639c83128e0f14ac3834b6ba40a51641c547078e721c1a5afc7f50aad19e6963917b16bd16061f586792e5a16025afd51f03152d360e28cc90979250e7c589431cb2097c826494384d26052127c24f12860994b6949439f1e09747d0421980765f9a10bc21704320994135901e90fb250c43e8e6304ce415a57fcf8b15fe09ac12e905c95ff4204130904c843308648214afd9fbe3eb41328f9c95ab064c70a8e27035238ba53bcfaf1c5e098c7cf4a6b8c524e72534c5d10cf129667d68e2d04c63e72519c2691f1527ce67889efabde27a24f6cfeb04ca3e7a3fcc1d50ff127ae2ef85dd14e927a600c8b0493cf0184b8a40cf8a4a033a33cc5cf1a3e0faa283c2a30a0d0afe02d83fd057e504a307c1290b3e19e430749e3893a125c73348cb8bc258fc2cf959a8687232c1a191fc93c317e48c849df8a323f724edc4b9007612fa4ecc5bd27d127560c481810199274e96380de93a31a2c33f84be939b04ecba449c98a4a15f403792d488af115c7cb49c78d02160a4e1c5fd0c89266ea6b87dd111a54724cbce0328ed2636b9d8dbf2e9526266f0956292ef034c06641ff854207fa4b7c461097920360b781790f523444b6c40cd901a033400e49499dee250607f8ea69277019c9044585970a2c3c2c28bb48d9f1b3ca009440926302c426749098312060400e48ff88f612f2474c0e7166d239e2de93d291b318a433f847109790d4e1a984bc901b203400e48ada98a250244bd6b9120a12f243ec931128521d685c86148a7f1c3429f48738c2a225c085480d9a224b923f9c0c90f5305e43d446c181921b02067c4090b7a) (ReplayFast.packedGroup 6 0x1284755d6fd26ed3a961cc94d49d3f3a7c524959f14193a7e74f8997237e290a74fc44113f50736b8181cc9d1702bc00e4e7da792258a42cc86510b244dc3064e75873653ba735d1c51345399626c87c69cc710841d397a72b4113662ff937909b207ba4b5c59112d50f2662483c914bd396640d8bd2925b1d0449680229caf16ac2c88a529ca716ac2c88a089c9316ac94a44e78bfa139a71cc5910b3a2bda273c71f2eea149427391f09c2b2b2cacc8bca9c135fe4a80888a9c0b07347fa4e03823e54a22d4c5a90c2937fe3878761117222ec43891472eb136368b597472d1514062fb8d8c86535274389812d06510c8e0b6832289db1404917846309d937e68228435204d379e4f18e7a9bcb001c00181949bc337846f2826b04ba418a6f2d03b04ca406a6f0d097204e09848294dd59baa3784132826f1ca5378683182631d15278e4f18c1c9baf3fb471981a71e7903f60338f2701f9375684b8e5f04ce414a6e6cf391e6a068470a4dbf9cfa57542488e709b6f01142364da980de06323c3cb250f0e2d0a6d3c11124d9369665283849aa3065c6a84da383860cfc0df4da180da070a412c8251361366614d9156856f101c15b4d359a6a4e3236ec3a7060a5ef435295f10cfe18ba0e4c1c90db9364e8238435205126ae2d289aa9b0b106cab64d77a77a1e3a6b9d5af00de12ea6b7c3a301471a6c0514d6d8e825a340114d5d877e46626a8c599022525ce38f973a8f0f087c589412192e6536c6a8400182420002221c2a90496110a2dcc40d0c0254642dc41fdac9a1e1c0fe4d578e6251c4b704cdf884a337a208c41125b1354e3bc963487870f7c1e14d5187e244ba199c3f128c21c441994d4f8e6a59342c6887129f5353609981430039351e300917f2a1a5444a0e91109a6303a40738a1293e7106c4f94d2b8e6255d4a844be98fda0bfa539c3f907ee27ea47ac41b11e914fe28f853e91eb23d4a644a4d81c2520a517d4e90e62165446e87ab1921104646f915311ba20a42084a058e62294a4cfc5ef0aad23c61e982a72c2922d6ad98a4c84af095c45a88f105f22952478c257088e29ca45ac257014e29745398a470d8e03141f788af146a203c17d8a54901f0314363880e915f530445788f08dbb0fc49dd425784ae22d2357c6eb1df9095e12b82f90549095e12b82a58f2a5a7212bc7670be610043ca91331a6a028433086dd0d5e1acc12b80dd054a290450280c105f61a944cf8a2e854b1d9c2f984010f2a44cc69a80a10cc21b7435786b3054a095ea21969d03a2107c21b97792c26095c17a42a597d20a92661c67f038d30ae3ad8fb4983b42f487684991cf929d6be28dbb1cc9289e2608681097522d651388b50f2d289e14488b594ea289c36f88b514821b1469f8c1d2c4628142fa944307fe19ecb0a8d41143602ac21a96c91f66293c17d8a2f10460e6452d8cc314c130769df8a40916b29d451386df116a1b0c06e8ea917d3031406189fa944f289c17c8a4f08320bf4b928a2e944f29d436182f9144e2fa433d938b14252fa653a8a2705f22fa4b1288f913ee038484a4be9ac4a27f2513c2f914ea1b0c5f4938b183a234445494c105fa289a60ec6c30bd2462c3b78a4b0e1a30aa5f4cc1d2d9227f253aca751a561b7c5248be9018a34c44d98a229a6319ecb394d2b94ea0be4695410d816e510a052c10d014934ae2238a56995305746c74c1da9c646dc4f84bf18b26105439b8ca90b62339a3a1cd270e852bc62fc871f2f051d0e3e383c900622bc43a185ab0c22222c89e9303183a0be4acf8bf09a4f164c692c8ef0c2932a696f81651951272e1fd89ca9a3f0e9c9d245678f8e00c42b34d19877a334a68bc2a719850c861e583209a2b0f1c48b43c98f8e182c1e480310b26277a654c73729e90f2665485dd0b260f243084d1392ae4f6249fc11f0e3e24fa654c7c70acd255e1de94c88acf084c1688956898b32a444843c99116223489e885d098a1e2c3c885090ace0f243d04d0b86ee071a674d2df19d1342696f96e11581341e3a081c699d35b84595487580fe21d2647c79b17bb02dc93c4835affe45823e3c7c7106a007c52098272b3229d4502883722ce286a3e3c7c71a0e20d43058bdd106e33a25eec01f17ba178455a82bd112221146474bdd8c262244454888d0fba222c89e801f0f161cbc5ee95990de61a6c647c2fb15452f765ee8c8b191d341e00f87c7106a341c68b8b1f0b56609c5b1861512b20bec5864d07803e20d468b8a8f10c22c7a67fd31322de33e2095d1971192450c0954c8f991e2ad25eed32b17b933c62628415290520d641a8cf1106e007c30580dd19fe0314b2c4cff803e1f1c41a84271bc622444548cff233e0bec54c4cff9bc622443e18607018651a2679c1d306ba061c179c54505e62772678c60b19d31e5cac74ce187360fbc181812921f5324e9958a9e906b3384649801f106a2842670c5dd2bdd331e3bc8fe49927324c44688530bba331c06286c728f1331e3e3801f112222a4af68cc585f6467c5814959911e1eac44888a929821a6c1d186b912b1330e211927092b32564a204cbfa2c22c22654c8a92981325636394c0992717746ea48138d8e324c409951299271774a524441888233e2647d2f117a1322e0c384448eef0a6c3bb4c898b5616745214c7d8b5627ea635c0c52f61)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x471457897cd01ba0c14b658ef4839b182c1d284410abe0c44207842703a60fec17381cd01de03c417982e5086a0be417d8db3040e18c42e285bb0f2e224c0a784650ab5224e0708311081e38fc7ee8615112622343ee89788e1723344fc42e78c160e94220855f0622103c21381d3039a03bc07882e507f636cc2a2940e839b0c4420782fb086a4ddc188840f05f20b9c30581cd060a2bc43cb41cd8882157c188840f05f20fec17397cd03224714bf1860b29a217142e387970a061c7c35c81cd1b7118de555982715310b9e17384410abe139e71f8fdc85cf4ddc220855f1c7e182c188840f074a146c17c81d309ce15141738fee89cf3bdc9a584e70c622e0c03784f1097a4e5c7f744e7a69638bcae6940f01ae2502220c60b05a211043e38031041e084c06e891d1102044c76c44418c6e182c2738d4909ce0fec73282d10622103c305870b01c203bc078851b127e0bec430844110ea3a7a49fd74b107e295a220c8610c2a22348a387dd146227bc22095ad1af22dfa220caab08822a62465c93f119527be5da982716f1139e0e986070622103c16889ef0e1603bc07884e707f639944308fdc89cf1d9c5c284e694af04ec00e49c393861b4c18949ef8e16182c28d89730ece0fec73282d110c23fd41fd8e650622103c4308615111a1f740708cf305f625e421a889385d6224a4cbc9ef0afd264e261850e92f35edc465893f119b2334512493f927e049c642493f9196077c1fa8b7326562892465cc9313f1218664495991c9120fe29297508fcf177c2f08a0c8c7b164431e425987f60962353c731105d18de10782131102268a269d51d233e2c3a22bd1d119f1103e49a800080ab015454843c38e8629c20fdc59d164105362f085db152102f62ef85db16d102960bc8d4c80ab176c4e7400188ae08ac0a68001014a177c02a82d11a8a5fe202ac22b029a000405283b507f6177c0cb80bd0a62470cc138aad12f20fe4309888b111a450c3ee8d83060a2efc20987e700aa07ea1bfc591041d02f6c138bc5017a265c55640bda75218dc5e140a5876a0fec2ef80a5162e0b442c897f9111a223c3d580bd1662470c5438d8305fa0c1458286a7165502f64cb84d3150e4ea459740a5888246fc2ce8a8723862cc202ac055014a077a000c14d045602f4000837f0b2216741688c27238638521bfc41b07862b2c2f0959f1c120dfa1e1c3b503a245fc2e085d90c2256e444583c318250dfe1688bca800300042c8859d06fe308c686892c86ff55bc4f080292bdd0006000956f076a24b420e83051a1a0dfa000d56f13c2065c0148611111a1f7444591430abe007c20d95b919ce5d6cbbb872f00aa05742228ac1181a264c0008bbe817b2cdc05e883f166655bc54385e1076a5fe4445888d227a21c43ee8e0919d2103c1de8d0d03be2cc408f957713ca057438b8445266a5c7241fd56f150e007cacf8b16817b2cdc2c8859d1666278459840298bc2176c562400187ea5fac05e81df005200023e7c3ab02f61cec1c5868f0b0514fe34d8270829b053422bc22b22ce2ca20a6c22b02990dfe22b85e106fe184222bcac506fe60a20b0c3a72ccd05360a687430ace3c1c509414d88ae05340b0801f119505861fd87cf14a216ac43085df26260584446883f060a0e9c6c1893e829b115c52b801f05a20534a948e57149e047c308888b111a44f443494e9166e14fc5984a578f9e29442d595fb107e107418283a72cce222c30a4a519472609c52b4a4f8bbe176c613483f982633fc5df47cf966e284c67f8b168e6b32944ee43c38786151222bd167142616ac30a888d0fba115c54395ad107e2c5a22bca130b5618544ac8b0507662244454888b227a1f3cb4d878a857b1ae437842b78592115a115c935056e08ac15e8abf0bc237d44b58c048d4f1cd475242bd926a0adc1158df5180a1cc48e18439180508ae21095510c161e5c2108df5076a08ac353892c84571d9c6fa892d07f60c14a1995ab1cc608ac4508e8a856f24d415b8a4b057a2244454919f1702293c604982705fa2ef2527c935056e292c15e888b227a16ac2008a4f157e567c5de923d05a1293e49a82b714960af4445913d1cca255e91e8030856f24d415b493f9e1a2b2a15bc2b70f8e1d0c5278a53089717744b542b7856e112c4fe85e12b32184c41f8a3888970fec7328031140a294215bc44b1cae0adc465ce570c2a20fe47782d0856f112c1fd8f050c2a222c446913d0fba478c41f82b70bc256b47818bc7060a0e9ca648d83077a2f2c49f81de856f2ab47868ac722c22b2ca648ac111025dd41e383bd060a0e9c15b483f9116223489e87dd107e56b45e28bc712ae58fa41fcac508922b1a225c1d307f6112c3b38607084220fc426d639244120fe2d5801f107e1784acf86111e062f144458c8b119644f43979784907f074c1fd84d908961d9c2108ac50bb64cac56083a70a8a0d7405797a701ed112e00f84d90b56218430a888d11221f748a3884d1e1a56b441f8cdb2e5e57f48bc8bc5016e047c35c8709131a5dac2258bc09e1b11045564861979621845654a51a38a10e45284f058c62398c4964f03a6562efa780c6351e093be62d58a3a9de721644704edf89e6141c31f9376919b17844664ecb8e0a0c3a5e8c0c301822f4275ac70d15a5235e94d88d72e213abeb78981e8943) (ReplayFast.packedGroup 6 0x109c0e987672ad6180431c840d2c2a0a9c01547c982e61f24ad544499bea042422480308e3337d4018455b8b12077e2ed81df0c1910e68b98173120d077e9a1895c821337d42ad84390bc20534acc861317ee2f4c445888d07e244f43ee92df03be2f7c08f8173075e56ac0de80e100ea04222adcdf508722adc57b880b291e222c89e92df15ba05ccad587c90e5e1e2a21cc719133608ac6fa855b02e656ac3e4872f087221f4107455b829a156cacc8bd48ab705342c4959f0ab62f3243ec213080250f238cc719029a37d443e889382e60ebc2b895aa90fb1c642ed8e390c22222c89e93031a122b1a38cc5db1bd638e4224820f04261c62439c39f29591f261d787c8901756d4562471988021c623a2c41921c11c66a1e95b915bd15c6b7888a102b20702090c303072a04822b3c143012207122adc7330871103e207951c898b1b1c262860c881f600437a414d862205342074451a3862a12203c5911341053617d816108a21d143b384070e3205344f08571110105360b087452ade058422887450ece101c38c814d0ace01d42ce855b2c922b722adc59d101617842ad480b80ea59244494567829a114403a856703f65fa406087c12b590ace3e1810a829b05843a2956f029a185444887c308a201d4b90414d82c211443a28767080e1c6403a8567029a21f4308959f11222a0c545880b11520e6434d94c104e20acc439487d8ace21f238cc30507561c622adc55b2b32104c56e48938b3a2f7a43ed5b916351d1620f8161076a21f238cc7bd2cf91b8e6358e43163d11460b083b508a1156e073979a88a3159c0b0860b038607140998143112611443cb8767080e1ef43a281790e324bfc31486832c564ad2228c89302c207140a181c31c763eec22886e304de156a449c161038a45dc4668767080e1ef40b0813f0ace224a466c56702c2071409f91770c161e5c7fa86e3181e184c445913d0b3a2334acc8aa49127224c4a08c0f0c26222c89e8d870e6616745cd49418b3a2c3a3dec3050d121ef46a6493fa3de58b23a2c1950e8a01b473e4893912660a4445913d119a567c8b08a9e919b45845b948cb96f6567c5534893954a567c5bc487d8c160fecb6d455b8ab63ffa3dec1d71a2d1d1695a96e300da065497f8007279d1c7e1a0935e8e3b082415387448e2f176c4ea851f2689159e0b083b50f7a05846fa84270ae255422aec44105a105860b0831105f2103a126c1c7041d0736c138a9682c309342ae874313d607342b397f9111a451c44591430e2e472438e83050622103c21181608e3b298451e950f14cd1c5e50d8a232a1e28422b3c7430f8e29c452292e114fd15762038767049a1f1c0e68311081e0bec2ae8305074e2bc471f8d370a8a1014153872b2f02036c3cd455d8882159a273c4410e82080453143438a522732177d23710fa5b0a126c24d0a620c4427388810e2e164410785250aba1224b9d84592e963f341a18341067e3e5c177825b1c211c5e2738ff48dc7108c4e54645a4d25dfa273c60b0f2e0934188840f05f610d457883050ae2182c3cb871f0622103c17d89730a361aac84342f38bfe1b8c327424d849a38fc7fa8645074e0c140e6824d0c16182471f83fb0622103c1d2879705f6354c69b84050e565e041798b8309ca139a322c24d1c7e3fd412685718882084a221c19f14550bb617582490ae1093612682ed0bfe0744188840f083e0fec21b8d5526f25d9c19c42ed90c23fd2126c311081e0bec0e6860b074a1e5c21a85fd049a038417582f12ee60aa4a2b871d12c628cc2218615111a1f744bc943b2b25093630587970bfa10d41d28311081e0bec0e6864503a25d545c1864f016e093444984430e2d093620f83fb05da0b8c12688ca8e2f1c5c03a88728e3339f4b7147178c2a29dc4458891227a1f0c93c8cbe8c8b182c3cb85fd086a0e94188840f05f607344308443119a1c6438b82ed26aa0aa438e92b5112a1a0c322471d9afa08dc31486448e2f107c1fd8a770362054cba183df05ea4e5c8e98237049d110e2fe82fb060a5e0c38e8717127e0bb4221493f860a107c1fd862f0e7634dc6c048cd80064b1c38c88cd123b48dc97f887d8d1a160a38cc6151116450c38c887c919b29dc01c8c3327e2093a465d6110552270a449c1cd22ce5e8243ec77d141d1c6630a91e5181e232a385d7c514ea36ec6bd8d888c632614bb0455d8c16146c7f4434d80720d322adc06d0ab911062af8d0684ef09dc1a3428d80c6025a0e6c311081e0a3417881cd20150a36146844088a321f49e482228883073415bc60b2b1d0a360e6828d039a11042af8311081e0b5415b825b1c0a268c244853108b23f341778f9704e60a1c1428fa71ffe38ec97991a719990ade188840f084e0adc1014405860a0fec90a89dc856f0adc0e68311081e074c6aa918507f60e9c70842b78882157cae6940f080a14c426881cd06224d2c70284591f9a079406b82af056d10160e684410abe268a173c69f0d420c4a146c4410abe39aa118d77d04621c620e6c1cd06220bec20741cd8c160e94220855f0622103c21382e701de03c417281cd080a05246d89433281e0ba20e6c2e70622103c17581cd0c1614643a180e1086a0be4385845118660a3452c42f38c0245f4a2042e7839a11042af8311081e182c3cb83fb086a0be49bb851909ce)) (q (ReplayFast.packedGroup 6 0x38e10f8a930e62164481b942901c50c7628d8fde809b001c01391c310a601342d38615111644f4176d30305f65664543404d800e009c8e1804d2b320732026c0272386001c0a684010bf21aaca8d82ed0d320c742d3804d2b3e2a0a18ec5a710f90bb659d81df16150b6e3d3915b003908f6acc8a8a83f7442480241df8d360132036c06d2469038e10f839f2045013610f955b2085009e013804d000e459c590404da186001c01381fb000e053458c87112a3a222c447913d0f564c0c4a38b1705f62c0a013c14d004e038c003804d07fe08f416d982703be0bec61387b12a6253620efc3ff2f162ed402a81de85b7609c627423d967e02f45b483ef0d8a452a0efc9bf1f2d038e8b3804d2ad604c43cd814d0b72009c0038b3f07de038c598829b08324c0c40788df11c22d748a988a910ca034416d86f309a6022411e86930945038e59f879b016e0b5417d85f7115e1ae4a2095112b6221b4aad404d800e009c8b3804c80ab313c10f8bb4809b56645484027923e0bb40a687270872015420780270c4e176c2ce87b11fea000421a82fb0c42105c2704027829a0bb402a8439041e16242ed958d13aa22443e184570e4e103c0ef86df004e0bec61087110d8e400a013c6df13aa222c8a191c90b120ffc2ed814d2f16009c1d784c4804f275444887c3111a21a42c485db032e0c7401380c5297a0e7c5d740278912042c0838027009a038c226897502461e7a0efc58907fe17fc894811f03bd115e00082fb09c22f745c14439923e0bb40a6872700aa103c003860b168a5e7c388843907720bec59b829b09be083c310845721e5137e1f785db03be183408f888d26f2478c2ff891716c510e65a283ff2f162c5421c88630641115e28c8417ac8e2e0c065853a85db176c20b82ec889b087c7c642ed829a001c20780550b720bb43cd80b72ad6047c2ed859d0e22077c2c580312b72547426f888b227a4c0c22683b9012a0bec0e1817b16551136ab5813116122c341d7817b10d6070a176c60b0f3655ac09885db05da184c445913d0b3a604ca74872f006259c406889de85db1674ab581310f3657142ed95b92a3a2ce44458891075e44f4454820905f62c1c176871680ab176c02a84178b3a36b202ac14d000e105c2ed859d2b3a1134543959d00a911362ed859d2b3a1c44a8e888f0f56251c17d8a82882f176caf785db15121674ace42ed81a221ac176978d10de38f2207c14d081e105c393860b10b255a43cb900e882f001c2078813029a176c2ce8dad0b3a55ac08f85db16761c4430a888d10422094aa19516881f204c2ed814d0b36113439384172b1a182c207871125f5103e2ed859b0c1a22348a3952d07fe053400082fb2f161aac2ed859b0c1a22443e18b970d32103c8da9590882f0534226859b1026001c22b83ff0c161e5ca1e8f99082d115e5a2869908ad1136409844d0bb6166c30688910f86323a226c8132ad6047c0a6859b0bb6001c466860d111a1134434895d006111362ed859b2ad6047c3cd80b7089a14f44778711111e1eac43348ef961a273c17d8b2e90cf55ac098879b01a2219cadc88ef07720bec4e78c9116561cbcac448ef8d322c243ae89cf075e1cbcbc68b04919b55ac08f879b016e1134098859b0bb62cf434c89cf2b720344207860d00022ce435c888f04920ebc0bb94410f560e2c384872f1921204e2ce881291430bec555481391420534409899b000e176c6d68a8c9143176c003814d1b5a176cace887d0bb6273c34c860d150e223c3d582fb13620e7c541487dab3e2a2242cd827188121563ed88c929ae527a429d5991519209600c8b2c902756645674717960e325459e44c598c613145d044e189c2312220bcb69082e2d42270c5dd09c213145cb44df87de177436384c510261834446885310d2137c2db90a30bef2cc42c2c2fb161d148e17d8b0686430e7c10f869b2056511484d4221818a1b1c64a83210216041c110804d265d048e388852302464ce229ec711073e1a74412954289bb1c441ca8d8c863b275444688690a3e053438b853d063a0c7c2c2432189ba378a16bc14d16320b5c59342b586420ad2226c5dd089a166c92f885310d2442a224c52f2df110e65a2821f1629101e4a889d4861f2cc4a4e800084134c0c000402b83ae00aa084c5e10bba2a3a078c15903aa4a9a015c5f70bae132c280400780561c7400391c31bea0374109890a800f1c74015814d084237d41078213080210e417d810926ee081c07880ef0b8a113c2809749037e001cb3041098bee10043c28715072e50f421081d302d606dc084830f000a112420382088e3b23bca47471985f62a7a224c2e5135e0faa21cc855086d101e0b581710b8a140209ac56d026a0702084c42703a605ac31f8533281a1c7200dc591003500ae22484070e32112421c840700562f1460d86c9184d00ae203810903a605343b3956b2b8a1e6c41e840d01b656ac055842100551c6622395b517dd101e38c81092c8e10e41158449170637d406580310c7e4ddc0708407184e293c4c747198212591c3cd80cb0c7e1c649bb80e110f9101e98195b511c2101c42c487d8e621644779878a88731124084814d1bd6254c018880b2f3221f44c784490212254c0a6880b2f3237ac01885912b7231a40b98439027a0ba243ecbd318861b24627480b92a6) (q (ReplayFast.packedGroup 6 0x1854448888b0442007ca7280d105ae2c9a068c00100520bb430a888b29ca007c11e889111522234410913d061e0fbc0f880d10f220e84b7d83c504562c2a187c23d19890b5e42282fb1629088630a888b227a255a0f8c615111e121c014895509b62592084c0290b560ffc000841f00520bb42ff831d032e04249bc822702ae4a6c9bb82070b920882084c109003e37c430a888d1042222c89e802903e20fbc30a889100020b5c422858485af18544468821111644f4094879107421c44a8541f196421e4409483a10e220ef4a8541099be200a401882ed10360b5c01883ff00520bb42ff831d0002042417d81f08213065c000810905f6131458742d78052131459042b79a0e00c2115d74b2dfe5cea0b0c7d9005300a411581610c6d08f61ff88f68413459c5114161803600a411583ff041217fc0b080010c161e5c4c48a4905f607c49c28a368457206c104c2090bf600a400d83490c2622348a3888b227a1c6c0188161000208ac00c8989089908ae1e48d1314b5082638d801b0052182c3cb89a2805300a4115801b005a139a014c029003605841049167142908ae00d81610456459c50a802d0e3a00c2115c001084600a420686010ece08249bc8b832b8a032c321856d0406088617287f88413006c0b0800105f216e406881412246459c4df8a0e8283459c3a14109843e38fc7c640d185f60002014c01b02c21c6c01880290896296a014c0290e36006c27340298e3600c420686010ece0744000842300520064478883d07d64ddc025c37d038d00a638d803100360064783948f14361d0c44685dd1c120fbc8f18d148037000417c800680330be4000c0290032006c49a8001045636f43ec8aca8053012c0148001045624d400d801905da1d9c21081d31b7a2b1c303884c8053000411589350036006401481090b56184c1688939111622345628aad227a20841d0871102520fbca8587908033006c176800104560c440cb801907fe4a4c2ff88b101a200b449a892d2b4203840188593016e564a05ec3a12d6d012e693801b926a006c36a800114a600b44fe85e11b8a22d200dc04b126a02f44fe85e1003502f6025855f017a050400383fd126a182c3cb943d12590506000800707fa0bf4375855f126a08ac188860b125a45cc0b9943d075e56ac66f85c72de20f7c18682210c5208e40a086d70a0606be75581c2828314649408fad1f160b4c18d8cc6817b02f4025c00107fe157c49a822b0622182c37581411fc6146428d85ff0032206c5c18227091211649bc8531252628e433785b90196128406895871f8e3e4c71a804b2002194410f932e8283000449a860b000e470c3cf8edf2f860adc070861311221f0c3cb86ed0f35042649a80010456343c2628ac4817b001c16880011bea08ac18888931a0d00b66fa840e803310842ff83ff17064de411388d680030004168800722ce1bac49a8a130b563fba000d167000224d46938a12800300040169167028218f416b8a868003459c00c82d1000e24d40008b31162e284c2ed859f215208f4446888f13d2208424387ab02520fbc3888ce107420c9459581af0ec20c0420e83ad289100668b38109017a00640008b37080e2cc2084d167005a042400382090002284c2628b308413006498185db11c228744328cf682134684384893500022cc426989151c062a1a016c02d04121b541e1402da2ce00b4176800114262cbc48c91c3150d00b61768019005a04248e18a1a8413459c3dd86131116223489e91470412156c981830f166d156e9818b2f1662246454386011b5e156a0a0c141000d1e7e40d80068e87001c508471b8f8e007c0034637800e053452f9827147515ae2b58d0f0b2618544488abd108a0bec31b4717800e566452446dd88e615f2226c3ff06220bec0f88007149228dc2c8844c8dab0b44003466f800e2942313ca0d133629ea307c0e911d118363f3894f1419013602687cc8bef1a0c1c5459d9c82159470d8f6f04ce3daa2cdc21f1c451626ad9820e8a7b1cc4bdc41f1a566512c0f845018ac2008a270c0e91661137e896882689b301840c641eba566512c0f544d38b1224ca00dc55f0035131685485db0e224d0cac244a390da077a1e1c7c705da294c01683c28037281400d443d8e6210f2015c02b0a01115e1d587bc86530fc41944451874226aa21cc3fb0db90136337804c85e7471417943c38f8e0f0a207c3ff1cc90b1e02d82c688170ffc26c41ff83a607fa1a4c9eb04ad0cf60008c06863b065c0b0411b82363b2a176c1970e8508f62ed860e8443102c36a404d87be0d22013c68b11b1001e1108027047a470c003804d029a2c645428919163d088619e8220847b08f41108027000e013417680e3867a17840a68b1916462c741f8861301c65d2a176c22105af17844b5423d8442001c026823d05ae17842d38dac847b1224305851b004e10049f385a70d3243b492990f0825751740954221809a009c003916708a101368b3804c839b1aac18e40e39a5a2232026d599009a009c8e1800703990136acc8007004e470c0a68a89009a1224298819701c6025417688db11be23848f187c30f5a22a443282210c262a3c2d984590a121bcc239898281c7009c8e18007029a2a242fc804d025e2a0c10f81df0d360e7c7c584b101c614942a987090e364e244bb817b0479) (ReplayFast.packedGroup 6 0x5e00b867b0002005c2af8cfb01c635b2076c79b081a18040e887ea81c71e6c0b983af035d00a6000968c802f00a40718109002e470ca3580ed1661005e08480e3002e00a4a35811f2386106c03e8bc5299246dc3b840178052206c8e183f3020a005c60d410981c65b24084946b023e470c014930300fa236c21f8b208213206c014946b023e470c1f9841924760ab45ae40178e1e17a400b4105a8d603b608f807c81c7000401480d18eda33ea03ec51f0b1a32f2016c0e9255652cc37882dd233e1bccb4485112d42191c365805d10060912014d1c3005217fc5c1881b2c8e4de4065811f0262007403e80bb005a309c59b8bcb0b1a1c4426e858b18262e2c0bb94be805b1064014807d017617fc9bc811f170602dc40d91c32d922da40168b2681775564220407d800200a440d807d16de30b4aaf8c0080fb0004b2385ff26f204c45c180cb003a047c40d91c3062216e403e8b35184a2f24398858d0e221374a748a2f0b16304446e8c1717120ebc3d5886b048e5abc3ae407d800210642ff9379023e2e0c05b881b23861a9c5b38b25005b4c0c2c6871121c20fbc46d8d570b6a269c7344029a38600a4a35811f005a01f46138b371b0a308203ec029005a51ac08f91c3083201f45b1956d16d101f60728029005a17d48e183ff00fa584c05d8bfb2c3a320205dc3110e4e16343888f1c80fb51ac08f91c300fa03b4640407d8832163438894ed1aae178c1cf82fd175d00b63ca92f51a8d00a600091c30052321c5b78c2d191a178c0e5841b01ca147ca71888923ba236c46f96eb0f421f0c8a982fd09aa041416e8267177500a600091c32ad6047c0148c1f166a36146124029800255ac08f841900522d84ab68b668053000420c956b023e0394014802d18fe520c2d990e08053000403e8029238e2fca03ec001238e2fe2016c4192ad6047cab6800111121a6c17e8bb28053178c3a2401b81ca07f200cc0010511004618283fd287a0ebc9d281c1038a0afc0bb8d60800f142c45c88bb227a2084a85878e8003000400c814c8003006c008800700320004acc8ef88003004400c85e1000e0004acf8611112222a48cf82fb16e100460038029005a16ac2c88010805b00a400380010c2a2244454919f005901de17c8bd2805b0bec54e40118daa27fa003c02d000e004403b807d0b56266c2c885a705a2083c05d8717131a1c3cb218a3e817700a43139141148501f638d837e80ef00a42d5860c805b0044000841f000e00b403b859105a204d416881230a4a038c2fe85e10ece000403e81d30c0e175c26484cb0c2622343ee97f7023e320c2ab8465062e082c299818520be1a2ca5d407d8bc201f4af78bfc80fb0b4403e80e280ef00a42c882d1017631f41f785ab1ca63924500830322c20e542d388db0212280a016c01108021d9c003802d05a201dc07185fd024604d49f3852501a216acacc8140826b00a44304123ab325e5a071c2ed0e3656645224077805a00442008767000e00a472485f901764f9c729852500ee03460e981870c0e175c96a84c90e762db203bc007002216ac03b40bb85da1c6c504407d8912566407140118022001a016c591000d00462c886d4800f001c03e801b00221784308888d0fba451cae391e10bc21844445913d14ce567c96f82d114910046016800700fa1f4c00d8029141a2b8c5f8820f00520bb48b0801111c21c24432973b0b522bb203ec007003601f42f089f50bc20004308888d0fba571c41380c105f2292203ec7d30052006c0038a0d0002006403e820f017600a4000835d01c221d4450407d805228342b58000803f248c09a400780fa001c00f85e10c22222c446913d0fba571cacf80191019007e003855d003e20d401480011562185444888450e31007e01488351401001e003801f0e82071c36a407d805a006c03e85e10c2222343ee95c72fee047c48c959f0bc21844445913d0032290491e8a452e9628fc34c80010c160bec0e6407d805a17e43b380191a4a034430a88911152467c30a888b10ba074c091852500f9048e014800105f6232a068c00101770bec30a8891115200a48cf8bfe80fb181c1ae85d701c2264a03bc02922ce27da016cd25005a0b4436a85e10c2222343ee95c729ae567c521402d9a4a1b5401480770bb6281c30a888d1122223c8f188691152121c3d5802c80ef3494308888d1122223c8f188691152121c3d581f1005b00a401684d1000201dc8cf80d080ef0b440948965005200041d084510e22261c24f812324ea06cc3b086710c96148403b807d05f60dcc4878a991076210c3d283ef11d61af405d41f18daa00a45038611111e1eac01480010e22251c17d89f881a30bec552402d8c16277a014c0290b5607c401682d703e20344014831d05da00045f8823d170602dc4aa82fb17190b5e0f8802905ae164c016c02d00610b5e014831d03e2000421382ed0bfe065c1ff93791706089c05b929b1bda080a0f8c1f10bbe57bc014831d01a207c4176982710362c620f8c0d100520c7411080290b5607c430a4221a2ce2d120f8c029063a034400095ed12b2148a0b0cb0b00fe166a068c161005216ac0684109904208aa068c0d10c2a2244454888d1042222c89e810900520adc0169167003e0bb48b08b1b0f220fbc1d096fb078a08ac67740d18002042401482ed047a)))) (q (q (ReplayFast.packedGroup 6 0x1b0496581ee89ff3ecc71981a51e7907be56a83a709fd05260c1867509f600c400b817d0eea095c33d83ff001207bc2e084ff0c720522323c67b0c2513fe6a8860d09fd002e21083ff03a2191ca688207022e002c1f585c126f1191e21083ff0b7617243fc937881ab03544db44df818617ac26f463d814e137231cc0af286518de25b85168c4f12d401d846e8c2b3fbc01b86151ff20a4cb3084b71fc518566158037037622aa2d4c497107221ec2d440018002392a12bc00104ad184e0008d6c8c230004419428380020a0a306c0010f05182e00096288bf70004b75435b80020d6a2f1c001144117860008a468bbf00045e445dd80022cd22edc00114a916d60008c2c8b5f000464345ab80022c022d4c0010b5d169e0008c108b3f0004570459b800230d22c9c00118c116460008c5a8b1700046374587800231fa2c2c00116cd15b60008a788ad70004633455d800232322adc00118ed15060008b588a47000454a452180022d8228fc001169d144e0008b428a0f00044d444eb80022f5a273c001188d13760008a5c89b7000462644d580023142269c00118a9131600089008943000453e449f80022992232c0011415114e0008a8088a30004536444d80022f8a225c001180111260008b24888300045fc443f800228d2207c001176d10360008b94881300045c4440780022df21e6c00116250f260008b9e878700045dd43bd80022aea1bfc00115d50dce0008af286bb000456b435580022be21a4c00117650c9e0008aa8863b00045d6431b80022e9a18bc001183d0c3e0008ac885db000461442dd800231ea16bc001182d0b460008bea856b106c6c888db0fd2361c0fc872f1951099e3ab87511031094ebd1917084a30944129826704c23ddc2b19078856309ac132901c8513419c81f825d2135099e82585631ee1094e8468261209d09468118f6d2041091e0778642848b38ec47e8ff4847f180c61f423d8ed21dac18941fd83fa2a640628aa283fb03040618b7683e302c42a741e980024c0c5e441cd945a161c01141cb83962cfc3868b4483971c3c12841b393822c6a0d7c17708a6424c84d8753223505de3848883212644143ac909c828313c4a0241059bce278cbe48c1c817700043c3400f85f213cc40d8017006237d405d85f5257e0d540bc94bf001e145a039c073176a1c3c5c840738e1a1c445cb400f802e00c40bc800f001a59c423d808b0a7603e403940bb829a000405d82fd020a005c01891c30d9e21bc1418141103a593a0a0c73b0dce3fe205dc2fd020a13cc40d80170062470c05d8b7508e205040a6c00119f50506ab5879b10de04c406486c10f4e23fa05dc4f308120ebca1e86210a7602ec3cb410589e6005c0188df5020a04c40a6800102ee470c3938783002e00c4b3882fd028105de000801700621e6cab581310d8259c417e82830d561bac7fc414d803a03e4283414180020a0c3558ffa820b13cc204912903d21fcc4734073a68e01ca05dc0c90f35005e00b801baae2029a00bc0170176006c33d91c3288651ac05b811f020a050440d814d168a2c6459f82ad0e1a0f1c956414d90360414a35811f05f6470c0a6841b2ec606ba0a6d727172d050600b80bb020a0bec33d801b028205340bb8122835f0ab45e9417786ea1a6ca7491cb0de905365838b71172e23d45c7414185f2005a09acb45189e2e5c61b869b1a9d048e5a28b190d922cf203ec6050a2501560da83848037470c00b80bb020a51ac08f82fb0cf6006c02a83f30e1e01f409a839502465dc458741359736208c17c8bde82470c0c1ca956722d5015602a8b69162a22fc5a84055a9d2237441487ab22d62e84634869b073e1c442c687648037470c082872728d6047c17d867b05f20ebc02a801b0e1e01f45908321161d006e5b48b1500362c9a082d1c30f2a44cc05082f910f2507202ac1cb28d604c409e811f28860bec8e1955905f20ebc02a83f30e1e01f4a74841b11b620848a3925501c61dd43448301064e0f3419282b1073e2de202ac0b729d2236c8f18821020a2fec5da83ef00aa0e7c15a4105a9d223743d588db10d2106c39887110b1a53b42a0875d2a6a25fc2f1839f091a2ea45d780cb05b502ee00080bb002e04146e48b42820b000411f895310162f5c62386c918a902ee00080bb0abe35b2076c3a50f2e03b4ab540bb81761db41ff8797287902ee0008017075e0be417d91c3017655ac08f81050c722c945b3801b16250416ab581310f360ebc30083ff287a005c1d291c30abe07440f9810509d61dd2082d1c3002e0ffc17c943d03e61e6cab581310c020e942af81d111e2585444f80ad089102ee0008bbb18021e0c393832080371c442c6858a802f005c0829571003619ec8e1946b1652300c08f841b01760ab4604401b820a005c00d946b023e470c33d95710832532415688df167e454c07288f904a63964621401b802e041409191c30cf655c405d8b45186e006c62740bb81760412091c67b2ae20d44aac8b4508361cc46c388df22a61eb4454802c82135c4c3b94105802e0414053833c81a3000406841058002005c08281230abe106401481092ade33ea084c00101d20422091c0012b5645cc07085bb22fe1cc420c81098f26237c8a987ad25565c8c9738bd6820b005c05380010d4e2d0a053c001014d038e36286c317dd) (q (ReplayFast.packedGroup 6 0xf341a48173003d05fe8b387c90799021e0bf8087043603ac06a801908661d9c1cf81eb00321a6c15491670a250aa66f5955d0425086e043839f0c79021e0bf80190ece035407582f9010e178434d821b0552002c44485e285531a6c17c85e10866035407596a3062e137421c83051b3a485471e421b8f3611940608eb31d7a087c21c84dc810f035404397fb01d60354355821b0122258c7138ea305d603fc777421b80321aac20f80d508661d9c13780eb06460b6c15380190d561d9c20f81d7113e0fac9cb87cd0a6602c4b4785fd06520aa43bc86d304360e2c0bd86090bae14bca678ba512c50ca68c6935086470bac44a95f105c6092432d9565003909be0ea89952cae0c8a043c0d504de0be4bfd930b00321aac17c80dd0bfa1d9c21980d5083e0ca41ad80d703ae0a9c265808727e212d427e88951a65021e0e18087272e0bd21adc03d006a0712194c0eb01aa0bac05487a712c509be06a8017006205ec282886d2ff505fe07582f901aa0064053817f073e13ac4df83990b3505fe7c3817f043e5ce42cd417fae72113205dc06d020e035407582f9017605fc13791df089909be0cb817f06b6029c7c3821f23be166a0bfc40707920e6c05386132bf6103413783cd024a03040bf8f37007a3a8a05dc19700da041c06a80eb05f2029c19481d922ce02ec2068407079a0e8409280c11e6e3a8c01e92a325624dda05dc01907463e1c05d95b322ea084a194c10700da029c06a80eb05f2459c00c826f07460ca4005879b01765d02194c26f06ba0ef418bc21f2ab60a769cb902884df0c9c00583cc846b046c1f541eb88ae4e92075c0d505f2029c00c84332f1607aca979455046a4ec4a259445043a03ac362860b077a13ac18a844106521c4c70b812d04de3d52075d52f28aa08d4a2280eb089613ac3c485f929521102075d52f28aa08d49d8944b288a4acc36380eb09a617ec2d58315018215740968e971d2a09bc70640eb81d61e2427385f90b0e1c441904235880e1b1c362831d01d60f0a0f5c01905f2029c959952f0866512c9d881eb046a51142219455053a0f0c07583170639110e7198fb304de3fda11ad52f1a7e4ec4a25944500b6101c2f08dd5037a08d41718086853b1db4bc593b1288a54bc10e84431baa0a741934443aa5e34fcbc593b12896016c11a82e3010e46fc0de84648813074c1728eed0a650c5e26886c7018a3b3214ec0c10572478c40888a711a2461ca6083c280db00640538107086a0a7418b833d00da10241cf84430389020e8a495fc80db01b401b803d01050b5e4b195cf2569020eb7886eb124901b619e810708120e7c0838435053a0c5c20484ff1c4e020c16b81c300da4ad4b7193dd112d01b6b5c806d12c513fe21a8107088710247d693f12ff50c5e18784090bb601fc053833d024a0e74176cf371c4e06c49ba429d853a177c005881b0bba26cc18b429d820e0abc17f4107821a053408682fb003210d417e85df08860a7437584ff0bb637d4176923d11be1f0c30996ef020d13fe0538fb507420cf214ec5df053a110e05b80c10f360c3a14eceeb0bb9043617d8267021a33d4899879508021fb459584150539043613380f505f62cdc30284212c8a0bec17e80f5021a099c59b84ff0be2002c2218605187e187c60c84350dd61a6476091d71da513fe00584fe84cf03d417e82fb04ce106c2c4923f2885162620d84432d2513fe22189131841099e89986b92e3d043607a82fd05f62f2c3ca86eb19ea264407c8f3081eb0becb4e82fb05fa043407a8aad0eda10d4b1286eb178613fc34c82f7210a099c31c8b1689ff473c44496770e622c5c2c48bbe81eb0bec17e810d00162c5c20d899101f21bac8ee87b71e6213fc07a8f148c8f3a6475f81a91da1043617d83f70d8a44e48ee91bf0de203841e388a5114e425489e91e315fa043415d450b8b32142a321ce331d5203fc77d46398be24a0a2dcc6292e1d13fe36286c31785110e56580c11795102e55a86c515e90cee5f08b1f0d8a2d8a174cd5f0dee0cec17582fb05f20ba420f84ff0816019c8b18740881748ac22187cb28ae102a27fd33b0b9617440eb81d32c0215fa174c2eb07c2075c0e9841f05d2357c8cd838485d30bec19d83bb06760bec17582f905d2110e0e981d52156075c8a28d211932346c2218d0285d3075c0e9914507760ba219dc33b09fe0ee42dc86ab050634ea2dcc4ff0b96170c2dac4350c3d13fe19d82fb0d56348469b875b1a750cee0ea81d70f9600740338d5f067513ee4a68018881732749e48c9e867707540eb87a703850ba664e9445193d07be1f1805b068907ae21a84fe8017002c20588370cf626ec2fd86df0a323f820f4c0e91b31060e19d81ea8293176cada85e08017002c32340d5886a0062034c58d0ad9012e2cc873107421c3c003400b8cf6012c9bb80e10842081c06a881b001616ec45880b700d207a48ca88de80d3012c9bb8421040e16ec45880a9001603dc03489dd1d5619ec06a881b01c200c48e391390b6a16e439891cf0d261a6c20483ad052d002e02593770842081c2dd88b101520ba401e853305ca002a06ac04b0cf6108410383ff26ee16ecb0980d51161012e1ff8421006207440a494d10b9216ec4589379007a190c055804b07d50526018801702fa060c3ba82570cf613ec33a81493056) (ReplayFast.packedGroup 6 0x317467a8b4719de5a4a0ffc1ff15b605fe005817e83ff0fe40ff92b718ad07fe0ff8b470bda33bca1a96c90fd2302c3ee82f92b162f6a0ffc591037b181467e417fa2ce2d1a0b4d2bf027d057e236982f08d504fe3a094b5004502e605c82f901f202fe2d586ae817302e400c801f086a0be405f81732b561bac070813f0c2a070209fcfb51c6a098c21d40bf85f2006421a801f0172096c2f384190dd63e8c7da82650f6d02e600f80bf1bea184c17e930311be22a43d6915311b6106416a80a7081a02e41938351075e1bac7da92dd005902fe17e817e817b0c1420e8734817313cc005881b001e005c09f9541076a0be401880c927961ea429d801d037a022402f86ab0a320a0c2d58f128053144c05380b90b3e166c0af849f074208bc092858b0ece02f41e296dd0ad617e405f88db10be05a4014878a82d3074c30385250bae130c3c585090e5e1b7205fc0a70b360fc43ee8821279a076c192859301821c248d0844c817b029c2cd815f093e08bc2c5812507420fc4309879111b623743ee8821090e4f34a6b92f103b602f42c9856b0b6603042c8822b1b9e113418081ff0b4d02e628982df0172057c05380bf09b9057e6fa8612817f10840a684010c2602fc1df8019074a0e6c399841503a6029c303916111b6237446f87dd0f5622a4b1f8cd31222136c27386110bf24884ba584592e7605a426184cb09921034a418b8701c200dc10540bf80320e941cd80a70a0e1ccc20a81d329261354303916111b6237446f87dd10521eac3d6835f06c2244402c815d02be1e340708cf12906144427384c3098e49cc910884709b61e7405f892a8173144c16f8613072a1c0c18183f10e66105421081d30c0e37d405c82570ada1e3c46d88dd104220a4115836106ca0574910878d0986293205cc22f06c61004092839506060fc4399841522c2236c46e88df0fba20a43d587ad11524bc40ed835f06c216cc2ec80bf0172057c6e7850902d21e8a16fc421014e0d742ee841506060e5416f86131bea11943c788db11c644f4410882b11720d84187815d2ea50c3e1ca8303082a4584a448911277a0dcc1bf871104560d5216fc3c122c2237c8a9852105be0c3a290c0a703e60d741f782f90ce9144e28985230bba5234072801e8a27184c8b3851f014e144c3818585072a0c0c1f891650fb6207c9e6852104564e9c2a0460d87f6347a2eec7330b3d16beada80ec8b57039c07485dc89a71d2c81c439381660faa1b1c5ab0e660e6c20a80a709a604941f8830307260d8c3c788db11ba4ef43ee8821090e1834b9585ae8c1b134c30680bd04560b720a5c7fb029519d6224800b01d919c6289800b06b919beb64801e85db01fc176420785aa007a0bec4252866081c0be87d08ca30a54355464b8e621fc231ec71115f518e6a2f81548c1718b4c1e46099e024ba22fec23d1b0117ee3988c528bbf1a64aaa45b1a9c6283a2d4c5a9301a2eba2d4c6c50d862dda2c4c2af018a0304572458798e61b1c5f6456f925e01148a6455d95ce31c4b128c74868b0ecc1a245518e662b7228ed3530c3d13fe21a8ea289fb049c26d40c58186031407644eb8a6a16a226bc6d31135112e3528a270d55110e7c597dd23023932220cdbf2baa127424990d4882f3fbc71a81a11ec9068e7b28fef03463ed2207c5bd2789101e2b085631f050f3e82a826105110f261e79684878706ac7b041999b9a0f0c0cc81a71ec10f0e717819d1c310ef697e806f2b5d0d6e2df936e8693239c95f41eb8b4a07aa199c6292f7d04ae671812a85530e8415443298a4a14b40ab43238c06365218ec4ad09050c5e2dc92c284df15dc3ea85d684371cc4486957683d70e6c13740ed83d60ef48b38a850c0a365455e83f33046057410d89fb01da1c3c1548ab92b662ac420a87331aed0aa639885991bfd086e8b38a851bea2ae40f59167150a0ef4a4a8ab1060603b4946815d304507ae1de9167150a2abc0f58ab930460574398821b156252544fd85990f16237415491352a122ada154c3bd0bde0c148b38a85074e07ac67a8abd1572608c0ae83fb212a181446d88dd228e44d42b7851d0b620aa402d81ef06ca0d1c35f855125761c246658db5156a135c3b742a983a650cc2eb82e50d6a545210dcaaf03d609fc55c41eba2ce2a141de909501c218140e995b3156210540f5821b156e17bc29283650bae130ca41421b83d62acc8b38a85077a56cc5588df513f6608c0ae83fb084242540e985a3043610dc1c8826f157a1d9c0509133065e4c1c1f5426f8e6610543868e7528b6357445c421b877a1e54a508abc83d70ef48b38a850c0a30fc55a95b3156242540708cf081db459c54283bd07420e544fd9495156103ae17c80eb0d3603b47d89397239e1d2c84840ed8d363edcabd8fb081d70e641cf8bcd292a1a6c4448b1881771c3c3868bd2810f5b0c6d092fe80db038c5fd401f829a01b400c810701aa0be420f80bb010e10fc07583c9003e55acab780ed2386005c09e879b026210340658349081e0e5429d871105064e2200fc01f014e103200fc407064e03041e4839506060ccc1a4801f02ff459c1e6401f9bd6007c962840e81d7006417c84070ece10cc06a80eb083e07ac137840d02fe1cbc8e7878b0506236c46f87dd11521bc4363831d04360c9c00b8417081d086e060916728c2))) (q (ReplayFast.packedGroup 6 0x28c8df8b1d02ee05fc20894f282ef05a45ad80f5014646fc58e81091432034c29c8b3b07f65cbc08f8305074e0d843068d831616087440383a300fe14fa0b4c1091432034c09580f501461e540b48b3b11022d543a38b1d05f205da0b4c12b0f2a042450c80d301ea028c1f892f1024a17ac0ed8b5319aa030458e40d38256034c0b482e119ea2cec095816905c233d40848a190f2a1f7c24387db227a03d4051888116aa049c2d2966316160bec9818b2c82ef0a9409541698fca23543ed913d02ee07a40ff816901ea028c8c38b1d0f220be4a48416982d2034c3ed91430fba04ac07a80a303ee0ad40f68c3c83ff05dc0b480d30fba03d405181e9102e2d540f68c3a83d305dc0b480d30fba31040f68b5a82ef05dc09581693046057430287df090e03d405181e92b664b040bf839b19fa1574093978883d31f6c438812b041e608c0ae957701ea07a42f785f10ab907a60958177250506f6bd1874882ef04ac30281fe82d304ac0848257037a04243ed914302ed034e069812b0fbe121c0b481e902121eac050870919ea0b8450c850b16ad07a6095810901ea028c5378c790b3226740ae816330462d6a069c7e511aa1f6c89e812b01ea028c0698795232e45940bf95b329c62d6a0bbc77d1431034e1888177021203d40694177aa4e04aa0b4c7e511aa03d48cb80a282c3030c952413faa8e5862095c10908a203d43088029074219bc2a0812b075a56cc1ae412b8212114418d809f05061aac03f80d51cb904261b981090256549c191813f02fe05841da81691ca208020b4d80f0d5a0a1c355416182560dcc19181092a4e058209fc41d075e50f412c817b1afe0f4439381c3070a0a04356412b86e6042407a80a302560fc409f841d075e50f4a4a955907fa3eec1cf816917522d6c5f682d9021905a6188870f24ee403ca2a8f2904e619020b0c727127a403a095c10902560dcc084813f287a55641fe8c41179e1b14803831723fe16e44bd873d0e9104ae12c813e821304243ca8372821304ac0bf81611bea083c08482dd0c0a608c0ae92df11ba44d4abb8c752afa1cb2084c1611bea083c095817f01ea028c1fc85ed02d21814c11815d082a53248dc81091a56082c46d91472bfa07a40bb94a713e21cb417b8c3883d32f9c0f4836282ef0ed42108cc105fa1aac0bb420b81ea028cb1b94c883d30bdc396416981ea028c6fa812b02fe07a4aff855a82c304ac0b0820b05ba31cc2f882f702d1082e0b08797025605fc07a80a3027e180c67e8b5322c20ad446d957318e10586105816083d302e41684161825605fc5ad87331b0e236c3ee80f50146031c119412b82c20dcc3ca9495025607a41058b5b04670d545f6420b81ea5894051412b81ea028c4de8c7316a604ac1198c3883d30abc1b180f5041505861d7841d01ea028c0b080b905a20fd40f495b30a820b6400f41e982c207a42ad437381720b4418ad5b5003d07a60b080b9003e1cc40f441618be20bdc95f94950f2a03d405182130e62008c30591d9077e37248df8b1d05fa2c2c34d82f90dde3fe207ac3730bfe0ffc1c683a501ea005ca1e9559041e0bdc95f40f5801603d48b38a1881eb0e34005837301ea459c5ad879510f103d68b3838d288602dc1b9881b00162c741e08b55238a2cec3878161131603d20b0c00b238a2cec1b9881b163a027c18a816087830e34005837310362c74a2180b728d6047c2d2870d0bca54b446784872cc62c2c3bb80f4874b0dcc1c6813f072b180c67e437386e60e36005866f0a8107b6afd81ed02fd0dce005837f06e60e341ca83a5077f459c5ad43a997521aac2ef809f00fe38c21d2c00b0bd20e94a87876f23161c341d482f917cd0ea68e2916716750e962f49443016e51f21cac00b22ce2d4a1c6d38b22ce2cb21b9c37306ff1e54a55437386c6002c1b986c316a65b2417c8c1486e7002c5ad8355ad920d521b1c5870d861b145f24361875211a21afd21523610d7665b8fae86ab0be460c4325813e23ea187c0c515a10c0672a85651c390b7e0628aef01822fba156c19904ad0aa62e3861e8003000423284dd025a15b2000c00109fa0d720f5c5892ba107a60f482d081470dfc0518aed0f2a07ac546837f01462bb4156955914060aa4b4f8ae885530dfc0518aed055a556412c82a8855b028c576837f0be6519409f42a9aa4e034e3da80d283d70dfc0518cf515d9028e1bf81eb05be065c1568a8d05522b3c1fd9823212a10841b2829b01462b0a14dc40905ca50cca0740a3855a2a341bf909501c20b7c0f58ae906021064ad1829b01462acc17e8aa086030e8c55082fd020e471c07642df855a2a341bf81eb1406525409f42a986fe0ab4546982302ba07ac57482a9140652544b4817e85530dfc1568a8d304605740f582a915d10ab60f58ae9055a5bb40bf42ad83d62ba43b6841b29d25a7c39888db11c244f450191470fde0ebcbbb802302ba0ab457381c303820e340a38acf0c121c3c7f885631fad0ab60f58ae90e62008c305876d0a620ab442a947f23de047c56783ed229d08ae9fd97ee83d707ac8d6420b81ba1b7c0628ea883d70dfcad9817f1bea280c30181eb15ce4b040ffccfd0a2d07ae1bf982302ba07aa0bfc17f15b616440ff8c5d0f2a082c66a82f918ae33d460580c329b22d1a105c17f15b62f6c060859103fe) (q (ReplayFast.packedGroup 6 0xdfc1da81b930460484a1489210a2a12b425b82e1041e028489993db2b62484417c80f9126e3c8a090c0d500ee06e421a844c8043008403b81bb01aa51ac0dc9823075e0e440908a83153e104ca6987330f1e2a9c46d8323047e451c555918b154504860108077011606e406a9823075e06ec1c8916716120c0c20a81350f2a100419185f30c460a0c5888121161d04d658a942d23722c3c225820e804303541da81b93046008434d9167160d008603b83b503720354c1183af00ea0dfc0e482f7026a2484a1484ad0a2a0ebc0dc86770916022c04883b5037651ac3018323089a27144cb842b086214b45348a6b0f4e008405582ad06ea3b6a09ac37f00ee0ed40dc80d530460ebc1c88135095a0b842c18b932e4e2d0209ad8230c460d243ca82130e4e04d42c6870d22050bde17b892086ff01dc04580d5037206ec2259429063e0dfc17093ab05ee4f1a1bfc5ef041e084c20082830c450c7e25684a9278d072659f9649186101de1da81bb01aa51ac0dc83af07221aac0e4832306fe0c3c249831f092a3fac1f08c31189e10448b08c0311b6451c8c38076892b2b4c56c8acd07c2230218fc0d50d5607241bf830f06460ed40dd81b909261c9ca3583af07220c7c24a871107c2440a24acadd2c3e2bea18fc6ab06fe0c3c0dd8f3b01aa1aac0e4837f061e0e440dc83af304606ec19183b50926125403a849703961c3c18f8c690e66361c46e880904e1125e06a86ab03920dfc1878323076a06ec0dc84930e4e10d488e4495825a0f847a844938bde453429287f51b1d0dfe0dc80d503920c8c1da81bb28d60ebc1c884930c06082c9c48a9f171a0dfc5d044938e124534039437fa32e1c3c46787ab0ebe1d94397873307c24b545cd41c9841603541bf9429076a06ec0dc83af0d564c7c17084930b9617242f8946b062e083c10986d30d9a10040508623050656c439486e50dfe10a488083eb07c20a646258c6503922bda249cd95041d0dfe35580d506fe083ca1483c1041612463989104891f1d040e6448d91ce5192245c1d703aa1e9a168c0dd05a112263059300890f4c7c235c46b1fa63fac1c68fc288ef3efc1fc8fdc88eb3fd47e683f91ffd11ae23583a507f23ef2235cfd1072a3f02234d46508ab16f447394591389114668c9434889b180c311861f095a5a02225c5ef2b82180c9dc84a9081e15fa224c5651d39110686b90c1071a43ca154c5bf055110ee2448454881b122423b40a38932028a203c49b01450fe624b80a287c3168405143c58b2e028a1e0c59501450efe24a80a28753124c05143a58922028a1cdc48f01450e5624680a2871b122c0514373893a028a187c69d014501361f0804c85c30c3c17040bd874e02f21b1c2a111e10d161fd834484cf099c00f43618aee22f20f7c3d703dd0d7632e862683db07b4bed432186220c820bac00302e90d5611e8dd0867b103cba443258e564ac218dc5a301450c5e1099557041d00ae29289c925aa05bc015430f880e3e042b4910485ef12dc32841cd839a359a179c2a107fa107c1f542e19ef243642b290e680bf017cbbd85152e0d0b664f685d6849312f40958515199107de07380e91609059e301851c81030204051410d84ae043428a8166821b04342fa825703ee059e12493a701450436124825700621cdc0058351031e105440d8741021a059c7be410d94225c9450795b50219092612b881b00160ffc1248a3d1422106ca7188df11525c9451287ed05f6041c07c86eb2df60bdc94f424984ae002c17082f305b21a6c3db8889239e27cc50b872f049218ba170c00b05c22854ada888914961a6c17d8a2885c3095c40d82e105b30b6400585b1141e237c07388a90de244e435c9133146d0b861ff825b043e0e7cbc581df272e364a16ed0e901450b66ada810683c307845a582e1061e1b0c5a482dd09120b62187c1e1169646f4afe8a8b103647145a4918b16710b863b68b1b03660b8446895fd0ee22a2c8e28b3885c322a4b3c82dd0d922d2216ec3950a3d078628f876d03c20b7458d41e18a3e0b8454581e101862d242f881f705b30be416c8b2a83c3147c1708a8b28ee234c89883f90bca0782170d44310360b8216ec5e50e1a180c4e097ed1192234489e88a92cf20b74545944319fa0b8605b885716910b7606095212bc50b66051869908321eda168c6df0dc60cec75442b58c4a4afa038c68f00e2180c8fd42ad97a20c3a152c741035d063603096cb24f60632141d1eb0c3e57649cc4281838a2b5412b4233814615f48ec870a843b06fc156420b8d32028a100c5a51e7107fe2258105820a130405141f78a2a4afa0f6c5f3014d07ae2e6852d175600720f4c05b243a4fec271922083b711d4051402d805a05fe20c801e805b05fc0ec802906a21e4446f91530f5a22a4016801e82ff029c0cb8207067a029cb1284e703b21e4407491dd11e6520c46d86b9016e130c3ee850300025cba0bbc125024e2f4a0b4c72711da01cc7a44085810a028a095c4bf0882028a084c70b014503d600f95b50891034e7fa80c78b5a028a003c3a10b321cc400340a3825605a43028cfd025605a467a80d3021203d4051825702ee31cc0638bed05fa0ea20bbc0d301ea028c66d81eb0212095cb9982fd17461aac1924169a2ce05a45ad80f5014605dc59691bf238105de0b48b5b01ea) (ReplayFast.packedGroup 6 0xebc89092d503861a2c18e409985421aaa034c0610131001eab8800e8003001c17e800b01d201a4016800102fe001c21282fb014e1bac4d68f3f2c724d6c28140e9800e05fc0058001084a05cc05c91730406171c17d86eb2de22f644d64007800e02e409c400782fe029c00580e9000207cc0a684010bf21e243848069050600b41f895b3000e0c5a0bfc6b902fe4772089c1e71cb500060058425014e00040b983af0406007c16a857080d356cc0684001814e002c0aa80012b663ce46a8806902250f3e1e7902a89cf0c141d383fb2b06183216cc39305b113760e883fb083a0c142a282cd0156585226dc6030a4a4e04259872c805b00b407440998bde02645dc940e89ab1aac15086a289a703940e54483ac661512150d1d305421974350862909a6120c85f8e7f014643c2269c65d0d420a4c26144d1818e34c2150c6a105424fc432e8629069e125624a8e2f1f820e6c7e84495892a028c1d48fbc85431a8432e82a127e23bc470980a31ded0a86350851b0a2e17c4148865d0cb618ac9f88365081a134401184d30eb238bc7e08d3701fe0e6c7538fd1054215cc23f44d39f9238dc0518ff089a33ebc71380a31f51131e72d9073073641da262c3e10105130e26190bb1cce0ea485644c38986028c1cd90d2898739c41c68e7a898315cca4544a18c32362a205cdb70a9e18a4205800d241d125ebc3806f033111dea1f81be88eb3dbc710825f1ee51196a1f810888ab431c85983a91cd909e613c810e88a718f456c410f8c0648dc08789c487270e4c2eb443f850248a4082423396ea15dc2bd823288331d040118e250879102e3158463099d03b607686c708150f2e093812915110c9e57d8125062b313c0938ad8860738bc1d28e2a85bb38c424b8e2e857b0a1430640d3814e17c4104825701a618640638fdc81a7029c2f8820901a6095a157c3a707f60c14bde86ab23b209f613e862e8413029c0bd83ab08aa070a0edc4750c3211dc7ef41bd87560c141fd89dd2cbe070c0a1936081fb16ec2de80fc8293485c0de920e81fb4a1c2be402d824a00b2074c0fd003e0b5417f80b9003210d498188df22a61064193846500fe0b5437580e90f6e4a141328f0b2692398207ec01f05fa16ba068c0d103b603f4c11810d02921b141578a73227646fc4fb414981a2052407e9823247a237c4548209057a44ca0edc0d101fa608c0ed80d101fa608c0868257109e083c8b389f7144648f446d88df228e1eb4a3b95fd01061ae416e82f91a610b7628782dd09861e620edd167142104e69c7801e81a3034418a85e081a3128412b80d108a6029c8d084dd0e121cc491e88dd0f5621cc17e843e81fb03f409c84a081fb03f40a4c20f19ea459c50f40fd8292095c0ed8139124e03f437585151a623c5214fc18f2b9a108430295d6829304e40ed8149124e095a0a4c2f9027204340ed8303247a237c45482bd04ae14547c24139840e05242ed80e9098a095c26882af09821db48d0870926064e2cad184191b9e1edc39888dd07960a7c2db86970d2a21fc09c86ca89831e5c00c81db24d6095a0edc3c103b512fe2f88dc083b7076ca1f8fd08947138c2a7449f82325c3224ec5ef153645320b4c15502d1126e1e281db1ce5126674883f91cdd125e1fc8e28892b38ac1c68e2889271c9c0d7444b9e1e394476a441596ea06ba209d7a3035d1046011840da34a3edc3a98ff087df008c88a87530ea23faa15cc7310425005e00b8030854302b415c40d7854e0a8406b439f873e0e941c690cc873f44141ca90c886430edc010431988d601144ad42b989ca133a14ec4ef266109c63019220843f025401041e381f203dc033982283bf0abc36f81df10461dc4469913111a22044362821f154617b413880c107de0ae477281e3086a0c6475f4271843e0abc06e421f90461dc4464913d0016538c58641df83be2ebc34d821f055e0c443938c810e220c8421a911d288a41220efc311175e0abc09781df2af60e7c10f86df1bf209c414e904884e32ebc34d839f043e0c443888c81081a095c03f8271100a44f4157812f03be0a74269878a853b10d414e440d855e470c06e840b025e030475b84351d650fde305893e878f10a4928437f9c4e3ebc0d08f5a86071cacbf1850c85ef46ac9bf821123d90aee12c8d06850700b433841c98bea005ca3280308107072459082fd010507260e48283214e2da2141c58522661ae43ca840101061fb4bab8b4a8393041c041cb0f0b0a0724590828316d210040508795010651aca048e112d822cfcad884a2810716141418b69161e020c50e807f03922c843ca869b22661ae454880c107ea46cc15d8b5d16ca08fca7b428383922c841fb8b0f010628741d1807f0b0a1a6c41186c527da46fc59f8b5d1522510c05b828305762d9411f809f1cba10d474842bb8d360e8c3988d6f0b320f1c3b182bb102a230a141c083143a2c3c2c286ab087208fc5a58b65082a35ba041c585161e1a6c0e48b210106090c59f821f10462da42f980a122665d7caac95b1103a2d2c9c687332081090e1fd83b51c21020e34d85850f2a2da441186c5167e55c40418a9083932c3c17c87c5166106e631d951480bb1bac16a805d0ce6090c4008849081a157c8ea413587fa50f2090c583095a0d2203bc62328be12cc2e293808043035403b80210d36))))) (q (q (q (ReplayFast.packedGroup 6 0x12c013810d28d6510c01e85f5019603a400581d10012251402e81072e0a0bf4301861f0c3a10d47cd84a10a4a15d41b0808302820c6c08484c71d0e094c3a68e8480bb012c0f3946b128a510c30185f501961aac30e947b05b901361058e308097079c013810d0bea032c1ff804d05fa0be402586030c3e1bac21a81a313ce38d2025c0e9041e01740f39443009a0b0417c82fd004e0434a35803d01960ffc00581d102fe10d42148dd90b920ce416687f90ffe055c0258369031d012e6ec85c90c46002c375946b023e03a41ff81d1082e019425b84b3301633441b5804b0d360b8202ec1e7004e0434a21804d05920b0406482f910360bf405b85f528d6032c07483ff0016074402e91c50c9e036c95f860308f6187c085842d086a1efc8a1814d0306173c38f926f026212dc35641838c0617d40e889c50afa279c64d826e829b17d4a2184dd0312173c4e240db820224b42a18305074e033e30592d680bb079c02682f9288602dc065805d019e040449640cf83ce009ca21804d016e032c30180cf021637bc3df405d83ce009c0869443009a032417e946b007a17d406580e90016074420e805d257e180c06789090c3e271421a84ad02610176107816300ba386464d81111b520b34715837d0a0238ba02ec163174a0532026c1e7004e0434a2180b728d6032c074800b00ba083c06d818302c6040413382ff03be07b495c946b288600f41ff82b1009907b601e8e1902223b0c94d8da9136a5de20efc3ff001647142a18305074e0fda0c1c1e701b603a402e820f004e0434a35811f288600f406583ff0016077c17f8183009a07fc8e281ec83ff07fc025404da6aa5c54a2b8ba5071653f48ea804c83ff0a2412a851506b607fa12ac6df04a907fe22c8799020a19640ff428981061c9c0e5858f1d09095619d8123073a397a0c1c1e70bea074400583ff01d2032ca21946b004e043402e80db03be0bfc107811f007a0e9c21a8183009649ac6ec86df252e4ae41b1833b0b9250e41b391d324c209520f6c543060a0fda0efc2fb075a05fe37580f9034604440c68e3481b70adc02ec1e7004e0434a359443007a17d406580e907fe002c0e892bf0c0608fc7cd861f252e036cbbc842d086a02ac02e81ed0bae0fac904852b19a203ac17f891d05ea474c3d79261035d04c670c91f906fd03ae17d80e58dd6068a02ecc9b25720bec083805d01ca335a02ec6eb0dbe0cec6fd402783ce51aca21803d0bea03a41ff81d1000e0724ab891c3002e4afc098842d086a180c7cd8289047e14ec94b80ab004e05fc0bd8121096e12cc25681370b9e02540bd87270e0e1b7c21a842d05fe4acc282866d0bfa595c3e680eb037a16a4836911300ba43aa075c2ff0dbe10d403980eb1bc20dd436381de804f005c01e802714d20ec60da81368513180c21a842d0942034c0a08a6901561ea400e81c300ca4fc4235414d8b323d82065c0e901960532104c2fb01f1032e104810d039210d406540278e4e3e6c0e896150dbe145c0558026819708240868075002e17d495f81c902fe185ca21946b007a001c8e1957101d20ffc0e881c30f52032c05586df0e4e00f47cd80750a2e10b4013ca690bae0f8c02d80270afa12ac23c84a50cda08f2104c5f528d6510c00581d1032e01fc04082090512180c11f861f086a10b40cf893b24120034bbc8207059a0be417e826f19a207dc1d5c0231dde1d3477f402796ea009c11e873f0e020b62144c2b70413082404085f5288651ac074800b03a20ac414486030b690ac621a926a8513083c08f807f075a0e9c02581630b323d8469c828880972c1c58a83f300950a2620e819706d23b0c16697788413020403f819728d6510c005819f0012081c1448ef71fba14541048ec32ef20be417e81f685130ffc20e84370102065c0d58fad0a2a0824113c59904250826a21946b007a242405681ec840f328469141ed8c06510ca35803d0bea07442eb84dd0651067e03a837f033e0f0a0bfc17f002d079e0a680e9817e0064a88879b01d213d431140e9817e1e6c07486010ece0ffc0e8883d2c2a540c05581e7083a548ca1c8be883cf02fc00c81c92ad61e6c07497d70c020ffcb0a80ab2a065de408687850ece002c0e88cd103160fac21481a281d34bd405fc0bf0f2a007c16a800b01f102fe3ca82070f2a002c05f40cb97064e4c11380cb02224a6c00e8179002d033633180cc817b14b44e2400f83ce0ebc069817b083a070c6bf80e90116024404a80bd1b4a0c2c17f800f02b1079e3cb80d302f600641d7844d038506f61e782b1051104e60eb81d50039034e069851b03cd034e104836503ce04e40bd86030c3205fc0de8b6b1afe52ec4e2803701a6173407888b1028211ac35583b1054207b2104c1e70412549c28d420983ce05ec1d5851b0392519424681bf038603f4104873b2f26483a1d5c1e702f611a428d431dae6e072a101c3730146433a0f9c4991d1107b60b985f70d45079e0bd81e70b0607b40b9812a83db06f40f3817b0b0604e40b9908683cf05ec0bf8b6b037b0ec4010417f82f60ebc0e141738d560a848ec413982e65564074836502f61c9c6d181392d2905ce00f851b05aa246a069c17b07562dac06992bf0b061ce43e78517037a135c0f6413982f60eac5b585830682115c4ee827b2d8903a6960860302f6) (q (ReplayFast.packedGroup 6 0x14da066c52509b902f626a8173138d00be13380e501b602f40668a6b09aa142409f826701ca036c066851503be02f42858a6b09aa00bc36f82cf05f212ec0e180fb0f6603e475c80230ea61d347f840cd84ce077c05e850b027e04140dd81b506924bbc35640bd817a1984220850f052a099c06d80e503be033480986e0819b13dc28740bd8a1e0a540e0826701b6077c06680e50a2a144425c80bc8883143c13380db01ca145428940bd8a0202f43ac84408a2b29ac9c6809509a9144e13380e503be1c9c28782950382036c06681db097214462bd81ae852b099c06d81df019a008410f829503b5143e0e2850d886a04fa284c26703be087c0db834913a2142c28481048a170114672450987724e32283c13f07ce12ac636450587862ec41664503a1c60ea47464501a0fe41c41c69074882745b40d743958d16104a05ed0bb21a60e548764001817a0002003c007000112862508000821f043c000406980d2000226dc4db000109e613c800083b7076c000444d889a000218fc31f000101de03b80008393072400044fda2420002090c12100011236246800085ef0bdc00044f3938a000226ed381000109c61388000853f0a7c00044bf897e00020f1c1e30001135e4278000893b1274000407180e2000219ec33d000109261248000847f08fc000410d821a00020c6c18d0001017e02f8000898f47b40004499a6fe0002234c99f00010aa6154800082cf059c000443b8ade00020afc15f00010a2e1458000884b18e4000440f99ea00021a4c34900010fdea83800086470c8c00042b5856a00021f8c40f00010d6e1ad800087d3517c00043e7a8ca000203ec07d00010f764b88000879f376400043cd9b2a00021e1cd8f00010e7661f800087171e6400043839f0a00021b3cee900010d8e9968000867f382c000431b8db60002176d26b00010b8687a80008027004c00042cd925e0002160ccc100010ade8a68000856751ac00042b1b0460002050c0a100010a26c1880008507602c000426da12a0002134d7f10001099e95f800084c755640004255a2660002129d443000107fea93800083db4f6c00041e7a92a00020efd2c1000106ce95d8000835b189400041a7a55e00020d1d283000106863968000830747cc000417f8c0600020b2c5ef0001055e3028000829b1e5400041418a2a000209fc623000104c630f80008217187400041098c360002080c619000103d630b800081d717d400040e58be6000206dc5f10001014e1d28fde80971b640004025800217242e0861f0ba60fa42e784a1009600042e483e90ba6173c2e0861f094225c402d876b07ce1da43b38025032e036c25b82e7096220b42558435038607140888053087205ec46380d5042626040fd8159195a039401e80eb05a616a2029c5c90b9e5b7c2be8213195a0394075843d1bd235d46e98dc30b1a014c4af40eb84d2098c6b28d6907063562072cd9b1b2e15846d540db800217242e0861f07d2174c2e784a112e2036c0728075086a2d3465c40e58002036c2e485c10c3e0fa42e985cf094225c421a80e5096603d46ef80f51b3e1da42e483dd0ece0f8c2e787590ea637cc6fb912b01d503d61ee876707c6615cc198c2f01d703ac1c2817b036a07bc30440eb8ece39445ba96e9028e3c92072cb4d1962192465a40db800217241f485d30b9e170430f84a1095a10d40e180fb3066377c33e8d9e81ab231c4814079953a2e5cb128b8e804b00042e483e90ba6173c2e0861f094225c406a8025095a26e412b81ef006e4d5469c8d2f1a3a231469140258002174c1f485cf0b92170430f897104ae035400080db19da0c442e483e90ba6173c2e0861f094234e464d8c59040e068419f8d051a960094136825f1a7a01e468e402598b2195401282250fee21049278d2909621d5469e40d58002174c1f485cf0b92170430f897104ae035464d8435040d036e69c81a71935035600085d307d2173c2e485c10c3e25c412b84a10ed21d9c25684b70966035469e96e901b60394b4189b930ad039600085c907d2174c2e785c10c3e25c402d83e705a60bf4b4340db8ece1b7c6a0837501da049467640d58002095c2e485c10c3e016c1f383e907ba1d9c2e7813f02aa4dd401b9333002a044405e82d30db6084c06a86e30676333a06ac1631a09032e90c931a81933ebc7ad85631f5502fe0329382817312f408440a7913a10ea02ec19f026100b6128826b04ba3dca014c9b50001007e3a99004803329ac9c64001805a000401491670bc5000600c80010172007cb6480f4805b029c8b3802905060e840f38197005a035407a82fd05da0f32014c001001600a200cc0190f2e02fc0144009819603a40f3944328d602dc08f8027021a012c004820f078a01740b181ad05661f5a02ec04b03ce009c08680e90012083c1e2946b288600f4065800b00ba0bec06483ad01b64d544a2838b0dde068a06dc6eb1d05032608382fd041e0f140c780c91c3e05940d9938a8193063c17d828f01c9017608680e9041e0f14065809f0d5601361058e808013012c01380cb0012027c355804c8013079ca2180b70196041c080805d051e079c013810d001203aa02ec00b03ce00240258027021a17d4a3594430196074402e836505fa180c01e8f9b0c3e175c21a852501060c6c0898e1e80bb032c716400983ce) (ReplayFast.packedGroup 6 0x2a22211c15524da0fecb5443278842063a18ac315062204a419343c7820a0504051436982ca04ec4cc40e781ce138207ed53f05f23c2409f93f10d560ff425883690a9a03f41078fef0b32095c09a83512dbe0a0c2c683c701ce020a1e3cf2f0e963cb21a8d57b24660ed41a840fd82fe059c09896df083a03f421b43698d5604fc27d84b127e20ff401282f91e1254fc07283cd0f02028412a85c52be21a9416582c30c6a114421483c712fa108c26e942b287a0da420b825688a3258c226c1f71df9108e9c68a6b2b62028220ac2eb05c1102e08f8dd6880f0a4426a415f8af2102c345948b080e483c001815e8817036c27184c0880f102c9144405873e437a1d8c3b11cf20e9474743b187520dcc873439b8a4a5f521c6c50322010d6629281ba82b703940ad42038d0213520f9c1f30406441c20390ca86af0d5c22a838d06b10e667439105077e437a1c0c72b24ad0dee1b98d3a85bb1cc41cf90e681470b740518373080e3f02051cfeb01463f0a181c30306e60efc7e8435d82fe05945dc435987363a0a1abc35721b5013e7f28fad1c5a3f747e7804f1f150a4614886aa86af11540518e7685230a44149849486a345dcbd142918d560a4414981c5264a028433f80452f760cfc661820e86330164239817f01b60e7404785250aaa13f419f836503b50b5604a81ad09660ec416a80f1063205fc10f8095035a12cc1d882d505de0f3402c84730682059a18cc1ad05de02443d482a7043e0be40da817f09b6107c1e6848b012a10cc01283eb063250c48ae841486330c641a4ce5107dd0c660d7834b2e8903c604a80f103590b5610f848b01220164239817b1afe009c00084f302b2173c20241ad85de024402c847302fe0fc42bf817b035903c625983b1043e122c048808b00b211cc0bf844d000213cc0e081010f4e17342e782a705aa24742a2802701e10b5610f81c1012a12cc1d880910632009c16a43198242025425983b106310d0672886ac83c306d404780910f52016423982ef1bea05fc1e6821f012a0d042be852b03c2474c39181ae83c311cc0bf857d0a564c6c15983cd073a078417c82a701ba02d406e81af0e464ffc33490991dba40f4832825d03f907861a481f70c1e4264444839903c10d2607c8f0e8683023c18cc17f079a394418c431d883e040417a9213086600942eb431985de087c35641ad82fe042c1f884b9035a2dd42be42ef812a0164239817f096e0fc42bf857d02f65b7a047d609011e0164239846a83b705fc3d485770529023e01d846f22da0d74069805908e62dd470381ae80b3016404481db08b60254047822506ba45b414786ac844b077c0ff85250a2e138c1ee41db83b601641128095051e51641f7422583b6016410cc09508d5076e1498059844a016410c81da848315ec1f7421980423eb43ad8fdc83b708640ed8fc3044a01641f8817f04824c84177857c84834c840bf822500b2042c07283f104320ec4010857d0afe41bc817920d21a206d482c90b50696097403941db82fe089402c810b01ca08641f883b10042076c12084af0afa33742bf872f21a206d4177834b063a3f5a177c65f2601090612084b9012205fc08580e50b8617041d8802105de5a640e087a90af60c640d7866927aa4574a18841f23050c661ad80f905fe0b245d542ef8482502401086ac848312e423c809102fe042c07285c30b8200bc14583b1004209040bd8d7f001e0484211873905aa0dec17784830682115a177c13f0e4e19b421985fc85ab108c4ca865302b1090601784b902fe042c072835b09320fc41d88021021e09042bd90f921022bfc82e8f7b06ae2e643618ba084830fc4087817f0216008447381b5210243b457f905d21fa3d341ac85351735076e1128059043205fc08580d304824c840ed424187e205fc2be86a908d5089610c806100ca022c069834908d501660108059006e0704112857b26420fba112d3f10042024418c4059813612b425b80591fa6065c2af8021043206d4112875b1fa10896837907720f213ac7a34059813612dc256802103820164a04822520ee142483c422588a2089486c405981360164256802104820b548e9907a85ab12b43ad91d321b5090604d84ad096e3f4a02cc4ad00021e9c279852b0b9e160c10c84b709160ec4010850106a242c486c90791ef2195c019805920b60bbcb628381054e4cf4112c75921c9016612e805906ae089412082d50dd6438a112c7fd243608949f583110e5243921a8c4ad0b06008428583510a1e41dc3aa907d253a41ea287c4f30a56160c3d7875b21b50d4625684f30a5608641d8802106a2143c22889dd0e51143e326906f20ee3dd4825803304c2228c3aa87fd20fa486ca0f87288a1712b400087a709e614ac2e785830432122c1d8802105de5b141c082a7267a1144284907688a31d6c2284501895a12dc0109030876305fc0b281df0a4a2e742aa84dd0762026a10cc17f0432077c5ce93b88433086428045098eaa41f2280c44100423eaa10cc35d08823f4c3ad835d088200ec86c82191e9606d427983f1096645b4228421982fe11041ae90d90076008408f9651073a0864228c75721b9110601d80651ac50d262c1867f02fe265a167ced91d8a1d6c77042b58cba0ad214ac0db03ae468a0b0c16110a2216c8a187e508a106ee0bf84d502e6))) (q (ReplayFast.packedGroup 6 0x14c8e74087801e006c352865f0c5a0bbc0e1817b010e0c8c11f801906a202ac39f81fa811f003c00d86a50cbe0bbc0e1817b010e0c8c11f801906a207146fa8567027a00f4bb9808f0156391403981fd1dc502ae4b185a8811f1a9432f802f85f21bac228401b847e0c8c00d82fd0dbd006e17e800f054208fc17781c3064637d400d85cd06c214ac173872303f60cec17d86eb0d6e0a64aa981068037007c00782ef038605bc0e2823f014a05fc01780dd007a3e6c00d942e805f0c8c007801f0956012c34f82ef038a070c0b7817b02f2057408f823f014a37d40bf82530e7e00bc31d85d50552133c00280b302b20fec2169610805f094c01780ed06761aec20d85d7301207e42ec83d703b900be17d80f90c85007e11f800f05de07140e1815d064637d401782b50af6023c17e80ab2106007c87740abacda0cea047c00f05de070c0bd823f038a0fc415a8681011e15ec01783231bea4e5c1a881fb0b520be4a9f81f71e29023e12d86a5021e197c4a1402b81ba1b7c2d481fd1db63b443ad8ebe801f0c8c01580e7011e00ac06581c907fe001c07583192c2a094c05582b3036a0084310801b03a202940bf800f085a1602007c323001d032e01583230196034c007c00f02f603c2065c02b0646032c073c05908e605fc0b280110a4a4d9427e81b516bd032e015805908e6032c10c802b004201642398319064637d4099977b01ba0b2417c91f50896183c07381f70e1a1a6c0de81e11ca2160a099c02b02660244045802100b211cc1918df5028a0be407c81eb0682012a0a2c02b05aa0bfa099c08f0055032e18c8cbb096606b2010c3b9004100ae01583b50772032c48283af064610d41f381ff0b7a09e40998e2500e504ce191802b076a10d40ff971a819700ac1d783230172032c0df8505293604cc21a900e826700ac05c83af07720ed40658505064604cc039414388a61c3c75a4133819606fc01583af077202e491b83b51c4a10d4214944b09f61234a9b82c6819700ac05c83b5064606dc2bd80cd0e4e10d43a4402b814a05fc0e281c302f200ac00883fb1a9a04cc06d823f052a0f9c2ba80cb01720f641154133826600ac0088143038a092405c94032fb2032cc0741338482070a015c02b0386071408880a5064605fc393813304a60a2c003813d1f3650bc1b081ae82671c9c0888159008a144405c402b8266070c0bc81c5022202940bf8775047e051c0a2802a828f056402280a28287145c21f40cb838a070c0bc8d4d02860fec0bd80a5028e032c11f81db0825051e0eb817f017204142ba857b020206bc66883928267070c0bd81c5019602e42bd81af19a215d40bc80a502fe05940ff835303ae04cc21681fe8197070c0bd81c5199201140d78577019605940a381ff2e8a10b40e187a903ae02940bf813388660e4a065c04516ea11c2052c5c1004a099a029c22704fa014c37583b5003604cc15593f101960292155d0850ea643c2065c1d7038605e40b38df5064605fc37580250196040490c85d706ae14ac11f82b905fa0b9c36f82aa857303e417f835117560eac66c860f22121ccc44486c3169104ce37583b507f6006c16082b905fe00949f8813285730ae409f41338d560ed40e1813300de48b41de4133876a071409981c30d56159c1fd80110976050416e81951a9a34440ab826d08420e5c058810103a6258216ec17101fa1ee410942c185260bf415082c108fe0a4435142c1838635cc0a080dd05720e5c07c81e484fb09f421c4167827e059c9f7848c844f014c37583b521321d4c88040538dd60ed43a8874f212100460a38053224e089c10f83b522ee159c03b808b05824ee425b80f506d203341fc82dd05f2004418fc7410e621bac88b90a50eb6443216ec3b507f6350c4b6807d05fd0b0602983b50ace45dc1fd8147044e087c89381650346099c1608d432f9a25b2160c053076a449c8bb808b028e0fc426e93ab02ca155c39083b104ce068c18f848b00ee089c10f82f900221bacb7b874112da1a44216811706a9087e10e821f03810af653583550dbd014e16e8365067a0af40a3837f06420704270806108b6014c07a84e30a8e0a14b4b405386fe0cf418c931f0582014a1bfc147076a0712015c1db00550c0e1818e311fd60ea47e942dd8582051c0b283e706fe0c8423b82dc86ff05941f382c122ee4c7c16ecff51ffe0e947ed42c1857a051c16083b70d550b068bb829309c10af60a384dd07e20dfc9f8837f028e0c840e0806106d20b74066931f09ba17141fc82c1057a0652160c42105820f1a16ec147019a0dfc98f84dd0b8a0c841fc9651007218343a0839f087a0c3c16e437f828e03340e281bf076e1aac232433d8a2e05940a383f1076a5ecc26e803b22ed089e0a0833c81930dfc0638227095a032427e82131f75089e09f81df044d0fe61e6820e87af0f5c06280c115e90f5e0628bf4804b0f5c01243c78e620e7a178c52503760f1a170c6eb05e20b8219cc33902a9083610683f91bb63b1a1fcc561089108367508ed70ac63b22053c657014e08321d8c165028e5eb21cfc39f080a42dc1fc90e687330ec41cc44e1838a00ecb2840539f9e014c7ee44db988a042a052c1c3014a071215ac12b0976011415a44c181ca099a24ac14d027d0a2e14580168907149c37d846888af0f2c0414455824e) (q (ReplayFast.packedGroup 6 0x12cc003820f09ba154c0da8609039900be1ef8011005609b4219800f004e12dc0a080950916001c012801700421734294811b0f4e02d406e82f9059201142a5802f249a06ba022c00f004207041be83ee805f152c127802e8057040407a8433085a003c01384b70282024404a848b0116009400380170042010c1f5804f01f2581493482f905d60c7436f87050a5e004409780451bc200aa027c00703ce0ac40b5863f0162175c08d8705002214ba013c087004e001c007931f08d6001c04386670c160262013c007001e021c98f820f0042009c02781e7011e015417d824b08d64ee4344978d0d0a1f3202ac3c10dd63fba027c027000e021c107804f0e820152027c00f000e021c010804f05f6138499287410133003c01081ae809f003c01d9361000e4c7c3759418804f001c0078087263e083c013804f00aa00ec459820d00c2026c17d86eb07823b4a044c0db02ae09b421084bf0bae010c219823480ab003c003931f078d013e0078007263e021c01087410e7a1074235830d007611bc9b080550905009e00780070132009c04781e70e81009e0438517016e003c0038099004e4c7c010846b007611bc27184ef26c2013c05a91d5001e1adc1898483089e02249d782fe809f001c1ed83d307ca10dc39e870107b9009e003800f263e021c01083fd009e1b4423583130076138c2778701004e0b4c1e483e507ba10da04cc00f010e00841f7408f84124672043c00f000e462404c82913031013e00382f90ddd011612785a880375134a278a6b003500be0fb8ed480371cf40d7400f8036003c017843503e6001c017800f086a04fc28b9429075e0ee41da801b09de241412a8045264a3c040df848524720e6410a843c808b00bc21a80072852006c3a4402f801e006c00381c3287e02e40e293250d59009e06d866b27f60044a0d88ac801f001c00b801b001e04ac05c8141004e10d421980f502022d340e281c3008a0444017815908be013c11d82fd112d014602281d304da07c418d404f8036003c05c8027086a0714003801703860444022812b028210cc07a8101169a00bc0ac8549085a053401282a505b6075c2a782d9266602b405983792e8a07ec1698297015500be0038011280611c41a384e70c564eb449884cf04da00340ca40278036003c09581410172009c00883b52aa2500c5a697d8804f006c003802703ce103c13487270e821d22013c2a90036003c09581410172001c00b8027075e04d4a1e8b4d038a070c06e8e0107a601140b682db016a03e417d82eb1c7a07f475d4027800e1d0400d800f0256050401383b9169a06ba013c4fb0036003c0958141004a02e40038027038a06fc21784291bca1d24bf3802f04aa1c5475683eb0d661dfa017c0b9120a1d24780940b0831009e00d82490e91003e00380170036009c09f82ed094a00bc1da83b9075e014410f8087009e50ac66886350506003a043c0072851013e8fb804f23f6000cbc9828327fa1062029c63b2cb9013e214813f004a13ec319804f05063c043bf825480a310a421783af076a04fc01284fb000e006c0db806f01f647ec31a8ead07d6010c136819502321374027d5b10e91010e05782e503c500be013800723ee006c0e281c3022201bc07d91fb005e06542078269072900be20e838707a250f2013c00723ee005c00d8435038a070c088806f01f6009c06d8141034604140ba819508b218bc0ac4027800e10d40e1806f23f618cc31a80fb038a0444219842d029a47dc00d8027020a009407a8101005e06540e9826d1262175c2978011089e50acbe7402f803618bc78081ae804f10d40e180fb00361294844401f8c5a5d7200dc01f0036009c13180070499007e00d8007080e00bc00f82ec805f006c013802f080e001c00b8043027e12c4027805101fa090c69a825506a20a0c0f2977324d2014c0ac967e80a7001c00b977324d20564a0a4051800e005c0278157081e0ac4136842102e20fe400c93112aa2014417c807d288a01240db8731200a088c2d4405185fe5bc41fe96b92521013e06e917b05f203f494c826c8087001c00d801f804e007a017c01b000e009c00f8007004e005c17e82fb01ba0ee40e1802f041e1bac3dc8022805f001c207932903c9009e017826303ce001c01380170e5e05cc0a0804301f2122417e810701ba1b7c321882f0675010e003867f05f6182c352402f800e1d02013c67f000e182c974942926020a1c027401b804e1a04003801b00a2070a00fc1c70425006e10184ab000e0ee41de8203094e12ac1dc849506a20d8c1ad8681271a12641da8007043e003ebc991fa800f003c00381bb017a13542ba8290800f003c191800702ca00440ef8525095612c406a804b0df60b32003c00f047e02946fa8007076a0ee400d96b9086a10bc21484fb0a0e059c07e801f2e8a59d417f401b801e001c1dc83b5000a006ca228435003f08fc0e4813f0a0e037425888988037003c00383b9047e37d421a80fc800f003c177823f064637d40e2801b06a20064043867f0d06001c021977303f600bc0554007801e021c33f8683064608fc00d801905de0d4400393c9015607ea003c00f003e021c33f82ef096207140e1816f0d26001c17c805302b1021e007801b05de007c25881c5038605bc0bd86930d4a18b40478087000e0be40ac873f00a7) (ReplayFast.packedGroup 6 0x18ec11840af829a2202056c0c91f5d02ae2a985590a520296003937480f712c403d409b8e6224a2016c02d08a902660d884d880af05942928056812b05fc0778533030a4892048c093011a0072047c525032e0204063820b06ba06ec7404085873613ca02ac00701a10086010805480fb021403e83a5077e32ba042cddd19660ea46e5407d9b8e0dcc65540598a521372022c0a1041d00b6094812d13ed007e06d807d0282068c003808500fa00b400f8141008a117402c802901a2096c62f841704b603440c784392536021e2868ad4810b08fc03ed3e100b300b400f80b901b6096c03e817f00b20be48d5808b256901f6016801f017204ac2778141000e036c0688317010a126a02cc02d003e04ac0a0830f0dd60e3201fd3fb264a108a01ac3fb056209b403396ac805b036c003825b008e00d40d8802d2692099c0c69376806b096c0038035005a007c01f81b109b2027c02384b908b21bac09f821301a23fbc2c7808302c63d7a01fc25b003e001c01a8047027e00fc98081b1042613640e6403f84b6001c01f804701b6196426d403582fe096c0038047004d00b612d8007008e036c133802d000e096c02380db034500b6003825b2d9e00b412d8007007e016404f804705f2107c1ad8183093200d4b51865919d63b9c9aa83ff2a461f342fe814d0b7100b6003825b0362136402c809f008e007c25c89db26aa0be48d5802d0426085a02cc25b000e1434023c141013d00fe25a809e805b0944016826b04ca405c9c89014805b00fc016825d20c2158c82d403fa06a40cc2b18f6e803f001c00f807d08b2096c2208047007e094c1ce817f23f6125c068403f84b6007c023805900fa1104347803e80fb007c023814106b6060a02cc681094e4e340d3403f807e3892023c25b000e011c0329386808f011c01f801f05da0e7403884351c79011e00f868104b61a9425381410cb231141ce403f84b600fcc0e803f003e05041c1825b03e900fe12d801f010e011c047825b0c5211e423e803f028201f402c925901425cfa01fcdfd0282069c24c89d9007e22dc2658239046e001c00e832b058a04741b78326811f007c12d80db028201f4189866509b501f606d807c810f050406d8681094e197c189807d8992449410884c6808f011c00f405985960b240d34047800e050412d82ed073a08fc1ad85cb01a20bdc023810515aa241419882be808f0194bb7401f8406481412d801f1c9e5b8c1018435061e3ffa00fc203008e11cc12d801f00b2027a00fc01f0406028a023c00701a24c7c90280c71c81007e12d92fd04b61104902801f0d0e4dac9ab807d0006011c0438d6b011e474c237408f82fe118c2768525047a13e2043c66b27f64ed42764047a6ae000c9b5817f04b611049028047051207a464f93fd28a60ada023c08f26d5007e12d8441240a036c04384ef008e3904047948b287e0c5c00f8373060209842ce8e46811f481412d84411c7a036c0bf808b886a04c2023c08709c6096c02d82890cd6011c11b86d106261a2c045817f04e22724987408b84b613bc22080db062e001c0688085078a0c3c740408784b6021c045866b276a0e0a045d20504b61104712408784b6110490281f5088501f633186f8804300841104055809e077c02a40218562008401187330bf6061c61b40218562001c52f974500fa008401ec0c704163faa010c15703a6009401e8ad9009e06cc6248021088e0bcc604407d809e05cc35884b1059a015601e804f02ca001c52f8c530bf65a7c5a282b104fe008c61b860906ee1ab433f8f570a4e1cf201ec04f000e297c1598253001600f45a281d102ca5a7c629817f03be149401285d71f365b2417c8c08809f00240038a5f062a05541008c4e808b12ec261402b8dbe320416f80e31d510086003825703b203740b280c500421b7c0158ea71d520114707804f1d2604940d4819d06ea3a8c74d83a7076601849a593b92b81013e0ec80dd018a1b7c754811f2e561f6c3f091430f86040c070826d0efa0cea022c1d9018a0374753800704ae06ac27f402b83b203740628eb08043076406e80c5029a3ac200fce4108ea1594747906904be410200bc0c30f825caa007c01d0996145a003c007001e005c24a802100560a4c00f840d0912008a00fc01f2af6196c00887228057005c24a800f0042001c35683ef0c124ba400897a2804f036c0854017801e008400b814d04c60954200840f09ee10dc20f80f9004e3844a9d84d70c6e1bac127844c804f005c007800704aa57641498095090d005e003800f002e008403a8027012a02440a084b7005601141f683fd05fe01f40278f110675013e02783d722761b8a027c0dd059d0116015800f004e12dc0078021012a384417c943d000e0c7c107402f87a25cf2015c0270282003c2458025004210b421980f5020200bc02282d907be00ac3d387f9022e0702015c0f5004a003c013848b085a10cc0a08101005e011416c83df095a0244003820f002e005401581b502b21514247402b81ea00940078027091610b42198141020200bc02282d907be00ac13684b7000e00840e0896d0a8a0df42494045801e02542458021000e01143d3852f009e4992022c11502320702017c433085a003c0138095091600940228529005e1e9c1f5804f85460a9c17f4045802204040078027095a)))) (q (q (ReplayFast.packedGroup 6 0xac0b2806d07f601d41d982852d5601e401a80690a4a077c04880250162041a03cc0bd004a039a03ac421021e0ac40cb8003174a5dbc306934a80db00ac158840f0016065c036809f00062e94073820f25a60db403c85990c121a6c248402b805601d4136819701a901d6015800b0562103c0cb809301be01d41fd83b3050a0a4c9d28349069501d6015806d84da002cbbd82fd0067103c00586df006500ae136800b2ef6103c0cb945702c21b7c015803386ea0ab4754402b84da002cbbd8197013e0ac45d294570842043cbb7803b02c201d4019840f001603b40a580ed005604dc0364033881e1b7c0b18fed1f8a3e4475485a5018200ca0b1c60d081e1b7c13680e10016058c2d28fec82c72bbc6788adc82c3001413682f903c502ae25980e6814b059405580a50e4a149c26e4053a562014c2ac40cd819a12744d2833e82bf014c498411d8806016c116811c82b31ab41f78ad501f609220abc2852edd052e2d288e4828f031c0408e2f007b065c04f82930079051606d80e50dbd04fe1148344827b2524717413787ea46ca09ac575025e0612099c4cd020d015e24f804a8007000c02b41318006362a028c00300a1022e001808a825f000c14a412d80061282034c00300d104ae00181368253000c0f4412580060b6208fc00308490476001817c8237000c1f4411980062ee208bc003079d045600183cc821f000cb8c410d8006464a085c0032bad0426001924a820f000c2eb4103800604c207ec003021503d6001810881b3000c06c40f1800609b41fd804328660e741b240ef8d56001c06a40e780060682013c003004d038e001839c81b31204a1f820481af0624b3740d585f63aba069c003029a001c1ae852506ce0f5417840d185f61aaa065c00300d2089417840c986ba0bc2062c0f92202134479140bf800606ca020c003008213e406c40b5832e05a2053c6810729028e0b28f56807f001c01f409d800e150a023c0470c6100ce01980a68137001c3bd408581ca1ba203ec0070219004e012801280ef109c14d4071884e102202ec25b05ad00c627e833f02224ac4358937512dd00be15b82cd08c212949588084802f000c0b280530a965142007c0170622003c18a8727000e05543888f40802f0c4400783150e4e001c0aa8c8115f60e842f58017176a00bc0a58f49075a31a2017c311062a320457d8017176a137c070810704da134a00bc07f002d003e117800f07e60c443938aef02860e84361964b11a222a4a608aa5005e003c57786c30622050c393900314d651342a88274805f0eb417e86df2141003e389812906221c9c003809c800705fc001821300ba083c20087ed00e200c402a800702ae003c93497730c8a515c0a88198801f05fc001820f08020174109813f00ee0be401885bb062e33643f6800f008a19842e3802f2bca4e54af492f9030611aa017c07702fe000c10784010426017420e84370fda16ec18b8045000e055c2e585c928720f7c17186b30efe0d7c023872b005d01de0bf800302ae20c2007c07100ba10740bf85bb00060c5c0228661041e100410985cb0b921bec39487ed086e14341bb836b0586003c17f407180ba05fc001821304b101760bf85bb00060c5c35c8031041e055c6ad853d0fe2058420d809b2782135c4a5400382fe341c0bf8055000600762cc8fee801f0eb407a8259000e0be40078047013e06c495c807704a64dd2007c0f502fe01f2001c41d003a003c0bf8055000e47540e68071017e4e0c1c7819900060024443401d801e001c0bf8157003900be17a800901ae0792007c05d01ea05fc02a80070012003c017819b05760552017c0f5001205fc02a800702ae1cac0c780df083a2b540c98437070202641fe84010282041c4b382d0801f03d40bf8055000e055c017872b031e003c12c92b0805f03d4017817f00aa001c2dd85c5033e02b4900855526aa1f8c0e689d70e8101f6122805480df09ec4ee405d82fe01542cc8fdc803b342c0c740118956080a007c17f02ae171426e8ad509660e02006c165002205fc29281df004a0174051806f00fa175c007823f003a003413789c8803b0444904801d016209b2007c52502ca05fc2eb8111016a272400740b582fe2dd411984a308d901f6037805d014600440e9893b293202d41ac807c816b08fc93f924880df017405181df02fe07fc2928165019a0adc39080b503ae07542ea801d139201bc99186330cfe0a7403e838b01160a0205ac02507f605942eb84e3050210ac19782d881470044963814f03a60334230822480bb077c012852502fe0fec0b283a7083a0c1402e8909107e053c140405d83ae0e4a014c05d02ca47140088055014602d41d38ad5040e04440a780bd1d86150c6d4800d00ce030c064802901b2325c06240c9855e0c0a062c305083a0fec06c82d901ea3bd2061c5270a921cf433f80b8817b0fec1368043286502d602a818f281e57343a08421063601fc01180bd0325028e02a97170425017605a80a30426015468383a700b902f61d9843c814702d41e184fd03be009405b80bd0146057c69b837b193102de0ef8025078613f4345852502fe4df41fd816508f608fc252821d059a053c9918335003a10740eb82d8816b00440b280b509fa0d742568266816b084c0e380b387f600443a089dd074e0c1499a868d26aa) (q (ReplayFast.packedGroup 6 0x962004d167060a0fec00193a501060accb2f862f04e62a0c40b8b14800b459c1d0808300060acc5448817009d000e0a391670012002c1fd8005000605340008197002208fc00b80832f0e212c2d286bb002a369c4e980df083a0e9c182977d0036434413e40178002003405b401180060534002800b002200040148003000a002c00f809d0c160c141d3800907f605340cb978723de3b0c1a389dd2bc209ccb2b93a280230fec1f185c100b600940738267003e0e9c067809c801700240058003029a00040cb815503be005c047802f006210d400881590159005e8b38005000605341d183a1168a2a2458391bf05fa2c62005c00b0006084c2cc8015802a10d40cf40158002387c21a8112801700140cb800906490016001814d0002065c0e9800b0562005400e81552562039c05f8005004a005c21d80a30426071c07d80c2803b0ac4088826d00ce002c0cb801d0322008c03c96f101bd008e1588197022209b4033801d03220c141d383fb0006053417d824705f201dc20a814f06661da439e862e803b0fec00a82b104da019c210800b03a6000c00081972b66003406f8da7000a03dc17d801b2dbe007415a8025086a010c38f8410803b1a040119233086a103200dc23f097a04142bd857502020094092832d066a06ba00ac2b1001600040cb80c70102006c06f8005009a108400a401b80360d94158811104da019c0008197001a02f40c8401b86ca1084005819702aa059402880fd0036032428b401b8016065c0aa82b125620014210836500a209b4240846b002b1aac17d810a8007000c0cb8009023d000e004811b07f6065cbc38003002a0e5c12c9208802b065cbc383a72412074c13684210026010c19c4003848a0006000802b003a006c01e80030126065c94d8155065203ac09582668003002400183b3005600f400e801b012600540cb809b01be5f54000812b095e421a015c03d0036000c0468015032e00b41d98157069500768b3801d0036000c00a80a1005600d40e58f4122ce007400a8003005600d4004801b08ad00d61fd8877003d00ae00e80030012006c00a819723ce00d40aa83fb0056007a01ac28f0005006e00a803d007200f4001808d002a00740cb801b23ce044490482cd0e0e117c2548053067d006e00d80e680570c1413b89dc8037459c01e84b7002a000c00e84b3059a007c1d681af008a16640a080a105fa02cc00d833b02460e848474003802a00740cb81b10056000c04c8035007600dc0048150807700f4015801500734b4c0734035803e00e44ee80632f5d00ae0cb81b1002a00f400e802b006a00ec4f2801f2e1a048201dc02b005900d60158035002a0074016803993ca007a016d1670566007404185a5002a02840cb802c806b459c01582b3003a020c2d280150142065c01a802d839600b47a94035832e06c400e802b002a2794b8683fb007a00d401c834d06960c2439f847909e616f40454035803a065c0d8970d0056025c03284f30b7a022c0cd402b832e06c401b800902a500560cb8035007600ac00a81b1000601045d2803702a60a3407489dd1ca101060cb803b002a000c01a802b008247bc334860d1ca100568b3802b007a00ec01a86fb003a065c1d9804100961c848e28053002a04ec18383432c0e04fc36f804680a714940b2808d012604e40488053062608f4099405388f21cec0c584fc8097002401a804123de19a4015803d16ea1834049819701be01ba020d16700560fec01a801d015e053404280830b4a443a015c03d007600d40cb802b02ca000c292804101261374025814d0012065c01d803d006a00ac0018f010df6059429280930082137439f83ad083a4ac4442827b0709012e01e819707ee045c958812a807700d401d81150c1101062598371029a03d201dd167007a00ec01a8741083a1bec00e8197015e0c1439083a7266a277426c809923ce00540ea852900b20d0c159813f03de0af402080478dc60cec323403b806a1d0437d802b00764cd44ee403b806a00ac3a0801d032e01848f381570c1900aead8802a806b00740cb8035003e107401d84d90e56026418583ad26aa0e1a01dc03b003a00d400f8445022a1c9a01dc035007600f40b280e7095a040c0e68212807700f400e819709b2479c0558058806b00f401a833f095a039a01ac03d003a065c01a803b098212b402b8582807700d401e8727024200740cb806124164824b7a8157068900d601e80d7006a1c9c2228181074e0fec0cb800902ae026c9d24035807a03a412a84c10cc212b42c1804b03021bf404d872909ee1832015c727280210040a6815a803f356c8b3864a803b00740cb809f01aa09b200ec01f003a01a411f82b1032e0bec14f401f8562002c0158311032e007404992b104da103c00780e7019a12cc969820f00a6016478085990a661b9c7f7401d832e09b4a2b803b03620ac45d2802b0622103c005801f001e029406691d3003a083a00fc19704da4d24a2b802b07420c44207800b01b600d4023810305f225ec00f8435016900ae158815d04da103c0cb802b006a01b404f9457047e011c107934b269203c417c897b003e086c5c8406d84da065c06a82b1005601a40cb823f2b9a09b417d81e280d356cc071826d032e607c01d80d901de11aa01ac26d032e02fc06a809e80570ac413681d3032e) (ReplayFast.packedGroup 5 0x10d4ad982b10196103c03e84e3025200fc23392c90111002e0008009000e095c00282e1097e10d402a81d32b660ac406583650842042cb788eaf025e04d41ab83612f76104a004c00122ce001c07080f9022a288c89c82f914210016000800701c6095a001c001000e095c0718001000602a4003825700fa001402f84f103c6002406880b88013000400180a9000e095c00281e305d213d412a805509e20324272806b1ae249f40a482b10aea04b2002c001000e009c12b400384da000c00091670ba2001c12b80db00aa08fc07e820b037613c46ee80c90989000e8b38001000e09b403e89f70006020c08a8a2328ee23248df913d14221e4417c89f2800700040038257017e000402a8525000e095c06d835d05e213a40984001a2ce001400182b30002065c0cc800b001a19e400481650106169400786e31d4d003e8b3800b0012059404185a50002000c0028199032e0acc006867905f203cc09e400b8016003606d80088017045400182b30016003c00683fb07fa0374019400d80160454000800315aa00140048435001a0514653944d14d60bf400c873f0e910036210810f04da074c000800315aa00140cb800d05fa0be41dd92cf25210036000800315aa001400485bd033210840878197001a00940e9826d00860fac0e78279022a0acc005800f01ba00cc1d9833705fe01c4024807b1c4a07f42d4840b1d2500360008003010d002e13681d3022a0004001819915aa05940738103004a10c4005800d08d2057c083400d82ca108400281970b9a1494086400b804a0594210810f03a600140008197001a503c08695cd290236ca002c00502ca0026001800101162b52002c009000a107408795b3056209b420781d3032e002c00883fd05f20bf400a8435039e004c02183ea802b000402e80148023001420780090e4e000c0008011002e0e84010801b1c6e06947a0401b80060acc0a191bf0175005e393800305663edc0a18f3702ee46fc18a40158e4e000c15988ed00e63d02008c41d021e56cc158826d03a6065c21a83ad085e073c009931505fd002e002841d021e0ac4ad9826d03a6065c02d800b075a10bc0e783eb058e0b9417f400b8006000456a4009800a56cc158826d081e074c001819707f60e9c306830503de151403b811d037258f2002d1670106001400485a500063ce2004d16700060acc1e54005800a1074001800107f627941d3860d060a07bc00597a32cbe0e2431782730012590403f8ca3242900161c883a30022459c1d083a30106000c1598a89160e001409382fd05f6039412a80a10802053468081ed0cc21ca4084961b113d0046004800b829a))) (q (ReplayFast.packedGroup 2 0x1c002826d041601f44fb800304ae015400483e10106034c51191bf14220be437580c480133a0478c80ff1d9d0016000800704ae0154002800903a6103c15895b3097e032c21a800b05f6027c355800d0172029c1a7400d800200140048055000e095c06d81a30016025402183650842074c25f843307d6) (q (ReplayFast.packedGroup 1 0x15400181bb0d564a24292808307c2002478d4003a2ce0004003820b000a09b412b80db00aa000c08c809f01060f8478c800985f634c2001c00122ce) (ReplayFast.packedGroup 0 0x2001c12b80e322ce0004002826d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36937 : (runProg 6 (evenMask 217) (s36937,get4 s36937 0) p36937).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [27, 54] [12] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h56 h60 h63 h64 h72 h80 h88 h96 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u63 (R u56 (R u39 Z2795 39) 56) 63)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s36937 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R (R (R Z7479 u16 16) u55 55) u80 80),(R u1 Z18 1)⟩,⟨Z768,Z4909,Z768,Z768⟩,⟨(R u96 (R u93 Z1530 93) 96),Z5501,(R u96 (R u93 Z1530 93) 96),(R u96 (R u93 Z1530 93) 96)⟩,⟨(R u109 Z2365 109),(R Z6690 u55 55),(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u8 Z159 8),Z3737,(R Z7706 u40 40),(R u8 Z159 8)⟩,⟨Z1025,Z5049,Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z5800,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2604 113),(R Z6863 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4101,(R (R Z7819 u55 55) u108 108),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1254,Z5185,Z1254,Z1254⟩,⟨Z1973,(R Z6230 u64 64),Z1973,Z1973⟩,⟨(R u113 Z2933 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4324,Z554,Z554⟩,⟨Z1404,Z5327,Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z6416,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3205,(R Z7377 u108 108),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3564,Z7513,(R u1 Z36 1)⟩,⟨Z901,Z4932,Z901,Z901⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5557,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R Z2485 u80 80),Z6773,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z193 u72 72),Z3817,Z7724,(R Z193 u72 72)⟩,⟨(R u93 Z1070 93),Z5078,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1842,Z5980,Z1842,Z1842⟩,⟨Z2670,Z6930,Z2670,Z2670⟩⟩,⟨⟨Z466,Z4152,(R Z7847 u64 64),Z466⟩,⟨Z1328,Z5215,Z1328,Z1328⟩,⟨(R u45 Z2089 45),(R (R Z6306 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2992,(R (R Z7157 u64 64) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z574,Z4431,Z574,Z574⟩,⟨(R u60 Z1429 60),Z5361,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u60 Z2256 60),Z6516,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3323,(R (R Z7417 u16 16) u80 80),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3639,Z7555,(R u65 Z68 65)⟩,⟨Z957,Z4957,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5615,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6799 u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3863,(R Z7745 u40 40),(R u8 Z261 8)⟩,⟨(R u88 Z1124 88),Z5103,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1870 u108 108),Z6024,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u56 Z2747 56),(R Z6988 u55 55),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z498,Z4195,Z498,Z498⟩,⟨Z1352,Z5241,Z1352,Z1352⟩,⟨Z2160,(R (R Z6332 u16 16) u80 80),Z2160,Z2160⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7199 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4556,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5421,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z6562,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3393,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R Z7612 u108 108),(R u65 Z116 65)⟩,⟨Z993,Z4993,Z993,Z993⟩,⟨Z1753,Z5675,Z1753,Z1753⟩,⟨(R u113 Z2553 113),(R Z6835 u55 55),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z300,Z3885,(R (R Z7781 u64 64) u108 108),Z300⟩,⟨(R (R Z1173 u24 24) u55 55),Z5133,(R (R Z1173 u24 24) u55 55),(R (R Z1173 u24 24) u55 55)⟩,⟨(R Z1950 u40 40),Z6146,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2785,(R Z7026 u64 64),Z2785,Z2785⟩⟩,⟨⟨Z518,Z4247,Z518,Z518⟩,⟨Z1383,Z5280,Z1383,Z1383⟩,⟨Z2197,Z6364,Z2197,Z2197⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R Z7300 u16 16) u80 80) u108 108),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4651,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1494 93),Z5448,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R Z6636 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3455,(R (R (R Z7463 u16 16) u40 40) u80 80),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R (R (R Z7484 u16 16) u55 55) u80 80),(R u65 Z22 65)⟩,⟨(R Z774 u80 80),Z4915,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1534 93),Z5519,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6704,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩⟩,⟨⟨Z175,Z3756,(R Z7710 u40 40),Z175⟩,⟨Z1029,Z5060,Z1029,Z1029⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u113 Z2614 113),(R (R Z6868 u64 64) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40),Z4122,(R Z7824 u108 108),(R (R (R (R u8 Z378 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1287 93),Z5196,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),Z6260,(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z1998 39) u40 40) u47 47) u55 55)⟩,⟨Z2946,Z7122,Z2946,Z2946⟩⟩,⟨⟨Z558,Z4351,Z558,Z558⟩,⟨Z1409,Z5335,Z1409,Z1409⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3209,(R (R Z7402 u16 16) u80 80),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7518 u55 55),(R u1 Z40 1)⟩,⟨Z920,Z4939,Z920,Z920⟩,⟨(R u96 (R u88 Z1637 88) 96),Z5572,(R u96 (R u88 Z1637 88) 96),(R u96 (R u88 Z1637 88) 96)⟩,⟨(R u113 Z2506 113),(R (R Z6783 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3829,Z7730,(R u65 Z221 65)⟩,⟨(R u93 Z1083 93),Z5083,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5992,Z1848,Z1848⟩,⟨(R Z2678 u124 124),(R (R Z6941 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z475,Z4164,Z475,Z475⟩,⟨Z1333,Z5222,Z1333,Z1333⟩,⟨(R u109 Z2116 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2996 u124 124),(R Z7162 u64 64),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z581,Z4449,Z581,Z581⟩,⟨Z1441,Z5380,Z1441,Z1441⟩,⟨Z2260,Z6524,Z2260,Z2260⟩,⟨Z3331,(R (R Z7434 u16 16) u80 80),Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z87,Z3649,(R Z7565 u64 64),Z87⟩,⟨Z979,Z4964,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5623,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2524 49),(R Z6805 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,Z3873,(R Z7752 u108 108),Z281⟩,⟨(R u88 Z1133 88),Z5110,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u109 Z1905 109),(R Z6074 u108 108),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2754,Z7007,Z2754,Z2754⟩⟩,⟨⟨Z502,Z4207,Z502,Z502⟩,⟨Z1356,Z5249,Z1356,Z1356⟩,⟨Z2171,(R (R Z6338 u16 16) u80 80),Z2171,Z2171⟩,⟨(R u60 Z3054 60),Z7245,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4571,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5426,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R Z6576 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3410,(R (R Z7450 u16 16) u80 80),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7621,(R u65 Z126 65)⟩,⟨Z1003,Z5014,Z1003,Z1003⟩,⟨Z1759,Z5691,Z1759,Z1759⟩,⟨(R u113 Z2557 113),(R Z6841 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4052,(R Z7786 u64 64),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u88 Z1179 88),Z5151,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1957,(R Z6166 u64 64),Z1957,Z1957⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R Z7053 u16 16) u80 80),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z536,Z4266,Z536,Z536⟩,⟨Z1389,Z5296,Z1389,Z1389⟩,⟨Z2209,(R Z6376 u108 108),Z2209,Z2209⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z718 u80 80),Z4675,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1498 93),Z5467,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2337 45),(R Z6648 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3462,(R (R (R (R Z7467 u16 16) u40 40) u64 64) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4922,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1564 29),Z5527,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6732,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩⟩,⟨⟨Z182,Z3761,(R (R Z7714 u55 55) u108 108),Z182⟩,⟨(R u88 Z1033 88),Z5066,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1826,Z5954,Z1826,Z1826⟩,⟨Z2626,(R Z6873 u64 64),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z434 65),Z4126,(R Z7830 u108 108),(R u65 Z434 65)⟩,⟨Z1307,Z5202,Z1307,Z1307⟩,⟨(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),Z6272,(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2002 39) u40 40) u47 47) u55 55)⟩,⟨(R u60 Z2962 60),(R Z7127 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z562,Z4372,Z562,Z562⟩,⟨Z1413,Z5345,Z1413,Z1413⟩,⟨(R u60 Z2248 60),Z6440,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R Z7406 u16 16) u80 80),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3235 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,(R Z7532 u108 108),(R u1 Z44 1)⟩,⟨Z929,Z4945,Z929,Z929⟩,⟨(R u96 Z1645 96),Z5591,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2510 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3835,Z7735,(R u65 Z233 65)⟩,⟨Z1102,Z5090,Z1102,Z1102⟩,⟨Z1856,(R Z6004 u108 108),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z486,Z4171,Z486,Z486⟩,⟨Z1341,Z5228,Z1341,Z1341⟩,⟨Z2136,(R (R (R Z6317 u16 16) u40 40) u80 80),Z2136,Z2136⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7169 u55 55) u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R Z590 u16 16),Z4475,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1447,Z5397,Z1447,Z1447⟩,⟨(R u45 Z2298 45),Z6536,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3339,(R (R Z7438 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3671,Z7582,(R u1 Z91 1)⟩,⟨Z983,Z4972,Z983,Z983⟩,⟨Z1733,Z5638,Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z3877,(R Z7762 u64 64),Z291⟩,⟨Z1140,Z5118,Z1140,Z1140⟩,⟨Z1924,Z6094,Z1924,Z1924⟩,⟨Z2770,(R Z7017 u108 108),Z2770,Z2770⟩⟩,⟨⟨Z506,Z4220,Z506,Z506⟩,⟨Z1360,Z5256,Z1360,Z1360⟩,⟨Z2182,(R (R Z6344 u16 16) u80 80),Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R Z7272 u108 108),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4595,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1485 93),Z5434,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2324 109),Z6592,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3427,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7689 u40 40),(R u65 Z130 65)⟩,⟨(R Z1015 u24 24),Z5023,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1763,Z5754,Z1763,Z1763⟩,⟨(R u49 Z2577 49),(R Z6848 u40 40),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z343,Z4068,(R (R (R Z7799 u40 40) u55 55) u108 108),Z343⟩,⟨(R u88 Z1184 88),Z5159,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1963,Z6182,Z1963,Z1963⟩,⟨(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z7072 u16 16) u80 80),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2864 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z543,Z4295,Z543,Z543⟩,⟨Z1393,Z5314,Z1393,Z1393⟩,⟨(R Z2215 u47 47),(R Z6388 u55 55),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3180 u61 61) u64 64),Z7321,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z722,Z4702,Z722,Z722⟩,⟨(R u29 Z1506 29),Z5475,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2357 109),(R Z6660 u55 55),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3467,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3538,Z7495,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5549,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨Z2475,(R (R Z6764 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R Z189 u72 72),Z3765,(R Z7719 u55 55),(R Z189 u72 72)⟩,⟨Z1042,Z5073,Z1042,Z1042⟩,⟨Z1833,(R (R Z5970 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u60 (R u56 Z2645 56) 60),Z6912,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4136,(R (R Z7839 u55 55) u64 64),(R u65 Z447 65)⟩,⟨Z1321,Z5209,Z1321,Z1321⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R Z6296 u16 16) u80 80),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2982,(R Z7152 u108 108),Z2982,Z2982⟩⟩,⟨⟨Z567,Z4402,Z567,Z567⟩,⟨(R u60 Z1422 60),Z5354,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2252 60),(R Z6504 u40 40),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3317,(R (R Z7412 u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R (R Z7551 u64 64) u108 108),(R u65 Z64 65)⟩,⟨Z933,Z4952,Z933,Z933⟩,⟨Z1659,Z5608,Z1659,Z1659⟩,⟨(R u113 Z2514 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z249 8),Z3858,(R Z7740 u64 64),(R u8 Z249 8)⟩,⟨(R Z1118 u24 24),Z5096,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1865 u108 108),(R Z6016 u55 55),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2734,(R Z6984 u40 40),Z2734,Z2734⟩⟩,⟨⟨Z492,Z4184,Z492,Z492⟩,⟨Z1345,Z5235,Z1345,Z1345⟩,⟨Z2156,(R (R (R Z6324 u16 16) u80 80) u108 108),Z2156,Z2156⟩,⟨Z3041,(R (R (R Z7195 u16 16) u80 80) u108 108),Z3041,Z3041⟩⟩,⟨⟨Z599,Z4492,Z599,Z599⟩,⟨(R u96 Z1456 96),Z5406,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6548,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3357,(R (R Z7442 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z7588,(R u1 Z102 1)⟩,⟨Z988,Z4981,Z988,Z988⟩,⟨Z1749,Z5666,Z1749,Z1749⟩,⟨(R u113 Z2549 113),(R Z6831 u40 40),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3881,(R Z7776 u108 108),(R Z295 u72 72)⟩,⟨(R Z1169 u24 24),Z5125,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1945 u40 40),Z6126,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2781 u120 120),(R (R Z7021 u64 64) u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z510,Z4234,Z510,Z510⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨(R Z2186 u108 108),Z6352,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u60 Z3068 60),(R (R Z7294 u16 16) u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z671,Z4603,Z671,Z671⟩,⟨(R u93 Z1489 93),Z5441,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,(R Z6620 u40 40),Z2329,Z2329⟩,⟨Z3439,(R (R Z7459 u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3722,Z7699,(R u8 Z147 8)⟩,⟨(R u88 Z1020 88),Z5037,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1799,Z5777,Z1799,Z1799⟩,⟨(R u49 Z2590 49),Z6854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4087,(R Z7803 u40 40),(R (R Z350 u72 72) u103 103)⟩,⟨(R u96 (R u88 Z1229 88) 96),Z5173,(R u96 (R u88 Z1229 88) 96),(R u96 (R u88 Z1229 88) 96)⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R Z2916 u61 61),(R (R Z7076 u16 16) u80 80),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z547,Z4313,Z547,Z547⟩,⟨Z1400,Z5320,Z1400,Z1400⟩,⟨Z2232,Z6406,Z2232,Z2232⟩,⟨Z3195,Z7364,Z3195,Z3195⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4905,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u29 Z1510 29),Z5489,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2361 109),(R Z6672 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3496,(R (R (R Z7475 u16 16) u55 55) u80 80),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R (R Z7480 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z771 u80 80),Z4911,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),Z5514,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6692 u55 55),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3738,(R Z7707 u40 40),(R u8 Z160 8)⟩,⟨(R u88 Z1026 88),Z5057,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1814 u103 103),Z5802,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z6865 u55 55) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4103,(R Z7820 u108 108),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1255 29),Z5193,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,(R (R Z6234 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u113 Z2934 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨Z1406,Z5330,Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R Z6422 u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3206,Z7386,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3566,(R Z7515 u108 108),(R u1 Z37 1)⟩,⟨Z906,Z4935,Z906,Z906⟩,⟨(R u93 Z1590 93),Z5566,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6779 u16 16) u80 80),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z194,Z3823,(R Z7726 u64 64),Z194⟩,⟨(R u93 Z1076 93),Z5079,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1844 u40 40),Z5986,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z6935 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z469,Z4155,(R (R Z7851 u55 55) u64 64),Z469⟩,⟨Z1329,Z5216,Z1329,Z1329⟩,⟨(R u45 Z2090 45),(R (R Z6308 u16 16) u80 80),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R Z2993 u124 124),(R Z7159 u55 55),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z575,Z4443,Z575,Z575⟩,⟨(R u60 Z1433 60),Z5373,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2257,(R Z6517 u55 55),Z2257,Z2257⟩,⟨Z3325,(R (R (R Z7419 u16 16) u55 55) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3641,(R Z7556 u64 64),(R u65 Z69 65)⟩,⟨Z959,Z4959,Z959,Z959⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5618,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z6800,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3864,(R Z7748 u108 108),(R u8 Z262 8)⟩,⟨(R u88 Z1125 88),Z5105,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1871,(R Z6028 u64 64),Z1871,Z1871⟩,⟨(R u56 Z2748 56),Z6989,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z499,Z4198,Z499,Z499⟩,⟨Z1353,Z5242,Z1353,Z1353⟩,⟨Z2161,(R (R (R Z6333 u16 16) u55 55) u80 80),Z2161,Z2161⟩,⟨(R Z3049 u124 124),(R (R Z7200 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4563,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1471 29),Z5422,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6564,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3395,(R (R Z7447 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,Z7618,(R u65 Z117 65)⟩,⟨Z997,Z4996,Z997,Z997⟩,⟨Z1755,Z5678,Z1755,Z1755⟩,⟨(R u113 Z2554 113),(R Z6838 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u8 Z302 8),Z3886,(R Z7783 u55 55),(R u8 Z302 8)⟩,⟨(R u88 Z1175 88),Z5136,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1951,(R Z6154 u55 55),Z1951,Z1951⟩,⟨(R Z2786 u120 120),Z7028,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z519,Z4248,Z519,Z519⟩,⟨Z1384,Z5283,Z1384,Z1384⟩,⟨Z2198,Z6366,Z2198,Z2198⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7301 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z696,Z4655,Z696,Z696⟩,⟨(R u93 Z1495 93),Z5449,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z6638 u55 55) u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3456,(R (R (R (R Z7464 u16 16) u40 40) u55 55) u80 80),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R (R (R (R Z7485 u16 16) u55 55) u64 64) u80 80),(R u65 Z23 65)⟩,⟨Z776,Z4916,Z776,Z776⟩,⟨(R u93 Z1535 93),Z5522,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2435,(R Z6708 u64 64),Z2435,Z2435⟩⟩,⟨⟨Z176,Z3758,(R (R Z7711 u40 40) u64 64),Z176⟩,⟨Z1030,Z5061,Z1030,Z1030⟩,⟨Z1820,Z5841,Z1820,Z1820⟩,⟨(R u113 Z2615 113),Z6869,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40),Z4123,(R (R Z7826 u64 64) u108 108),(R (R (R (R u8 Z379 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1292 93),Z5198,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R u39 Z1999 39) u40 40) u47 47),(R Z6266 u108 108),(R (R (R u39 Z1999 39) u40 40) u47 47),(R (R (R u39 Z1999 39) u40 40) u47 47)⟩,⟨(R u60 Z2947 60),(R Z7124 u55 55),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z559,Z4352,Z559,Z559⟩,⟨Z1410,Z5338,Z1410,Z1410⟩,⟨Z2244,Z6432,Z2244,Z2244⟩,⟨(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R (R Z7403 u16 16) u40 40) u80 80),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3579,Z7519,(R u1 Z41 1)⟩,⟨Z923,Z4940,Z923,Z923⟩,⟨(R u96 Z1639 96),Z5575,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u113 Z2507 113),(R (R Z6784 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7732 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1088 93),Z5086,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),(R (R (R Z6942 u16 16) u55 55) u80 80),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z476,Z4165,Z476,Z476⟩,⟨Z1335,Z5223,Z1335,Z1335⟩,⟨(R u109 Z2121 109),(R (R Z6313 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z7164,Z2997,Z2997⟩⟩,⟨⟨Z585,Z4451,Z585,Z585⟩,⟨Z1442,Z5384,Z1442,Z1442⟩,⟨(R u60 Z2261 60),Z6528,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3333,(R (R Z7435 u16 16) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7579,Z88⟩,⟨Z980,Z4966,Z980,Z980⟩,⟨Z1712,Z5632,Z1712,Z1712⟩,⟨(R u49 Z2525 49),Z6807,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z282,Z3874,(R (R Z7753 u64 64) u108 108),Z282⟩,⟨(R u88 Z1134 88),Z5113,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z1906 109),(R Z6076 u108 108),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,(R Z7008 u64 64),Z2759,Z2759⟩⟩,⟨⟨Z503,Z4215,Z503,Z503⟩,⟨Z1357,Z5251,Z1357,Z1357⟩,⟨Z2172,(R (R Z6340 u16 16) u80 80),Z2172,Z2172⟩,⟨(R u60 Z3055 60),(R Z7258 u108 108),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4572,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z5429,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z6578,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3412,(R (R Z7451 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7622 u64 64),(R u65 Z127 65)⟩,⟨Z1004,Z5015,Z1004,Z1004⟩,⟨Z1760,Z5693,Z1760,Z1760⟩,⟨(R u113 Z2558 113),Z6842,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u39 Z316 39),Z4055,Z7788,(R u39 Z316 39)⟩,⟨(R u88 Z1180 88),Z5152,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1960,(R (R Z6174 u16 16) u80 80),Z1960,Z1960⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),Z7057,(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z539,Z4268,Z539,Z539⟩,⟨Z1390,Z5298,Z1390,Z1390⟩,⟨(R Z2210 u47 47),Z6378,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7307,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z719 u80 80),Z4676,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1499 93),Z5468,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2338 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3463,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3533,Z7490,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4923,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1565 29),Z5530,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R Z6733 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z183,Z3762,(R Z7715 u108 108),Z183⟩,⟨(R u88 Z1034 88),Z5067,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1827,Z5958,Z1827,Z1827⟩,⟨Z2628,(R (R Z6902 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z440 65),Z4130,Z7834,(R u65 Z440 65)⟩,⟨Z1309,Z5203,Z1309,Z1309⟩,⟨(R (R (R u39 Z2003 39) u47 47) u55 55),Z6284,(R (R (R u39 Z2003 39) u47 47) u55 55),(R (R (R u39 Z2003 39) u47 47) u55 55)⟩,⟨Z2965,(R Z7146 u40 40),Z2965,Z2965⟩⟩,⟨⟨Z563,Z4373,Z563,Z563⟩,⟨Z1416,Z5346,Z1416,Z1416⟩,⟨Z2249,Z6444,Z2249,Z2249⟩,⟨(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R (R (R Z7407 u16 16) u55 55) u80 80),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63),(R u63 (R (R (R Z3237 u47 47) u55 55) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,Z7533,(R u1 Z45 1)⟩,⟨Z930,Z4946,Z930,Z930⟩,⟨(R u96 (R u88 Z1647 88) 96),Z5592,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u113 Z2511 113),(R (R Z6788 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3837,(R Z7737 u55 55),(R u65 Z239 65)⟩,⟨Z1114,Z5092,Z1114,Z1114⟩,⟨Z1857,Z6006,Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6948,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z488,Z4172,Z488,Z488⟩,⟨Z1342,Z5229,Z1342,Z1342⟩,⟨Z2150,(R (R (R Z6318 u16 16) u40 40) u80 80),Z2150,Z2150⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7171 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R Z591 u16 16),Z4480,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u96 Z1450 96),Z5398,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u45 Z2299 45),(R Z6542 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3341,(R (R Z7439 u16 16) u80 80),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3672,Z7583,(R u1 Z92 1)⟩,⟨Z984,Z4973,Z984,Z984⟩,⟨Z1735,Z5641,Z1735,Z1735⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z3878,(R (R Z7769 u40 40) u108 108),Z292⟩,⟨Z1146,Z5120,Z1146,Z1146⟩,⟨Z1930,Z6102,Z1930,Z1930⟩,⟨Z2777,(R (R Z7018 u55 55) u108 108),Z2777,Z2777⟩⟩,⟨⟨Z507,Z4227,Z507,Z507⟩,⟨Z1362,Z5268,Z1362,Z1362⟩,⟨(R Z2183 u108 108),(R (R (R Z6346 u16 16) u64 64) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u60 Z3062 60),(R Z7275 u108 108),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4596,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1486 93),Z5436,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2325 109),Z6596,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3433,(R (R Z7455 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R Z7690 u108 108),Z139⟩,⟨(R u88 Z1016 88),Z5024,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1765,Z5759,Z1765,Z1765⟩,⟨(R u49 Z2578 49),(R Z6849 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4075,(R (R Z7800 u40 40) u108 108),(R Z347 u72 72)⟩,⟨Z1186,Z5160,Z1186,Z1186⟩,⟨Z1964,Z6192,Z1964,Z1964⟩,⟨(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R Z7073 u16 16) u80 80),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64),(R (R u56 (R (R (R Z2865 u24 24) u40 40) u55 55) 56) u64 64)⟩⟩,⟨⟨Z544,Z4296,Z544,Z544⟩,⟨Z1394,Z5315,Z1394,Z1394⟩,⟨Z2229,Z6392,Z2229,Z2229⟩,⟨(R (R Z3181 u61 61) u64 64),Z7326,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z724,Z4703,Z724,Z724⟩,⟨(R u29 Z1507 29),Z5476,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2358 109),Z6664,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3488,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3540,Z7496,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4928,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5552,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R Z2482 u108 108),Z6765,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3769,Z7720,(R Z190 u72 72)⟩,⟨(R u29 Z1044 29),Z5074,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R (R Z5972 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u60 (R u56 Z2646 56) 60),(R (R Z6917 u16 16) u80 80),(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4143,Z7840,(R u65 Z452 65)⟩,⟨Z1322,Z5210,Z1322,Z1322⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R Z6298 u16 16) u80 80),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2989,(R (R Z7154 u55 55) u108 108),Z2989,Z2989⟩⟩,⟨⟨Z568,Z4403,Z568,Z568⟩,⟨(R u60 Z1423 60),Z5356,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2253,(R Z6508 u108 108),Z2253,Z2253⟩,⟨Z3318,(R (R Z7414 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,Z7552,(R u65 Z65 65)⟩,⟨Z934,Z4953,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5610,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z250 8),Z3859,(R (R Z7741 u40 40) u108 108),(R u8 Z250 8)⟩,⟨(R Z1119 u24 24),Z5097,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1866 u108 108),Z6018,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 Z2736 56),(R Z6985 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z495,Z4190,Z495,Z495⟩,⟨Z1347,Z5237,Z1347,Z1347⟩,⟨Z2157,(R (R Z6326 u16 16) u80 80),Z2157,Z2157⟩,⟨Z3045,(R (R Z7196 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨Z605,Z4495,Z605,Z605⟩,⟨(R Z1463 u124 124),Z5410,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R Z6556 u55 55),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3359,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3679,Z7599,(R u1 Z103 1)⟩,⟨Z989,Z4982,Z989,Z989⟩,⟨Z1750,Z5667,Z1750,Z1750⟩,⟨(R u113 Z2550 113),(R Z6832 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3882,(R (R Z7778 u55 55) u108 108),(R Z296 u72 72)⟩,⟨(R (R Z1170 u24 24) u55 55),Z5128,(R (R Z1170 u24 24) u55 55),(R (R Z1170 u24 24) u55 55)⟩,⟨(R Z1946 u40 40),Z6130,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2782 u120 120),Z7022,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z511,Z4235,Z511,Z511⟩,⟨Z1370,Z5275,Z1370,Z1370⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨(R u60 Z3072 60),(R (R Z7296 u16 16) u80 80),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4615,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1490 93),Z5444,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),(R Z6624 u40 40),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3451,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3726,(R Z7701 u55 55),(R u8 Z148 8)⟩,⟨(R u88 Z1021 88),Z5040,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1800,Z5781,Z1800,Z1800⟩,⟨(R u49 Z2591 49),(R (R Z6856 u40 40) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4095,(R Z7805 u40 40),(R (R Z351 u72 72) u103 103)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z5176,(R u96 (R u88 Z1232 88) 96),(R u96 (R u88 Z1232 88) 96)⟩,⟨Z1969,(R Z6220 u55 55),Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z548,Z4314,Z548,Z548⟩,⟨Z1401,Z5321,Z1401,Z1401⟩,⟨Z2235,Z6408,Z2235,Z2235⟩,⟨Z3196,(R Z7371 u40 40),Z3196,Z3196⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4906,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u96 (R u93 Z1527 93) 96),Z5492,(R u96 (R u93 Z1527 93) 96),(R u96 (R u93 Z1527 93) 96)⟩,⟨(R u109 Z2362 109),(R Z6676 u55 55),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3498,(R (R Z7476 u16 16) u80 80),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3508,(R (R Z7481 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z772 u80 80),Z4912,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5515,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R Z6694 u55 55),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z161,Z3739,(R (R Z7708 u40 40) u55 55),Z161⟩,⟨(R u88 Z1027 88),Z5058,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1815,Z5805,Z1815,Z1815⟩,⟨(R u113 Z2612 113),(R Z6866 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R u8 Z376 8) u24 24) u40 40),Z4104,(R Z7821 u108 108),(R (R (R u8 Z376 8) u24 24) u40 40)⟩,⟨(R u93 Z1281 93),Z5194,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R (R Z6236 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u113 Z2939 113),(R Z7120 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,Z4345,Z556,Z556⟩,⟨Z1407,Z5333,Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R Z6424 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3207,(R (R Z7398 u16 16) u80 80),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,Z7516,(R u1 Z38 1)⟩,⟨Z907,Z4937,Z907,Z907⟩,⟨(R u93 Z1591 93),Z5567,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6780 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R Z7728 u55 55),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),Z5081,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1845,Z5988,Z1845,Z1845⟩,⟨(R (R Z2676 u120 120) u124 124),(R (R (R Z6938 u16 16) u40 40) u80 80),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z471,Z4156,Z471,Z471⟩,⟨Z1330,Z5217,Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z6309 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2994 u124 124),Z7160,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z579,Z4444,Z579,Z579⟩,⟨(R Z1434 u32 32),Z5375,(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u60 Z2258 60),(R Z6518 u55 55),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3327,(R (R Z7421 u16 16) u80 80),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3642,(R Z7560 u64 64),(R u65 Z70 65)⟩,⟨Z960,Z4960,Z960,Z960⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5619,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z6801,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3866,(R Z7749 u108 108),(R u8 Z263 8)⟩,⟨Z1127,Z5108,Z1127,Z1127⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6042 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u56 Z2749 56),(R Z6991 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z500,Z4200,Z500,Z500⟩,⟨Z1354,Z5245,Z1354,Z1354⟩,⟨Z2162,(R (R (R Z6334 u16 16) u55 55) u80 80),Z2162,Z2162⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4564,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1473 29),Z5424,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),(R Z6572 u40 40),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3397,(R (R Z7448 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7619 u55 55),(R u65 Z118 65)⟩,⟨Z998,Z4997,Z998,Z998⟩,⟨Z1756,Z5687,Z1756,Z1756⟩,⟨(R u113 Z2555 113),Z6839,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3946,Z7784,(R u8 Z308 8)⟩,⟨(R u88 Z1177 88),Z5148,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1954,(R Z6156 u55 55),Z1954,Z1954⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),(R Z7030 u64 64),(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z522,Z4254,Z522,Z522⟩,⟨Z1385,Z5292,Z1385,Z1385⟩,⟨Z2199,Z6368,Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7303 u16 16) u55 55) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z714,Z4656,Z714,Z714⟩,⟨(R u93 Z1496 93),Z5464,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2335 45),(R (R Z6640 u55 55) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3458,(R (R (R Z7465 u16 16) u40 40) u80 80),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R (R Z7486 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4919,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5525,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R (R Z2456 u40 40) u47 47) u64 64),Z6714,(R (R (R Z2456 u40 40) u47 47) u64 64),(R (R (R Z2456 u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z177,Z3759,(R Z7712 u108 108),Z177⟩,⟨Z1031,Z5063,Z1031,Z1031⟩,⟨Z1821,Z5845,Z1821,Z1821⟩,⟨(R u113 Z2616 113),(R Z6870 u55 55),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4124,(R (R Z7828 u55 55) u108 108),(R u1 Z408 1)⟩,⟨(R u93 Z1293 93),Z5199,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R (R u39 Z2000 39) u40 40) u55 55),(R Z6268 u108 108),(R (R (R u39 Z2000 39) u40 40) u55 55),(R (R (R u39 Z2000 39) u40 40) u55 55)⟩,⟨(R u60 Z2958 60),Z7125,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z560,Z4362,Z560,Z560⟩,⟨Z1411,Z5340,Z1411,Z1411⟩,⟨(R u60 Z2245 60),(R Z6434 u55 55),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R (R Z7404 u16 16) u80 80) u108 108),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R Z7521 u64 64),(R u1 Z42 1)⟩,⟨Z926,Z4942,Z926,Z926⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5579,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u113 Z2508 113),(R (R (R Z6785 u16 16) u40 40) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7733 u40 40),(R u65 Z227 65)⟩,⟨Z1091,Z5088,Z1091,Z1091⟩,⟨Z1851,Z5996,Z1851,Z1851⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z6943 u16 16) u80 80),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z478,Z4167,Z478,Z478⟩,⟨Z1336,Z5225,Z1336,Z1336⟩,⟨(R u109 Z2122 109),(R (R Z6314 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2998 u124 124),(R Z7167 u55 55),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4452,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u96 Z1444 96),Z5385,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u60 Z2262 60),(R Z6532 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3335,(R (R (R Z7436 u16 16) u40 40) u80 80),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3656,(R Z7580 u40 40),(R u1 Z89 1)⟩,⟨Z981,Z4967,Z981,Z981⟩,⟨Z1723,Z5633,Z1723,Z1723⟩,⟨(R u49 Z2526 49),(R Z6810 u40 40),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z283,Z3875,Z7757,Z283⟩,⟨(R u88 Z1135 88),Z5115,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 Z1917 109),Z6078,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,(R Z7011 u40 40),Z2768,Z2768⟩⟩,⟨⟨Z504,Z4216,Z504,Z504⟩,⟨Z1358,Z5252,Z1358,Z1358⟩,⟨Z2179,(R (R Z6341 u16 16) u80 80),Z2179,Z2179⟩,⟨(R u60 Z3056 60),(R Z7266 u40 40),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4583,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5431,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2322 109),Z6580,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3417,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,Z7624,(R u65 Z128 65)⟩,⟨Z1005,Z5016,Z1005,Z1005⟩,⟨Z1761,Z5696,Z1761,Z1761⟩,⟨Z2574,(R Z6844 u55 55),Z2574,Z2574⟩⟩,⟨⟨(R u39 Z320 39),Z4056,(R (R Z7797 u40 40) u108 108),(R u39 Z320 39)⟩,⟨(R u88 Z1181 88),Z5155,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1961,(R (R Z6176 u16 16) u80 80),Z1961,Z1961⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),Z7062,(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z541,Z4291,Z541,Z541⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨(R Z2211 u47 47),Z6384,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3158,Z7309,Z3158,Z3158⟩⟩,⟨⟨(R Z720 u80 80),Z4687,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1500,Z5471,Z1500,Z1500⟩,⟨(R u45 Z2339 45),Z6656,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3464,(R (R (R Z7469 u16 16) u80 80) u108 108),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3534,Z7492,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4924,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5542,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z6749 u16 16) u80 80),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩⟩,⟨⟨Z187,Z3763,(R Z7716 u108 108),Z187⟩,⟨Z1035,Z5068,Z1035,Z1035⟩,⟨Z1828,Z5962,Z1828,Z1828⟩,⟨(R u60 (R u56 Z2633 56) 60),Z6906,(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R Z7836 u64 64),(R u65 Z441 65)⟩,⟨Z1315,Z5206,Z1315,Z1315⟩,⟨Z2067,Z6286,Z2067,Z2067⟩,⟨Z2978,(R (R Z7148 u40 40) u55 55),Z2978,Z2978⟩⟩,⟨⟨Z564,Z4374,Z564,Z564⟩,⟨(R u60 Z1417 60),Z5347,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 Z2250 60),(R Z6448 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u96 Z3306 96),(R (R Z7409 u16 16) u80 80),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R Z7546 u108 108),(R u65 Z62 65)⟩,⟨Z931,Z4947,Z931,Z931⟩,⟨(R u96 (R u88 Z1650 88) 96),Z5593,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u113 Z2512 113),(R (R (R Z6789 u16 16) u55 55) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z244,Z3841,Z7738,Z244⟩,⟨(R Z1116 u24 24),Z5093,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,Z6008,Z1860,Z1860⟩,⟨(R u113 Z2726 113),(R Z6955 u55 55),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z489,Z4182,Z489,Z489⟩,⟨Z1343,Z5230,Z1343,Z1343⟩,⟨Z2151,(R (R (R Z6320 u16 16) u40 40) u80 80),Z2151,Z2151⟩,⟨(R u60 Z3009 60),(R (R Z7173 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z593,Z4487,Z593,Z593⟩,⟨(R u96 Z1451 96),Z5401,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u45 Z2301 45),(R Z6544 u108 108),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3351,(R (R (R Z7440 u16 16) u55 55) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3674,Z7585,(R u1 Z99 1)⟩,⟨Z985,Z4974,Z985,Z985⟩,⟨Z1736,Z5645,Z1736,Z1736⟩,⟨(R u49 Z2531 49),Z6816,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z3879,(R Z7770 u40 40),Z293⟩,⟨Z1148,Z5121,Z1148,Z1148⟩,⟨Z1934,(R (R Z6110 u16 16) u80 80),Z1934,Z1934⟩,⟨Z2778,(R Z7019 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z508,Z4229,Z508,Z508⟩,⟨Z1365,Z5270,Z1365,Z1365⟩,⟨(R Z2184 u108 108),(R (R (R Z6348 u16 16) u64 64) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u60 Z3066 60),Z7280,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4599,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1487 93),Z5437,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),(R (R Z6604 u40 40) u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3434,(R (R (R Z7457 u16 16) u55 55) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7697 u40 40),Z141⟩,⟨Z1017,Z5027,Z1017,Z1017⟩,⟨(R u39 Z1770 39),Z5772,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2579 49),Z6850,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4076,(R (R Z7801 u40 40) u108 108),(R (R Z348 u72 72) u103 103)⟩,⟨Z1200,Z5163,Z1200,Z1200⟩,⟨Z1966,(R Z6208 u108 108),Z1966,Z1966⟩,⟨(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R (R Z7074 u16 16) u40 40) u80 80),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64),(R (R u56 (R (R Z2866 u24 24) u40 40) 56) u64 64)⟩⟩,⟨⟨Z545,Z4305,Z545,Z545⟩,⟨Z1395,Z5317,Z1395,Z1395⟩,⟨Z2230,Z6396,Z2230,Z2230⟩,⟨(R (R Z3182 u61 61) u64 64),Z7344,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z741,Z4704,Z741,Z741⟩,⟨(R u29 Z1508 29),Z5479,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2359 109),Z6666,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3489,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3542,Z7498,(R u65 Z34 65)⟩,⟨Z883,Z4930,Z883,Z883⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5553,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6766,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z191,Z3810,Z7721,Z191⟩,⟨(R u29 Z1050 29),Z5075,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1838,Z5974,Z1838,Z1838⟩,⟨(R u60 Z2648 60),Z6923,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z455,Z4144,(R Z7841 u64 64),Z455⟩,⟨Z1323,Z5212,Z1323,Z1323⟩,⟨Z2083,(R (R Z6300 u16 16) u80 80),Z2083,Z2083⟩,⟨Z2990,(R Z7155 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z569,Z4404,Z569,Z569⟩,⟨Z1427,Z5357,Z1427,Z1427⟩,⟨(R u60 Z2254 60),Z6510,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3319,(R (R (R Z7415 u16 16) u40 40) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R Z7553 u55 55),(R u65 Z66 65)⟩,⟨Z936,Z4954,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5611,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z6793,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z255,Z3860,(R Z7742 u40 40),Z255⟩,⟨(R Z1121 u24 24),Z5100,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1868 u108 108),Z6020,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2738 56),Z6986,(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z496,Z4192,Z496,Z496⟩,⟨Z1348,Z5238,Z1348,Z1348⟩,⟨Z2158,(R (R Z6328 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7197 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4553,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),Z5418,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z6558,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3361,(R (R Z7444 u16 16) u80 80),Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3680,(R Z7606 u40 40),(R u1 Z104 1)⟩,⟨Z991,Z4986,Z991,Z991⟩,⟨Z1751,Z5670,Z1751,Z1751⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3883,(R Z7779 u108 108),(R Z297 u72 72)⟩,⟨(R (R Z1171 u24 24) u55 55),Z5131,(R (R Z1171 u24 24) u55 55),(R (R Z1171 u24 24) u55 55)⟩,⟨(R Z1947 u40 40),Z6136,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R Z2783 u120 120),(R Z7023 u55 55),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z512,Z4236,Z512,Z512⟩,⟨Z1374,Z5278,Z1374,Z1374⟩,⟨(R Z2188 u108 108),Z6360,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7298 u16 16) u80 80),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4616,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1492 93),Z5445,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),(R Z6630 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3452,(R (R (R (R Z7461 u16 16) u40 40) u80 80) u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3733,Z7702,(R u8 Z152 8)⟩,⟨(R u88 Z1022 88),Z5042,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1801,Z5796,Z1801,Z1801⟩,⟨(R u113 Z2602 113),(R Z6857 u40 40),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4099,(R Z7806 u40 40),(R Z352 u103 103)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z5178,(R u96 (R u88 Z1238 88) 96),(R u96 (R u88 Z1238 88) 96)⟩,⟨Z1971,Z6224,Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R (R (R Z7078 u16 16) u55 55) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4316,Z550,Z550⟩,⟨Z1402,Z5322,Z1402,Z1402⟩,⟨(R Z2236 u108 108),Z6410,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3198,(R Z7375 u40 40),Z3198,Z3198⟩⟩,⟨⟨(R Z750 u47 47),Z4907,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u96 (R u93 Z1528 93) 96),Z5494,(R u96 (R u93 Z1528 93) 96),(R u96 (R u93 Z1528 93) 96)⟩,⟨(R u109 Z2363 109),Z6680,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3500,(R (R Z7477 u16 16) u80 80),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u65 Z21 65)⟩,⟨(R Z773 u80 80),Z4914,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1533 93),Z5516,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),(R Z6696 u55 55),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z165,Z3741,(R Z7709 u40 40),Z165⟩,⟨(R u88 Z1028 88),Z5059,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1817 u103 103),Z5809,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2613 113),(R Z6867 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40),Z4115,(R (R Z7822 u64 64) u108 108),(R (R (R (R u8 Z377 8) u16 16) u24 24) u40 40)⟩,⟨(R u93 Z1286 93),Z5195,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6240,Z1976,Z1976⟩,⟨Z2942,(R Z7121 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z557,Z4347,Z557,Z557⟩,⟨Z1408,Z5334,Z1408,Z1408⟩,⟨Z2241,Z6426,Z2241,Z2241⟩,⟨Z3208,(R (R Z7400 u16 16) u80 80),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,Z7517,(R u1 Z39 1)⟩,⟨Z908,Z4938,Z908,Z908⟩,⟨(R u93 Z1593 93),Z5570,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z218,Z3827,(R (R Z7729 u55 55) u64 64),Z218⟩,⟨(R u93 Z1082 93),Z5082,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,Z5990,Z1847,Z1847⟩,⟨(R Z2677 u120 120),(R (R (R Z6939 u16 16) u80 80) u108 108),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z472,Z4163,Z472,Z472⟩,⟨Z1332,Z5220,Z1332,Z1332⟩,⟨(R u109 Z2115 109),(R (R Z6310 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2995 u124 124),Z7161,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z580,Z4447,Z580,Z580⟩,⟨(R u96 Z1440 96),Z5377,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u60 Z2259 60),(R Z6520 u55 55),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3328,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R (R Z7563 u55 55) u64 64),(R u65 Z71 65)⟩,⟨Z970,Z4961,Z970,Z970⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5620,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2523 49),Z6804,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3868,(R (R Z7750 u55 55) u108 108),Z267⟩,⟨(R u88 Z1132 88),Z5109,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6058,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u56 Z2750 56),(R Z7002 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z501,Z4203,Z501,Z501⟩,⟨Z1355,Z5248,Z1355,Z1355⟩,⟨Z2170,(R (R (R Z6336 u16 16) u55 55) u80 80),Z2170,Z2170⟩,⟨(R Z3051 u127 127),Z7239,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z618,Z4567,Z618,Z618⟩,⟨(R u29 Z1474 29),Z5425,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R Z6574 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3399,(R (R (R Z7449 u16 16) u55 55) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7620,(R u65 Z125 65)⟩,⟨Z999,Z5000,Z999,Z999⟩,⟨Z1757,Z5688,Z1757,Z1757⟩,⟨(R u113 Z2556 113),(R Z6840 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4051,Z7785,(R u39 (R u8 Z309 8) 39)⟩,⟨(R u88 Z1178 88),Z5150,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1956,Z6158,Z1956,Z1956⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7036 u64 64),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z531,Z4260,Z531,Z531⟩,⟨Z1388,Z5293,Z1388,Z1388⟩,⟨Z2203,(R Z6374 u108 108),Z2203,Z2203⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z715,Z4667,Z715,Z715⟩,⟨(R u93 Z1497 93),Z5466,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2336 45),(R Z6644 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3460,(R (R (R Z7466 u16 16) u40 40) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4921,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1553,Z5526,Z1553,Z1553⟩,⟨(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R Z6716 u16 16) u80 80),(R (R (R Z2457 u16 16) u40 40) u47 47),(R (R (R Z2457 u16 16) u40 40) u47 47)⟩⟩,⟨⟨Z181,Z3760,(R Z7713 u108 108),Z181⟩,⟨(R u88 Z1032 88),Z5064,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R u113 Z2617 113),Z6872,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z429,Z4125,(R (R (R Z7829 u55 55) u64 64) u108 108),Z429⟩,⟨Z1304,Z5201,Z1304,Z1304⟩,⟨(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),Z6270,(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55),(R (R (R (R u39 Z2001 39) u40 40) u47 47) u55 55)⟩,⟨(R u60 Z2959 60),Z7126,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z561,Z4364,Z561,Z561⟩,⟨Z1412,Z5343,Z1412,Z1412⟩,⟨Z2246,(R Z6436 u55 55),Z2246,Z2246⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7405 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,Z7522,(R u1 Z43 1)⟩,⟨Z927,Z4943,Z927,Z927⟩,⟨(R u96 (R u88 Z1643 88) 96),Z5588,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u113 Z2509 113),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z7734 u108 108),(R u65 Z232 65)⟩,⟨Z1095,Z5089,Z1095,Z1095⟩,⟨Z1854,(R Z6002 u108 108),Z1854,Z1854⟩,⟨(R u113 Z2708 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z483,Z4168,Z483,Z483⟩,⟨Z1337,Z5226,Z1337,Z1337⟩,⟨Z2133,(R (R Z6316 u16 16) u80 80),Z2133,Z2133⟩,⟨Z2999,(R Z7168 u55 55),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),Z4474,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u96 Z1445 96),Z5388,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2264,Z6534,Z2264,Z2264⟩,⟨Z3337,(R (R (R Z7437 u16 16) u80 80) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3658,(R Z7581 u108 108),(R u1 Z90 1)⟩,⟨Z982,Z4970,Z982,Z982⟩,⟨Z1729,Z5636,Z1729,Z1729⟩,⟨(R u49 Z2528 49),(R Z6811 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z3876,(R Z7758 u64 64),Z290⟩,⟨(R u88 Z1137 88),Z5117,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1920 u103 103),Z6084,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,(R Z7016 u108 108),Z2769,Z2769⟩⟩,⟨⟨Z505,Z4219,Z505,Z505⟩,⟨Z1359,Z5253,Z1359,Z1359⟩,⟨Z2180,(R (R Z6342 u16 16) u80 80),Z2180,Z2180⟩,⟨(R u60 Z3060 60),(R (R Z7271 u40 40) u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4584,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2323 109),(R Z6588 u55 55),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3424,(R (R (R Z7453 u16 16) u40 40) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,Z7688,(R u65 Z129 65)⟩,⟨Z1009,Z5019,Z1009,Z1009⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩⟩,⟨⟨Z340,Z4064,(R (R Z7798 u40 40) u108 108),Z340⟩,⟨(R u88 Z1183 88),Z5158,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1962,Z6178,Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7071 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z542,Z4292,Z542,Z542⟩,⟨Z1392,Z5305,Z1392,Z1392⟩,⟨(R Z2212 u47 47),(R Z6386 u55 55),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7314,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R Z721 u80 80),Z4688,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1505 29),Z5474,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),(R Z6658 u55 55),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R (R (R Z7470 u16 16) u55 55) u80 80) u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3536,(R Z7494 u108 108),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4925,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2469,Z6761,Z2469,Z2469⟩⟩,⟨⟨(R Z188 u72 72),Z3764,Z7718,(R Z188 u72 72)⟩,⟨Z1039,Z5071,Z1039,Z1039⟩,⟨Z1832,Z5966,Z1832,Z1832⟩,⟨(R u60 (R u56 Z2639 56) 60),Z6911,(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4134,(R Z7838 u55 55),(R u65 Z446 65)⟩,⟨Z1318,Z5208,Z1318,Z1318⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R Z6294 u16 16) u80 80),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2979,(R (R Z7151 u40 40) u64 64),Z2979,Z2979⟩⟩,⟨⟨Z565,Z4401,Z565,Z565⟩,⟨Z1421,Z5350,Z1421,Z1421⟩,⟨Z2251,Z6500,Z2251,Z2251⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R Z7550 u108 108),(R u65 Z63 65)⟩,⟨Z932,Z4950,Z932,Z932⟩,⟨(R u96 (R Z1655 u80 80) 96),Z5596,(R u96 (R Z1655 u80 80) 96),(R u96 (R Z1655 u80 80) 96)⟩,⟨(R u113 Z2513 113),(R (R Z6790 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z247,Z3854,Z7739,Z247⟩,⟨(R Z1117 u24 24),Z5095,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1863,(R Z6014 u55 55),Z1863,Z1863⟩,⟨Z2731,(R Z6958 u64 64),Z2731,Z2731⟩⟩,⟨⟨Z491,Z4183,Z491,Z491⟩,⟨Z1344,Z5233,Z1344,Z1344⟩,⟨Z2152,(R (R (R Z6322 u16 16) u80 80) u108 108),Z2152,Z2152⟩,⟨(R u63 Z3018 63),(R (R Z7191 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨Z594,Z4491,Z594,Z594⟩,⟨Z1453,Z5403,Z1453,Z1453⟩,⟨(R u45 Z2306 45),Z6546,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3352,(R (R Z7441 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,(R Z7587 u64 64),(R u1 Z101 1)⟩,⟨Z986,Z4977,Z986,Z986⟩,⟨Z1737,Z5663,Z1737,Z1737⟩,⟨(R u49 Z2532 49),(R Z6817 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3880,(R Z7773 u40 40),(R Z294 u72 72)⟩,⟨Z1165,Z5122,Z1165,Z1165⟩,⟨Z1943,(R (R Z6112 u16 16) u80 80),Z1943,Z1943⟩,⟨Z2780,(R Z7020 u108 108),Z2780,Z2780⟩⟩,⟨⟨Z509,Z4231,Z509,Z509⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨(R Z2185 u108 108),Z6350,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u60 Z3067 60),(R Z7291 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4600,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1488 93),Z5438,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),(R Z6608 u40 40),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3436,(R (R Z7458 u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3721,(R Z7698 u108 108),(R u8 Z146 8)⟩,⟨Z1018,Z5036,Z1018,Z1018⟩,⟨Z1789,Z5774,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R Z6852 u55 55),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4083,(R (R (R Z7802 u40 40) u64 64) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R u88 Z1228 88),Z5172,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1967,Z6210,Z1967,Z1967⟩,⟨Z2893,(R (R (R Z7075 u16 16) u80 80) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z546,Z4306,Z546,Z546⟩,⟨Z1396,Z5318,Z1396,Z1396⟩,⟨Z2231,(R Z6400 u64 64),Z2231,Z2231⟩,⟨(R Z3183 u61 61),Z7347,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4904,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u29 Z1509 29),Z5488,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2360 109),Z6668,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3495,(R (R Z7474 u16 16) u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,(R Z7500 u64 64),Z35⟩,⟨Z894,Z4931,Z894,Z894⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5554,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6772 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z7722 u64 64),(R Z192 u72 72)⟩,⟨(R u29 Z1057 29),Z5076,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1840 u40 40),Z5978,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2664,(R Z6925 u108 108),Z2664,Z2664⟩⟩,⟨⟨Z459,Z4151,(R (R Z7845 u55 55) u64 64),Z459⟩,⟨Z1327,Z5213,Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R (R Z6305 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,(R Z7156 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z573,Z4424,Z573,Z573⟩,⟨(R u60 Z1428 60),Z5358,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2255,Z6512,Z2255,Z2255⟩,⟨Z3320,(R (R (R Z7416 u16 16) u80 80) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7554,(R u65 Z67 65)⟩,⟨Z941,Z4956,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5612,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6795,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z258 8),Z3861,(R (R Z7744 u40 40) u55 55),(R u8 Z258 8)⟩,⟨(R u88 Z1122 88),Z5102,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1869 u108 108),Z6022,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2744,Z6987,Z2744,Z2744⟩⟩,⟨⟨Z497,Z4194,Z497,Z497⟩,⟨Z1349,Z5240,Z1349,Z1349⟩,⟨Z2159,(R (R Z6330 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7198 u16 16) u55 55) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4555,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1469 29),Z5419,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z6560,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3392,(R (R (R Z7445 u16 16) u40 40) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R (R Z7611 u40 40) u64 64),(R u65 Z115 65)⟩,⟨Z992,Z4989,Z992,Z992⟩,⟨Z1752,Z5674,Z1752,Z1752⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3884,(R Z7780 u108 108),(R Z299 u72 72)⟩,⟨(R (R Z1172 u24 24) u55 55),Z5132,(R (R Z1172 u24 24) u55 55),(R (R Z1172 u24 24) u55 55)⟩,⟨(R Z1948 u40 40),(R Z6142 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2784 u120 120),Z7024,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z515,Z4246,Z515,Z515⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7299 u16 16) u40 40) u80 80),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z694 u16 16),Z4649,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1493 93),Z5447,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2332 45),(R Z6632 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3454,(R (R (R Z7462 u16 16) u40 40) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3735,(R (R Z7705 u40 40) u108 108),(R u8 Z158 8)⟩,⟨Z1024,Z5045,Z1024,Z1024⟩,⟨(R Z1812 u103 103),Z5797,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z6859 u40 40) u55 55),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4100,(R (R Z7816 u40 40) u64 64),(R u8 Z354 8)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),Z5181,(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1972,Z6226,Z1972,Z1972⟩,⟨(R u113 Z2928 113),(R (R Z7079 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4318,Z551,Z551⟩,⟨Z1403,Z5325,Z1403,Z1403⟩,⟨(R Z2237 u108 108),Z6414,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3202,(R (R Z7376 u40 40) u64 64),Z3202,Z3202⟩⟩,⟨⟨Z767,Z4908,Z767,Z767⟩,⟨(R u96 (R u93 Z1529 93) 96),Z5497,(R u96 (R u93 Z1529 93) 96),(R u96 (R u93 Z1529 93) 96)⟩,⟨(R u109 Z2364 109),(R Z6688 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3503,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36937 ok36937)
