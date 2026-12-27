import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s14076 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 101164465176588) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 119311039013063) (lf 132507057856689) (lf 13087260736)) (node (node (lf 44531361882121) (lf 972885284000301124) (lf 44531361882121) (lf 44531361882121)) (lf 712787) (lf 1040507) (lf 1117002666804314128)) (node (lf 1333088032240467976) (lf 6510338135) (lf 3391829) (lf 112158642372654)) (node (lf 499763) (lf 108807751488355205487591464) (lf 131952334995472) (lf 1117010363385905238))) (node (node (node (lf 2483134469) (lf 1441806) (lf 2483134469) (lf 2483134469)) (lf 5167996939) (lf 8121131061) (lf 138546787385411)) (node (node (lf 5838659603) (lf 15973417070) (lf 5838659603) (lf 5838659603)) (lf 12544308438262711091220) (lf 3293443) (lf 1135043453861691408)) (node (lf 3154485291) (lf 1876163) (lf 3195235) (lf 900818887963639860)) (node (lf 2621505) (lf 15906726091) (lf 107213927219244) (lf 101164466003980))) (node (node (node (lf 13355786375) (lf 114361557975062) (lf 13355786375) (lf 13355786375)) (lf 130305886822541) (lf 69827109511255) (lf 92365419511824)) (node (node (lf 1335331) (lf 8560262142076933308496) (lf 1335331) (lf 1335331)) (lf 6510288983) (lf 3309861) (lf 94564442816556)) (node (lf 1062946280693858444) (lf 7852630117) (lf 3539321) (lf 131948912312374)) (node (lf 918844288368394372) (lf 139104396091621) (lf 98966986031156) (lf 96766150230024))) (node (node (node (lf 1155085) (lf 108864000622662) (lf 1155085) (lf 1155085)) (lf 7583965201) (lf 136905775554793) (lf 4295409680)) (node (lf 8412490009117514285188) (lf 680011) (lf 3375425) (lf 4295409710)) (node (lf 134702591025301) (lf 16577798375) (lf 3539327) (lf 131949851967552)) (node (lf 48933703852103) (lf 8523735147) (lf 117660831105088) (lf 1071957875511640072)))) (node (node (node (node (lf 1335429) (lf 11812306956) (lf 1335429) (lf 1335429)) (lf 119310502109321) (lf 1085498367919587504) (lf 112156629106755)) (node (node (lf 1225023080250834952) (lf 13289062470) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 14430134419) (lf 14020088513050675216444) (lf 1080976068271767568)) (node (lf 97318121824393) (lf 1040479) (lf 3490135) (lf 136347495694382)) (node (lf 417835) (lf 136904835915977) (lf 8456265744) (lf 1135024762298269782))) (node (node (node (lf 10000343173) (lf 14496235534) (lf 10000343173) (lf 10000343173)) (lf 1053954476615417994) (lf 136905641320629) (lf 8456503363)) (node (node (lf 5972877321) (lf 108864805060676) (lf 5972877321) (lf 5972877321)) (lf 119311441748167) (lf 3449251) (lf 92363272077352)) (node (lf 11068532865973856059428) (lf 1892547) (lf 3178857) (lf 1116991671688233012)) (node (lf 614467) (lf 68726792478797) (lf 10939187246) (lf 891820483057057819))) (node (node (node (lf 1140924423) (lf 101166882258980) (lf 1140924423) (lf 1140924423)) (lf 8707854107422429315212) (lf 69826975162423) (lf 963864884028997648)) (node (node (lf 1368227) (lf 130855843250256) (lf 1368227) (lf 1368227)) (lf 729161) (lf 3391789) (lf 94564442882092)) (node (lf 1360147563759845390) (lf 15638241477) (lf 3391869) (lf 109959619084352)) (node (lf 98531217821732469624815622) (lf 132507057627309) (lf 10939269174) (lf 828753600028393480))) (node (node (node (lf 9887797121270128132100) (lf 135252279689334) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 53331750395921) (lf 136905775456441) (lf 8456159248)) (node (lf 30239724216359) (lf 1728715) (lf 3506497) (lf 112155286831150)) (node (lf 134152768102548) (lf 16040911047) (lf 94568939094032) (lf 8855355999663247949896)) (node (lf 44535120437257) (lf 131957436268774) (lf 131952334995520) (lf 7969876220142187741192)))) (node (node (node (node (lf 1335431) (lf 7969876222341210996748) (lf 1335431) (lf 1335431)) (lf 128107668906121) (lf 16577896691) (lf 112161125810252)) (node (node (lf 1220629) (lf 13960151120) (lf 1220629) (lf 1220629)) (lf 7852466245) (lf 16980541660) (lf 1080981565829988368)) (node (lf 101716705222793) (lf 1585320401457348688) (lf 3375457) (lf 1135043453861691438)) (node (lf 8389140541) (lf 136905372803273) (lf 918826693899681832) (lf 136347898544224))) (node (node (node (lf 13221601413) (lf 972874286468104212) (lf 13221601413) (lf 13221601413)) (lf 44535388872717) (lf 136905641205941) (lf 131952335110256)) (node (node (lf 153937533648916) (lf 8560262135479863541828) (lf 153937533648916) (lf 153937533648916)) (lf 118761685926086) (lf 3375377) (lf 92365419708456)) (node (lf 97318390243469) (lf 1925283) (lf 3375473) (lf 6442975286)) (node (lf 1663171) (lf 62129722466349) (lf 6442827811) (lf 972886377069330459))) (node (node (node (lf 92368171745412) (lf 1107986674409717796) (lf 92368171745412) (lf 92368171745412)) (lf 12322920488879407054918) (lf 136905775440087) (lf 112155286683664)) (node (lf 88255274378863047984037892) (lf 136903762043081) (lf 3522863) (lf 7896125292435443646508)) (node (lf 16107577512) (lf 16443547845) (lf 3506557) (lf 117654187327552)) (node (lf 1035937878814244998) (lf 9298240007368016167116) (lf 131952334995510) (lf 972874285662797832))) (node (node (node (lf 13758734477) (lf 13960085584) (lf 13758734477) (lf 13758734477)) (lf 62127843385361) (lf 136904835801273) (lf 6442975248)) (node (lf 126455112851618) (lf 6510321741) (lf 3162439) (lf 136347495432238)) (node (lf 65424633159703) (lf 15503777959) (lf 10939269136) (lf 963882476886474828)) (node (lf 57730333810761) (lf 16040935654) (lf 136347495456832) (lf 7969930263337716285448)))) (node (node (node (node (lf 1597579) (lf 96768163627022) (lf 1597579) (lf 1597579)) (lf 8560262142083443769480) (lf 8389566579) (lf 1135024762163740739)) (node (node (lf 12147925139) (lf 1108013064030961768) (lf 12147925139) (lf 12147925139)) (lf 12544308438262711205956) (lf 1720444884832141406) (lf 136347495694352)) (node (lf 8560118009301034123428) (lf 106994141370981130044981282) (lf 3490145) (lf 918833285130879028)) (node (lf 21475369020) (lf 9150666052579048063176) (lf 94568939110444) (lf 891787497707888648))) (node (node (node (lf 1105927) (lf 12349472790) (lf 1105927) (lf 1105927)) (lf 100344827885064449117683724) (lf 1117027414004498612) (lf 138549404876924)) (node (node (lf 1220749) (lf 127556503011396) (lf 1220749) (lf 1220749)) (lf 1777753) (lf 3424537) (lf 1080956277062631464)) (node (lf 96768634421388) (lf 8929278100447367282850) (lf 3252619) (lf 109957605818422)) (node (lf 97926681079912863791333380) (lf 139104396091627) (lf 138549404860462) (lf 101164196675592))) (node (node (node (lf 109962438189188) (lf 11812519974) (lf 109962438189188) (lf 109962438189188)) (lf 5436448785) (lf 2039929) (lf 98960341893136)) (node (lf 125905692598437) (lf 761939) (lf 3359031) (lf 1135001672419639340)) (node (lf 1482805) (lf 7986815079) (lf 3408255) (lf 136347495694400)) (node (lf 44535120453701) (lf 62129856897071) (lf 109964249595968) (lf 891813890416492552))) (node (node (node (lf 3154255887) (lf 15973351534) (lf 3154255887) (lf 3154255887)) (lf 16107839692) (lf 9187586568371679461560) (lf 8456241168)) (node (lf 22542605918217) (lf 8389369933) (lf 3539277) (lf 1080973869248479278)) (node (lf 136901614280873) (lf 108807751488355205487820872) (lf 117653516083216) (lf 112158642536524)) (node (lf 99135164195684672269221896) (lf 1657386792662171728) (lf 138551552344128) (lf 118756383326216))))) (node (node (node (node (node (lf 1106053) (lf 828753600296828940) (lf 1106053) (lf 1106053)) (lf 128107668906183) (lf 132507057660081) (lf 109957605818435)) (node (node (lf 1224988445433233416) (lf 1044942878038360132) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 942163) (lf 2072701) (lf 1135017065582231568)) (node (lf 1333122667058085896) (lf 794719) (lf 3424597) (lf 117654187327534)) (node (lf 499755) (lf 108807751488355205353373736) (lf 136350381572112) (lf 1135024762163822678))) (node (node (node (lf 2483200005) (lf 118759604551694) (lf 2483200005) (lf 2483200005)) (lf 15772262603) (lf 8389566565) (lf 138551552344160)) (node (node (lf 5838921751) (lf 16376070260) (lf 5838921751) (lf 5838921751)) (lf 1761367) (lf 3326211) (lf 136347898544144)) (node (lf 3020251147) (lf 1876131) (lf 3260771) (lf 918833286473154612)) (node (lf 1597507) (lf 16040943819) (lf 1080958479508570156) (lf 882782497342185484))) (node (node (node (lf 13356032135) (lf 14496235542) (lf 13356032135) (lf 13356032135)) (lf 8117504253868195217548) (lf 69827109511223) (lf 94561087356944)) (node (node (lf 303139) (lf 8707836094666878156880) (lf 303139) (lf 303139)) (lf 6510288969) (lf 3326245) (lf 7896017206044386557996)) (node (lf 61026049777679) (lf 7315693637) (lf 3187075) (lf 136347495694390)) (node (lf 1026930679425286276) (lf 132507057823917) (lf 98962489499700) (lf 792723703497785352))) (node (node (node (lf 24740152582155) (lf 114361558761552) (lf 24740152582155) (lf 24740152582155)) (lf 53331750395977) (lf 136905775554777) (lf 6442893328)) (node (lf 8412526037914533249156) (lf 104576584825608356753915930) (lf 3408193) (lf 112155286749230)) (node (lf 134702322458773) (lf 15638257863) (lf 13086752803) (lf 1135043453861691456)) (node (lf 48933166964745) (lf 69826438324271) (lf 10939531328) (lf 1107986672530669576)))) (node (node (node (node (lf 1597573) (lf 972878683977744396) (lf 1597573) (lf 1597573)) (lf 128106595131529) (lf 1085498367919390896) (lf 112163273048140)) (node (node (lf 1543675923) (lf 972891881070067792) (lf 1543675923) (lf 1543675923)) (lf 7852417093) (lf 14020088513050138345532) (lf 1135019264605519888)) (node (lf 101716168335497) (lf 12986944728738600517712) (lf 3359067) (lf 138546787385390)) (node (lf 11585104750432842235930) (lf 136904835915945) (lf 13087260688) (lf 1117024657037197408))) (node (node (node (lf 11074084997) (lf 15972810766) (lf 11074084997) (lf 11074084997)) (lf 1679437) (lf 139104664576181) (lf 13087260768)) (node (node (lf 5972860937) (lf 7969930296323065118788) (lf 5972860937) (lf 5972860937)) (lf 135804250415303) (lf 3482023) (lf 92365419561000)) (node (lf 11068532857727317475340) (lf 1892515) (lf 3211625) (lf 98964503003188)) (node (lf 680003) (lf 68726792478765) (lf 4295344163) (lf 972885277557686299))) (node (node (node (lf 2751602697) (lf 1044931881579905060) (lf 2751602697) (lf 2751602697)) (lf 8707854109071898083468) (lf 69826975031351) (lf 98959536537616)) (node (node (lf 1351717) (lf 134154378182736) (lf 1351717) (lf 1351717)) (lf 991321) (lf 3457325) (lf 918828887084367916)) (node (lf 132503030833321) (lf 15638241445) (lf 3416479) (lf 112156629106752)) (node (lf 127008023060679) (lf 139104127590573) (lf 13086752822) (lf 91268592222216))) (node (node (node (lf 11610988683) (lf 1507504) (lf 11610988683) (lf 11610988683)) (lf 62127843418129) (lf 136905641238745) (lf 109955995140112)) (node (lf 88859811084653856798556166) (lf 14765670602) (lf 3522881) (lf 117653516058670)) (node (lf 134152566636692) (lf 16040911015) (lf 10939121680) (lf 1117002666804510792)) (node (lf 57730333745221) (lf 131957436268774) (lf 131948912074816) (lf 8560172030501967134728)))) (node (node (node (node (lf 1597575) (lf 7969930265536739541004) (lf 1597575) (lf 1597575)) (lf 8560262142083443769540) (lf 16443662547) (lf 112158642372675)) (node (node (lf 172051) (lf 1044953873154637912) (lf 172051) (lf 172051)) (lf 5973254165) (lf 16980476124) (lf 1135024762163740688)) (node (lf 128105521225897) (lf 1585320401457315920) (lf 3408225) (lf 138546921832494)) (node (lf 4094074925) (lf 136905372803241) (lf 92369916264488) (lf 138546921832544))) (node (node (node (lf 11074183301) (lf 11812372500) (lf 11074183301) (lf 11074183301)) (lf 59928820162573) (lf 139104664461493) (lf 131949851967555)) (node (node (lf 153937533648904) (lf 8707836088069808390212) (lf 153937533648904) (lf 153937533648904)) (lf 135254427492562) (lf 3457297) (lf 92367432974376)) (node (lf 130304007577765) (lf 1990851) (lf 3408241) (lf 131948912050230)) (node (lf 1728707) (lf 68726792429645) (lf 10939531310) (lf 972891874627551259))) (node (node (node (lf 109960357789828) (lf 12349374500) (lf 109960357789828) (lf 109960357789828)) (lf 12322920488879407054862) (lf 136356019716326) (lf 6442827792)) (node (lf 88255274414891845003001860) (lf 14564376776) (lf 3375413) (lf 918828890439909420)) (node (lf 3691421747) (lf 16443547813) (lf 3539325) (lf 1080981565829988416)) (node (lf 8486466154191170060422) (lf 8855504637150434525356) (lf 138549404860470) (lf 1044931879700856840))) (node (node (node (lf 918828891447050372) (lf 14496956504) (lf 918828891447050372) (lf 918828891447050372)) (lf 62128917192721) (lf 1121531563521933528) (lf 131948912050192)) (node (lf 1035920284480454790) (lf 8389402717) (lf 3457353) (lf 138546787123246)) (node (lf 1396180759362289702) (lf 9076870068535266164902) (lf 4496818192) (lf 9150548943038434689100)) (node (lf 48933703852041) (lf 1974385) (lf 136352529055808) (lf 8560226073697495678984)))) (node (node (node (node (lf 1335443) (lf 101166210138126) (lf 1335443) (lf 1335443)) (lf 8560262142083443753096) (lf 7852679221) (lf 131948912312387)) (node (node (lf 12147925125) (lf 15570763880) (lf 12147925125) (lf 12147925125)) (lf 12544200349672228290580) (lf 1720444884832075870) (lf 8456503312)) (node (lf 8560081976655523119240) (lf 1892581) (lf 3514795) (lf 98962489475124)) (node (lf 21475369020) (lf 9150634525732254580904) (lf 94568939257900) (lf 972852292208517128))) (node (node (node (lf 1543626759) (lf 118759067680790) (lf 1543626759) (lf 1543626759)) (lf 100344827939109294114947084) (lf 1135041812513980596) (lf 138546921832515)) (node (node (lf 1810581) (lf 129755526299716) (lf 1810581) (lf 1810581)) (lf 6510288983) (lf 3178789) (lf 92367433236520)) (node (lf 129754184655012) (lf 7315726437) (lf 3277175) (lf 112156629106742)) (node (lf 125907840344261) (lf 132507057873069) (lf 10939777070) (lf 1071931485486956552))) (node (node (node (lf 1006739467) (lf 1107986674543935526) (lf 1006739467) (lf 1006739467)) (lf 5436416017) (lf 66528440393833) (lf 98962489376784)) (node (lf 125906229469349) (lf 761931) (lf 3424567) (lf 94566456492076)) (node (lf 11363716799950764785684) (lf 7047274567) (lf 3441023) (lf 138546787385408)) (node (lf 48933166964805) (lf 8523751535) (lf 112161125400640) (lf 936849886690279432))) (node (node (node (lf 9346855575561) (lf 16376004724) (lf 9346855575561) (lf 9346855575561)) (lf 16107839688) (lf 1121531562716496056) (lf 918844280247222288)) (node (lf 57727112241189) (lf 16980353229) (lf 3359055) (lf 109959619084334)) (node (lf 12416614568) (lf 108807751488355205487820840) (lf 10939531280) (lf 1080976069211586636)) (node (lf 114912455614661) (lf 1657386792527921232) (lf 8456241187) (lf 127552476479496))))) (node (node (node (node (node (lf 1138821) (lf 101166882062348) (lf 1138821) (lf 1138821)) (lf 119310502125705) (lf 132506789224625) (lf 963882476215304259)) (node (node (lf 1225023080250851340) (lf 13154844740) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 679955) (lf 14020088513050675347548) (lf 109959619084304)) (node (lf 1333122667058069512) (lf 8523620447) (lf 3473749) (lf 1135024762163740718)) (node (lf 499739) (lf 132506789404873) (lf 138549404860432) (lf 117656200675414))) (node (node (node (lf 4630814725) (lf 1507342) (lf 4630814725) (lf 4630814725)) (lf 13758980235) (lf 8389566517) (lf 8456503331)) (node (node (lf 1543675913) (lf 16510287990) (lf 1543675913) (lf 1543675913)) (lf 103366625961301253300994070) (lf 3350935) (lf 138546921832464)) (node (lf 1417261) (lf 1925351) (lf 3309923) (lf 963869282746941492)) (node (lf 565315) (lf 130857723322570) (lf 1135001675037114412) (lf 972854491231772684))) (node (node (node (lf 108862792335495) (lf 792724804888477732) (lf 108862792335495) (lf 108862792335495)) (lf 8707800064226900869260) (lf 66528440148023) (lf 94562295316496)) (node (node (lf 319523) (lf 118761215164496) (lf 319523) (lf 319523)) (lf 8120967257) (lf 3162407) (lf 810742497369554988)) (node (lf 1360112928808026126) (lf 6778560549) (lf 3219847) (lf 8456503350)) (node (lf 1026932878448541828) (lf 139104396091597) (lf 107214464090164) (lf 828752500516749320))) (node (node (node (lf 24740152582149) (lf 118759605272664) (lf 24740152582149) (lf 24740152582149)) (lf 44535388905489) (lf 136905775554745) (lf 131948911968272)) (node (lf 8412526040113556504708) (lf 1810643) (lf 3440961) (lf 6442893358)) (node (lf 101167217803412) (lf 15638257831) (lf 112161125400643) (lf 136347898544192)) (node (lf 48933703852101) (lf 8523735143) (lf 6442999872) (lf 12349145096)))) (node (node (node (node (lf 1138823) (lf 1107986672799105036) (lf 1138823) (lf 1138823)) (lf 119311039013001) (lf 1085497268139327664) (lf 1080976068271767619)) (node (node (lf 82814444134824463330082835) (lf 1044949475108126800) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 5570600981) (lf 114852565098911132447113276) (lf 112158642372624)) (node (lf 128104447402121) (lf 12986944728738600517712) (lf 3391835) (lf 8456503342)) (node (lf 4362575925) (lf 128108608430249) (lf 774711505823563816) (lf 1135039055815114848))) (node (node (node (lf 13221568645) (lf 16375513102) (lf 13221568645) (lf 13221568645)) (lf 59928551710789) (lf 139104933028069) (lf 1117024659922944112)) (node (node (lf 153933104447496) (lf 8560226106682844512324) (lf 153933104447496) (lf 153933104447496)) (lf 135804116164807) (lf 3547567) (lf 810740298346299432)) (node (lf 11068532865973856059404) (lf 1990891) (lf 3178861) (lf 9298239976024551850036)) (node (lf 1614019) (lf 68727060930637) (lf 10939269166) (lf 13153894427))) (node (node (node (lf 4899086345) (lf 1071953479344177188) (lf 4899086345) (lf 4899086345)) (lf 7449747527) (lf 113038991888536552793096246) (lf 3624255504)) (node (node (lf 29140078370853) (lf 129756868477016) (lf 29140078370853) (lf 29140078370853)) (lf 6510288969) (lf 3359023) (lf 94564442964012)) (node (lf 11879678120) (lf 15906676933) (lf 3441021) (lf 1135019264605519936)) (node (lf 118210990497927) (lf 130307497500845) (lf 112161125400630) (lf 101166882029576))) (node (node (node (lf 11610988677) (lf 13154779204) (lf 11610988677) (lf 11610988677)) (lf 62128917192777) (lf 136905641238713) (lf 112155286831120)) (node (lf 127004935774343) (lf 1810525) (lf 3547567) (lf 6442975278)) (node (lf 1098979476296204436) (lf 16577781959) (lf 98966985670672) (lf 109959619280968)) (node (lf 48933166948361) (lf 16108085482) (lf 131954482479168) (lf 107761266884616)))) (node (node (node (node (lf 1204363) (lf 114358605185036) (lf 1204363) (lf 1204363)) (lf 8560226109437932765320) (lf 135256306770130) (lf 117654187327555)) (node (node (lf 172037) (lf 1108004267937939544) (lf 172037) (lf 172037)) (lf 7852466197) (lf 139104597410012) (lf 117656200593424)) (node (lf 128104984289417) (lf 1585320401323098192) (lf 3440993) (lf 98960341909556)) (node (lf 8389107765) (lf 132506789159081) (lf 1134999476013858856) (lf 1135039055949430896))) (node (node (node (lf 13221666949) (lf 936849887495585812) (lf 13221666949) (lf 13221666949)) (lf 59928551661581) (lf 1135043461982863588) (lf 131954482593904)) (node (node (lf 153937533632520) (lf 9002983993249698086980) (lf 153937533632520) (lf 153937533632520)) (lf 135254427492550) (lf 3522833) (lf 900812290893873192)) (node (lf 130304007577741) (lf 1990819) (lf 3457393) (lf 138546787123254)) (node (lf 1613893) (lf 68726792233005) (lf 6442999854) (lf 792710509358055432))) (node (node (node (lf 900812293645844612) (lf 118758262374436) (lf 900812293645844612) (lf 900812293645844612)) (lf 1712209) (lf 136356019716310) (lf 131948911902736)) (node (lf 88255274414894044026257412) (lf 16644776136) (lf 3391797) (lf 963864884700430380)) (node (lf 3691405331) (lf 1892455) (lf 3359103) (lf 117656200593472)) (node (lf 1035945575395639430) (lf 1957999) (lf 10939777078) (lf 11812274184))) (node (node (node (lf 25839664226315) (lf 15570698344) (lf 25839664226315) (lf 25839664226315)) (lf 132505178579145) (lf 1121531563521933496) (lf 136347495432208)) (node (lf 126455045701766) (lf 761933) (lf 3391821) (lf 8456241198)) (node (lf 1396180759362289686) (lf 1908841) (lf 13086752784) (lf 963882478899740748)) (node (lf 57729796874249) (lf 62129856946257) (lf 138549404860480) (lf 114358336749576)))) (node (node (node (node (lf 1597587) (lf 12349472782) (lf 1597587) (lf 1597587)) (lf 630859) (lf 8389599349) (lf 136347495694403)) (node (node (lf 98966046916740) (lf 15839199340) (lf 98966046916740) (lf 98966046916740)) (lf 12544308438262711205908) (lf 3162371) (lf 1117024657037197328)) (node (lf 8560118005452542083208) (lf 1925349) (lf 3539297) (lf 1116991671687970868)) (node (lf 21475369020) (lf 7449976939) (lf 918828892922937388) (lf 666609712476880908))) (node (node (node (lf 2617368583) (lf 135251742343190) (lf 2617368583) (lf 2617368583)) (lf 100344827939109294114897932) (lf 1135043461982748852) (lf 138551552360572)) (node (node (lf 1810573) (lf 114362497499206) (lf 1810573) (lf 1810573)) (lf 8120901719) (lf 3195173) (lf 94562295332908)) (node (lf 129754184654988) (lf 7047258181) (lf 3424633) (lf 1135019264605519926)) (node (lf 112713432342661) (lf 139104127639725) (lf 98966985769012) (lf 792714907404632072))) (node (node (node (lf 13624254603) (lf 12349390886) (lf 13624254603) (lf 13624254603)) (lf 7584096337) (lf 1693419988264583272) (lf 1135006070465789968)) (node (lf 99517413499013) (lf 778323) (lf 3391803) (lf 98960341893166)) (node (lf 101716973625493) (lf 7047274535) (lf 3473791) (lf 8456503360)) (node (lf 57729259987013) (lf 69826572574767) (lf 112163272884288) (lf 972878683709308936))) (node (node (node (lf 44531361898509) (lf 16510222454) (lf 44531361898509) (lf 44531361898509)) (lf 131955422757064) (lf 1121530463204868280) (lf 109957605818384)) (node (lf 57727112241161) (lf 1810637) (lf 3457359) (lf 112156629106734)) (node (lf 16644513972) (lf 108807456308923179341512744) (lf 6442999824) (lf 1117004866230616140)) (node (lf 119310502125765) (lf 132507192107217) (lf 10939777088) (lf 96766418599948))))) (node (node (node (node (node (lf 1204357) (lf 936845488912203788) (lf 1204357) (lf 1204357)) (lf 114912455598217) (lf 1085498367919587536) (lf 112161125564492)) (node (node (lf 1225023080250851336) (lf 1107994372333289542) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 16309215443) (lf 14020088513050675347516) (lf 963882476215304208)) (node (lf 101716705222823) (lf 8523604055) (lf 3359063) (lf 131948912312366)) (node (lf 1007677) (lf 132506789404841) (lf 10939777040) (lf 1117010363788755030))) (node (node (node (lf 9463472261) (lf 13959299086) (lf 9463472261) (lf 9463472261)) (lf 15772246155) (lf 139104933028083) (lf 10939777120)) (node (node (lf 5972877333) (lf 7969885260326791331908) (lf 5972877333) (lf 5972877333)) (lf 103367511432038939215151126) (lf 3416479) (lf 774711501327269928)) (node (lf 59926403915789) (lf 1990887) (lf 3342691) (lf 963869284760207412)) (node (lf 581699) (lf 1941613) (lf 94568939765804) (lf 972858889278283796))) (node (node (node (lf 1122313) (lf 828753601907441700) (lf 1122313) (lf 1122313)) (lf 8707854109071898132620) (lf 69826975260727) (lf 918828887084204048)) (node (node (lf 1351843) (lf 127557308317776) (lf 1351843) (lf 1351843)) (lf 794713) (lf 3457321) (lf 9297969755648862617644)) (node (lf 1360147563759878158) (lf 15906709733) (lf 3375485) (lf 109957605818432)) (node (lf 1630279) (lf 139104396091565) (lf 98966986276916) (lf 792724803009429512))) (node (node (node (lf 42334217707533) (lf 127555698294888) (lf 42334217707533) (lf 42334217707533)) (lf 62128917192781) (lf 136905775456473) (lf 138546787041296)) (node (lf 1368103) (lf 1810635) (lf 3473729) (lf 138546787041326)) (node (lf 134152768102564) (lf 16577847527) (lf 92369915805712) (lf 138546921832512)) (node (lf 57729796874309) (lf 8523735087) (lf 13087014976) (lf 7674728314962298044424)))) (node (node (node (node (lf 1204359) (lf 12349177868) (lf 1204359) (lf 1204359)) (lf 128107132035209) (lf 7986913395) (lf 1135019267223158860)) (node (node (lf 14094074003) (lf 1107999869891428432) (lf 14094074003) (lf 14094074003)) (lf 7852499033) (lf 16980541676) (lf 117654187327504)) (node (lf 97318121808009) (lf 1585320401457348696) (lf 3318163) (lf 131949851967534)) (node (lf 4362575917) (lf 136904835899593) (lf 92369916002344) (lf 131949851967584))) (node (node (node (lf 11074117765) (lf 96766955536404) (lf 11074117765) (lf 11074117765)) (lf 59928820162629) (lf 139104933028021) (lf 1135039058432458864)) (node (node (lf 1261056275651919880) (lf 114362363281476) (lf 1261056275651919880) (lf 1261056275651919880)) (lf 1108004270019068102) (lf 3244301) (lf 92365419626536)) (node (lf 11068532865973856010252) (lf 1925315) (lf 3285391) (lf 112155286831158)) (node (lf 1630403) (lf 68727060930605) (lf 112161125400622) (lf 13154345028))) (node (node (node (lf 110512261111943) (lf 11812503588) (lf 110512261111943) (lf 110512261111943)) (lf 7449665551) (lf 136905775538391) (lf 4295344144)) (node (lf 88255274414894044227608610) (lf 8120967257) (lf 3457327) (lf 94566456229932)) (node (lf 16107577516) (lf 15906676901) (lf 3473789) (lf 112158642372672)) (node (lf 127008023044231) (lf 139104127393965) (lf 10939531318) (lf 936845488643768328))) (node (node (node (lf 13758472325) (lf 1071971072335528016) (lf 13758472325) (lf 13758472325)) (lf 53331750363153) (lf 136905641107641) (lf 117653516058640)) (node (lf 92370185240710) (lf 794717) (lf 3293509) (lf 131948912050222)) (node (lf 30239992635415) (lf 16577781927) (lf 10939187216) (lf 1080973870188331080)) (node (lf 57729259970569) (lf 16108085478) (lf 136350381572160) (lf 108860778528776)))) (node (node (node (node (lf 1335435) (lf 8707836057283482812428) (lf 1335435) (lf 1335435)) (lf 8560262138234951729288) (lf 2007157) (lf 1080981565829988419)) (node (node (lf 434197) (lf 14497022040) (lf 434197) (lf 434197)) (lf 7852302357) (lf 1720444884832141422) (lf 131948912312336)) (node (lf 6789194545579406164104) (lf 843877) (lf 3473761) (lf 98962489393204)) (node (lf 8389107757) (lf 136904835670185) (lf 92369916510248) (lf 882780298318929928))) (node (node (node (lf 13221798021) (lf 114359142055956) (lf 13221798021) (lf 13221798021)) (lf 100344827939109294114947140) (lf 1135043461982863540) (lf 136352529105016)) (node (node (lf 221203) (lf 118760409858116) (lf 221203) (lf 221203)) (lf 135254360342726) (lf 3391763) (lf 918826689403387944)) (node (lf 130303739076749) (lf 1597603) (lf 3482023) (lf 8456241206)) (node (lf 5167980613) (lf 110016382146554406048989228) (lf 131952334995502) (lf 96766150164488))) (node (node (node (lf 109962438189190) (lf 1044931881714122790) (lf 109962438189190) (lf 109962438189190)) (lf 6510223437) (lf 136356019618006) (lf 8456093712)) (node (lf 99517413531813) (lf 778333) (lf 3424565) (lf 963864886713696300)) (node (lf 7717937171) (lf 7449944167) (lf 3383707) (lf 131948912312384)) (node (lf 1646665) (lf 62129856929839) (lf 109955995164736) (lf 882806691161735176))) (node (node (node (lf 25839664226311) (lf 15839133804) (lf 25839664226311) (lf 25839664226311)) (lf 14027423944) (lf 1121531563521802424) (lf 138546787123216)) (node (lf 1384489) (lf 1024093) (lf 3457357) (lf 109957605818414)) (node (lf 1396180759362191382) (lf 66528037642313) (lf 112161125400592) (lf 1117004865827766348)) (node (lf 57730333745161) (lf 13577312605488510992464) (lf 138546787147840) (lf 8560262102494514708488)))) (node (node (node (node (lf 7158066364012550996100) (lf 114361021104142) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7181279307) (lf 68727597867061) (lf 138549404860512)) (node (node (lf 3691175955) (lf 1108016362565845102) (lf 3691175955) (lf 3691175955)) (lf 12544308436063285182484) (lf 3187075) (lf 131949851967504)) (node (lf 8560118009301034107016) (lf 1990885) (lf 3162467) (lf 98964502741044)) (node (lf 21475369020) (lf 16040960235) (lf 94568939520044) (lf 101164465217548))) (node (node (node (lf 11208302727) (lf 1441814) (lf 11208302727) (lf 11208302727)) (lf 130305886871693) (lf 2023543) (lf 92363272028176)) (node (node (lf 14765162636) (lf 118760544075846) (lf 14765162636) (lf 14765162636)) (lf 729175) (lf 3227941) (lf 918828887084220460)) (node (lf 129753983254668) (lf 7047258149) (lf 3449251) (lf 117654187327542)) (node (lf 1026932878649893058) (lf 130307900154029) (lf 107214463828020) (lf 81372987424776))) (node (node (node (lf 13557137547) (lf 118758396592166) (lf 13557137547) (lf 13557137547)) (lf 6510223377) (lf 1693419988264583256) (lf 98964502642704)) (node (lf 125906229502117) (lf 778315) (lf 3350935) (lf 98962489376814)) (node (lf 134702591025317) (lf 7986864231) (lf 3506559) (lf 1135039055815114816)) (node (lf 40136939708425) (lf 7584210991) (lf 117653516083264) (lf 1044936277747367944))) (node (node (node (lf 44531361898505) (lf 936856486981271620) (lf 44531361898505) (lf 44531361898505)) (lf 1728595) (lf 1024123) (lf 1080973869248479248)) (node (lf 57727112224777) (lf 2072797) (lf 3539279) (lf 1117004865827602478)) (node (lf 16644513960) (lf 108807751456828358694338600) (lf 13087014928) (lf 1135019264740130892)) (node (lf 110514274869385) (lf 132507192107185) (lf 8456265792) (lf 7969660049559096819724))))))
set_option maxRecDepth 524288 in
private def p14076 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb04189496d861e25ae47b849892d308f4188490d81ae04ea2aec179123914e60c8853a89db052c1e4813c89830f3c02c43ef806a07121e9c2d108f503161f780c483730d1401281b881a300941a280d086e3004c48641b983721304068434f8aba13b209bc53909150386017834f026e03821a3c401068e0f4a021c04306e1259e213841492cb109c248490b873e242a4b1c2f30a61258617f84910926109c1e043a387460baa4afc2d505692576178893687830f041dc833892b70c1429388f7061d2566025808888af048403c845692af0c04182875492ab0c9c18d843888af0f9c22b49538626021425ac4b50a390e161c281cb042510f61a8843d038601be03780be825f0ba4159412b825e060c095495183d2079c3fd48b9915e1fb40fa88b8929f0ae414e494d85020afc14e493f85fe124a480c18f127d123617889010919252e1b780f089970484265492d925a1532268c14709a2094a2a7c3270a9d252617c848a8a5f117c2978498928f0f7424b4945899a051a4a1c2ef058a0c2a4a0c353069e1252293c3050a4d24fe090812c927b0ed417c81c892770be42464939831e24cc0cdc4e3033524ce26484d5126524de10e823a926b0bdc2444933825a06240ad4931885e1242497c30911d924b6281829c9243128425b48db87860eec19c482b87ce20aa299c309124113be0ca842509110a9e27782a685bf23b41fc82df11b614ca495c3dd09352386470848892530d340e1492791d21222298c19b11c2122a1fbc53107ed135e0ca84d7091124961b580f088bb14bc22e492391ae126a42bc0f910ad1506256854092430f6c24d491f874e122a48ec0d702cd246e1ee88ec92330f1c24949018aa2137c18548f591b2241a476c8ed0935236e27a823a8aaf13f4128454b87ce126a26bc4d702b5107e2ac88d9083d150e24d84fd04a514ee17b841d091114de18485268a5f12a42ad452988961262293c4430931134626884fe89df13bc2af452583620baa291c03306a6058c071451b8062070228cc1fd03850c76196831d08710aa615482ea887b00d421e44f184460e921b8c37101e50d2e1a980e285cf157446d424b86960382075c4f101d500ae0158050848b0914173824a8a1f0c3c24e85128a1b045402b4383805a0e060208052862f0e0c18b83808a1714a41bc4225844a017a265c197099513b606188f4891b11fc48041c988fe1232067c0c3019d035606180d481a7030c06940eb834e0722062c0c501d5125e24084968933120424c441f88fe107a244c47f0911122e23f848a8937120424d44b589da12d226fc51b0a3108a626f82288943143c25044f78a6e13da279c53709e5131e29b84c6896714dc259449d8a9612720c5c54b031502362a5808c89eb152c27a42e38aae0b8a26cc55709b11376297853a8003150c00043198a4e0c6225bc5250631128e291831885c7142c171449d8a1a0b8a0c5c4dd0315023625b808c8003127400044a189420002114c4a3000103c606480f0836306c411440e5818e0392071c0c701c5038606380e081df032407741c1835a07020e2c1ad0389074e0d781d2837f06b40df44af808612ba475c2fb11d5245e01f810900a12456088805087df0fbc1be49138a2614062a5850083ab010c0ea48f9860a23e202ac02900a924460148052838706b40e1490f80520142363c02700a115160138052876f082c363439d873a0eda290c5450a420c62079c0c901e51b1e1a4839a8d3b044402b454f865a0fa2278c4f10a51152634e83db0d4513160d781ff0a9110f60d684c4886f06440c6818f0d8d0c7e21e831f086d132e23f82f900ce24041da812d0a9e14dc26548db86b60dfa22bc1470902236a22ac455064e115a07ac0c906de03d229fc1750ab6136e29f84da921b004419c490b81920dac19c43ef87de14a2281c53f0a0524260d682090a9300b40e1453d800212ec2a1849c894f15242538513061d12a6254853c920f0bcc24241b9834a06e2278c54309e1034606180d0890f11fc243441388260baa482c8fd061d240e1c88275081924060cb83b5091523fe18888fd833e08f628c851b09d108e611c82db047923ee17782c30615016617d849280af0164001805691f30c4424d88f791ae144225cc53f097123d619f80d091e700d404e48f18322067a2aec52b097b151425e436386c60742261c03302c60272252c4a5098507460d781d0890b11fc24244fd8aba13f2477c0c901e914e6284831083ab06bc1b881d4895f03241b880f4868714e4257433d867a0d0a27dc55709f5234e20884348a0f155c28344c98a961322284c8d90a2513be28d8508898313bc28784c086870d0c1fd452d8632234c296441f883e065424448ed8a620fe226bc4d70a7e15322aac36708a514c62aa85570a6114d61fc84ab895614d2468c48107b62342475c3cf092923a6470819a91cf035c09c44d58a961352472c1b103660baa471c281054d238646c84e291bf09fc17548dd827e04f406b81508a3f054c0ba44c586a2070a1f7c54309890fb61f6832507dd13ae0cd84ad895a13aa268c4ad09a1127e24f851f0631236e267849a8abb14dc2ae44cf8aba14dc26744cd8aae133246cc54b0a91235e2ab855491ab0c6429488d38a86147a468c3090936233e0cf85550aae138218ac30306210c4e18a82d70625) (q (ReplayFast.packedGroup 6 0x217419f835d019e12f4295853906fd02d60c8819909c623641948159010602d44358179020102d60c8819909c623641948159010602d40bc81130222035404a815901060d643fd40b58322066427284b909c62364194815906ee25f406b840d0fca05b408a809108fa0ae405a43778322066427188d902b2020c1bb80d5809a03521bbc0950652056404187e5022a226c1acc78f0f220ddc3b64329812a068427284b909c623640ac808300ae05440c8832900961f52194c6b70d6a189402680910891032e04a81510342138c46c819102920eec06541498c4a01c40ae8138820b0afc471409f813e024c046410387ce052204ac0950342138446b87930a961c2a04ac09501ae052c0818179072624dc08f803f0192052c0b988ef0136026419487ff003d040e08280950296035c07b819107e604940ac8103033a075c1ca84e111ae213c43a833f019e12f4295837d06b20d5c24b4105812a052c06b8159010604140bc8393126e047c01f805300da239a224c2c9016907760388140820b05640418103812a06440ce84e311b2052c080c2d501aa0b2443940ef832202ca06ac5390ed502ce0cf80ad89c2235c2a540958322066427084e309ce139446b88d90966131c27984b9130611e40bf89490096025402b854b0dca1bdc05682c9016a02cc04881710c4a125c37e81b704ca07e41278086815b040c3e584af01e203bc3f7831b000607740e187ec812b012c22c83f3024a05640eb854b0b6216d437282f7091612241a084190612126424d844907c20c640808987094a05c408280d5012a02b2080c10302020cfc2854987888e1124285c49f0a1525260cc84e111ae261a23cc9830322066427188d909c2235c4c4804b131a11e402b87e488f30e442a586e50a521c0c1688479087e252223cc40d08f126360c8819909c6236427088d70a96262e29c8708931306440cc84e111ae260c4c3c54b0d5526164a584af0569260e0ac80830322066427384b31306012c38689810ed9260e35586b5009a260603c825b84b6021a0a4c079029125fe014816492fb020c026876c92f706442444979885e25d24a3c443128d1ffe03588e6851b0a343ff497780f61f920a0c0d7029605024a4c3090931066e480818f0992066a02cc3c500b1152e184854a8d730b9417482488d6f1ae40a386b68863037c21881668c4b01c4312493d8726053249bc3930296035c08c406f813601ba49ac2750792101a1e1c3c301be04fa48fc0990136007a486c0a3016123a60a7886a913b139c21e487782a221aa404c41d0c570b2c22f462585fa02fa2a9c0310389148601f80ee890f01f440443bb874e21da19dc1910a761e2a18bc3af10ed032e0d084e7098e0c5c35b873b01961bf218bc1a109ce131c27188d90322051c35c87410e0e032e02580e90202032c09d41c984b224da0a2c0710279020e3ae87930e560644041833b0f21020e3c98083028a1d7418b86db03920ed60c888e912750c5e3ae85530aba0c5c35d41c985fa1de20a2c2ed0eba06440d084e311b2122c17e8779075a1e3c29c81450f2105ce06b8164828b1d740c881790d761d14025819909c6139c27288d9096612e40e4819105fa1de40b98391076a02cc051878505a205121dac2b9057e05143c241c98eba06443a2819909ce131c27188d902f2072435d804b0e1a03a408080cb017605aa0e4c15f03920bf43bc83b50db602f409f40838f26020c3ae87910757064419dc1a109c6236429d4147875a2522041c7930eba0644243890d0106051a18bc75d0342139c263804b0e8a0c5c074870c862f04040658166828f1d742a9839107e611640c886290c4a075c23a847d087e0b443c281470db60eec3a281a10146138444d88a3113a136419d831708320eac0bb852b06ba14821ddc2b9009606843f288a309ca082425c8885052e02d20a3c2b90775020e0a38082890f1e4c3ae8191090e18ac486c3a70342138c46c887785ee122a315c78f0c5621dc36d83af113921de435891d02a118ae3ae8553832210342a984ad034113361d78876890f1d740c881a109c6236417b891f0f1e1d740c882f7090e122c1d786da890f1e3c3ae819105ee122c1d6877900e202fc0ae813e881b105c49a4409809602ca1ddc3bb0d76012c0cc84e5097202d404881688777052c06b840d041a047a041c75d032205e435d87450096066427284b90166028c04187848393105c2434145874e18ac31383bb07860f243bc82f90392105c239844f08a20ce2041c2d10eba06443a2819909c2136426681790722020c239843f0289020e3ae81910332139c25980828313035c08f414785720e443ae8191028e11f42398179033210fc3a284e1099a13640a241738db6019c12c8088828b1aec38680e902e6062403c8144828f0e443ae8191082e0bdc0cc84e109c6139c26688d9096607241d387450e1a051c204840704aa09d43bc893d00f21b6c043814b00961aea0a3c3d500f205240a380e902421aec36d814b1219258e0338958810705e40b086bb017e012c030808300f21c3247cc48111f125760c88962837f0d440df445784ae257205bc30908ad023605b808c89df0bdc277493d832e24f228cc0350a310fbe1a883ee92eb0bfc248497385e2099c1884529860e14a221ec18f033106fe0df82fd087925c6182830e92df) (ReplayFast.packedGroup 6 0xc5e1cb836285cf031c064811884b3087412c82528497028c12542df84c20942147c41108a509ae208895508a5092e225853f0a51066e04b815a827b04f409d802f069506060c0836b0e8906060c08791088a1e120c0c44308961e0206ac80501aa207208ac00d000601ca081c80f12ee2092080c2c905961daa074c1cb0431037603980be819f20cc045c86d052621ca041c8cf093502061ed8261125d016e06e808100f601fc4034021810603a409080cf00b60bfc010808b127e25d41d3842b02c202fc030819b0eb21cc43ae81010886053c3ab887d07ba155443c410180b204543ae40e9810600840c040cf92f2016a041c08b00421b04376818f03321394254805b0dca020c0bc8709019e25d2041c08b0202016a037c2fd00dd016e02d80e902b2020c02d80e9016e03a4010810281d31c3437687090dca039e0d084e111ae14da02dc0e70042022c0bc80e900b602dc35d405b81ce0084045817901d2016c05b8744836b243c36380be80b70084045817901ce053402d40e9829a1b2402d86a681cf1c3437686e50342138446b85290e06022c376870b0042068427188d90d820ed437e81790d56012c0cb814d0faa015c168887301d20a3c24583a71206039a0c0c6db015a1b32067c417019d05de1cb805282eb181c305801e81e706d4150408b8042022c49f83a701e61d7438686db087a138c264890100ce1de402c88e881e7022c0ba8975085e105c01080f3015b02b40d040f38d8210f427284a901e505d601088e900421bb4366812100b204560a4874a81071e4c3ae808312fa1db40c8819909ce12cc4c0408b822a0564041876d01161d74010810312fa2604259889c829301e41f3830904b2087426841158042022c05b81038d9a1b6407786da81171c2c38681030dda0084360818f033e138c46c898b01160c5c383408b8dda008436083b50dfa0bf40c7819f09c6236427088d7022a018405f809b05ee122c1d381270612126424d843f07aa11d40458393080a092c4274115901e02e40b441038042105c074c6ed0e161b040c7819f05ee2382073c70b099a1c1a068c2fb078a1252045c40b127a101a03ac36f08a5008601089750042130408a8103004210cc17f814902c202fc03681c501d210bc20b80d701ee049449f83a7026a039c427886d106620fc41081770186069406880250076022c03a410380420bfc0a48161017e018408a86ed0e960bd43ab875d127e0e9c0814149804205241d38175085e045420b80e702ee01e441241778dca06842a080ce81cf1e2c38487770f2209ac1ee80e7034105d608a8757004210bc3ac86ed0bc6179c219842b0e6205241de83390eba0f7422188a106ce22920a4c93f00410456010810b878e24fa084c079010903ce0798708820709ac1ee82de807f00fc42588570fa500fe01f80fd01fe2112074c0e9004204064bc817e81f30c242a140f38dca033e38682cb019d03a6010893f078e21da073c53509cd035603d87cc819f110c22f40b58faa216407c884e807f1f0c07d87c6804302d4010875d01aa039c01f8731019e035c083817902161d64221813b074e04e40a480b90e9605ac17c8417090a151c2a684d9095203cc0bb40cf8eba1bb435889250a42012c084403f81aa008401f80d702ca03a405c80cf0296239a074c0d702ca24743ae86ed0bce10c421480b911ce04fc0a5890b0eae010e1ee88a0807f0354010803f00861ac4080804b124a1f843dc824f0fb100fe01080d50d6200fc17340d5865200843ae86ed016a035439880e901ae052c08881790eae1d6422189470ab2156c46c84db095214ec0c0817501e605ac05c88dd074e0bdc20e848481e7105c0b0833b08bd03a601087310dda1ac407481030eb9035619480210eba1bb405a80f301ae052c48e81650eae105c3988115023a0dd406a8759088611744a340d581e6035c01080b50eba0ca40b2891d082e1cc408a811d072e03543f241158dda052c3ab83dd0122045405c88dd074e0bdc24285470a9a235c2818947092e126c3ac843f05ba253c23d40f380421bb407986b0865300843ae86ed0e620ca41ac80d702f2239c3ac80b908860d821acc6ed0d6203a41ac432980420ca43764377850e113c214841486d71d0c220873e86c305ac20b854b0ab612a4315435980f220621a1c0e90f8d0cee05480a70f7d01d603a853c865301e440e40818f6e1ff4040881e81bb1edc3da807d0f9d00fe01f80dc85cf012c3e640dd921e014406e816484e30d8422941038206133c2a5410987ce01e43dd4101922e03744bf40f38e6203a403c881a819f1cc43ab86ed0eba0f743ac8443114222941b580ce81ab01343a340cf8a9e114a05ac0210eb5025601f80f280d3047c08c803f01e9008604a80210f1a068427088d70a661e4a010c191012a02d40cf84e311b2008403481790201032e0da829a80d3032c010405b809603a43ea852110b1008604a80b510ee035c0c8819f09ce12cc27188d909c2235c092815910a60ca422c80d5004201342a586f6804321ac07b87e5022a042444d885d067e0d7406784bf097a0d0c295837f06f6051c1388089010e008402d806881ab116442980f703ae0e5c06a811d113612bc19f888905ce033a194c191033e138c46c810191a20cea06ac1d710d603dc0c8819f09c6236408a81091136))) (q (q (ReplayFast.packedGroup 6 0x2943ed4441804219f2212c47f05ee127220cc7330cca1d041e0c25f0777148419743a189de14244a1439f896a021a1b4c2c1061d0d76180855a86a30a241594345847a0c3a19cc1910a610c5618282ef094e13ba185c913053908d60a4857a846725942208493077a0432118c39f06d20432018c03101fe07141a8849480bb0e8402e81b08017002c22f422f80160eea0ecc00b11b506be0058960835b002c1e0410d80160ce200fc00b003d031617b8544812b0d940868094807b050c01e80c48317062c271417588ce0d72061c25f062902ee05d80c3102608bc40840c3846608d445540bb9186205c11888b28027030c1a280251241002e0ba82c70026002c30081af0bf20bcc4ad85ca8033019c17881c88027004c0d784188027002c29081e08017004c00581ad003217cc2ba81af0bf20bcc2da851111ae076447280bb05fa109416880530bb20c2c02682770fcd109630085e10a52172a00cc1df084a18dc2c580190c6a10d61398522884b077c20cc63d07670bcc29085b48033016400c41df8a42077a1d4c27306250e461d3893e86f30f9c29b435b860a24aa0edc27303b504b6410812d10f10cde162895a83470c140d14333817a149a197c2c706250c86179853e81f323dc4a140dd87ce01e407c401d85ee0a0404b854480330074005801905fe25e4085809d01b90c2e30585d885db0bfc171c09d017d0abe451889b08b62292149c54d06250a364a888b884df09e4462426d84de099c136428b84ae0c42141c39500a5076612f857482eb179c2d8828b001600741418059003224fc1e3857f002605d42d0806712ea105c1d381d912710a2e2d885e706b2188a141c1490afd076604b85b083670bec49841af85fe23920d1c269062102ee05d82ff0bf102f647b830a8177179c17e80bd01760b042f040bb8bce02ec2f682fd017a17741d6832f0642120c1e881af035a06cc1578601087e22ec18284990ab223641488906817b02ec2f68483065e0c842ee83d1075a233205dc5e705fa17742ba8269034602f405d41a38bce0b1c0ec85d905fe0bf42ee85e70bf20c0c146839108b208741f9856305da0c3428984f50a02236414581a3046a241a0d1c1d9035e068c0d688b1046e0a64453835b07660ea4141850a85170bb42f381d90bb20bfc2fc8303061a144c27a85110722116417e85dd043a11fc1f98563035e068c0d68423084a10642df828b116208dc453835b08d20de2145c2ed066e004c00c828b052e0b8c26b87a6851b17e42f38321066606b42f98435058a10744a188b50a2608d447a40bb835a0a343d187a5052602ec3ce428d85fa177410e85e7060609a417f85f908fe0bb40d680bb062a0b1c2888811051a0b8a305c1b70bb9076630581d8889311242a8462b92260a6a0ecc1ad035e0762305c1d70026002c02945c58a260c4a2dac303061d16c62bf80210b891696163830e86fb0cfc1be43af832e0ebc179848a8ab70bbc187455580421902234c3a911a9119e1ef83e70edd1186179855486bb1bec1ed86f8818b0d7406241e385e6154a0f0c2c503bf0bbc4b841db87ba23e209bc197075e04da0ecc1d903b61fba0e3c1c7117a22a40f288be83b722a40f688be83b307643fc81df116d07660ed81e30fd9071e0e388b703b223120e3c1c703c222bc0ed88bc819b0334424434988ce11842348349112e221414888a284df09bc33f82630d1109be13782690ed114f6182853c84db09b4139867a8497054c1254555860a064447f4553832223f44b8422d858a107417c847f05020c044a185110a26140446c8299091212140c2822d05c5153e21784948a9b0fe425585168a8f0b3c189454589de10944964543832624ca09bc2f3026d14de1828537061d15063f481e70fed14fe0cb848883830d440e240ff848203fa01bc0370381074e18d81d28a7b25ac18845379246144229ac305093114ae18288fe8a470c4c290c23d0341140e063813a859b0b34167868089cb07bc45544db860a0c4222fc91f08bd135e05d88e5123d0e1e1c388ee89ab0bbc4ad44bf83420c144b44037806e12fa267c30512d9131e06384c6899b0bcc178868a898f032408b40ff869a154a07ec89b01fa03ec07f87c881fb1f1407e8846897f00d40b544bd831e06442d244a585e60bc43a644978322249a23cc06712a5117e05f801f05ca023a22ec83b0fa20294418444989be0c4a0fcc2cd009a09bc0fc444590461f7403d880a86ff1af40cb86f2869f0d741a7837e88830f2c216848e84b30c2403c825888670334358436b817e148c09c412d82862162091c12300c604b20a4c14906d610cc4ba841700421cac0c684050e8910ce1b5814900421cac3c9835983420d64271442982a606344ba819b882e066a206c0330271102e46b8532880f06340c786c4826b04d40a7440582a6066e0cc819b09c50dae0a481a109c2235c29988d70a961c1a0a4c14906d50eee227845111b5066e26a819a86c304542a241498eba1bb41b0893f00b20f1c3a586cd02420522132c26501110ed604b894c831704840c9818a86f70f240a2436f841a244212cc3e704b10dae1b087570eba24fc1b3c3a701010d86010875b0e361d74376854b0ab20d6646c84ee857b111415e845e8677054c19d417782ee045a19dc42505ee025c26b4329831a067a0cac195028d) (ReplayFast.packedGroup 6 0xaa004c0090461029e004823280170024005408b8012135a039c009045d015600481d8803f00240d7401b801206b200bc0090219004600f8009803621ac00480f702fe005c00480f702f6058400480f70036032400880c701aa02d443d847100aa082c439829110d9008e05380ab0f81005e004801b10660354435801708da11c443d829510e5005e00480c90036031c05a80d501ee0cac191839b076e084404540098036051c10780c7027201c4084817702f2002400b80730af615dc2c085870ae215b4178826703b5002600d8147041e031c0848459027202e409280c9001200440c583930236014c0eb8833109e216443a8023067e0d3a0f1c2f103b7063429541098036051c10780c70272076c0c580710a060cac064833510b2114c41f810910fa0ff40b888710b9e15bc13485cc83b7006c0638147041e04e4038801700e615ec2c185770b02099c16783130a22235c16b418b80360cc4191807107a1051e2b3858f028e164c1738594828f005c2b340c1880224fa043c8b9051a231c0f787f48107097c47f40518606062a021c30307b9006e02882c5003617242ea85d30b52174447884e10b9e235c1ad401b858a0144198832b07d208d4060801b010616e431c80430c5d020e179819112ba125c0cf841709c2235c041830503c614d4293852b09360ae421f83f508ee18b2041c191033e13a426f83eb0b0d006e02882c5046a03040a8801b0226068427084e311ae2364043819112ba131c1d3841703b618c40a380830c21076e0c882f3060a078c29a85270a56126c15c843f07ea11cc31640c180a217f41a585e90ae216b417981da810f16e431c835b0c5d020e038834680a3006c16280510bfa18e447884e311b2030430882f9092e0ce420b83a7068e02e429f84ef0b8d0146162801b029603240048011010615c42fa85ad0b1e03042ed82f90bc6014413481a3009623e428b84b3010e050c3e54083858a006c1ca80830c3e030430782f10a42068a041c01b0106030603883c9068d020e47884e311b2138446b8191072a006c1f98125018211a42d786070aca0bcc29a84c701060ce41af840f06820f8c296839c88d323c427484df09c6236406382f9092e0ce420b83a7068e02e40b581a309de17021cac2c50b0a03bc2b5434b858a17d200dc01b0ae20e5400dc34b00360b142b582e70b710d2e16284bd016618e400d814d05ce0d2a00dc5b30b3e006c2bd4467858e078a1f5c2f301850f761398136872b17f4198832b0b5a0fc403c882a869706440cf84e311b2031c17b84ef0a72125c2b68583082e05e40b34347818e04fa16bc51f0add0b1600b85710af6161c129c30503170b140d0415f82be0d2a041c3050105017611f805c82df0efc278412d85ae0b6c12984d109fe060c27540d5819211a442c80fb10e901ce1e38502802f005c063807301aa097c096813f074e0eec2fe85ad0bd20c1448d413589d2137c197412d81aa04b4198832b07d224fc4ba813502121194435412d86620cac1f4833508a624fc09a81098192216441f887d025a05c42d440d58216005a039c627004217042f1818d0332138446b8108807f01ec3fa4017802e167c2d9801b816e189a00bc03f003612c425988d709ce005c21e85a68037006c03080d5002e1584256843d00b6166200bc009002e006c03980590a6104262a585b281ab189c2dd805b84be042200dc05b00360cc419580c900b20fc42cc814f0259016e02d801b00b2063c198832b0192053c1f5812d08ce23442dd405b8bc6006c49f80590bfa0e9c1ee825f0bd20c14476403f8b3617f405b85ac8037016c01f801b06620324063849501aa04744ba816108fd03561a3893e80b7053400d403f803603240048011008e245401f805b0042167c2e080670bc6200440187a10f3e10f42e785b302de062a02dc2f104d2016c04484b309ce145c06a843d09b617f206ac1a10b35016e13482f100ce166c25f85a6807f16742d780b70c21006e00480110036014417f80bf00360324063805b04aa153401f839501aa11b44ba454d8b26163c2c685910b2e063c178852a872b00441ca890f0a99156603389008a9b05fc06a43dd8bd216b41ee85fc8a8b04fc20181388a7f031c0b545318a66152c2db44c785e625ea107c01b0ae2083c263856f02f2160c2b4818f0332138446b857b0a3f149c2c344c7803615b42b8857b0b0e0c1421bc329058b13a407fc4df0939033e162855a8037083c1ca80cf0bc6006c07f89750be903fe0bc85bd0676172200dc17908de16f4004801b013a025c1638830819f083c1ca8179098e10dc237851f05fe24fc05f80ff019d147e19183350875142e1818904886f083c1ca817912ea142c21b85c70baa0cec31c443792ea083c1ca8179086e067427484df094d142e2e083590c3d131e107839502f2002400d809c894f0c1424ec2c70ab50e5624e83950782008224ec5c90bc617bc16785ef05de256c2fe439582fa083a173c2f304c3068427484df0185083e0bb84c705ce00240088053093a0e54107858304c218b224ec4c705ce0024008805304220b2c432426184c2218a24ac2ff017d11fe004801b05d911a6063884e87a30f4428144678b4618c405b85b682ef03240048011018e05dc173445f8896147a1a2c3450341110e34c869b0886198a22dc841106a)) (q (ReplayFast.packedGroup 6 0x1d7a003c0070175038e478819f031a061c39640bb84a6068a01fc2b7050a0ac2003c03f0216054405d800700da05c424a40bb8176123c1e583bd01f2029404c8017021600fc0a8817b04f20bfc0718139017201741758289047e073c15a82d100ae09b422d40bb81f2042c01f815104f200c417f8427085a04f41b583bd00da0174052801705d60a2411f81cf056a0b442358057052100fe07c810b04f200fa053c2c7017500fe12f823d0a22235c085830509320fb421f82ff127e029c41383bd07160a3401f8015047d00fe0368299007e205214cc06d052b00a424a4291810e0a440e5826d02ea23e2148c2b5042a0ae40ba8536851b073c0768372847f0274008806b092903e6130825b058e03e418a823e834706940d142858572099621f84ce84b725d418e82ff04b6005600a82890a49096e4ba82ff127e0f2c1de8439082606c402e800505d908c6035823083470bbc37986dd03461ba20c5c2ef046a0b3c4ad873d03161b9a128c25f08c1090638e84d50e2903e60be871d063e03e211fc76305de256c39a423d860a169211bc33b083108d60d28710834713bc28481a28467098c47d42298cd20cec32f40f981f208a438f40f9860a03e439787150e6a09a41d040f9860a08a429380f90e3108a621088a2801f003c001809c83c7019c04b8542835708a40d3805903561d4411481a702ee1dc4010872502161b54033818d127e0e9c17a81c909d613e20d5c1a70356016411441ab846608d40d581a702ee097c0f18521046d078e182897905de0c4428e84ad087a1b440f186c2846f035418982cf0ee508d611981ab034e05dc3ba86d704d2019c0b08787127e25d44bc83a7082e1c9c04b8938846708a408581a6846301b40084229845205dc1e08177034e1d4c1398755065e09cc28b84ab07b60e441fc422f812e02c2114c14902ed082e1e583bd002d03e613480f884130bcc1888509127500d6026825a802700d400941fb806a08a2000c035000107e601a831883df00d424f41af809a09920d6c17902a1069e0d387830ea205dc01083590e49069e0d381ab05ce05da04fc035081e108c20e84a3096e1374250844d050a027a0d5c1770dd606943aa41a7834e05da0d4c273077504b61ef812c834f1e240d2870481930bbc064419d832e06720d2c25f01fd05de0bb83030d1d05de34781a5034e05dc32486950d22061c17884c10d0d05de34a866f031e05dc0d2c1a702160bbc3378649031e069402c81a68167063c05941a78d2619bc0c882f3058e24120d2c68711fa0a2a0cec53b0a12033a0c5c2570211061e12e83db11f1060e11e88f082ef234434840a588a2113c00b4099850e105201ac03501320294165861c814b02642f2857d006a0afc30a81770c4218a41648603014a06720bbc099004205da052c1a5034e016400f8031039622a204cc2c7006b029404c8035031612041798187060a06940d581a70352143c18785130a2e14042798183035a17c42b981f90bae0b443d587b103f6082c3d941ad85e608c20c3c30505e6061c2ef418b814a062c30c8035013206b430281af00b2185a0d7c305035e144427d83db041106be1d48578835b08bc13485788317026401a818b0bee0c1424081ab03520bbc24e850f0a3a0614275418b813200d40c58091060a06ba0c5c099006a07bc0c585eb0ae609cc189851109f606b20c5c0350132062c24a82ff060a12040d281ab03520bbc187850f0a261404119848f082e0a62119c1a5034e090411f87ab05521ea20c5c1ef013200d411982f1031618320f7c09903de00d2119c099006a08c6182818683df0c1402c82ef006207ba0d7c1a503560bbc315855a813306bc31d8629076617fa047c2890132023a0d7c1af034a06ac49f8975082e18a430982ef078a0a6431985010a2618a41d48588845f0bc40d281ab035208bc11b83a7091e105c14c8913062508be27a85c4835f08ac0d281ab035224fc4ba83a7035e105c14c850509ee08dc12b8628841f0b441c24209834e06a412e8250835f0bbc17a8608833b06bc30d418b84ba062a0c3c30f0a3a12b40d581a9030e143c0c2819c830f061c0ce41ef834a06ac0d487af0f5a143a0ecc41711d502960528035806a18840f785e502ef0d642e14035834a07bc2f285c3031a025c0ce84e30a0205dc20b897480630bfc0188495006a0fbc0e2834d091d074e2378490814b076418382a3034a069c177820f03a61eac3d482d3040a02943cb41d383b2083c17783070546069c10482d30f62074c052879a8413076410782ef060e069c10480a5861e06940d581a70a22144c2838501054a029414d4209845e1ec41048798845f07f40ff879a83a701040e984c4841f0bbc1838481035606a4287420b84be15ca0f7c0210af9076631483010bfe14842ad4183834a06ac0c1418b8612069c0d4818a8227044c088821a835f14cc27e81ad8612069c0d483db05bd062e29983db0aad060e20e82f7053105de14f82d9054105c605c840d013904b603c825f060604b447f80c303062514288410d8aaa18fc17786a9021a1aca0b0c2cf0a45051e18984b512b103fe08682db01b9031616384ef018a154416e80fe821f0bcc20f8526821b097c084c3e711f1035617881a28193063c29540c788821c8205ac85f02e2210a055c53307b609741fb402b821e) (ReplayFast.packedGroup 6 0x1c4014802b007e01041778625055606ec29b404f800e01c4014802b007e0b440e58625001e01c417e81e1027a04fc156844f02e2005c0b7835301b2085a01fc04105de0c7c0be82c7025a0b5415c82ab040207f41018537048a0abc1e48548805700a4312807105fa001c03784af044a022c0e781cd00560ddc0d681c300da005a015c2c705de011416a8829099e14dc42f80b502861932014c625005600a401f807105fa001c17782c70082133c21f8235056d010611486a4807f189400782d100e2010415881bd03c21ae2015c02900aa1892014c007009e05f401482cd05aa225a014c02b000e013c312807105de011401f8041056a0a1c1448271005100ae003804f00560ae417780450a6e25c428e84ad07ce0ca4325404f8c4a01c400382250116013c177804500ae0b34132895e80af0b1c312815d01be035c0b18071044a022c17e8007099e14dc21f809900ea0dec0a28549074e0abc4ad837501561992022c6790d4a0eac351404183460ac2015c6790cee19d4330810f0cb1001e003808f005601c4312806f00d608940458057008a01040e781cd00e60574081407385aa08ac092813f02720f241e6892902a20b1c1cc827b01ee215445b80870371015e1e788eb098604fa022c02b0c4a001c0388225011601ac02780d700e60b5402b8985008901ce0158625000e01c403582250116013c0ae80df01ae0bf40408075058e040c4128073041a21ca03ac13302a209d4123824505d20ac415b890900ea0112040c327065a0a1c07883f1056201141068211126a20940a88073890e21c2027c13f02720f241e683bf02a201cc022804f0d3a257c469816680e703b4083837102ce0a1c20882b680d700ac038800700de189417e8377035a0894045806b039a073c0e1837100db0efc111824880d700ac312800700ab01c4112808b035a0bf41bb805502c6035c0ae806b05a20ad41588985014a0ba402283bf048e081c124406b80ae01144a580f106ca11d202ac139027e0f241df83ed02a202941b8838b051900ae12f802b00e6001c047805500da038c4ba806b002202e403080a701ae057c04081cd008203e2040c985008a011c1638080814f25d42158031014e073c105893e814f059421582b5026201d413b80450d3a04ec1e381c7014d01ce0158007011e0154035806d002202e416a81cd00e625d4215813101ae038449f416b80f21bd2098c16502fe013c02280ed020e082c09d407385720bbc12f81c503160c4c13f83c1037e144c3b2876711b20c0c10e841d09120614212402b80aa02e401582d10a3605d2015c00700aa02e4047806b00da004401580d701be04c4070816b039a01cc15a416b930a0bbc1bb801104be015c02281cf06e205ac11e88f9087e0f5409783a482d7015c4c283c10e6e1bd43a4810d009a0d0a015c16b02ca119415a81cd04ee097c015409b873e0c4a02ac0550136125405f82e501c6071612f82b90626145425482d50482062c10083c1056e1d943b3843f101106fe3a7877d07561dfa0c3c41d0539026e0038055013609040c58279078215143b287670dea058c20e80791059026e02a809b05aa001c0478975098610ac09f83c7041609e41f681cb04be209c464824f1179026e02a809b01c7062c071409b800e023c0188975098610ac09c813f078e082c0a88279013609b40c380a704de22bc28681eb118d026e0e5838d04250156003805501360b4401b817584ee097c41b827704be22bc448846f052e232a053c3ed02ea232201bc1bf006d026e02a80bf05ca0acc039c43f047a038a02ac05505a209dc12f8815104e01ec3fa88710d3a224202ac007013606b4113800b038a0ddc03980e3060a129c11e8511087e235c15a849b039e073402083d506e2061c02a83a480e70ba403982b1039a01040c3407385d204bc158843f00e6073413b823d0782029c3a7422780be04bc11380a4835b037c21883c3035a04e2120c18b0782097c37a8079104d062e18284a70316144446b849b07ce08fe37882378a4e1b820c5c2510315038e1e086f5058e01e4414402b858e2312003c0070056130402880e2842f05ec23e41a385ca0a24171418784fa09b40c3402991e600a410b416f87120e3c00b412d82fa225a015c00700560f04071c71f0ece02ee04b80c4805700ac12d4081862612d4044402b80560bfc08581d305a209e4136889080570bfc003891904f20b1c0158269118900ae3a7877b025a1c02003c007098200ac18f807105de08dc21f8099047e0ae416a853707aa05bc0408289056e08040e581fd03460912040c62500e20274019813f074e0f240718241010202ea11fc35102fa1894038809d0052040a015c0070c4a130403882fd00560b4411a82d105720bbc2678537087e06ec15b423585d20a2447986b904860f2413d41bb801e24440e88363064e0c6c21d851908ea05ec276827b010e05d2015c00709821894007807105fa0c1417781e1027e051409e8033005610fc228809d09320a242af81710562137c05281d106220d240dd8255043507861e683bf014a0acc15a8287033f10ec0cf40e385de038c4ae84e9046a137c0f0423d85de08de16384ce83470f3400b419f88ee11cc18b817a830f1fd4413807b102905c61d1816e827b0d4415988f30d7103e613b845a800f0bbc00340bb846e)))) (q (q (ReplayFast.packedGroup 6 0x2343b2803f006a1d842498273074e018a01ac67901a2105c181816b019e144c28b850109660f1417780a9006a01843a4849504ea0244079824480c70f7c14940198002010c0d981a50cea0bbc00c4043808600e6177806c802301840328063044a004401c80748087000433c8081008601c40d382c702d6097c052809b0d6601340bc874904ea0b4444540718cf21d9c160808b079201c40b5814104be0294086408b85e6009428b84b30a26236428082c105fa1b3c0cb848b074e05ac054803500c21d2405f82750122091414080ca808719e43b387610116001c02186ce811719e43b0876705e6069c4ab82c1004a0f7428a86cf09721894048890d0e6d02063b380010eca00fc04080070606022a040c76701021d8433c895702d6097c052810d0126022e0ce86ce81030bcc33c82730a8e022c28986cf0a02189401b8091010102a612f807912a5027e0c788d081270f240ee408d83660002044c0590001021e3ed87df03ce1f5a023c047008b021c022801c810f07940f881f30fd5011e2a087f080471174011882f01521ef2020c307008d00be17f8941005d002615a80410012124a040c281030d007645688c103da1fca002c2c1060a112c00282d9099d00061778000800b14a405180aa80030004002801c800300043a78001000a06ac012851111ae14a439740478146112c082401d803a06aa012c30106d100060008005004a06ac134852112dd0096002800102ee0bc400ec30105820d12000c2f1000a06ac4ab82c1010e19e42fd8269061a144c28b84c909ea12cc255801d0ec2011c04f815901021b3c0338963076208ec11c83fb052604ac044833d05c2087c1108357004a034c02484bb03de000404981570119020617881ab0582255c33c8269061a145425c8081085e1cdc059855d0d65020628a84a9010206aa04fc0050356255c04382f1058219e4134830d0a2a12e439b80a3013d02063b28975082e0af439b40478ec20bc4160867904d20c3428a84b90a26236428885070ece12340ca83ad0d9e1c7c2428417045a1d9439b80a301661acc06b817902da02440578105009a10fc3a4839708e90076043867904d2011c00e80b512f2020205ac087008e1b3c38f867904d20bc400281ab0582255c1868513003a140427a80b50cf1011e085801d85e200140d582c112ae021c33c8269061a145425c8767091a1b3c00e80b70e6e028c05986b302f20e4c0a58189008e02bc0488172816f06ac33c82690ece08b43b2401d8ece007438f408d8142023205ac06703920e9c24784170769021e0028957000a06ac16080b501aa144446b8529010e1b8205ac2c1010e193a059c0a3081102ae22582a6814f0ffc49f408785e2095c04340a58096026a04fc22f0e3d02661438966811709cc22483ae80eb027c0aa81fa80330f9c00c4073804e014a035c2bb06b9007615f801c806f001c0d5402b83fe0e0a014c0a308bd0016035802b000a001c12f8651005200da036c2c706f101ae12b80048057001412f807280330b3c29b4005800a001c00c802b0e02032435f402b80da00a605981a50c8d006600282f1060614841454005800a129401480190dd100a60038303000a01ac33b82090c890066084874e800b001437480070d961d3c05b866c800b0bfc0458019003e25e449f8975064a0e9c20b8015058e0c0c17882ff061a144c27a850108ae018424a8091013a00140144019800e0064015864e80330c0c17882c7061a144c27a851109f6001c03a893f04b20e9c00c86ce8117001c1f68279029e022c37a86ef07b621ba045c14f10de0f7c1f38760810f02f42a540758cc219b433a82cf05e219e4182833280db1b4c09a843c80d701ac0d2806d0de500ae03a8081060a00ac2af84df0622035416d80dd0dd1020601f816b0d9e11e43a7407584c20b6c178807501ba1bfc07386e280eb05843be406d8d7a01b4374407384ae19b2036c303041101ae3b386f50d9e132c3a74033804e0e02017c0e5006600bc24a4027804e0a5202fc1cb071211441b9405780aa046a016c213043200b40e04055895e03d415a404f814a11ea022c1f703d61f9a01fc2cf0ec900de12b868c805703fc11f40298362237c14e4007858e001c01480370d1a00ac085869f04ce0c4c28e84ad034219e201bc2c703be001c014866d060a00ac085867312e6102c288402b800e00dc0158045060a00dc01f80070052013c3458683046614742568056809f119c022c007006e0c1401484cd0cda00fc33582630622144c46c8054806f00fc0038029006e19e4352868d0d0a0b0c1318183062500de01f8029006e001c022804f04ee017a027c045000e00a401f803704ee013a02fc4cd058e154c3458683036e098c455404f899a0ae42a9868b0d0606dc13188ae808b00fc0148037000e19ac33681b704c609dc457403f858e001c01484cd008a00fc0038029099a0c14267830f087e144c28e88d9095a013c02a88f100af0ca432e40558cee13bc32c404f85a20d4415a812f0082073411880bf00be022a022c6790d4a0644285403f800e00a401f404185ca0aca01fc4cd058e0114182830f0a3a12b401f867511e21a8201fc95b0cc223c4333402b8cbe025c35280c50cbd00a6260802b005201c4003803f009e0104312800f03a20c9c18d8451033d0106003804f058e) (q (ReplayFast.packedGroup 5 0x2ee05d887f110207c444140bb8176222c0f38892817707ac0f2888c816f006c03b40ab85120272032c0650156033401f40b581d60df2000c001018d02ce00084428163000433140af8002194a055c0010d8102a6000870a814b000434b40a1800219c204fc0010dc9026e00087168133000439d409380021ce2048c0010e61023e000875a811b00043a5408b80021d1a044c0010d89020e00087228103000432d407780021c6a03ac0010e5101c6000872a80df0004364406d80021b32035c0010d59019600086aa80c70004357406180021aea02ec0010d31016e00086ec809300043ae404780021e4a022c0010d3500e600086da806f00043b6401d808e011401b801d03d222c201bc1f509c900d600086cd08661c6a012c001080d0086000814880270bfc4ba893f12aa0174009401b80020082009c413003500160c08001800a094c000801300c5001600986f500021c4c17982610cad000604480390002004c01b814f004a004c12f83ed000a0bbc0ed80348073004c37a870f0352195a000c00100720b041f68013000a053c012825f062614742568329006b00d443c40258c9e195404f864280030004009800500d6009428e8417095a23ac194806280730b04009870f0dea10d432b403587b61bba009c039000a02ec002801301120c0c0374025812e0182009c06d00261d9c0d48794802700140ac83ed05de0b1c0098037005e053c0128761031a0192012c2730626145c28e84b3095a0ca436783df006a016c093884c8027025c000828100c2076417782c1004a144c28b85150a3a132428084ab097212b419487610d9e025c030829b04e604840c984170836012424783a7024604a41fc83d707b202c4050801280db0014181806c80df10dc3b3406d886e19e2032c3030105018e00280bb0de50186177806b05020aec1854049809201dc04d404585720112028c2c70201013e2278098807f001436f4019870e047a00bc11d02990046201893e8017045424a4007840a0dca002c00b0032014436e86f500020014378864f0dde09cc2a3851111ae08da002c007000a06aa003c6ef060a193c13980070d7a04dc37982fb06ce153a005c01900a21b7437a800100161bd437882ef066e1b82005c1b30016069c002c0050dc1002e0d9864f000e1af41bf86e103661bcc17985ab04be030c47c853d0a260f541f083e5088e2364190848b08460e9c0fc8417058e023c037843f0dc20ddc15181b30de616ac2788011028e1aa40bc839302ce05a406d80b9002e0894146800a80330064028803e80870b44027403f8cb2069438f403584ba018a00cc0510086000417d80190cf2) (ReplayFast.packedGroup 4 0x1f8c013891710b603ec44f803d049a075c01988868013029400d8009092a004c0524009803600444ba80c100120ae4028800d004e02ac0078385051e0aca007c0ab00560ac2006c0e904360a3c1a888f2801325d400d80b902fa00bc0608009087e003c4aa800d05aa00544778016802b009c10280ab056d00362228351004e0272004c00f04d62254406807b00fa1f8c1b7888e80070294001801b00120034048809b00de0ca427184c900b224fc04c83a70ab2027a006c1ab01460034225803900e201244ba818f02a6066a006c00d08aa05f4434400d805e0e4c4ba883d08ca01a2004c2ff0356006c017817b109200d4012819909c21364004804b0f9a002c0da400980c601ac01480608007000c00d802f02f601e4032400385fe029400d802f0012000c013801902fa074c1c980568013006c01780a50012003417f893f00b20ee408a81b1092a02ac175400b80b2003c005400985fe0a8c052803b003e0164027831b064a114400a809d0086074c0048055056a008c02f80328087007c192831b072600640218052807703dc052817d011e212400c8839095e23bc0298095007621841aa81d7016a219a00cc019011f045c08c80270505011e023808f015a02a2052c0210149025e04b815302b6134c27d8258817b01dc047833b0121))) (q (q (ReplayFast.packedGroup 3 0x138427385070966001400f8059010600c403381af0082021400081ab04aa083a001c047014a042c0014005803601dc04d807501ce01c2001c0470006029417f80c112ea105c00d8011014e001400f8059001600c40098031003600bc20b8009087e11ec00783d30356001c10a81d501fa0474030806b0496018a003c027122e001a007c01b001e01340398086802705ec0e9811302220074007c08b0002024c006c02508090026018800908a2118c1b681ab017600b40008093049600da004c88f08f601f403f880d0fc6009c48b800706c1001605280a70022006c01780c102fa0024002845510a22264447833f00fe) (ReplayFast.packedGroup 2 0x25d420b80b1000602cc4bc810b001a0202001c0450612001424c805d0ac225e42568002800b0b2c297400386520202000c047014a000c08580a5000202dc024806d0122064c02c8975011a105c04b805a8003029400080a50652138c02c893f12ea0e9c20b842900de078c04c40018036022404d8071087a)) (q (ReplayFast.packedGroup 1 0xfcc002800700e201dc00080ef007d001e1f9800106b200141f98001090602f2001c0210005001600d80038142011405680ae8003029402380010142) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14076 : (runProg 6 (evenMask 217) (s14076,get4 s14076 0) p14076).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h39 h42 h64 h72 h76 h78 h79 h80 h94 h95 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u75 := (R u95 (R u80 (R u79 Z756 79) 80) 95)
  have u71 := (R u95 (R u80 (R u79 Z758 79) 80) 95)
  have u111 := (R u95 (R u80 (R u79 Z760 79) 80) 95)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u89 := (R u95 (R u93 Z1489 93) 95)
  have u85 := (R u95 (R u93 Z1490 93) 95)
  have u77 := (R u95 (R u93 Z1491 93) 95)
  have u125 := (R u95 (R u93 Z1492 93) 95)
  have u31 := (R u95 Z1553 95)
  have u91 := (R u95 (R u93 (R u79 Z1591 79) 93) 95)
  have u87 := (R u95 (R u93 (R u79 Z1593 79) 93) 95)
  have u127 := (R u95 (R u93 (R u79 Z1595 79) 93) 95)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s14076 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6921 u28 28) u75 75),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1849,Z2879,(R (R Z4552 u96 96) u127 127)⟩,⟨⟨Z366,(R Z7690 u28 28),Z366,Z366⟩,(R u45 (R u42 Z2084 42) 45),(R u45 (R u29 Z3121 29) 45),(R Z4865 u72 72)⟩,⟨(R (R Z1010 u24 24) u28 28),(R u45 Z2383 45),Z3708,(R (R Z5558 u87 87) u127 127)⟩,⟨(R u29 Z1469 29),Z2653,(R Z4034 u72 72),(R Z5854 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z7117 u24 24) u64 64) u71 71) u128 128),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u45 Z1880 45),(R u42 Z2962 42),(R Z4703 u112 112)⟩,⟨⟨(R u12 Z516 12),(R (R (R Z7729 u28 28) u64 64) u128 128),(R u12 Z516 12),(R u12 Z516 12)⟩,(R u42 Z2162 42),Z3325,(R Z4901 u72 72)⟩,⟨(R u29 Z1044 29),(R u113 Z2509 113),Z3767,(R Z5612 u112 112)⟩,⟨(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),(R u113 Z2713 113),(R Z4352 u112 112),(R Z6059 u28 28)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7345 u28 28) u75 75),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1969,Z3005,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z830,Z7797,Z830,Z830⟩,(R u12 Z2249 12),Z3495,(R (R Z5426 u87 87) u112 112)⟩,⟨(R Z1147 u94 94),(R u49 Z2527 49),Z3864,(R (R Z5698 u91 91) u112 112)⟩,⟨(R Z1760 u106 106),Z2771,(R Z4450 u112 112),(R (R Z6767 u24 24) u75 75)⟩⟩,⟨⟨⟨Z247,(R (R Z7634 u24 24) u28 28),Z247,Z247⟩,(R u39 Z2040 39),Z3080,(R (R (R Z4838 u72 72) u91 91) u96 96)⟩,⟨Z932,(R u45 Z2306 45),Z3614,(R (R (R Z5521 u87 87) u91 91) u96 96)⟩,⟨Z1349,(R u113 Z2603 113),Z3886,(R (R Z5749 u96 96) u127 127)⟩,⟨Z1823,(R u39 Z2801 39),(R Z4532 u96 96),(R Z6835 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z6981 u24 24) u64 64) u128 128),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1859,(R Z2888 u128 128),(R Z4603 u112 112)⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z7704 u28 28) u64 64) u128 128),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u109 Z2122 109),(R Z3181 u64 64),(R Z4872 u72 72)⟩,⟨Z1021,(R u45 (R u39 Z2396 39) 45),Z3722,(R (R Z5578 u87 87) u112 112)⟩,⟨(R u29 Z1477 29),Z2662,(R (R Z4047 u72 72) u127 127),(R Z5862 u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7157 u64 64) u71 71) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1920 u103 103),Z2976,(R (R Z4707 u112 112) u127 127)⟩,⟨⟨(R u12 Z574 12),(R (R Z7740 u64 64) u128 128),(R u12 Z574 12),(R u12 Z574 12)⟩,Z2217,Z3333,(R (R Z5329 u87 87) u96 96)⟩,⟨(R Z1117 u24 24),(R u113 Z2513 113),Z3793,(R Z5644 u112 112)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z2742,(R (R Z4374 u87 87) u91 91),Z6533⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z7501 u24 24) u28 28),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1975,Z3017,(R Z4807 u72 72)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7814 u64 64) u128 128),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u42 (R u12 Z2257 12) 42),Z3528,(R (R Z5449 u91 91) u112 112)⟩,⟨(R (R Z1173 u24 24) u31 31),(R u113 Z2551 113),Z3874,(R (R Z5716 u96 96) u127 127)⟩,⟨Z1789,Z2776,(R (R Z4470 u91 91) u96 96),(R Z6807 u28 28)⟩⟩,⟨⟨⟨(R Z272 u14 14),(R (R Z7641 u24 24) u28 28),(R Z272 u14 14),(R Z272 u14 14)⟩,Z2045,Z3087,(R (R (R Z4848 u72 72) u91 91) u127 127)⟩,⟨Z941,(R u109 Z2322 109),Z3618,(R (R Z5533 u87 87) u96 96)⟩,⟨(R (R Z1356 u89 89) u94 94),(R u113 Z2613 113),(R Z3990 u72 72),Z5757⟩,⟨Z1831,(R (R Z2835 u87 87) u127 127),(R Z4538 u96 96),Z6841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6994,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1864,(R u113 Z2921 113),(R Z4618 u127 127)⟩,⟨⟨Z459,(R (R (R Z7711 u28 28) u64 64) u128 128),Z459,Z459⟩,(R u42 Z2150 42),(R (R (R Z3207 u94 94) u125 125) u128 128),(R Z4890 u72 72)⟩,⟨Z1032,(R (R Z2459 u16 16) u64 64),Z3758,(R Z5584 u87 87)⟩,⟨(R u29 Z1504 29),Z2671,Z4278,(R (R Z5867 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7231 u24 24),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1937,Z2987,(R Z4718 u127 127)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z7748,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,(R (R Z2237 u75 75) u111 111),Z3392,(R (R Z5368 u96 96) u112 112)⟩,⟨Z1133,(R u113 Z2517 113),Z3826,(R (R (R Z5658 u91 91) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z2750,(R (R Z4401 u87 87) u112 112),Z6573⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z7520 u28 28),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u39 Z1998 39),Z3033,(R (R Z4817 u72 72) u87 87)⟩,⟨Z906,Z2276,Z3543,Z5475⟩,⟨(R (R (R Z1252 u72 72) u87 87) u96 96),(R u113 Z2556 113),Z3878,(R (R Z5738 u96 96) u112 112)⟩,⟨(R Z1814 u103 103),Z2781,(R Z4498 u91 91),(R Z6822 u24 24)⟩⟩,⟨⟨⟨(R u78 Z293 78),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u78 Z293 78),(R u78 Z293 78)⟩,Z2049,Z3098,(R (R (R Z4854 u72 72) u96 96) u112 112)⟩,⟨(R (R Z984 u87 87) u91 91),(R u45 Z2331 45),Z3642,(R (R Z5539 u87 87) u96 96)⟩,⟨Z1380,(R u113 Z2617 113),(R (R Z4006 u72 72) u96 96),(R Z5802 u112 112)⟩,⟨Z1835,(R (R (R Z2839 u87 87) u103 103) u127 127),(R Z4543 u96 96),Z6856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z7095 u24 24) u71 71),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1869,(R u42 Z2952 42),Z4687⟩,⟨⟨(R u78 Z491 78),(R Z7721 u28 28),(R u78 Z491 78),(R u78 Z491 78)⟩,(R u42 Z2157 42),(R (R Z3234 u31 31) u64 64),(R (R Z4895 u72 72) u112 112)⟩,⟨Z1037,(R u49 Z2505 49),Z3762,(R Z5599 u96 96)⟩,⟨(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),Z2675,(R Z4314 u87 87),Z5993⟩⟩,⟨⟨⟨Z88,(R (R (R Z7332 u24 24) u28 28) u75 75),Z88,Z88⟩,Z1947,(R Z2996 u106 106),(R Z4730 u127 127)⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z7758 u64 64) u128 128),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,Z2242,Z3434,(R Z5408 u112 112)⟩,⟨(R (R Z1142 u85 85) u94 94),(R u113 Z2521 113),Z3854,(R (R Z5667 u91 91) u112 112)⟩,⟨Z1735,Z2762,(R Z4414 u87 87),(R (R Z6737 u28 28) u71 71)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,(R u39 Z2034 39),Z3052,(R (R Z4827 u72 72) u96 96)⟩,⟨Z922,(R u45 Z2298 45),Z3572,(R Z5501 u112 112)⟩,⟨Z1307,(R u49 Z2577 49),Z3882,(R (R Z5744 u96 96) u112 112)⟩,⟨Z1819,Z2794,(R Z4516 u96 96),(R Z6830 u28 28)⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R (R Z2080 u72 72) u103 103) u112 112),Z3102,(R (R (R Z4858 u72 72) u96 96) u127 127)⟩,⟨Z992,(R u45 Z2337 45),Z3679,(R Z5547 u87 87)⟩,⟨Z1454,Z2649,(R Z4027 u72 72),(R (R Z5810 u112 112) u127 127)⟩,⟨Z1840,(R (R Z2864 u24 24) u64 64),(R Z4548 u96 96),(R (R Z6868 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z6960 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1852,Z2882,(R Z4571 u112 112)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z7691 u28 28),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,(R u45 (R u42 Z2089 42) 45),Z3158,(R Z4866 u72 72)⟩,⟨(R (R Z1014 u24 24) u28 28),(R u45 (R u39 Z2384 39) 45),Z3710,(R (R Z5572 u87 87) u112 112)⟩,⟨(R u29 Z1470 29),Z2654,(R Z4038 u72 72),(R Z5855 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z7121 u28 28) u71 71),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u109 Z1905 109),(R u42 Z2963 42),(R Z4704 u112 112)⟩,⟨⟨(R u12 Z522 12),(R (R (R Z7731 u28 28) u64 64) u128 128),(R u12 Z522 12),(R u12 Z522 12)⟩,Z2189,Z3327,(R (R Z4902 u72 72) u127 127)⟩,⟨(R u29 Z1050 29),(R u113 Z2510 113),Z3771,(R Z5620 u112 112)⟩,⟨Z1659,(R u113 Z2719 113),Z4354,Z6061⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7382 u64 64) u75 75) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1972,Z3006,(R (R Z4799 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z7798,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u42 Z2253 42),Z3496,Z5437⟩,⟨Z1167,(R u49 Z2528 49),Z3866,(R (R Z5699 u91 91) u112 112)⟩,⟨(R Z1762 u106 106),Z2773,(R Z4451 u112 112),(R Z6794 u24 24)⟩⟩,⟨⟨⟨Z250,(R (R Z7635 u24 24) u28 28),Z250,Z250⟩,Z2041,Z3081,(R (R (R Z4844 u72 72) u91 91) u112 112)⟩,⟨Z933,(R u45 Z2312 45),Z3615,(R (R Z5523 u87 87) u91 91)⟩,⟨Z1353,(R u113 Z2604 113),(R Z3930 u96 96),(R Z5750 u96 96)⟩,⟨Z1827,Z2802,(R (R Z4534 u96 96) u112 112),(R Z6837 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6985 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1860,(R Z2890 u128 128),(R Z4604 u112 112)⟩,⟨⟨(R u1 Z408 1),(R Z7705 u28 28),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u42 Z2144 42),(R Z3182 u64 64),(R Z4874 u72 72)⟩,⟨Z1023,(R Z2456 u64 64),Z3733,(R (R Z5579 u87 87) u112 112)⟩,⟨(R (R u29 Z1483 29) u31 31),Z2663,(R (R Z4048 u72 72) u127 127),(R Z5863 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z7169 u64 64) u71 71) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1924,Z2979,(R (R Z4708 u112 112) u127 127)⟩,⟨⟨(R u12 Z580 12),Z7741,(R u12 Z580 12),(R u12 Z580 12)⟩,Z2223,Z3335,(R (R Z5335 u87 87) u112 112)⟩,⟨(R Z1118 u24 24),(R u113 Z2514 113),Z3794,(R (R Z5646 u112 112) u127 127)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z2743,(R (R Z4377 u87 87) u96 96),Z6541⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z7506 u24 24),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1976,Z3018,(R (R Z4813 u72 72) u87 87)⟩,⟨⟨Z883,(R (R Z7816 u64 64) u128 128),Z883,Z883⟩,(R u42 (R u12 Z2258 12) 42),Z3531,(R Z5455 u96 96)⟩,⟨Z1240,(R u113 Z2552 113),Z3875,(R (R Z5720 u96 96) u112 112)⟩,⟨Z1799,Z2778,(R (R Z4472 u91 91) u96 96),(R (R Z6817 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u78 Z281 78),(R (R (R (R Z7642 u24 24) u28 28) u64 64) u128 128),(R u78 Z281 78),(R u78 Z281 78)⟩,Z2046,Z3092,(R (R Z4849 u72 72) u96 96)⟩,⟨Z959,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3619,(R (R Z5536 u87 87) u96 96)⟩,⟨(R (R Z1358 u89 89) u94 94),(R u113 Z2614 113),(R (R Z3994 u72 72) u87 87),(R Z5780 u112 112)⟩,⟨Z1832,(R (R Z2836 u87 87) u103 103),(R Z4539 u96 96),Z6842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7009,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1865,(R u113 Z2927 113),(R Z4619 u127 127)⟩,⟨⟨(R u42 (R u12 Z463 12) 42),(R Z7712 u28 28),(R u42 (R u12 Z463 12) 42),(R u42 (R u12 Z463 12) 42)⟩,(R u42 Z2151 42),(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4892 u72 72)⟩,⟨Z1033,(R (R Z2460 u16 16) u64 64),Z3759,(R (R Z5586 u87 87) u127 127)⟩,⟨(R u29 Z1505 29),Z2672,(R Z4294 u112 112),(R (R Z5868 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7237 u24 24) u64 64) u128 128),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1940,Z2990,(R Z4719 u127 127)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z7749,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,(R (R Z2238 u75 75) u111 111),Z3395,(R (R Z5372 u96 96) u127 127)⟩,⟨Z1134,(R u113 Z2518 113),Z3827,(R (R Z5659 u91 91) u96 96)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z2751,(R (R Z4402 u87 87) u112 112),Z6601⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R Z7521 u28 28) u64 64) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u39 Z2001 39),(R (R Z3047 u91 91) u127 127),(R (R (R Z4821 u72 72) u87 87) u112 112)⟩,⟨Z907,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3563,(R Z5480 u127 127)⟩,⟨(R u29 Z1255 29),(R u113 Z2557 113),Z3879,(R Z5739 u96 96)⟩,⟨Z1815,Z2783,(R Z4506 u91 91),(R Z6823 u24 24)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z7672 u24 24) u64 64) u128 128),(R Z296 u72 72),(R Z296 u72 72)⟩,Z2050,(R Z3099 u128 128),(R (R Z4855 u72 72) u96 96)⟩,⟨(R Z986 u91 91),(R u45 Z2332 45),Z3656,(R (R Z5540 u87 87) u96 96)⟩,⟨(R (R Z1382 u28 28) u31 31),Z2626,(R (R Z4007 u72 72) u96 96),Z5804⟩,⟨Z1836,Z2840,(R Z4544 u96 96),Z6857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z7096 u28 28) u71 71),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1870,(R u42 Z2956 42),(R Z4695 u112 112)⟩,⟨⟨(R u78 Z502 78),(R (R (R Z7722 u28 28) u64 64) u128 128),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u42 Z2158 42),(R (R Z3235 u31 31) u64 64),(R (R (R Z4897 u72 72) u112 112) u127 127)⟩,⟨Z1038,(R u113 Z2506 113),Z3763,(R (R Z5603 u96 96) u112 112)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),Z2678,(R Z4326 u96 96),Z6001⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7336 u24 24) u75 75),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1948,(R Z2997 u106 106),(R Z4731 u127 127)⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z7762 u64 64) u128 128),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,(R u42 Z2243 42),Z3488,(R (R Z5411 u112 112) u127 127)⟩,⟨(R (R Z1143 u85 85) u94 94),(R u49 Z2523 49),Z3855,(R (R Z5675 u91 91) u112 112)⟩,⟨Z1750,Z2764,(R (R Z4418 u87 87) u127 127),(R Z6744 u71 71)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7586 u28 28),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u39 Z2037 39),Z3054,(R (R Z4833 u72 72) u112 112)⟩,⟨Z924,(R u45 Z2299 45),Z3575,(R (R Z5502 u112 112) u127 127)⟩,⟨(R Z1330 u28 28),(R u49 Z2578 49),Z3883,(R (R Z5745 u96 96) u112 112)⟩,⟨Z1820,(R u39 Z2795 39),(R Z4518 u96 96),(R Z6831 u28 28)⟩⟩,⟨⟨⟨Z354,(R (R (R Z7686 u24 24) u64 64) u128 128),Z354,Z354⟩,(R (R (R Z2081 u72 72) u103 103) u112 112),(R Z3103 u128 128),(R Z4859 u72 72)⟩,⟨Z993,(R u109 Z2363 109),Z3680,(R (R Z5550 u87 87) u127 127)⟩,⟨(R (R (R Z1460 u76 76) u91 91) u96 96),Z2650,(R (R Z4030 u72 72) u112 112),(R Z5813 u127 127)⟩,⟨Z1845,(R (R Z2866 u24 24) u64 64),(R (R Z4549 u96 96) u127 127),(R (R Z6873 u64 64) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6971 u24 24) u28 28),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1853,Z2885,Z4599⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z7696 u28 28) u64 64) u128 128),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u45 (R u42 Z2090 42) 45),(R Z3179 u64 64),(R (R Z4867 u72 72) u127 127)⟩,⟨(R (R Z1015 u24 24) u28 28),(R u45 Z2385 45),Z3712,(R Z5575 u87 87)⟩,⟨(R u29 Z1471 29),Z2660,(R Z4042 u72 72),(R (R Z5856 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R (R Z7127 u28 28) u64 64) u71 71) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u109 Z1906 109),(R u42 Z2965 42),(R (R Z4705 u112 112) u127 127)⟩,⟨⟨(R u12 Z567 12),(R (R (R Z7732 u28 28) u64 64) u128 128),(R u12 Z567 12),(R u12 Z567 12)⟩,Z2211,Z3328,(R (R Z4903 u72 72) u127 127)⟩,⟨Z1095,(R u113 Z2511 113),Z3773,(R Z5638 u112 112)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z2731 u85 85) u125 125),Z4362,Z6073⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R Z7489 u24 24),(R (R Z139 u71 71) u75 75),(R (R Z139 u71 71) u75 75)⟩,Z1973,Z3009,(R (R Z4802 u72 72) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7802 u64 64) u128 128),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u42 Z2254 42),Z3498,(R Z5438 u112 112)⟩,⟨(R (R Z1169 u24 24) u31 31),(R u49 Z2532 49),Z3868,(R (R (R Z5701 u91 91) u112 112) u127 127)⟩,⟨(R Z1763 u106 106),Z2774,(R Z4452 u112 112),(R Z6795 u28 28)⟩⟩,⟨⟨⟨Z259,(R (R Z7636 u24 24) u28 28),Z259,Z259⟩,Z2043,Z3082,(R (R Z4845 u72 72) u91 91)⟩,⟨Z934,(R u109 Z2314 109),Z3616,(R (R (R Z5527 u87 87) u91 91) u112 112)⟩,⟨(R (R Z1354 u89 89) u94 94),(R u113 Z2605 113),Z3939,(R (R Z5751 u96 96) u127 127)⟩,⟨Z1829,(R u39 Z2804 39),(R (R Z4535 u96 96) u112 112),(R (R (R Z6838 u28 28) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6990 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1862,(R Z2892 u128 128),Z4607⟩,⟨⟨Z429,(R Z7706 u28 28),Z429,Z429⟩,(R u42 Z2145 42),Z3183,(R (R Z4875 u72 72) u127 127)⟩,⟨Z1025,(R Z2457 u16 16),Z3735,(R (R (R Z5580 u87 87) u112 112) u127 127)⟩,⟨(R u29 Z1501 29),Z2664,Z4254,(R Z5864 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z7171 u64 64) u71 71) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1930,Z2983,Z4710⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z7742,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,Z2229,Z3339,(R Z5347 u112 112)⟩,⟨(R Z1119 u24 24),(R u113 Z2515 113),Z3810,Z5648⟩,⟨(R u113 (R u65 Z1695 65) 113),Z2748,(R (R Z4378 u87 87) u96 96),(R (R Z6565 u64 64) u128 128)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z7508 u24 24),(R u12 Z159 12),(R u12 Z159 12)⟩,(R u39 Z1983 39),Z3023,(R (R (R Z4814 u72 72) u87 87) u91 91)⟩,⟨⟨Z894,(R (R Z7826 u64 64) u128 128),Z894,Z894⟩,(R u12 Z2260 12),Z3536,(R (R Z5459 u96 96) u112 112)⟩,⟨(R (R (R Z1248 u72 72) u87 87) u96 96),(R u113 Z2554 113),Z3876,(R Z5723 u96 96)⟩,⟨Z1800,Z2779,(R Z4478 u91 91),(R (R Z6818 u24 24) u28 28)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u78 Z290 78),(R u78 Z290 78)⟩,Z2047,Z3093,(R (R Z4850 u72 72) u96 96)⟩,⟨Z972,Z2329,Z3620,(R (R (R Z5537 u87 87) u96 96) u112 112)⟩,⟨(R Z1359 u94 94),(R u113 Z2615 113),(R Z3998 u72 72),(R (R Z5782 u112 112) u127 127)⟩,⟨Z1833,(R (R (R Z2837 u87 87) u103 103) u127 127),(R Z4540 u96 96),(R (R Z6847 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z7015 u64 64) u128 128),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1867,(R (R Z2942 u89 89) u125 125),(R Z4675 u112 112)⟩,⟨⟨(R u42 (R u12 Z474 12) 42),(R Z7716 u28 28),(R u42 (R u12 Z474 12) 42),(R u42 (R u12 Z474 12) 42)⟩,(R u42 Z2152 42),(R (R Z3209 u94 94) u125 125),(R (R Z4893 u72 72) u127 127)⟩,⟨Z1034,(R (R Z2461 u16 16) u64 64),Z3760,(R (R Z5587 u91 91) u96 96)⟩,⟨(R u29 Z1507 29),Z2673,Z4306,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7240 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1943,(R Z2993 u106 106),(R Z4720 u127 127)⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z7751,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,(R (R Z2240 u75 75) u111 111),Z3399,(R Z5377 u112 112)⟩,⟨Z1137,(R u113 Z2519 113),Z3829,(R (R Z5661 u91 91) u96 96)⟩,⟨Z1712,Z2754,(R (R Z4403 u87 87) u112 112),(R Z6719 u24 24)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7551 u64 64) u128 128),(R Z191 u76 76),(R Z191 u76 76)⟩,Z2030,(R (R Z3048 u91 91) u127 127),(R (R Z4822 u72 72) u87 87)⟩,⟨Z908,(R (R (R Z2294 u76 76) u106 106) u112 112),Z3564,(R Z5494 u112 112)⟩,⟨(R u29 Z1266 29),Z2575,Z3880,(R (R Z5742 u96 96) u127 127)⟩,⟨(R Z1817 u103 103),Z2787,(R (R Z4510 u91 91) u127 127),(R (R (R Z6828 u24 24) u64 64) u128 128)⟩⟩,⟨⟨⟨Z303,(R (R (R Z7677 u24 24) u64 64) u128 128),Z303,Z303⟩,Z2068,(R Z3100 u128 128),(R (R Z4856 u72 72) u96 96)⟩,⟨(R (R Z988 u87 87) u91 91),(R u45 (R u42 Z2334 42) 45),Z3672,(R (R (R Z5541 u87 87) u96 96) u127 127)⟩,⟨(R (R Z1383 u28 28) u31 31),Z2628,(R (R Z4008 u72 72) u96 96),(R Z5806 u127 127)⟩,⟨Z1837,Z2843,(R Z4546 u96 96),(R (R Z6862 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z7107 u24 24) u28 28) u71 71),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u45 (R u39 Z1873 39) 45),(R u42 Z2958 42),(R Z4699 u112 112)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z7726 u28 28) u64 64) u128 128),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,(R u42 Z2159 42),Z3317,(R Z4898 u72 72)⟩,⟨Z1039,(R u113 Z2507 113),Z3764,(R Z5605 u96 96)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),(R u49 Z2682 49),Z4334,Z6033⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7341 u24 24) u75 75),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1950,(R Z2998 u106 106),(R Z4732 u127 127)⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z7775 u64 64) u128 128),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,(R u42 Z2245 42),Z3489,(R (R Z5420 u87 87) u96 96)⟩,⟨(R (R Z1145 u85 85) u94 94),(R u49 Z2525 49),Z3860,(R Z5678 u91 91)⟩,⟨Z1751,Z2769,(R Z4426 u96 96),(R Z6752 u24 24)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z7587 u28 28) u64 64) u128 128),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u39 Z2038 39),(R (R Z3074 u28 28) u64 64),(R Z4836 u72 72)⟩,⟨Z926,(R u45 Z2302 45),Z3591,(R (R Z5510 u87 87) u96 96)⟩,⟨Z1347,(R u49 Z2579 49),Z3884,(R (R (R Z5746 u96 96) u112 112) u127 127)⟩,⟨Z1821,Z2796,(R Z4520 u96 96),(R Z6832 u28 28)⟩⟩,⟨⟨⟨Z357,(R (R (R Z7687 u24 24) u64 64) u128 128),Z357,Z357⟩,(R (R Z2082 u72 72) u112 112),(R Z3104 u128 128),(R (R Z4863 u72 72) u112 112)⟩,⟨Z999,(R u109 (R u78 Z2364 78) 109),Z3684,(R (R Z5554 u87 87) u112 112)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u96 96),Z2651,(R (R Z4031 u72 72) u112 112),(R Z5815 u127 127)⟩,⟨Z1846,Z2869,(R (R Z4550 u96 96) u127 127),(R (R Z6889 u24 24) u71 71)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z6974 u24 24),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1857,(R Z2887 u128 128),(R Z4602 u112 112)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z7703 u28 28),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u109 Z2121 109),(R Z3180 u64 64),(R Z4870 u72 72)⟩,⟨Z1020,(R u45 Z2394 45),Z3716,(R (R Z5577 u87 87) u112 112)⟩,⟨(R u29 Z1472 29),Z2661,(R (R Z4046 u72 72) u127 127),(R Z5861 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7151 u64 64) u71 71) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u109 Z1917 109),Z2973,(R (R Z4706 u112 112) u127 127)⟩,⟨⟨(R u12 Z569 12),Z7734,(R u12 Z569 12),(R u12 Z569 12)⟩,Z2212,Z3331,(R Z5322 u112 112)⟩,⟨Z1114,(R u113 Z2512 113),Z3774,(R Z5642 u127 127)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z2734,(R Z4366 u127 127),Z6205⟩⟩,⟨⟨⟨Z141,(R Z7490 u28 28),Z141,Z141⟩,Z1974,Z3012,(R Z4804 u72 72)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7807 u64 64) u128 128),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u42 (R u12 Z2255 12) 42),Z3512,Z5441⟩,⟨(R (R Z1172 u24 24) u31 31),(R u113 Z2549 113),Z3873,(R (R Z5712 u96 96) u112 112)⟩,⟨Z1765,Z2775,(R Z4466 u127 127),(R Z6806 u24 24)⟩⟩,⟨⟨⟨Z263,(R (R Z7637 u24 24) u28 28),Z263,Z263⟩,Z2044,Z3086,(R (R Z4847 u72 72) u91 91)⟩,⟨Z936,(R u109 Z2315 109),Z3617,(R (R Z5530 u87 87) u91 91)⟩,⟨(R (R Z1355 u89 89) u94 94),(R u113 Z2612 113),(R Z3986 u72 72),(R (R Z5752 u96 96) u127 127)⟩,⟨Z1830,(R u39 Z2807 39),(R (R Z4536 u96 96) u112 112),Z6840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6991 u28 28) u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1863,(R u49 Z2895 49),Z4614⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),(R Z7710 u28 28),(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,(R u42 Z2148 42),(R (R (R Z3206 u94 94) u125 125) u128 128),(R (R Z4889 u72 72) u112 112)⟩,⟨Z1027,(R (R Z2458 u16 16) u64 64),Z3756,(R (R Z5583 u87 87) u127 127)⟩,⟨(R u29 Z1502 29),Z2668,(R Z4270 u96 96),(R (R Z5865 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7176 u24 24) u75 75),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1936,Z2985,Z4714⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R (R Z7747 u64 64) u128 128),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,(R Z2236 u111 111),Z3375,(R (R Z5358 u91 91) u112 112)⟩,⟨(R Z1121 u24 24),(R u113 Z2516 113),Z3823,(R (R Z5654 u91 91) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z2749,(R Z4386 u87 87),(R (R Z6567 u64 64) u128 128)⟩⟩,⟨⟨⟨Z177,(R (R (R Z7511 u24 24) u64 64) u128 128),Z177,Z177⟩,(R u39 Z1996 39),Z3028,(R (R (R Z4815 u72 72) u87 87) u96 96)⟩,⟨Z905,(R u12 Z2261 12),Z3540,(R (R Z5463 u96 96) u127 127)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R u113 Z2555 113),Z3877,(R (R Z5724 u96 96) u127 127)⟩,⟨Z1811,Z2780,(R (R Z4494 u91 91) u112 112),(R Z6821 u24 24)⟩⟩,⟨⟨⟨(R u78 Z291 78),(R Z7663 u24 24),(R u78 Z291 78),(R u78 Z291 78)⟩,Z2048,Z3094,(R (R Z4853 u72 72) u96 96)⟩,⟨(R (R Z983 u87 87) u91 91),(R u45 (R u42 Z2330 42) 45),Z3639,(R (R Z5538 u87 87) u96 96)⟩,⟨Z1374,(R u113 Z2616 113),(R (R Z4002 u72 72) u91 91),(R Z5785 u127 127)⟩,⟨Z1834,(R (R (R Z2838 u87 87) u103 103) u127 127),(R Z4542 u96 96),(R (R Z6855 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7017,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1868,Z2946,Z4679⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R (R Z7717 u28 28) u64 64) u128 128),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,(R u42 Z2156 42),(R (R Z3233 u31 31) u64 64),(R (R Z4894 u72 72) u112 112)⟩,⟨Z1036,(R u49 Z2490 49),Z3761,(R (R Z5593 u91 91) u112 112)⟩,⟨(R u29 Z1509 29),Z2674,(R Z4310 u127 127),Z5989⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7271 u64 64) u128 128),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1945,(R Z2995 u106 106),(R Z4728 u127 127)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z7753 u64 64) u128 128),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,(R (R Z2241 u75 75) u111 111),Z3403,(R Z5385 u112 112)⟩,⟨Z1140,(R u113 Z2520 113),Z3830,(R (R (R Z5662 u91 91) u96 96) u127 127)⟩,⟨(R u42 Z1723 42),Z2757,(R Z4406 u87 87),(R (R Z6736 u24 24) u71 71)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R Z7572 u24 24),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,(R u39 Z2032 39),(R (R Z3050 u91 91) u127 127),(R (R (R Z4825 u72 72) u87 87) u127 127)⟩,⟨Z920,(R u45 Z2297 45),Z3566,(R Z5498 u127 127)⟩,⟨(R u29 Z1273 29),(R u49 Z2576 49),Z3881,(R (R Z5743 u96 96) u112 112)⟩,⟨Z1818,Z2791,(R Z4515 u96 96),(R Z6829 u28 28)⟩⟩,⟨⟨⟨Z306,(R (R (R Z7681 u24 24) u64 64) u128 128),Z306,Z306⟩,(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z3101 u128 128),(R (R Z4857 u72 72) u96 96)⟩,⟨Z989,(R u45 (R u42 Z2335 42) 45),Z3675,(R (R Z5546 u87 87) u112 112)⟩,⟨(R (R Z1385 u28 28) u31 31),Z2645,(R Z4014 u72 72),(R Z5808 u112 112)⟩,⟨Z1838,(R Z2861 u64 64),(R Z4547 u96 96),Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z7110 u24 24) u71 71),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u45 Z1879 45),Z2959,(R Z4702 u112 112)⟩,⟨⟨(R u12 Z515 12),(R Z7728 u28 28),(R u12 Z515 12),(R u12 Z515 12)⟩,(R u42 Z2160 42),Z3318,(R (R Z4900 u72 72) u127 127)⟩,⟨Z1041,(R u113 Z2508 113),Z3765,(R (R Z5607 u96 96) u127 127)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u113 Z2708 113),(R Z4350 u112 112),(R Z6057 u28 28)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7342 u24 24) u64 64) u75 75) u128 128),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1960,Z2999,(R (R Z4788 u72 72) u96 96)⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R Z7781 u64 64) u128 128),(R (R u78 (R Z722 u77 77) 78) u94 94),(R (R u78 (R Z722 u77 77) 78) u94 94)⟩,(R u42 (R u12 Z2246 12) 42),Z3491,(R Z5422 u87 87)⟩,⟨(R (R Z1146 u85 85) u94 94),(R u49 Z2526 49),Z3861,(R (R Z5693 u91 91) u112 112)⟩,⟨(R Z1759 u106 106),Z2770,(R Z4428 u96 96),(R (R Z6763 u64 64) u128 128)⟩⟩,⟨⟨⟨(R (R (R Z244 u71 71) u77 77) u85 85),(R (R Z7617 u64 64) u128 128),(R (R (R Z244 u71 71) u77 77) u85 85),(R (R (R Z244 u71 71) u77 77) u85 85)⟩,(R u39 Z2039 39),(R (R Z3075 u28 28) u64 64),(R (R Z4837 u72 72) u127 127)⟩,⟨Z927,(R u45 Z2303 45),Z3613,(R (R Z5516 u87 87) u112 112)⟩,⟨Z1348,(R u49 Z2586 49),Z3885,(R Z5748 u96 96)⟩,⟨Z1822,(R u39 Z2797 39),(R Z4531 u96 96),(R Z6833 u28 28)⟩⟩,⟨⟨⟨Z360,(R Z7689 u28 28),Z360,Z360⟩,Z2083,(R u45 (R u29 Z3115 29) 45),(R Z4864 u72 72)⟩,⟨Z1005,(R u109 (R u78 Z2365 78) 109),Z3688,(R Z5556 u87 87)⟩,⟨(R (R (R Z1464 u76 76) u91 91) u96 96),Z2652,(R (R Z4032 u72 72) u112 112),(R Z5816 u127 127)⟩,⟨Z1848,Z2870,(R (R Z4551 u96 96) u127 127),Z6910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14076 ok14076)
