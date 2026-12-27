import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1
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
private def s29354 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918841537910636588) (lf 57349) (lf 57349)) (node (lf 16040452267) (lf 116561118134312) (lf 16040452267) (lf 16040452267)) (node (lf 7449665551) (lf 1130534361507938372) (lf 7449665551) (lf 7449665551)) (node (lf 17248952557) (lf 1153049058022850582) (lf 17248952557) (lf 17248952557))) (node (node (lf 4899282953) (lf 1080980469741125716) (lf 4899282953) (lf 4899282953)) (node (lf 135802505339063) (lf 1008923976355463220) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101255881) (lf 5534689829625983565832) (lf 15101255881) (lf 15101255881)) (node (lf 7986864191) (lf 9076734934150581715000) (lf 7986864191) (lf 7986864191))) (node (node (lf 99516339626117) (lf 1080963976596946998) (lf 99516339626117) (lf 99516339626117)) (node (lf 16980091061) (lf 1130511267736879112) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 8781695088973470040072) (lf 1876069) (lf 1876069)) (node (lf 3424585) (lf 1153056760509939822) (lf 3424585) (lf 3424585))) (node (node (lf 8412526040113556504708) (lf 1080962877219536948) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 1130504671606538262) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 7231952417295469838350) (lf 1941613) (lf 1941613)) (lf 10604478531))) (node (node (node (lf 1597587) (lf 900827139937992756) (lf 1597587) (lf 1597587)) (node (lf 16107700398) (lf 123159664312360) (lf 16107700398) (lf 16107700398)) (node (lf 132506252353737) (lf 1130531063778312272) (lf 132506252353737) (lf 132506252353737)) (node (lf 8389566517) (lf 8707691955289546227748) (lf 8389566517) (lf 8389566517))) (node (node (lf 1155085) (lf 94568604467244) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 1135030263614505014) (lf 1515577) (lf 1515577)) (node (lf 2056415) (lf 9002686722688942260232) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 1153030369411907652) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 1080976071224852556) (lf 118209782210711) (lf 118209782210711)) (node (lf 17248559295) (lf 140754333794312) (lf 17248559295) (lf 17248559295)) (node (lf 15906676901) (lf 8707502790911056789516) (lf 15906676901) (lf 15906676901)) (lf 3473749)) (node (node (lf 22542605918217) (lf 138551351296124) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455598217) (lf 936838887815544859) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104396091597) (lf 1153056754067488782) (lf 139104396091597) (lf 139104396091597)) (lf 15033720988))) (node (node (node (lf 10000375941) (lf 112163071557699) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337380) (lf 7527172396562072010796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544200348022960848916) (lf 140754334580840) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 974903) (lf 9076861023945032040484) (lf 974903) (lf 974903))) (node (node (lf 385039) (lf 109961632350248) (lf 385039) (lf 385039)) (node (lf 499755) (lf 138553499058300) (lf 499755) (lf 499755)) (node (lf 14832804045) (lf 9002758780282980319240) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 9002947965552190685254) (lf 3162407) (lf 3162407))) (node (node (lf 466953) (lf 109961766567976) (lf 466953) (lf 466953)) (node (lf 97926681115943860034904130) (lf 738675560569667598) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 9002839847275296391180) (lf 16577798375) (lf 16577798375)) (lf 3211625)) (node (node (lf 8633859947400709554314) (lf 123159664902230) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1130512369261789222) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 1153030366190682132) (lf 7584210991) (lf 7584210991)) (lf 12886196291))) (node (node (node (lf 4765048839) (lf 918844280247222339) (lf 4765048839) (lf 4765048839)) (node (lf 9002857885867424759972) (lf 1008923975952810030) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1540295949585891398) (lf 6789032397843495747592) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 206715971502136) (lf 9076861025044543668262) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 5435924489) (lf 900815593455288366) (lf 5435924489) (lf 5435924489)) (node (lf 1466539) (lf 138005084799003) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 9076680864566774104072) (lf 1892581) (lf 1892581)) (node (lf 3359031) (lf 9076861048134287851600) (lf 3359031) (lf 3359031))) (node (node (lf 8191210140077751713934) (lf 1135001674701570092) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023060679) (lf 140747891392526) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 6124994650483552600078) (lf 132506789404873) (lf 132506789404873)) (lf 3449251)) (node (node (lf 12684992653) (lf 819754091852234792) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 1044936279022436408) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722695761) (lf 9076626829067826954262) (lf 62129722695761) (lf 62129722695761)) (lf 94568939094056)))) (node (node (node (node (lf 1138821) (lf 1080958476085649452) (lf 1138821) (lf 1138821)) (node (lf 12819226767) (lf 954873077803057192) (lf 12819226767) (lf 12819226767)) (node (lf 1504262754050588686) (lf 140754334285892) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16175145169) (lf 1153052356557783062) (lf 16175145169) (lf 16175145169))) (node (node (lf 109960357789828) (lf 1135024762163740739) (lf 109960357789828) (lf 109960357789828)) (node (lf 100617327796375) (lf 900825490804768822) (lf 100617327796375) (lf 100617327796375)) (node (lf 15034138824) (lf 7674512142180183867400) (lf 15034138824) (lf 15034138824)) (node (lf 25636487230) (lf 9003056044246666379320) (lf 25636487230) (lf 25636487230))) (node (node (lf 810733704834072708) (lf 117660630351958) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9298023808193998979228) (lf 1130517864806744072) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7047258149) (lf 8781713103371979554824) (lf 7047258149) (lf 7047258149)) (lf 3391821)) (node (node (lf 88859811084653856798556166) (lf 918834390145531958) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12101532530700077006856) (lf 1130537656955863062) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 68727060930605) (lf 8781478919489890746382) (lf 68727060930605) (lf 68727060930605)) (lf 94568469520428))) (node (node (node (lf 2483101701) (lf 123157382455348) (lf 2483101701) (lf 2483101701)) (node (lf 12282405043) (lf 1008901985585709100) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1130537660848177232) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 7674728330355460833316) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552835723) (lf 12886196380) (lf 112711552835723) (lf 112711552835723)) (node (lf 3825639465) (lf 1080973874617516104) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 6789140484234552836104) (lf 1728667) (lf 1728667)) (node (lf 3416479) (lf 9076734940747651481668) (lf 3416479) (lf 3416479))) (node (node (lf 963870386419851410) (lf 1135023664799907924) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1153027620231151800) (lf 1130494775330652172) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 8559964867118130970636) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490135)) (node (node (lf 57727112241161) (lf 123158725378120) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638077641) (lf 1130531060825522212) (lf 15638077641) (lf 15638077641)) (node (lf 139104127590573) (lf 7674584206371291693076) (lf 139104127590573) (lf 139104127590573)) (lf 131951865233475))) (node (node (node (lf 13221666949) (lf 117660630409302) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 1008923975818592300) (lf 101716973740181) (lf 101716973740181)) (node (lf 14295916741) (lf 140753327317100) (lf 14295916741) (lf 14295916741)) (node (lf 135805928259798) (lf 1153056755543883812) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 86871016292486) (lf 131951865233448) (lf 86871016292486) (lf 86871016292486)) (node (lf 516123) (lf 1008922878454431820) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 7674674271766769500168) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 9003056051943247773766) (lf 3375405) (lf 3375405))) (node (node (lf 1269899) (lf 131951999451176) (lf 1269899) (lf 1269899)) (node (lf 125907840344261) (lf 1130504671069667342) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911047) (lf 8707800028486463782924) (lf 16040911047) (lf 16040911047)) (lf 3244397)) (node (node (lf 11068532865973856059428) (lf 138553498779772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 1062940781927301158) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132507192090799) (lf 8707908119275567382548) (lf 132507192090799) (lf 132507192090799)) (lf 112163273556044))) (node (node (node (lf 13355786375) (lf 1135017070347386952) (lf 13355786375) (lf 13355786375)) (node (lf 9002857885867424645268) (lf 7822239241346715402292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577650899) (lf 8559919828922833928200) (lf 16577650899) (lf 16577650899)) (node (lf 2072701) (lf 8560172056890246201400) (lf 2072701) (lf 2072701))) (node (node (lf 1543675923) (lf 105565197140020) (lf 1543675923) (lf 1543675923)) (node (lf 2056363) (lf 1130481580922486792) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 8707754990291166740488) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1153055658985029712) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 900815593589506094) (lf 1368227) (lf 1368227)) (node (lf 1035937878814244998) (lf 1130504671472320532) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080992019110461640) (lf 1153003977508569102) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3219847)) (node (node (lf 130304812884133) (lf 954862082686615592) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886822541) (lf 1130534360702631992) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192107241) (lf 8707745990788493377558) (lf 132507192107241) (lf 132507192107241)) (lf 109964249595944)))) (node (node (node (node (lf 1138823) (lf 105564794544174) (lf 1138823) (lf 1138823)) (node (lf 8781505959233624260750) (lf 1135017065582231592) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 663625) (lf 1062958374113345606) (lf 663625) (lf 663625)) (node (lf 16577896691) (lf 7305658340891777351716) (lf 16577896691) (lf 16577896691))) (node (node (lf 1006739467) (lf 131956429316208) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322663) (lf 123158188703798) (lf 135802505322663) (lf 135802505322663)) (node (lf 680011) (lf 1153002877594271752) (lf 680011) (lf 680011)) (node (lf 141304224555201) (lf 9076870042139403075640) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 954862087519248516) (lf 954873082634993736) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 516143) (lf 1130533257969762312) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 9076870015751124008968) (lf 7852564517) (lf 7852564517)) (lf 3359055)) (node (node (lf 127005875364007) (lf 1080963976731164726) (lf 127005875364007) (lf 127005875364007)) (node (lf 110514274869385) (lf 140754333909014) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016382146554406048989228) (lf 8781587005880947834894) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13087801500))) (node (node (node (lf 4630618117) (lf 105565330628662) (lf 4630618117) (lf 4630618117)) (node (lf 16308953267) (lf 9297969755648862617644) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 1062977065811017832) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513849524) (lf 8707800041680603316260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112711552966797) (lf 117658348650582) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115288719541) (lf 1080976073640771660) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525)) (node (lf 3383707) (lf 9076843027138708570180) (lf 3383707) (lf 3383707))) (node (node (lf 1543675913) (lf 131956428996720) (lf 1543675913) (lf 1543675913)) (node (lf 614467) (lf 1130512367516958732) (lf 614467) (lf 614467)) (node (lf 7047274567) (lf 7674584201973245181964) (lf 7047274567) (lf 7047274567)) (lf 3490139)) (node (node (lf 57728185999369) (lf 963882481047224396) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560226109437932765320) (lf 1130534359360454692) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9298240007368016167084) (lf 8707691946493453205524) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 10940039208))) (node (node (node (lf 1543577607) (lf 15033958467) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447589) (lf 1008906383766503470) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416773) (lf 140754334629998) (lf 16443416773) (lf 16443416773)) (node (lf 135805122822326) (lf 9002839861568947552294) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 783713206178758790) (lf 105564660269100) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548467) (lf 1135030265090900044) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 9002839845076273135624) (lf 14967038111) (lf 14967038111)) (node (lf 3522861) (lf 1153051260267364422) (lf 3522861) (lf 3522861))) (node (node (lf 990895282651873428) (lf 819749700785061932) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8412670172896167502018) (lf 1044920335231418382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 9003056020057410568204) (lf 15503777959) (lf 15503777959)) (lf 3441009)) (node (node (lf 11611234445) (lf 123156845396008) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 1130537658029604902) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796782) (lf 1153055654958497812) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 15033679939))) (node (node (node (lf 11208417415) (lf 123158994116684) (lf 11208417415) (lf 11208417415)) (node (lf 65424767508503) (lf 963875885453852724) (lf 65424767508503) (lf 65424767508503)) (node (lf 16577650887) (lf 1152998479547695112) (lf 16577650887) (lf 16577650887)) (node (lf 1711436585126035516) (lf 8560181064089500958776) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 12013723795) (lf 123157383184436) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 1130485978969063432) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 1153030365385375752) (lf 1892515) (lf 1892515)) (node (lf 3227973) (lf 1153051262549065832) (lf 3227973) (lf 3227973))) (node (node (lf 29140078370853) (lf 123156980547630) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453701) (lf 1130531059751780372) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 7674584203072756809742) (lf 7449976939) (lf 7449976939)) (lf 3441021)) (node (node (lf 61026049777679) (lf 900819985864507432) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 891820488761327684) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194345) (lf 9076689879462610255894) (lf 16175194345) (lf 16175194345)) (lf 117653516083240)))) (node (node (node (node (lf 1204363) (lf 1135002774548742190) (lf 1204363) (lf 1204363)) (node (lf 16174817453) (lf 1080976068271767592) (lf 16174817453) (lf 16174817453)) (node (lf 7583965257) (lf 1130538759688732742) (lf 7583965257) (lf 7583965257)) (node (lf 9224480056519836713138) (lf 9002758795676143108132) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476787339) (lf 1135039058432458864) (lf 11476787339) (lf 11476787339)) (node (lf 9076653869361651925142) (lf 1008922876978036790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 7674521149379438624776) (lf 1810635) (lf 1810635)) (node (lf 141304157438144) (lf 7674737355146901635140) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 118208171532435) (lf 1135017067730141256) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292335) (lf 1130537656016338952) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 1153056753664835592) (lf 15638241477) (lf 15638241477)) (lf 3539279)) (node (node (lf 1035923583015338118) (lf 116561118740564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 1130504672546062372) (lf 13490512009) (lf 13490512009)) (node (lf 139104127639725) (lf 1153051256509267982) (lf 139104127639725) (lf 139104127639725)) (lf 116558702215235))) (node (node (node (lf 9463472261) (lf 109964049014856) (lf 9463472261) (lf 9463472261)) (node (lf 31339638464533) (lf 963875884916981804) (lf 31339638464533) (lf 31339638464533)) (node (lf 46734814781461) (lf 1099005862830047336) (lf 46734814781461) (lf 46734814781461)) (node (lf 974963) (lf 1153035864822644772) (lf 974963) (lf 974963))) (node (node (lf 918828892453707914) (lf 94568469332008) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12886417590) (lf 123159665180758) (lf 12886417590) (lf 12886417590)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 1153052359644790852) (lf 3195173) (lf 3195173))) (node (node (lf 3825393673) (lf 95668115193896) (lf 3825393673) (lf 3825393673)) (node (lf 1663171) (lf 1130533258238197772) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 7231952416195958210572) (lf 7986798663) (lf 7986798663)) (lf 3195235)) (node (node (lf 11611234443) (lf 963886879093735508) (lf 11611234443) (lf 11611234443)) (node (lf 1053954476615417994) (lf 140754334023716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007367613317292) (lf 7674728321559367811092) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 95668115365934))) (node (node (node (lf 2617368583) (lf 138551351337084) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 123158188638254) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 140754334695542) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986815033) (lf 1153035864956862502) (lf 7986815033) (lf 7986815033))) (node (node (lf 122889) (lf 123156846313516) (lf 122889) (lf 122889)) (node (lf 1564851) (lf 1080987070233444438) (lf 1564851) (lf 1564851)) (node (lf 17248821469) (lf 7674728314962298044424) (lf 17248821469) (lf 17248821469)) (node (lf 3522863) (lf 8781695128555888640080) (lf 3522863) (lf 3522863))) (node (node (lf 855771350710796430) (lf 954857689606422572) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8412670172895966150788) (lf 1071941932995690510) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584161865) (lf 1153051256375050252) (lf 7584161865) (lf 7584161865)) (lf 3252619)) (node (node (lf 130303739125901) (lf 105564793585704) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 1130511270958104632) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 7674593214670058078230) (lf 1974385) (lf 1974385)) (lf 131954482856048))) (node (node (node (lf 1122313) (lf 963886874261880899) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407855638) (lf 1008918478797242420) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 8559928836122088685576) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445872513900345131196) (lf 8560226100085774745656) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5704687637) (lf 900819991501799478) (lf 5704687637) (lf 5704687637)) (node (lf 12953559197) (lf 1130494775062216712) (lf 12953559197) (lf 12953559197)) (node (lf 1990851) (lf 9002947931467330224136) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 9076870070726705397868) (lf 3211591) (lf 3211591))) (node (node (lf 810742502000967812) (lf 105565197156404) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 1130538756333289492) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 9076536752677232869390) (lf 15906726059) (lf 15906726059)) (lf 3408255)) (node (node (lf 11142328850567594852366) (lf 1080963973643681832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436432455) (lf 1044942876092203076) (lf 5436432455) (lf 5436432455)) (node (lf 141303419347177) (lf 9076734915458884042774) (lf 141303419347177) (lf 141303419347177)) (lf 138549404860456))))) (node (node (node (node (node (lf 548871) (lf 123156846370860) (lf 548871) (lf 548871)) (node (lf 12819226791) (lf 15033958440) (lf 12819226791) (lf 12819226791)) (node (lf 1504262754050588742) (lf 1130537660042870852) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16175177937) (lf 9076861016248450646038) (lf 16175177937) (lf 16175177937))) (node (node (lf 4899282953) (lf 1135023662652096579) (lf 4899282953) (lf 4899282953)) (node (lf 101717107859607) (lf 1080987067951743028) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101239497) (lf 6789068426640514777096) (lf 15101239497) (lf 15101239497)) (node (lf 25636552814) (lf 1153035866164822072) (lf 25636552814) (lf 25636552814))) (node (node (lf 117108525670533) (lf 109964048957512) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684992669) (lf 891797947497889800) (lf 12684992669) (lf 12684992669)) (node (lf 7315726437) (lf 9003056017858387312648) (lf 7315726437) (lf 7315726437)) (node (lf 3457353) (lf 1153056760912593012) (lf 3457353) (lf 3457353))) (node (node (lf 1368103) (lf 1135006072748081204) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1130517865746268182) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930667) (lf 7305739393590442262542) (lf 68727060930667) (lf 68727060930667)) (lf 13087522972))) (node (node (node (lf 7158066364012550996100) (lf 954870335466537012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16107700396) (lf 131956428636200) (lf 16107700396) (lf 16107700396)) (node (lf 131955422757064) (lf 1062963871671484496) (lf 131955422757064) (lf 131955422757064)) (node (lf 7852433461) (lf 8781478931584518651940) (lf 7852433461) (lf 7852433461))) (node (node (lf 5167751181) (lf 95668116095022) (lf 5167751181) (lf 5167751181)) (node (lf 3825655861) (lf 918844288031883336) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 9076473698983914684424) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 8560226106682844512324) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145159) (lf 1135019266753396812) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953559225) (lf 698136016963354636) (lf 12953559225) (lf 12953559225)) (node (lf 16443547845) (lf 8781289767206029213708) (lf 16443547845) (lf 16443547845)) (lf 3359063)) (node (node (lf 57727112241189) (lf 918844285750181960) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638012101) (lf 936838892849070116) (lf 15638012101) (lf 15638012101)) (node (lf 139104396091565) (lf 6789077440436839301140) (lf 139104396091565) (lf 139104396091565)) (lf 15033663555))) (node (node (node (lf 11074117765) (lf 116561118781524) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337364) (lf 7822338316140471222316) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12544308438262509879316) (lf 1071986464089030764) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986667575) (lf 1153051257985663012) (lf 7986667575) (lf 7986667575))) (node (node (lf 96217938911371) (lf 112160655638568) (lf 96217938911371) (lf 96217938911371)) (node (lf 499739) (lf 1135039060378615920) (lf 499739) (lf 499739)) (node (lf 16980353237) (lf 1153012773199069192) (lf 16980353237) (lf 16980353237)) (node (lf 3211559) (lf 9076734941847163109446) (lf 3211559) (lf 3211559))) (node (node (lf 1286299) (lf 112160789856296) (lf 1286299) (lf 1286299)) (node (lf 97926681079912863791333380) (lf 1130493675953225742) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 9076626823570268815372) (lf 15638257863) (lf 15638257863)) (lf 3309929)) (node (node (lf 1417261) (lf 1080981568917209174) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1130517866820010022) (lf 59928551661581) (lf 59928551661581)) (node (lf 909419) (lf 8560226080294565445652) (lf 909419) (lf 909419)) (lf 13087801502))) (node (node (node (lf 9597689991) (lf 954873077803057219) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424759956) (lf 1080987067549089838) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1540295949585891350) (lf 7231754255613330292744) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 2072827) (lf 1153056755678101542) (lf 2072827) (lf 2072827))) (node (node (lf 663565) (lf 918829991964803118) (lf 663565) (lf 663565)) (node (lf 1466523) (lf 698134917183275016) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 1153029265873731592) (lf 1925349) (lf 1925349)) (node (lf 3424567) (lf 1153051260938453072) (lf 3424567) (lf 3424567))) (node (node (lf 303139) (lf 810743601041932334) (lf 303139) (lf 303139)) (node (lf 127007083520135) (lf 140754333843470) (lf 127007083520135) (lf 127007083520135)) (node (lf 132506789388489) (lf 6789077437138304417806) (lf 132506789388489) (lf 132506789388489)) (lf 3506553)) (node (node (lf 15906349229) (lf 105565196288040) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323533) (lf 1130531062167699512) (lf 130306155323533) (lf 130306155323533)) (node (lf 1657386792662171728) (lf 1153022669743390742) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 95668450738216)))) (node (node (node (node (lf 1204357) (lf 1080971124496269356) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 963880277192015912) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1130517868967493702) (lf 1712209) (lf 1712209)) (node (lf 17248952529) (lf 1153055655092715542) (lf 17248952529) (lf 17248952529))) (node (node (lf 109960357789828) (lf 1135024766928781398) (lf 109960357789828) (lf 109960357789828)) (node (lf 135801968418983) (lf 918839889314283574) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034122440) (lf 8559955857719852957704) (lf 15034122440) (lf 15034122440)) (node (lf 210014640652350) (lf 1153049060304551992) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 954848892909928580) (lf 15033958556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564735) (lf 1044920334828765192) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 9003074032256896827400) (lf 7315693637) (lf 7315693637)) (lf 3440973)) (node (node (lf 88859811120682653817520134) (lf 954863187164561462) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 1130538756467507222) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129722466349) (lf 9076626824669780443150) (lf 62129722466349) (lf 62129722466349)) (lf 98966986522676))) (node (node (node (lf 4630585349) (lf 123158390014004) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1130538760359821392) (lf 5839167571) (lf 5839167571)) (node (lf 139104664330421) (lf 7674737337554715590692) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 95118293049477) (lf 109961767256136) (lf 95118293049477) (lf 95118293049477)) (node (lf 3825639465) (lf 1135017070146060360) (lf 3825639465) (lf 3825639465)) (node (lf 2056395) (lf 7305649318299359805448) (lf 2056395) (lf 2056395)) (node (lf 3449251) (lf 1153035866970128452) (lf 3449251) (lf 3449251))) (node (node (lf 963870385950048390) (lf 123159664885846) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1597507) (lf 828747552983023628) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 8707538819708075819020) (lf 1892455) (lf 1892455)) (lf 3359067)) (node (node (lf 31338833158153) (lf 1080973872335814728) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399305) (lf 1062939682415673380) (lf 14027399305) (lf 14027399305)) (node (lf 130307497500845) (lf 7231952420594004721684) (lf 130307497500845) (lf 130307497500845)) (lf 138549405122684))) (node (node (node (lf 13221798021) (lf 117660629778499) (lf 13221798021) (lf 13221798021)) (node (lf 134702591025331) (lf 1080987067414872108) (lf 134702591025331) (lf 134702591025331)) (node (lf 14295916693) (lf 140754334613612) (lf 14295916693) (lf 14295916693)) (node (lf 135805928259766) (lf 7674674288259443916838) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 95667109314694) (lf 138548935098408) (lf 95667109314694) (lf 95667109314694)) (node (lf 417835) (lf 9298113888429124780108) (lf 417835) (lf 417835)) (node (lf 16980353181) (lf 8560117987306438590472) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 9076843028238220197958) (lf 3391789) (lf 3391789))) (node (node (lf 103914386137229) (lf 138549069316136) (lf 103914386137229) (lf 103914386137229)) (node (lf 112713432342661) (lf 1130511268139532302) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040911015) (lf 9076734909961325903884) (lf 16040911015) (lf 16040911015)) (lf 3309933)) (node (node (lf 11068532865973856059404) (lf 1135039058096914544) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939109294114947084) (lf 1130533259983028262) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507192058031) (lf 9076843000750429503508) (lf 132507192058031) (lf 132507192058031)) (lf 116558836432963))) (node (node (node (lf 10134610055) (lf 954875276826345507) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 1008906384169156660) (lf 1499191) (lf 1499191)) (node (lf 14430134423) (lf 8707493781512778776584) (lf 14430134423) (lf 14430134423)) (node (lf 1711436585663037532) (lf 8707746009480191049784) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10134659219) (lf 900818891990171700) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 698139315229851656) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 8781541966586139164680) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1153056758496673872) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 918829992099020846) (lf 1400995) (lf 1400995)) (node (lf 8486466154191170060422) (lf 1130511268542185492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 128108541542600) (lf 6125057700878335901710) (lf 128108541542600) (lf 128108541542600)) (lf 3375485)) (node (node (lf 130303739076749) (lf 123157382332456) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 1130537659237564472) (lf 130306960629901) (lf 130306960629901)) (node (lf 141303419363565) (lf 1153029266813255702) (lf 141303419363565) (lf 141303419363565)) (lf 112155286634531)))) (node (node (node (node (lf 1204359) (lf 105564793757742) (lf 1204359) (lf 1204359)) (node (lf 12953444525) (lf 954875276826345512) (lf 12953444525) (lf 12953444525)) (node (lf 925777) (lf 1130533262130511942) (lf 925777) (lf 925777)) (node (lf 16443662547) (lf 7674593222366639472676) (lf 16443662547) (lf 16443662547))) (node (node (lf 9597722763) (lf 138553498820732) (lf 9597722763) (lf 9597722763)) (node (lf 135801968320663) (lf 1080969475899916342) (lf 135801968320663) (lf 135801968320663)) (node (lf 1558296054108602394) (lf 6789077433839769534472) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 141303419248833) (lf 1153052358839484472) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1237015) (lf 963880281889751112) (lf 1237015) (lf 1237015)) (node (lf 12953575607) (lf 1071941932593037320) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1153052355618258952) (lf 6778560549) (lf 6778560549)) (lf 3408207)) (node (node (lf 127005875298439) (lf 1135007172259708982) (lf 127005875298439) (lf 127005875298439)) (node (lf 14027399367) (lf 747687708499165220) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091627) (lf 9076734911060837531662) (lf 139104396091627) (lf 139104396091627)) (lf 109961632350275))) (node (node (node (lf 2483200005) (lf 963877534855512118) (lf 2483200005) (lf 2483200005)) (node (lf 16308920467) (lf 1008906383632285740) (lf 16308920467) (lf 16308920467)) (node (lf 8929188018558074372242) (lf 1130533264412213352) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1103514964915290292) (lf 8781587017975575740452) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 774704907278172292) (lf 15033680028) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105565532897460) (lf 1135019269169315916) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820749) (lf 9002749773083725561864) (lf 6241820749) (lf 6241820749)) (node (lf 3375377) (lf 1153049061109858372) (lf 3375377) (lf 3375377))) (node (node (lf 3825393685) (lf 138553498763388) (lf 3825393685) (lf 3825393685)) (node (lf 680003) (lf 1130517865075179532) (lf 680003) (lf 680003)) (node (lf 7047274535) (lf 1153011673955860492) (lf 7047274535) (lf 7047274535)) (lf 3318163)) (node (node (lf 1400875) (lf 123158993813580) (lf 1400875) (lf 1400875)) (node (lf 630859) (lf 1130537657895387172) (lf 630859) (lf 630859)) (node (lf 8855504637150434525356) (lf 9002839851673342902292) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 94568940027948))) (node (node (node (lf 2617319431) (lf 15033983168) (lf 2617319431) (lf 2617319431)) (node (lf 103916265447573) (lf 8855256906177794457646) (lf 103916265447573) (lf 103916265447573)) (node (lf 14295802005) (lf 1130538762775740532) (lf 14295802005) (lf 14295802005)) (node (lf 1112522164304265398) (lf 1153022670817132582) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1006739465) (lf 918828892453175340) (lf 1006739465) (lf 1006739465)) (node (lf 1548459) (lf 1080987070099226708) (lf 1548459) (lf 1548459)) (node (lf 15101321425) (lf 9076626821371245559816) (lf 15101321425) (lf 15101321425)) (node (lf 3359023) (lf 1153052359779008582) (lf 3359023) (lf 3359023))) (node (node (lf 990895282651873420) (lf 105564660285484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 7822338331541218279556) (lf 1130531059349127182) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 9076842996352382992396) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457393)) (node (node (lf 15906218155) (lf 1080958476085461032) (lf 15906218155) (lf 15906218155)) (node (lf 130306155323595) (lf 1130538757541249062) (lf 130306155323595) (lf 130306155323595)) (node (lf 131957436268718) (lf 1153056754470141972) (lf 131957436268718) (lf 131957436268718)) (lf 15033983134))) (node (node (node (lf 13355901063) (lf 1080976073842098252) (lf 13355901063) (lf 13355901063)) (node (lf 65425170161703) (lf 123158188687412) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430036119) (lf 6051171642093026263048) (lf 14430036119) (lf 14430036119)) (node (lf 14020088509751603462204) (lf 8781541992974418231352) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 14161207443) (lf 1080962877085319220) (lf 14161207443) (lf 14161207443)) (node (lf 8389107757) (lf 738675560167014408) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 1153052362060709992) (lf 3293509) (lf 3293509))) (node (node (lf 88255274378863047984037892) (lf 1080959578684653614) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 1130533258775068692) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 8560027918612425900046) (lf 7449960491) (lf 7449960491)) (lf 3473789)) (node (node (lf 11142112669538808283150) (lf 918834384642424872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 1130512371275055172) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 141303419363537) (lf 1153030366324899862) (lf 141303419363537) (lf 141303419363537)) (lf 15033983016)))) (node (node (node (node (lf 1335435) (lf 105565197197364) (lf 1335435) (lf 1335435)) (node (lf 12886327468) (lf 1135019264605519912) (lf 12886327468) (lf 12886327468)) (node (lf 123709085556937) (lf 140750777180230) (lf 123709085556937) (lf 123709085556937)) (node (lf 2007157) (lf 1153012775078117412) (lf 2007157) (lf 2007157))) (node (node (lf 13624270987) (lf 1135039055815114819) (lf 13624270987) (lf 13624270987)) (node (lf 9076626847213796245654) (lf 1008923976489680950) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 8559964864919107715080) (lf 2056413) (lf 2056413)) (node (lf 141303352131776) (lf 8560181070686570725444) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 118209782145171) (lf 954875281658249292) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292319) (lf 1107970729612066824) (lf 12819292319) (lf 12819292319)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445)) (lf 3375445)) (node (node (lf 1035927981061849222) (lf 117660630368342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 882795697320525860) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 1153052356020912142) (lf 130307900154029) (lf 130307900154029)) (lf 116561320050772))) (node (node (node (lf 10000343173) (lf 109964048269379) (lf 10000343173) (lf 10000343173)) (node (lf 64325255864357) (lf 123158188621868) (lf 64325255864357) (lf 64325255864357)) (node (lf 51132995510293) (lf 1130537662458789992) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 8707908128071660404772) (lf 7986896983) (lf 7986896983))) (node (node (lf 7527046286980775231620) (lf 95667980976168) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12886417588) (lf 1080981571198910550) (lf 12886417588) (lf 12886417588)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 8560226107782356140102) (lf 3227941) (lf 3227941))) (node (node (lf 172041) (lf 98966650126376) (lf 172041) (lf 172041)) (node (lf 1728707) (lf 1130534357749841932) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 7305739392490930634764) (lf 7986798631) (lf 7986798631)) (lf 3309923)) (node (node (lf 15772000427) (lf 123159530684500) (lf 15772000427) (lf 15772000427)) (node (lf 1679437) (lf 828753601303609382) (lf 1679437) (lf 1679437)) (node (lf 1957999) (lf 8560172037099036901396) (lf 1957999) (lf 1957999)) (lf 107214061944878))) (node (node (node (lf 4764852231) (lf 138551351017539) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 1080969475363045422) (lf 134702591025301) (lf 134702591025301)) (node (lf 9003002017000365523092) (lf 5239505895649074839560) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852597305) (lf 8707908129171172032550) (lf 7852597305) (lf 7852597305))) (node (node (lf 5435940873) (lf 1080958479038808108) (lf 5435940873) (lf 5435940873)) (node (lf 1564843) (lf 1135030265761988694) (lf 1564843) (lf 1564843)) (node (lf 17248821457) (lf 8560172030501967134728) (lf 17248821457) (lf 17248821457)) (node (lf 3375413) (lf 9003056057440805912656) (lf 3375413) (lf 3375413))) (node (node (lf 999886538786652302) (lf 963864888861179948) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1630279) (lf 1130534357884059662) (lf 1630279) (lf 1630279)) (node (lf 7584161833) (lf 6051198666989325418510) (lf 7584161833) (lf 7584161833)) (lf 3375481)) (node (node (lf 12684992677) (lf 900815587817930792) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871693) (lf 1130512370469748792) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1153012774138593302) (lf 62129856946281) (lf 62129856946281)) (lf 138549405139068))) (node (node (node (lf 40134925950981) (lf 963886881576763476) (lf 40134925950981) (lf 40134925950981)) (node (lf 101717107957927) (lf 8855355988668131672116) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 8707502788712033533960) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345000124) (lf 8707800052675719594040) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99516339626131) (lf 918834390011314230) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123837) (lf 828747552714588168) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 9076734907762302648328) (lf 1990819) (lf 1990819)) (node (lf 3293511) (lf 1153052362329145452) (lf 3293511) (lf 3293511))) (node (node (lf 1026919682631049378) (lf 900818892124389428) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729259986953) (lf 140747891441684) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 1153011674090078222) (lf 16040943819) (lf 16040943819)) (lf 3441023)) (node (node (lf 11142328850567594819598) (lf 1135007169977434152) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449747527) (lf 1130531062973005892) (lf 7449747527) (lf 7449747527)) (node (lf 132507057856721) (lf 1153035863883120662) (lf 132507057856721) (lf 132507057856721)) (lf 138551552344104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123156845584428) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 138551351017512) (lf 11745419407) (lf 11745419407)) (node (lf 1504246260973486094) (lf 1130538759554515012) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 141303419314385) (lf 1153051257046138902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9195012228) (lf 123159664312387) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669479) (lf 1135030263480287284) (lf 135802102669479) (lf 135802102669479)) (node (lf 15034138836) (lf 7231790284410349322248) (lf 15034138836) (lf 15034138836)) (node (lf 210014640652350) (lf 8707908139066776682552) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 117110136348821) (lf 112163072213068) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091053) (lf 1130512367248523272) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 9076842994153359736840) (lf 7852597349) (lf 7852597349)) (lf 3490121)) (node (node (lf 30239724216359) (lf 105565331374134) (lf 30239724216359) (lf 30239724216359)) (node (lf 12101424440460528091144) (lf 1130531059885998102) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68726792478765) (lf 7674674275065304383502) (lf 68726792478765) (lf 68726792478765)) (lf 10940022824))) (node (node (node (lf 1089541) (lf 963869282075697204) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 138553498501160) (lf 1466419) (lf 1466419)) (node (lf 131956429430988) (lf 1130533262801600592) (lf 131956429430988) (lf 131956429430988)) (node (lf 68727329169461) (lf 9002839860469435924516) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049483) (lf 98966650978356) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655849) (lf 954873085050912840) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1153003977105915912) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8707800059272789360708) (lf 3219847) (lf 3219847))) (node (node (lf 819742003734659206) (lf 123159530668116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17248559293) (lf 1130481581190922252) (lf 17248559293) (lf 17248559293)) (node (lf 16443547813) (lf 1152999579327774732) (lf 16443547813) (lf 16443547813)) (lf 3424599)) (node (node (lf 31338833174537) (lf 954873082769211464) (lf 31338833174537) (lf 31338833174537)) (node (lf 13490495625) (lf 1130517866685792292) (lf 13490495625) (lf 13490495625)) (node (lf 132507057627309) (lf 8707538824106122330132) (lf 132507057627309) (lf 132507057627309)) (lf 15033983132))) (node (node (node (lf 13221601413) (lf 116561118134339) (lf 13221601413) (lf 13221601413)) (node (lf 93091568025198314593222676) (lf 1008918478260371500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308434414017740820) (lf 1130534364192292972) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986896951) (lf 1153052357497307172) (lf 7986896951) (lf 7986896951))) (node (node (lf 96217938911367) (lf 116558702215208) (lf 96217938911367) (lf 96217938911367)) (node (lf 516147) (lf 8855355999663247949896) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 7231952413996934955016) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 1153035867104346182) (lf 3309863) (lf 3309863))) (node (node (lf 1302683) (lf 116558836432936) (lf 1302683) (lf 1302683)) (node (lf 97926681115941660810297348) (lf 1130494775464869902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 1153022669072302092) (lf 15638257831) (lf 15638257831)) (lf 3342697)) (node (node (lf 59926403915789) (lf 1135024764445753430) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1044926383417786406) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449960495) (lf 9002947938064399990804) (lf 7449960495) (lf 7449960495)) (lf 109961766568003))) (node (node (node (lf 10134560903) (lf 963880277192015939) (lf 10134560903) (lf 10134560903)) (node (lf 9002839869819446395028) (lf 1135030263077634094) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104419007622332438) (lf 7305541231908302716936) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056435) (lf 7305793459875714990136) (lf 2056435) (lf 2056435))) (node (node (lf 663561) (lf 963865988238589998) (lf 663561) (lf 663561)) (node (lf 2056371) (lf 1130480481410842632) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 7674737322161552801800) (lf 1990885) (lf 1990885)) (node (lf 3473719) (lf 9076870055333542608976) (lf 3473719) (lf 3473719))) (node (node (lf 319523) (lf 819750800296689710) (lf 319523) (lf 319523)) (node (lf 1035945575462789314) (lf 698140415546802196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1080992019110461640) (lf 8559964868217642598414) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3539321)) (node (node (lf 15906218125) (lf 900818886352863272) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629957) (lf 1130533261190987832) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657386792662138960) (lf 7305793441184017317910) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 100066497314856)))) (node (node (node (node (lf 1335429) (lf 1135014320024813612) (lf 1335429) (lf 1335429)) (node (lf 16040452239) (lf 123158724673576) (lf 16040452239) (lf 16040452239)) (node (lf 7583965261) (lf 1044943975603830854) (lf 7583965261) (lf 7583965261)) (node (lf 9445818464107210014928) (lf 1153056754604359702) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 13422895238) (lf 131956429054064) (lf 13422895238) (lf 13422895238)) (node (lf 135801968418967) (lf 954868686333313078) (lf 135801968418967) (lf 135801968418967)) (node (lf 761939) (lf 8707529810309797806088) (lf 761939) (lf 761939)) (node (lf 141304224686305) (lf 9076861034940148318264) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 954862087519248530) (lf 131954281513072) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 4228309039) (lf 1130531058946473992) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 9076861008551869251592) (lf 7315693605) (lf 7315693605)) (lf 3457357)) (node (node (lf 88859811120685952352403462) (lf 963870386419318838) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 140747554906134) (lf 13490512069) (lf 13490512069)) (node (lf 68726792233005) (lf 1153022669206519822) (lf 68726792233005) (lf 68726792233005)) (lf 12886237340))) (node (node (node (lf 1409392645) (lf 1080962877555081268) (lf 1409392645) (lf 1409392645)) (node (lf 16308936883) (lf 1008905284120641580) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 140751448268880) (lf 14430150867) (lf 14430150867)) (node (lf 1135041812513980628) (lf 8560181053094384680996) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 112710479093893) (lf 112160790511692) (lf 112710479093893) (lf 112710479093893)) (node (lf 466997) (lf 963882483328925772) (lf 466997) (lf 466997)) (node (lf 1663131) (lf 7674584199774221926408) (lf 1663131) (lf 1663131)) (node (lf 3482023) (lf 8707908145663846449220) (lf 3482023) (lf 3482023))) (node (node (lf 963870386419851398) (lf 1080981568782991446) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 565315) (lf 1130504670935449612) (lf 565315) (lf 565315)) (node (lf 7449944167) (lf 1153003977374351372) (lf 7449944167) (lf 7449944167)) (lf 3391835)) (node (node (lf 57728185999397) (lf 1135017067864358984) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035209) (lf 1130533259848810532) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127393965) (lf 7305739396888977145876) (lf 139104127393965) (lf 139104127393965)) (lf 138548935098435))) (node (node (node (lf 7231862348606289805445) (lf 117660831973462) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 1135030262943416364) (lf 134702322573477) (lf 134702322573477)) (node (lf 117112149942421) (lf 1130537662861443182) (lf 117112149942421) (lf 117112149942421)) (node (lf 135805928128694) (lf 8560118003799113007142) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 95668115988618) (lf 810742501396086828) (lf 95668115988618) (lf 95668115988618)) (node (lf 11584834534455200006170) (lf 1008923977966075980) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 15101321431) (lf 8707691939896383438856) (lf 15101321431) (lf 15101321431)) (node (lf 3440941) (lf 1153049061244076102) (lf 3440941) (lf 3440941))) (node (node (lf 846763051944411276) (lf 783720903766032428) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 117111747289221) (lf 1130512367651176462) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 1153035863212032012) (lf 16577781959) (lf 16577781959)) (lf 3375473)) (node (node (lf 11068532865973856010252) (lf 900814488306286632) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939107644646129676) (lf 1071947981182058534) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131957436268774) (lf 9076861015148939018260) (lf 131957436268774) (lf 131957436268774)) (lf 116561320067156))) (node (node (node (lf 11208351879) (lf 954875276826345539) (lf 11208351879) (lf 11208351879)) (node (lf 31339772698647) (lf 900825490670551092) (lf 31339772698647) (lf 31339772698647)) (node (lf 14967038151) (lf 8781280757807751200776) (lf 14967038151) (lf 14967038151)) (node (lf 1711436585663037500) (lf 1153029269094957112) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 12013707411) (lf 918833290499686452) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 1130484879457419272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 9002902895471056437256) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 8781713156148537688168) (lf 3178821) (lf 3178821))) (node (node (lf 1466531) (lf 954858789118050350) (lf 1466531) (lf 1466531)) (node (lf 1035945575395639430) (lf 1130512368053829652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582792) (lf 6789140487533087719438) (lf 131957033582792) (lf 131957033582792)) (lf 3391869)) (node (node (lf 8707709974640019669132) (lf 1135006070465789992) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132676) (lf 1130538758749208632) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194349) (lf 7674737329858134196246) (lf 16175194349) (lf 16175194349)) (lf 112163272884264)))) (node (node (node (node (lf 1335431) (lf 123156979802158) (lf 1335431) (lf 1335431)) (node (lf 16174669997) (lf 963882476215304232) (lf 16174669997) (lf 16174669997)) (node (lf 5436448841) (lf 1130534361642156102) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 8560036937906308562980) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476770955) (lf 138553498501187) (lf 11476770955) (lf 11476770955)) (node (lf 7010591510958326464662) (lf 9298059833138968330294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 7231799291609604079624) (lf 1827037) (lf 1827037)) (node (lf 141304157569248) (lf 1153055657374416952) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 5838921751) (lf 123158725361736) (lf 5838921751) (lf 5838921751)) (node (lf 12953575599) (lf 1130534357481406472) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 9076897037348888281096) (lf 15906709733) (lf 15906709733)) (lf 3440975)) (node (node (lf 819750800901554310) (lf 109964048973896) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 1130494776941264932) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057873101) (lf 8707908115977032499214) (lf 132507057873101) (lf 132507057873101)) (lf 109964250284104))) (node (node (node (lf 4630683653) (lf 123158390030390) (lf 4630683653) (lf 4630683653)) (node (lf 8929043885775664726162) (lf 900825490133680172) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1071984265065775208) (lf 1744981) (lf 1744981)) (node (lf 1135041811574325428) (lf 9002947946860493013028) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 918820095354028164) (lf 131951999811696) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105565532897460) (lf 123159530963028) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 1153011673687425032) (lf 8389369941) (lf 8389369941)) (node (lf 3457297) (lf 9076861041537218084932) (lf 3457297) (lf 3457297))) (node (node (lf 188425) (lf 1135039057962696816) (lf 188425) (lf 188425)) (node (lf 1614019) (lf 1130531059214909452) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 6789149493632830849036) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 3154485291) (lf 1080976071359070284) (lf 3154485291) (lf 3154485291)) (node (lf 15772262603) (lf 1130538757407031332) (lf 15772262603) (lf 15772262603)) (node (lf 9298240007368015970476) (lf 1153022669609173012) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 94568603738156))) (node (node (node (lf 4764803079) (lf 131954281570416) (lf 4764803079) (lf 4764803079)) (node (lf 134702859493557) (lf 900825490267897902) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443416725) (lf 140753864188020) (lf 16443416725) (lf 16443416725)) (node (lf 7986913385) (lf 8560181054193896308774) (lf 7986913385) (lf 7986913385))) (node (node (lf 122893) (lf 954857689472204844) (lf 122893) (lf 122893)) (node (lf 1548443) (lf 1135030265627770964) (lf 1548443) (lf 1548443)) (node (lf 17248821471) (lf 1153022668803866632) (lf 17248821471) (lf 17248821471)) (node (lf 3408175) (lf 1153056757825585222) (lf 3408175) (lf 3408175))) (node (node (lf 8117414155484147122316) (lf 900814494077878316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8412634141899923931268) (lf 1062934733740933134) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 9003074034455920082956) (lf 1908841) (lf 1908841)) (lf 3482023)) (node (node (lf 95119232770189) (lf 1135001672419213352) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 140748629696550) (lf 114912724082829) (lf 114912724082829)) (node (lf 131957436235950) (lf 7674584207470803320854) (lf 131957436235950) (lf 131957436235950)) (lf 131952335372400))) (node (node (node (lf 13356032135) (lf 1135019264605519939) (lf 13356032135) (lf 13356032135)) (node (lf 65424633159703) (lf 1080969475765698612) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650839) (lf 6124958618387998687240) (lf 16577650839) (lf 16577650839)) (node (lf 141304224719085) (lf 9076689898154307928120) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7748434236364146507923) (lf 1135006072613863476) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559221) (lf 1130493675550572552) (lf 12953559221) (lf 12953559221)) (node (lf 1925315) (lf 8707800026287440527368) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 1153055660595642472) (lf 3342661) (lf 3342661))) (node (node (lf 88255274414891845003001860) (lf 1135002774213197870) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 1130534358286712852) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 8781388847497343172622) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 11142328850567594852390) (lf 963870381587218472) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 936856485035114564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952559) (lf 8560226081394077073430) (lf 17248952559) (lf 17248952559)) (lf 131952334995496)))) (node (node (node (node (lf 1597579) (lf 105565196410932) (lf 1597579) (lf 1597579)) (node (lf 16107552940) (lf 1080980466318344232) (lf 16107552940) (lf 16107552940)) (node (lf 132505178579145) (lf 140754334302278) (lf 132505178579145) (lf 132505178579145)) (node (lf 8389566579) (lf 7674674287159932289060) (lf 8389566579) (lf 8389566579))) (node (node (lf 13624500363) (lf 1135039060579942512) (lf 13624500363) (lf 13624500363)) (node (lf 9076653869361651826838) (lf 8855401025763917086774) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 8707538817509052563464) (lf 1810587) (lf 1810587)) (node (lf 1157563658807279808) (lf 8707755023276515573828) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 100615985488007) (lf 963882480913006668) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 1130538755527983112) (lf 12819226783) (lf 12819226783)) (node (lf 16443613413) (lf 6789041407241773760524) (lf 16443613413) (lf 16443613413)) (lf 3391829)) (node (node (lf 8486322024707295297670) (lf 15033958558) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14027399365) (lf 891802896575283236) (lf 14027399365) (lf 14027399365)) (node (lf 139104396091621) (lf 9076897040647423164430) (lf 139104396091621) (lf 139104396091621)) (lf 117658213859395))) (node (node (node (lf 11074084997) (lf 109964250579016) (lf 11074084997) (lf 11074084997)) (node (lf 64324987297813) (lf 1080969475228827692) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130538761970434152) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 9003056033251550101540) (lf 7986896951) (lf 7986896951))) (node (node (lf 918828892453707908) (lf 98966515908648) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 516157) (lf 1135024766727454806) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 8560036922513145774088) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 8707800060372300988486) (lf 3309861) (lf 3309861))) (node (node (lf 466965) (lf 100066161770536) (lf 466965) (lf 466965)) (node (lf 1613893) (lf 1130537656284774412) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7674674273965792755724) (lf 6912794663) (lf 6912794663)) (lf 3342691)) (node (node (lf 11745452171) (lf 1080980469405581396) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162629) (lf 1130504672680280102) (lf 59928820162629) (lf 59928820162629)) (node (lf 925807) (lf 7674737328758622568468) (lf 925807) (lf 925807)) (lf 98966650249268))) (node (node (node (lf 2617434119) (lf 138551552901244) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 1008918478394589230) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 6051162634893771505672) (lf 1761367) (lf 1761367)) (node (lf 206716105818168) (lf 9003056034351061729318) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 663567) (lf 1135001674567352364) (lf 663567) (lf 663567)) (node (lf 1564827) (lf 1135039062526099568) (lf 1564827) (lf 1564827)) (node (lf 1153045214564942032) (lf 8707745983091911983112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391797) (lf 9076843033735778336848) (lf 3391797) (lf 3391797))) (node (node (lf 999903581552459926) (lf 123156846329900) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5839069255) (lf 1130537656418992142) (lf 5839069255) (lf 5839069255)) (node (lf 7047028777) (lf 8559955861018387841038) (lf 7047028777) (lf 7047028777)) (lf 3408249)) (node (node (lf 11611185293) (lf 123156979630120) (lf 11611185293) (lf 11611185293)) (node (lf 121510062301381) (lf 936849887965347896) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856946257) (lf 7674674279463350894614) (lf 62129856946257) (lf 62129856946257)) (lf 138549069316163))) (node (node (node (lf 335881) (lf 123159530078275) (lf 335881) (lf 335881)) (node (lf 101717107957911) (lf 9298077846437966217268) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101255893) (lf 8781289765007005958152) (lf 15101255893) (lf 15101255893)) (node (lf 9445872513899808129212) (lf 8781587028970692018232) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 117108525670547) (lf 963870386285101110) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685058221) (lf 1130504670667014152) (lf 12685058221) (lf 12685058221)) (node (lf 1597603) (lf 1153035862943596552) (lf 1597603) (lf 1597603)) (node (lf 3342663) (lf 1153055660864077932) (lf 3342663) (lf 3342663))) (node (node (lf 1026915284114751620) (lf 954862087652933684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874309) (lf 140754333892628) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772246187) (lf 6789149494732342476814) (lf 15772246187) (lf 15772246187)) (lf 3473791)) (node (node (lf 11745452199) (lf 109964048269352) (lf 11745452199) (lf 11745452199)) (node (lf 5436399631) (lf 1062957274601717828) (lf 5436399631) (lf 5436399631)) (node (lf 16175177961) (lf 8707908120375079010326) (lf 16175177961) (lf 16175177961)) (lf 105564660326444))))) (node (node (node (node (node (lf 1106053) (lf 123158389948460) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 918844280247222312) (lf 16040452263) (lf 16040452263)) (node (lf 12322920481182422974478) (lf 140750642962500) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 17248952553) (lf 9076870023447705403414) (lf 17248952553) (lf 17248952553))) (node (node (lf 109960357789828) (lf 123159665205334) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669463) (lf 9298239976024551850036) (lf 135802102669463) (lf 135802102669463)) (node (lf 14363033800) (lf 7305577260705321746440) (lf 14363033800) (lf 14363033800)) (node (lf 25636552766) (lf 8781695115361749106744) (lf 25636552766) (lf 25636552766))) (node (node (lf 117110136283269) (lf 116561118724180) (lf 117110136283269) (lf 117110136283269)) (node (lf 16980091037) (lf 936833943771676680) (lf 16980091037) (lf 16980091037)) (node (lf 7047258181) (lf 1153049057083326472) (lf 7047258181) (lf 7047258181)) (lf 3375437)) (node (node (lf 88859811120685952419553314) (lf 900819991636017206) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12101532526851584983048) (lf 1130534358420930582) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 68727060930637) (lf 8560117990604973473806) (lf 68727060930637) (lf 68727060930637)) (lf 94568940011564))) (node (node (node (lf 872488965) (lf 963877534721294388) (lf 872488965) (lf 872488965)) (node (lf 3691421747) (lf 1135039055815114792) (lf 3691421747) (lf 3691421747)) (node (lf 131956429430984) (lf 1130534362313244752) (lf 131956429430984) (lf 131956429430984)) (node (lf 139104664576181) (lf 1153022670682914852) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479093899) (lf 100066162606134) (lf 112710479093899) (lf 112710479093899)) (node (lf 466999) (lf 123158725656648) (lf 466999) (lf 466999)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 3350935) (lf 8781587035567761784900) (lf 3350935) (lf 3350935))) (node (node (lf 963857191810515078) (lf 1080980469271363668) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 17248559289) (lf 1130484879725854732) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 6789077436038792790028) (lf 15369543845) (lf 15369543845)) (lf 3473751)) (node (node (lf 57728185999399) (lf 963880282023968840) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 1044925283906158628) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590605) (lf 1153003977911222292) (lf 139104127590605) (lf 139104127590605)) (lf 131952335356016))) (node (node (node (lf 11074183301) (lf 116561320345684) (lf 11074183301) (lf 11074183301)) (node (lf 101716973740197) (lf 1008922876306948140) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509764628) (lf 1130537662727225452) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986667575) (lf 1153055656032239652) (lf 7986667575) (lf 7986667575))) (node (node (lf 783713206178758790) (lf 15033663528) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 516139) (lf 9298077857433082495048) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 7305739390291907379208) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 8707908146763358076998) (lf 3326247) (lf 3326247))) (node (node (lf 1269907) (lf 15033679912) (lf 1269907) (lf 1269907)) (node (lf 117111747322053) (lf 828747553117241358) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 8560181039900245147660) (lf 16577847527) (lf 16577847527)) (lf 3178861)) (node (node (lf 11068316684945203691532) (lf 131956429013104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 1130531060959739942) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 909359) (lf 1153035863748902932) (lf 909359) (lf 909359)) (lf 112160789856323))) (node (node (node (lf 11208302727) (lf 1135017065582231619) (lf 11208302727) (lf 11208302727)) (node (lf 9002857884217955877012) (lf 864791196093300788) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134471) (lf 7674476113383164837896) (lf 14430134471) (lf 14430134471)) (node (lf 2056427) (lf 7674728341350577111096) (lf 2056427) (lf 2056427))) (node (node (lf 1225023080049508360) (lf 123156980531246) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 1400987) (lf 698136016694919176) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 8560181037701221892104) (lf 1876163) (lf 1876163)) (node (lf 3359035) (lf 1153052360450097232) (lf 3359035) (lf 3359035))) (node (node (lf 1351843) (lf 105564794503214) (lf 1351843) (lf 1351843)) (node (lf 963880284776317062) (lf 1130494775867523092) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131957033582820) (lf 9076473702282449567758) (lf 131957033582820) (lf 131957033582820)) (lf 3187075)) (node (node (lf 103915460010125) (lf 918833285130780712) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793800333) (lf 1071957876786708536) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657386792527921232) (lf 7674728322658879438870) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 109962102112296)))) (node (node (node (node (lf 1597573) (lf 819750800632234030) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 1080973869248479272) (lf 131403384938639) (lf 131403384938639)) (node (lf 663629) (lf 1130531063107223622) (lf 663629) (lf 663629)) (node (lf 7986913395) (lf 6789149506826970382372) (lf 7986913395) (lf 7986913395))) (node (node (lf 13422895236) (lf 131956428636227) (lf 13422895236) (lf 13422895236)) (node (lf 105015642742935) (lf 963875885588070454) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 9002677715489687502856) (lf 761931) (lf 761931)) (node (lf 141304224686273) (lf 1153051259327840312) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 954862087049461892) (lf 138551351279740) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516151) (lf 1062934733338279944) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 1153051256106614792) (lf 7852564549) (lf 7852564549)) (lf 3490125)) (node (node (lf 100617059360903) (lf 123157517418550) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147973) (lf 140747891458070) (lf 128106595147973) (lf 128106595147973)) (node (lf 110016824881924623630630988) (lf 8560226076996030562318) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 12886179907))) (node (node (node (lf 2483134469) (lf 105565331415094) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 8855247897879028072492) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 140754334384208) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 8560226089090658467876) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 112711552835717) (lf 116558837022804) (lf 112711552835717) (lf 112711552835717)) (node (lf 466985) (lf 123158994092108) (lf 466985) (lf 466985)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3547567) (lf 9003056050843736145988) (lf 3547567) (lf 3547567))) (node (node (lf 188437) (lf 1135024764311535702) (lf 188437) (lf 188437)) (node (lf 581699) (lf 1130511268005314572) (lf 581699) (lf 581699)) (node (lf 7986815079) (lf 6125057699778824273932) (lf 7986815079) (lf 7986815079)) (lf 3440987)) (node (node (lf 57727112224777) (lf 954875281792467020) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638012041) (lf 1071946881670430756) (lf 15638012041) (lf 15638012041)) (node (lf 9298240007368016167116) (lf 7674674278363839266836) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 138551552606332))) (node (node (node (lf 1105927) (lf 15033958563) (lf 1105927) (lf 1105927)) (node (lf 134702322573461) (lf 1008905284254859310) (lf 134702322573461) (lf 134702322573461)) (node (lf 14832803989) (lf 1130538762373087342) (lf 14832803989) (lf 14832803989)) (node (lf 1112522164304265398) (lf 8707691956389057855526) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95668115988614) (lf 819749700650844204) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564861) (lf 1080987069562355788) (lf 1564861) (lf 1564861)) (node (lf 15101321375) (lf 8781478916191355863048) (lf 15101321375) (lf 15101321375)) (node (lf 3457325) (lf 9076861042636729712710) (lf 3457325) (lf 3457325))) (node (node (lf 990878240020267148) (lf 810742501530304556) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 1130517865209397262) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 8707908114877520871436) (lf 16577781927) (lf 16577781927)) (lf 3408241)) (node (node (lf 11611234469) (lf 918828887084204072) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114897932) (lf 1130534359494672422) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1080995317913796782) (lf 1153052356423565332) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 117658348077123))) (node (node (node (lf 13355835527) (lf 123158993141827) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508519) (lf 954868686199095348) (lf 65424767508519) (lf 65424767508519)) (node (lf 14967038103) (lf 9076428662987640897544) (lf 14967038103) (lf 14967038103)) (node (lf 1711436585662906428) (lf 7674737348549831868472) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 14161191059) (lf 954862087518715956) (lf 14161191059) (lf 14161191059)) (node (lf 4094074925) (lf 698140414741495816) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 9076689871766028861448) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 9076861061328427384936) (lf 3195205) (lf 3195205))) (node (node (lf 1351717) (lf 963865988372807726) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 1130517865612050452) (lf 1646665) (lf 1646665)) (node (lf 131957033566408) (lf 7305649321597894688782) (lf 131957033566408) (lf 131957033566408)) (lf 3416479)) (node (node (lf 1433647) (lf 105565330522152) (lf 1433647) (lf 1433647)) (node (lf 8117504253868195217548) (lf 140754334187576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 141303419363561) (lf 8560181045397803286550) (lf 141303419363561) (lf 141303419363561)) (lf 116561319460904)))) (node (node (node (node (lf 1597575) (lf 123158389964846) (lf 1597575) (lf 1597575)) (node (lf 16174817455) (lf 123158993141800) (lf 16174817455) (lf 16174817455)) (node (lf 7583965261) (lf 1130537660177088582) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 8707610890496253411364) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624254603) (lf 138553499082876) (lf 13624254603) (lf 13624254603)) (node (lf 9076653869361651925158) (lf 1008918478931460150) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 7305586267904576503816) (lf 1810643) (lf 1810643)) (node (lf 141304157569216) (lf 1153056756886061112) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 100615985488019) (lf 1080973872201597000) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953575583) (lf 1098963530357309448) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645)) (lf 3457359)) (node (node (lf 1035927981531652258) (lf 112163072229452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 828752501791981604) (lf 15638012103) (lf 15638012103)) (node (lf 139104127639757) (lf 9076861011850404134926) (lf 139104127639757) (lf 139104127639757)) (lf 112160655638595))) (node (node (node (lf 4630814725) (lf 1080963977066709046) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 918839888643194924) (lf 1482805) (lf 1482805)) (node (lf 64327135158341) (lf 1130534363923857512) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 9076734923155465437220) (lf 2023543) (lf 2023543))) (node (node (lf 918828891447050372) (lf 138549069578364) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12416630964) (lf 1135023667215827028) (lf 12416630964) (lf 12416630964)) (node (lf 8389369933) (lf 6789149491433807593480) (lf 8389369933) (lf 8389369933)) (node (lf 3178789) (lf 1153051260133146692) (lf 3178789) (lf 3178789))) (node (node (lf 466967) (lf 94568603549736) (lf 466967) (lf 466967)) (node (lf 1630403) (lf 1062934733606715404) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 1153012773467504652) (lf 7449927719) (lf 7449927719)) (lf 3162467)) (node (node (lf 11745468587) (lf 1135019266887614540) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 140748495478820) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 7305793440084505690132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 95668451655726))) (node (node (node (lf 1543626759) (lf 131954281152579) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 963875885051199534) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 140754334679156) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986913337) (lf 8560226090190170095654) (lf 7986913337) (lf 7986913337))) (node (node (lf 5435940877) (lf 963864888726962220) (lf 5435940877) (lf 5435940877)) (node (lf 2056381) (lf 9298239993616737894484) (lf 2056381) (lf 2056381)) (node (lf 15101305041) (lf 7305793433487435923464) (lf 15101305041) (lf 15101305041)) (node (lf 3457327) (lf 8707908152260916215888) (lf 3457327) (lf 3457327))) (node (node (lf 105014031999119) (lf 918828892587393068) (lf 105014031999119) (lf 105014031999119)) (node (lf 8412670170696942895236) (lf 1130533258372415502) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584161893) (lf 9076861010750892507148) (lf 7584161893) (lf 7584161893)) (lf 3506545)) (node (node (lf 130303739125925) (lf 819750793317302312) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 140754334040102) (lf 130305886871749) (lf 130305886871749)) (node (lf 131407344877742) (lf 1153011674626949142) (lf 131407344877742) (lf 131407344877742)) (lf 131951999451203))) (node (node (node (lf 7305658333200028598407) (lf 1135019269370642508) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93694038668630720082395158) (lf 1135012671294242868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 6789041405042750504968) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131228) (lf 1153030368606601272) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1220629) (lf 105565331357750) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 747682759421771784) (lf 12953559213) (lf 12953559213)) (node (lf 1925283) (lf 8781587002582412951560) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 1153056760107286632) (lf 3162439) (lf 3162439))) (node (node (lf 99517413499013) (lf 819754098831573044) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874311) (lf 1130537656821645332) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 9002749776382260445198) (lf 15906726091) (lf 15906726091)) (lf 3383707)) (node (node (lf 11142328842320922066958) (lf 123157516566568) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 1130517868833275972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194321) (lf 8781587010278994346006) (lf 16175194321) (lf 16175194321)) (lf 131954482479144)))) (node (node (node (node (lf 1335443) (lf 900818886352986164) (lf 1335443) (lf 1335443)) (node (lf 131954281660588) (lf 1135023662652096552) (lf 131954281660588) (lf 131954281660588)) (node (lf 132506252353741) (lf 1044949473161969744) (lf 132506252353741) (lf 132506252353741)) (node (lf 8389566549) (lf 8560118002699601379364) (lf 8389566549) (lf 8389566549))) (node (node (lf 7453250302387237781643) (lf 10604478504) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 1080987068085960758) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827019) (lf 8781325793804024987656) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 9076689904751377694788) (lf 3162371) (lf 3162371))) (node (node (lf 118208171532423) (lf 123158993797196) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575609) (lf 140747891343368) (lf 12953575609) (lf 12953575609)) (node (lf 15906676933) (lf 7674485122781442850828) (lf 15906676933) (lf 15906676933)) (lf 3424597)) (node (node (lf 31338833174565) (lf 131954281529456) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035269) (lf 1130512369127571492) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823949) (lf 1153055654555844622) (lf 132507057823949) (lf 132507057823949)) (lf 117660831678550))) (node (node (node (lf 13221568645) (lf 112163072270412) (lf 13221568645) (lf 13221568645)) (node (lf 93089501971846011145191444) (lf 1135012670757371948) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879364) (lf 140753058881640) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 974935) (lf 1153049058962374692) (lf 974935) (lf 974935))) (node (node (lf 1171471) (lf 12886179880) (lf 1171471) (lf 1171471)) (node (lf 499763) (lf 131956429291632) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 8707610875103090622472) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 8781587036667273412678) (lf 3326245) (lf 3326245))) (node (node (lf 3825377289) (lf 12886196264) (lf 3825377289) (lf 3825377289)) (node (lf 46734412161093) (lf 140754333827084) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 8707691942095406694412) (lf 16040927463) (lf 16040927463)) (lf 3178857)) (node (node (lf 15772016811) (lf 1135023664934125652) (lf 15772016811) (lf 15772016811)) (node (lf 44535388872717) (lf 1130511269750145062) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 8707754996888236507156) (lf 7584210991) (lf 7584210991)) (lf 12886237342))) (node (node (node (lf 4764917767) (lf 918844280247222307) (lf 4764917767) (lf 4764917767)) (node (lf 6936804533563976614036) (lf 1008922876441165870) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 6124949611188743929864) (lf 65426780905495) (lf 65426780905495)) (node (lf 206716105719864) (lf 1153049059096592422) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 106505) (lf 105564794486830) (lf 106505) (lf 106505)) (node (lf 2056383) (lf 137997836312584) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 8781532959386884407304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 1153049061915164752) (lf 3424565) (lf 3424565))) (node (node (lf 999903581552459918) (lf 1080958479173025836) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 98531217821732469624815622) (lf 1130538755930636302) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 6051207674188580175886) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3424633)) (node (node (lf 15906218149) (lf 1080959575597105192) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 1130517868027969592) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856913489) (lf 8781478923887937257494) (lf 62129856913489) (lf 62129856913489)) (lf 138551552622716))) (node (node (node (lf 598025) (lf 123159530987604) (lf 598025) (lf 598025)) (node (lf 105015777091735) (lf 1008922876843819060) (lf 105015777091735) (lf 105015777091735)) (node (lf 14430150857) (lf 9076437670186895654920) (lf 14430150857) (lf 14430150857)) (node (lf 9335178535360133824700) (lf 9002947957855609290808) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 117110136283283) (lf 123157517402166) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058205) (lf 882790748243132424) (lf 12685058205) (lf 12685058205)) (node (lf 8929278100447367282850) (lf 8707908112678497615880) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408201) (lf 1153056760375722092) (lf 3408201) (lf 3408201))) (node (node (lf 1026919682161262724) (lf 123157383200820) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120437257) (lf 1130494776001740822) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 8560036925811680657422) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506559)) (node (node (lf 11745452175) (lf 112163071557672) (lf 11745452175) (lf 11745452175)) (node (lf 7449747471) (lf 1130533261996294212) (lf 7449747471) (lf 7449747471)) (node (lf 141303419347153) (lf 9076843001849941131286) (lf 141303419347153) (lf 141303419347153)) (lf 900814488306475052))))))
set_option maxRecDepth 524288 in
private def p29354 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xac1a25075866a41d2846c4751f4d422e30886750c5942260b2853b04ea062a843cf530acd421610290839c6610046b850819c6a41fe3088648a0eb012483a507d82ca14f40c5507b8a8a3ef283cc4750c9941de19a851920eb0e8c1ab5073800e005c291845106ad41c6229810aa0df07840e882eca0db3dd437c506b800e004c834c45504b6043a833c7330d89419624f83ec88df11bc23584aea0c707840a590429e4f01d479350618a4611447f346d9866a1b6282fc53908be0d7a14ec54d00d20daa14dc29b05b20a7282ec5170ad53f2e0b18fcaa0b711cc1b55059800e049a82bc33706c941561d7808e84d301bc1b4426584d20b441324f7380ea3dca829c47106c904b601c8085002202da094c12d002604a231ac167008605e2318c63509ca18c22dcc019014e3caa2dac5b909c616d2828c3ab09b9413e25e84210d1a1372826c41b09760fda825c4b701460f3c2c681cb20931dcc367c7550d9d2ade3108623156d1bae0a780eb1e551b4637586d0a08f113425750458b7a104c3545043812602ca820c6110c5d40fe291862e82bf0b5416784cf02bd067618d831d03393c562de8f14a07b0c6414a503b81d6049a81cc4e30b9d40de2098e791cfa176c73d50358e121dbc389417382c600bc0e28172a06703ac08750318126032a817c093018d40b604980b68ca3198c34c464d8c9a13b43284f35828a3cd4257501b828a125480d502b81fa4072814c54f0339409e2df9025882e3f1a811c0cb0372024c0f6502184f2407e3bd86e38ec21b8a80ec4c502a1406e065815e82a7050c0a95019862a173a80bc093016940560a481430169404e04980c8a02305ac0dc8022a01f14fc2e6500d84de062a805c01509fd1746103854b0ba1402618d812a9a9703946a550078a921732802c32f00c20d7a801c20d019d400611482ec9fff037463c4ffd8092042a7fdc1690a9613fa7fcc0f308d610ca7fbc2d5095d3fd62e9873e8eeb1dd43bb871a9fe7187c31f8c529fe3004c00c80c89fdf30a432a8c2a9fdb0e0c1bb8b049fd7187c5bb4fe9887e1dc438fc7610e3d3f9e19a83a5007e0d5a7f2c4ff0cca1854257475f8a7e159a355c6ab0ebd3f8e19683429fc31adc7efc7670ded3f7624e84ad07dd3f6e13789f09fb3058c0b94fd780ca021a6d1c13b026a05046d14b6596ca2bbc0978aea96cb04ec09a8b649fab0bc43364fd38a7e15927e6c6651f993f3e2f5851d0cea3f3c2d84fd1865a141c1be83429f9f1a5c10980ce9f9b184c2574fcb8472142401981749f9303ac08540bd82ba0c7406740b98172002405e448f8c7e1a0a1e7c2f30b1a19c20aec14502b90f261e4848f079d3f1e25b85871e2919f6263867c8223198c33d867d0c22147427f410d821a002c0884fc582ce00f4292825902fd023e047800701193f0e032808c8d4b01241a946a3800a1a943514fc18af60ee27dfc09707aa02da1b6c073066e11e42a6836c9f7b05a4141819a9f7714240b94f99866e3e627dcc45509093ede2fb80ce9f6b11c41b54fb382d215140cc4fa185263e827d8c5170acd08c611882ec9f5f13041f94fad84520a5a7d5c049021d3ea600c81269f4f03ac0954f9d866e3e727d2c33502ce012c0114b5996b62d642574fa38a4e012c1aa46f38e661bca35cc7690d713e86308864e9f3f08dc15a4f9d88e60e4c1b34f9b8a863e3a7ccc47307260daa7cbc0ed05d91afe238864e8d4f1a9c35f409f8292027a101c20303fa0bb27cac09b01913e4e19b83669f1f0cdc1b44f27866e3e3a38bcf270e2d3e462ba85cc9f1f15441b44f8d82d20672783c4bf1e0d3e2e08180fd00453e26279862e9f0f15347c2c33706d93e0e19b855106d93dae0a18f6a9f0305a42a8819c9ed312ec20d83ee8eb3050c7b447118eee1c423a4c7590e913dfe25e84bf12453df6308862c9ef712ec1f74f79897a0c047bbc6630cf93dd63b486ee9ee715440cd4f718e921d6437847238eee1c8a356c6ad0e2d1b2e3b786ca9edf1c8c3bb876a8e531cd43944f6d8d561c927b3c1431ecd3dae2648f6985f2054a784c4c91e113d9e2658f609ecb1bbc3b487409ec705140a480c89ec30c1c0a94f5f8c420bc43374f5d8aea16c27adc6411ead3d367a685e29eb3151c2e6456f89c2192a2b6c56d09c215ba7abc55b1ea13d5627684f30b993d4e27084e30b993d462de8f471e9f17947a6c7750eee1d32358c6b10eea1a223a9c6ad0ea53d2e3438f499e1a1daa7a3c5bd0d053d1614f8f4385c208427a0c0ad02a53cfe0b5816d05d93cf61db84ae9e77198c18285ad0cfd3ce603580c88dc31ac437082789e6f03140af4f3581e6057236ec76f0db93cce19c833b095d3cc621584429e5f10ac2314f139e26179a796c58903953c2e114876d836e0bf417646a985e616242f1874d0e9e1ac435487110eda3c2a795c153029e0bfc0874f298a2e159236cc52306ad175635b85d38ece1b02067c5d309d61752066c0cd0022033a357c6af0db11cde2df86410d091a86350873709bd3c9e3aa877c9e4b1a24791c1f91e431df436bc7550dad3c7e2de86889e3b17043444f1b862a1a5a369c7770da53c6607580229e2f05140af4f158bc619c4789c74f1e231dbc3b64f0f80c60322786c7770ee93c2e338848f08113c260a180b11e0f0c0c0a9415182860542782c3b507d9) (q (ReplayFast.packedGroup 6 0x5560a181548303059c0c0417f82ce05fa0bdc16702f505f60b3817c832b05a40ca4353866a0d4a1acc33506b115fe333857e8cf7198c33d46798cc619e233bc6630ced0dae19b836a846b05b411a4433867610ca0bcc16702f1056e0a2815a82c305140b04159828a056233fc6630cfd0d5619a835486a30cd41a844798a9a11e26eac07120f536a60b590aa9ae301b47d44ba580ea3e025d1c3351f451ba62638f3a86cf0f841aa4357804613bc0cc408d86ce38ac04680611c260d5c374806500b635c45d0c0850ed3002410280ca86cf0d5c3748065066e0e6423983668dd32e841ab86e900ce375402f87691c552e861ab86e900ce02343b4c5510e8b0e647c746e99baa384c02e8357011a1b061cc808e853b042400c80b2850301a412ac5491f1d062e1cc833708e20a72046c357011a38ac140818b06e638a48308e350cb619543b48e1c8317062c70e808d050241e471b86551c6a38e419382bb04aa0ae413e827f1c562e945d18f0b0e8a420a1a1c5750b5d062e1408113011a38ac29883571742196c32c82af054e38d437490611c521b04709818b20fa0d0c6d446c18d820232140cdd50502430a3a2c35700c62e945d182ed03fe3d82140c35720b60d5c01d8e2b2122384c0c58e1d0e8a38dc71c832705720aec11482811c560d5c5d28ba3010a3c2c03190838bea420a848c3570076421e03380849fcf147c84c4f0b84421db41114e33844638c618c8f0a8dd30d5c04685050a0e38d48308e2886cb019c1b246c78dd21b1a3a2c08d0caa38e471a825b0def0c9c15d418b9fce0234298832f0cb619640d38e351c6e38e422a8611211638c40c58dd5216e1b1c37486fd0e8a0d7c2af845d0bb63fd4719418b9fce0d5c046853100ca03ac23a818b1fea1d9c719873f21351b0632c8e370a9e11d4865418b82ca0cbc36086f703160d7c135845d025542161db83f29fcf0d5c04685010a0e3f9a82dc36f011d32b60318cac9feb151c3244f618132032a21cc06508711da683c8e368ddf3fd42af443b807e0e947eb44398256002c04243458136032a1a1c035065e1b0c36387690dd21bbc37e8343068a0d7c21d843907661c96249872508c532b6042800901950d5e656808d06ae06a47098f6102d201d42a8905a9ec302347158cad06ae06a47098169036238748678dd5050601c47b0427b82d20a142a78196833705a40cd819904f6080a2dcc4c90b713d860cd81950a9642121b2c169210d0d5e656808d1ec20e04714833506f638ac1b7909d08a601241ab84e10a4638d41b2847121214276656808d1ec20e04714837b1c560dbc84e8473066a42ba84eccad1b5204c46ea50538a9a414a38ec76f0e39426e2ed855ea12f08148184f8380ea3e0a823c0ef095d115e22b90469ec332b47b0909d08e6425a840c16503e206227b0d0cf1baa4204656808d1746434c71b86551c7238d484d80eb08aa096c242810f021a18c426c80411ec1434e84e90cf1baa01cc8408cad050e434a866c32d068942068408e1ca18f05940c55081a102427285bc1650a6642da840c08d0cb238dc2a69080a13b32b47158055219a0234298832f21ae11741af86fb0e661b1486384751c6e195471a8e39064e43647098165031609ac84e82b4a15715e485550d7a19a433c6ea90d71c6e32b404685550caa38d409d8da904b603ac22a84871f560ec286cc2830571435e86690c721ab0a1c32650d39f4e426a868c1ef2061433e09a8caca19b38740a08caca1970a4c865502980e205a41499028a197023432d864f0c2238d2840c08d0cb64202845c51d211542be0398366a153114c243509f89261c9639287610e5d424632a8e36a0f30a1c83c50878a9e424283ac54f0c913ece0398fb28897112c2574479866e01cc23c836a86d30cdc03483689c5f114424346e78a321b9a046ce2f011a0dbc84f46e788a641d2166c7770dce0b32046c08d210e01a4656806f215d421e7179055210d3f9e8548fe71c51421e7179087011943262758566a10f431c0358d711c561004719853f0be2421a863d0971959055e01d8086811b38bc0ab8cad075e02327b9c1691ee5431601d8084a18704bc6d450c1866a0d5a85fc4c5029d42f62a08566a17715ac272864882af055c71750b784da062a84cc335008a4262854c45308aa42a471450b588ea0a1c09450b384b6115431950b183fe0bb2846c25304920bb2806c1652019418e2b8859082af01f40ab505ba16206620abc1571c5604d46ea8fb38a860cdc1cb905a9f5308147d94d3189de13c40114157a11a38dc02a90b31c2642d46ea81650a722e945d180d901be35c46988093028204ec70e8da90082418c0758157216e1bea0abc32f06be3ea422e8157019604ac0ff90b984fa0bb285bc7330d8a06240f780ca9f530cbc1af845d1f52032285ac32f04ea417c83e9067a0ce1bea859cfb321630814857c0d91ae142b628a90a4a1330fa41aa43e787ce0f64257508d828204ec09a8e1d1b52375484c908c9f6b0cdc2a083971f6942ae0ff81d301320702854c50f1c690a46145829105d9429e1c785688e731da439c84dea14b17f42b350a382d2066a850c543071e14642b5509f8ada181c71c509d84b6426e09d8da8a1330a1c84bc1351ba942562fe85430a2a159a849c16500a6403629d900ca1230a140cd508f865a) (ReplayFast.packedGroup 6 0x3c028aec58d1269456e32e91598d561dea8abc71f087d45562e3868aa2a712fc86b51518c8e1a1a8a7c641022a09e238cc30f0c821a1a357c6af0e31453635587708e531ca43bf513f8a4a05ea89ec7710d56198288fc3b9095d44760248fd2a14f11543184fa1808e05e278cc51b02f53bbe25f87589dc312fc0a94ecf80e63e4a730c51b1c8300f40be4dcd8a32429a6cbc0eb00823e826abc6d703f134360358f18974314f40c443ad81da08d21cdcdcd1b2e08346cb83ad00de0e6c68680cb0126355a1d6c39b1a1a4474777839b1a1a2e847208029229a398435b8fd9038637346cb83ad227939867678dcd1b2e083c730853d07363434029914d0ba606240f7911f1dc13bbe5d08e410a123bbc6e68501227d44f6106821ca1c701bc12a4e8d887a438a5d0c39b1a1a2e840a08e8c97430e6c6868ba104ae44f25d0cba1057544fe89f875ea29b365c6e6839b1a1a083c73081a1229a3902107c06d041d45366e6839b1a1a06a4777851b21f13bfe27986329dc33b8477f85f3019d0b3616686c90395452e11b810ca293010c0be4d978736365c6864ef98a4e3be289bc047226d451e2688f169f7b01c47de5145808e149412e817ea28701141a950e1871a43828a0c52700960d6289fc5ef1dfd446e0e082eca22b13cc2718632a22309640bf4ef9809643026e6cdcd2229380e2368467095d37361cd8d0d223a3734767839b1a1a04d47158e029b9b3be40208dcd073604ec6864ef99df2446c888513d8276373289dc4530d49446e88d8ee101260e6c6868141026a04ec7468e031b9a01ac0758eff09b60c9c4278853004544e6293839d06cd0e7e28c839f06cd4246024909086cf01141b351378a3644d612b817ea25b08ec896513380e63e6a898c5131fc544be2e38188a25b14440ba4d5781be355a88ad1151aad44ae304856ca2530ed42bf51278a8615a2892c2290531445e3049116a24714641d1856aa24309b44f8511f87360394686511d81ca3b8288dc3fb1df144663048222a22f0ea42b651158736037c68651138aa206626cbc0d91b2d44462008d9683cf09440f3510f85fe0532886cfe31eca157a885c063010d442602e826d218d441e38f8492a20b14940bf510384520c6414c510189c23e3a87fc51b02f943f635c87410abd43d637a86a702e9079e0f38178a18714fc86150e98a4e05fa1d0c03f07420222857c52702f941e60ee817c9d6b01940424ba1864e3bfa1cdc39b1b2e023c1cc83ab17423b3a71ac03d02f12e861fe8ee0875b182c77f439b80c602145d08e61011e38d40318009007a39040d18eef07360eb47678ee107f6032c1068ef89743018c5d04e3580c638d475a803f074a022271ac73d011e0dbc1cc83af07563b3c7778ee10a6238d27d0c455021d38d601e803b007239046e68d571ff2113c37a85df0d4e3be477f8e35041a43d474643f78a6606a40c443f187e212641fb420f841e3d027c0c023022e031a227d0791ff1112e227844a8af3153c7d041d985da07642bc8d5e9c6703ac7d54d7b8452097a6bcc54f0331116622c8260837f06fc27f4d7781ea008a6bac45906b135be27585ae9abf02540e04d5b9ea61d7a2f4c53f0a2a17a42b34b43a15e2d0c5a0808f011a0ebc1cc8d731ade3e043aa8d7521d235b46ad906b1aee19546bc4d5b8eaa01946af812f1ab535e66bc8d7b064e17d487a864d1c660aea874c6590cb643a46bc50fb877a3f4287cc5f10ebd43de0f7821ca1eb0c9c2fa8220a1e70c9c11150f1897a19da877c27d025543b618a8328a1d715247c250e9a1ca35da873c4bb07d93fe60188ff8a1cb18447fa50e38a1e4332870c4532181437e167829ea1bb14641aa50db893e137286cc5410ad5435e17c8150a1a70c5c0ac50cf812e02d2865c22b01e942ee2a090baa18717bc2b250bf80ce022285bc54120fd42be06e808ca15713240a7509da0da0d7a84dc0671efd4266267815aa123116436c508380d23e4a83ec3b7013d41ee5ce8b9f095d3d1618c8f44a0f33d9482f5067a0be141c01a87411eea433282fc5070abd412e833850c9ff30efc7e84fd38a3e0d527e7c5ef0ad93f2e303856c9f833d4c7e94fbb9eaa3fd27d4c31b1f47133c78b4f9d85fe054a7ccc4bf029d3e0606e80e31a3535d61fe83fb1ae93dfe1038f418a96066279bc55106d53cb62a1836a8dd7050c3754f2b82863caa3bbc2f320951dbe2ba8fce8ecf0bcc7964367866a0d9a3b0c06d01111d5601c80848e7b018c042473b865e417a39ac1631f751cce2648f4082eb058c0ba4341865a0d020c6c16503190d7e197835e831305940c4418782ca061a398c31d1e6d1cb639a872c8e1f1cd438747058e6a1c1237dc7330df51c363aa870c8e071d5438146b58eaa1ad2380c7610e011b7e3b086de8d3f1dbc34f47098ede1c22395c7770e5500163b3800489bf1cf426f472f8e76137a249c72f09251cae39584928e5b1cc4249469f8e5a124a002c69f00093d8627985b09e77050c85f4f078a92415a286c06120f909a619b8268833b05a40ce41738a1a05ca71cc33b1ff138de19c8fc08cfb198c33e4e35835a3f2a352c3350d4938ae0398f9c9c5301cc7cc4e1d82863c1a709c4bb1efd03d60a380f48c33199430c41c182d607020ccc1690331065e0b4819687730ce41dc414d828605320a7c143029d))) (q (q (ReplayFast.packedGroup 6 0x34c41068205042a310c5e48dcd1862068c2ef87f4a41b12b40a1849d029202e4059804507d9482e8fd8b370086050c0a481dd016547ee8fd80e1161d48061029200a3f7035c8fd8b54a41301c41418194a40f0ff460852059a623e3a901c5030352157a900c149028a01b406851ff8c06180424e84a309ba47f60a18145116547ee0318f62a22701d488951f9975e06bc61a5071828e050c83851f796060ddc8f591e3160d275e13689d6a3eb47ac58545698a2a15a28f9c4e709d2008a87ec50921f947c60a38143008e095c08451e9873a47a27c4cf890b6147be2a28566a3db17540c451b5808e46d28f5cb0306e62bfa5fad1eb07020e0c5fa51eb960e0df457f51e988a20d4202ac05506bd479e0a38143008e042a2bac5751ff5478628f91e0a3cb0a1432551e38a3e0e748f0c3df06a934c60a381491a6125ee1dd8435046e25ea8efc5150bf60ea42b251dd828e05140934b9b9736012c01f8af297372bfc01e8b9aa3b711c414c51d984b205ea8ebc5950b3e13fa8eac4c50136024c25782d702a5474e7b380412341047e08c811f004546d612e91b48c530cd419c83ec8c4f189c31484fea39b06d406091cca3a30c6c268812102b9473e27684e10c65473618885c71e49472e18d811d02b1472629190912182471e05681549d473a8c67983751d7547161b8837f198d470e1bf837d1a0d47067558ce307063aca8dfc577077146f63108efca3770c1c33d51af899646ba8d0c4cb234146e626583070cf6180433f51b7996238ec0d48e16a36b14940c051ad804613dc1dc51a58c7e3cba8d0c30702a1466e1838f6707c619f2367c5c703f1090631082f30b1219b43b887730dbe1b3c1204955897a2552791c5c71e461a2a8b8c5fd0dce0fb28b7c54f032d45560da8776a03b18941214eff862a0872779c1710556156c1938e1e9c8f1b4c36449ad85f63dda4d5c06d032926a62ad8ef2934b11e479b8296934746843b849878a4205f2357c1f90d5e10224bdceff0b6525563488f768ce312dc33849418d96072a258c61508650f2e32e91590d0d09ee0388194848b14840bd41f3830a07ca0e6c1cd055e25020e6c1cd135626541228217011e25a44a0807d019a030463b4245839a26ac8b88955079626b4179899504f6261c1589155048a25ec36f86210ee2459c33791b1134a12c44d188ab13523dac17c8693015a18d4815815120d2391a13dc995039a26ac320827b0d2626a213dc941042e25a40c28941011e01f4661827b1a31091617982b122aa25ec80e86210489407607b80f91156269417c901c848305c40e482cb0481455615891b712f543b617c8328839b0f2c4d6894122e225542c482f3132a07344bd82f521da19c425884b5233622aa876c8ab0ee61b3c3b58f0d132a45c44aa83cb135a45543b382c71e3d07362c482f302e222ac87687730d9e07348aac0a101463dac4d150ed8c423f526abc6890efa03746ab43cba2e225541e588ab05de25ec265899505f605444a090ed13561a3c10b8f770cf625a412d82af0bda023c03e85c7199d43b68b88955079622ac177897b0996265417d81510bb226a417d86910cf6096c8769154879726548da83ca934f1494290867e87970f2c4ca82fb0cfa16844d35155935625a42e389410ada156c0678ef2934f26ac4a0856d0ab6023c03e8d06879745c44aa89a307961de43ae89a9132a1a4417d84bd0cf6186c4d191ad234a46e44d2847d134e18fc8aa831523760ca28aac96922de45528dcd1b9130e190418791bd06520c548aa8968a37b46e44c3864123770a8432e51b986260ca415082b1128225ec07c81710d9b07343668244a36f05c44a043cb932a0f2c8dac691135146ce0da81ca8797265417d83cb236619ea1e5c3cb236712f44d443cba2e225544ca83cb135146960508f6711550f2e45582fb235a1a4430d871d0e123d9c0a880a101ee46944d284b3088612cc248842b0796269c20591a6a34b054407b916112f60ab48d251b18b1a12dc33951af860e3dda1e7c4b7079d46b62c0858b1eee1a344d551ab8396090c366c6df0d99469636586dd234946a61628242a34f133426e51a583960b2c12151a388aa121a8d0c71f0885467e0c7903ca333105c2f15171915626548b884bf135145c64d48219233245c28cec72908c545c61098969135616fc17b8f091346105c8b79171230a26b28b8c9ab22e21a228ccc2f71e12268c3488693135a26ac8b884b7233219ac7af861f12f6466e8b089a4a333105c3b98753230e25023bac42b0c7e110c3ba8686a2f70c148bd51978452098a8cac49f07e5464e28f90c0a29b12d432e914d0cdd407e25e867a84f3191c13c901f0d0d462e178918aa2f712f48bd51918a96065a8c7c4bf02a145ee346917aa31b18fc343518b84861b7c8c4c7710cdd461e2ad85e6a30b3d9c26581e51eed3d3620b8f4ca307190432e5181876610228bfc5bf0d1145f615586230ab63a22372c6d70dc945ee2d18f76a2f319048ad8718a2ef0a9c32087190c3e456a8bac4b51ebd45ce12d86309e9b161c344cf4d0d112e2658c8135171145c64d58587134545be1888968a2db153482b516b9f9a18ca8b4c5c70d113d2e31f8f4aa2c7458c20149df8b8e277a38bc6890e2e10228b3c4b50c3e19ba8b2c3b30795458e38b868aa2c304140a8515f8c82) (ReplayFast.packedGroup 6 0x41cc7c74fe78cb22c7c5ea8afa978b14dc0168b170a3e0f7c8f4402d83d60cf42518b0b05aa0b8c30d802d173601240258aeb12f7099c11e8559028623ca1c5c36b0caa41c2016c1eb06de14dc7f38ae3066a128c5858c31162614b459591f723260e2c58385df08a62bac0168b4715d62f2457b861b028e0b54171814915e6099c11e882d02ea008c35b804f00de174c84a41eb89462c2c6188b130a5a2cac0a3814302922f1458385df12f62c5c282855f0e821ae40f58aff066a405457990f321921e9c01150f38bbe14b42af873f0ba6001c02783fb16062f240378af7212b42045735015968e14da0f5c4a316162cac2ef852d0a0a157c3a08f750a6e40542278af315c642540f5497b89462c2c589852d160e177c87e8b2b21e62bfc227905f15c61d047ba86b921ea25ec57950f5828605248da804315d602ec01a83bb1fa125ee2518b0b0a0e14dc28e8b2b006e3f44866897b02e943ce2518b0b16262c1c2ef90f321e943f62518b0b165614dc0ef8a9d21fa2bca87ac143122d43ce5838b13071a0fec5815095804a011c84a50c9804a01240ba823d15d52e4e1ef8b92978b2f1458f5015806e405457581431eea1ae48668175086a452a856c47323b942567468aea8edf19543b78b168ddf1bbc0c44b9395fe0eec1f18be100622b8a54ec4a316162cac29b81c303ca077c5718af3005e1cd2251c4a30bd214da251cb13094642545818b930a6e15048ef44a3a1922c4c8568af7212a2c0c29b85fd09460b7417184a90292051458d80c900d62bbc14f847b04ea117c2de8a9ca1932c4c84a8b0308022b9a856d0ad0a6d425684a8536974b0a645d2507188e22c6a0f5c143029207ac05950159d1a08f487a4b41968216c2805c0370a263f6261ac47b09ba1222618cf910a6d307e00b900a8bab175439a4c0d82ce010c0114be18a0e3f8a1c5c38b23c12f76021920497ab19d45dbc3270d2d2e9e0238bfc97270fec5834b4780962ff25a0c675163d2cae0408536824b48045734081965612b424e8081168204942908bfd03be010c02583ef181a2d449008b4696a32e4c5858af7034e2bea5a3c081024a2ff40038b4116563dfc5db8ba716a22d1c5ee81b1183d2d465f381b118692d1e1ff8b5103622d1a5dbc521176d04965a08b2b024a2f5457d91f3215a2c2a5eacb2b168204945ea90ad17c12f565958b41024a42b46184bb78bfa47ba092c12515e62bdc0cf8afa9683020459584ad05ba1274171814517aa2d0428a85fd217a15b42b385e9074613b42758545202a07941f785af20e234c45db80cd00d6084c14f82b8976f0b9c16e821104420c9c5db8ba6a0e30b9c16a82dd093a001c0268f632166084433d83270441405628a85e90bfa159c2a2856d07460b9c0a182dd02920514606821d1fba0844059800720252f5625682d5093a14845fe81df0086476402583ef172e19ec8ff85b4972f18048794b41973a48045cb8f7f174e47e45a083ff17a92e5e5ce8075172e2c1c58183fd15cd2e5e5a08b9707fa2f5604681af183d2ede5db81a117a930362fe90c9224d2eee0249070974f2c1c57383ff16252e765d3920f16152d065a881af16812e5e60681af17392e4e8fd9218824b04940d581a5172504965dd81a1172d020609292150102001c03690151645020690a812501020e4c1d492111efe47f490381af24152f865f081af172d30c60d88c309647036406f8b22a3fb0e7430191fca42b0494040839d0752180c5d391fd83be088c90a82d505ba0ca45e2c4db23f92e9e90d8bc503422e9a90dc1a9035e2e4a90ccbe103522eea90ac1df044614845fe8043095a0b5424e91d9064e19ec2da8f6923f9049604083a90c062cac0a381451616485457b81a703462bec579852117fa077c8f8800702f6088c158812516c948560408b2b242a001c0369015242f2b9c06a8ae2a42b0e4c58192111efe484e57384011625483e57b81a315e502060a281cd0102483a5fccc0d06ea2fe2907c145039a2cac88b855d161547ee0d881a5178947ce0d681b115e530c658581ab174d2cae595808e8ad317f42a2856896572cac8f68c31241e47cc1d791faa41f0e648f68b2b2136019c90890ad241d48460a48145040a031a907d207035a482e5a88c0d080230d2903c4ad09461274254907b168210045d74b2b986205240a28b2b1e1e2d1a595cc310286052406a8b2b0072079405952058a4207ac0be51fb974e067c5e251f3a3e606b40d38b92a3e72e5c0d18bbaa02b0f8c80a50ad8a8a42b21c8c391011147b601e8bfca24f17f428a85b2a22317f428a91269863128c24e808f186231260a18c43828a22a2618c32720a247f2611c147029247ca608c147029213d427b802297fb077c4c345378286051445985371846136c6244bab8a4a44425aac52323d12cde2ea8fd8961f00e404445378a6e2d549038bab23f62cdc0228b0f072201a49024b0f8a6e2c3c5aa4bc9828e05240b4807500452eae205849d095a0fb429b8b5523f62cdc80a8039161f036c5874537a4162eac8fd8b37081612b424e8149028a48340e18c1100de30c40638bfd07da07bc1068205006e144c80a8c43179200e429b8b0f0342014c8f68fd8982305146088dcd841a0332608cc1107f6310a618d1fb166e011419a840b241a482c5d581470292051403780c70046)) (q (ReplayFast.packedGroup 6 0x6b465e525181c231da927c25b2341493620b8c30a4970bf48d0825b248d492675a875500ce0a7a923c4cb1ece079433f5245a3062942921c2af14051cde1868736a48313bc27a85cca47f0c5c19441bb8376173a91ec647022a328a91dc49b1d192a6e31f8a9aa4730dcc672523784520a5291ac15d00d63c5a919c2fd020202ac0a65231810a1d5401d814ca06340c40ac522f89a247d2916c62d04c148169028cc2a4571d242c8522998e631dc0d68c78a44f2fbc62081ad1771488e0319223010948962a0864aa4470024063522180c640c290fc433095d4876188918ca43716fc7a6521984560bb2908c311242148567298cc30356386a908c5c72421484e0c292031e4245a2908c6850efa1b5c901520f80ca04aa905c00b0255481e18e876ca407171c9015097898a425a902ccb50346341a901c0c103f547ee8fd8aa0a4033ccc08851ff85b607b28fec5a10cf947ee512818514c9179e2ac85e6a3f30f0c7335195892a46520ddc66703760bb28c2c0b1230947de1bd8e78a3b310441ae8404a38f03148ec514d8c3e45322cfc101238d14a62cf8528a3eb3c5c04990f4a3e701c40cc51f18c5a098a7b8cf710b2147ae07d8101004547a638e84b51e610d1e1a383f0a3c310f483351df823e05728eec3b721e90b9e17082d305ce06fa8ecc0c300453cd60ae8f35025547561308263008e05f28e4c803100e13fa522c589148946ee1158022956b3fdc55a51b1896e163405183cf0ee61c3484a51ad8c3e19728c2c4c902a945fe26482ff16061ccc0a887310b7245c607d802283830ed41db81c0a2cb06f4108449d893a12b490683f2a2c305448988152837f3cfc0df82eca2a3010c87f514b8086410a898c041016d449e0a98151008240b287ec22d05d943d60ae8f1700d6032a879c085076143be0228358a1c3006409546158c2a13fa864c34707d942be04c81c0a15b091c1765097820a0552529c4c514a5425620791649e3b163478e5081837644a283cc4130bc541c618d82eca0a7010c83c4ff785fe2c0a789c587082e3c4c3384fa5894a0fb2338c5870ce114a61a485289e6f07b40db82209e3b028c0e54e8d85fe05422e4c5c90b9613fa6bac60922e130c6188917e95c7131c5714bd58c022f52606c53324052fd60a191d497e30ce48d6444f86fa113a2dcc0090b7125ee291897a8a230c4478e405b8a22016a120c2ab048102ee05d91ea97930c148c24bc581e243ba5d0c30f22a12e6e0369096972700dc8984b4180c22e8258dc52523b12c5e01a8e8c9627019481d4b0b85e646c2581c4c522c115e623a857895ff012487041e78086079a57bc33720a51cee02f873a95e70c5c7d1473382861cca398c1450e61128e29184a295df012c857495585f62552575c4cb23752b9e03a8f3695c7198c1ef83d11fee3dda54ec15323a602da529c15102a6024c7c549d7820605524bdc351099247223b7c4cf0d261372328cf17039917062d6867c8aaf194461743e587ae0f9425744a980ea0e342388f36833b06740ae43f780a60fda251c0491ae90e2e0328fa683d7051c0a48c0c831311c4326417b8cea049626d869481770dec1c08bf080b708f40ba402d8a6e00b43008b1e805b02ec2518b0b0a6e016c00391f7005a13ac270852b024a14142ab8b1721fa2d02092c0bb09462c2c29b805b000e47dc581802d09de2cac092817b160e43cc589854716361dbc58f4125809e14ac36186f90e820d7c2af81eb162610042e08ae7031201b457b405b81762c0c01684e109462c2c29b814705aa0b8c0a48d31024a016c8f583731f4a01241ef8b9b15d647a44bd8b1680b700b409280bb1606016c2958b2b02f61b0c37c835f03d63d8c90941eb8a96151c57b8b1b0c8614320bdc02d09d613842518b0b0a6e3dd435c8b93153a16ca092cb07017605ec581405b80c2016c0928af682f705240a283fb07fa2c4c573820d01a102ee01680bb0a922c4c16e854d1636154457b82e705c601bc0398ae704222bbc14f81f104ea16f452940bba15a00b42a482dd0a9a2c6c2a882e315de0a7c05d8f6315cd02ee57b827516260b9c16e8145017e07c41088964805b128c5858c31162607ac1b7802d15fe2fd48fa832d04d22b9c7148aef02f62bcc0b18037071612a405d836b08e22f1458d40bb80ae128c585852d165614dc0a18149000e01d48358af715d607c407481890d861ae43518a9d01222b8c1f180ba895307ac251802d23ea2c2c5fa8e2915de0dbc1348ae718622c4c59582e705ba0b8c57d84a900ea2bdc108829503e2275a254cafb005a07ac25191f516160dbc1b584710cb22c6a1c5cb17005a2bfc0bd8af3006e07ac1b784a316162fd48fa826915ce38a457780570a0e30c4589852d1656051c0a184a920e22f241c5810897930cdc11b810702ea2f2435b8af70ba64202838c1470286042c1c5c007071512a658b8af315fe0b5424e82e309522bac22d82671fcf10f411e89e882f700b457f8b2b028612742548fe7162e05ec8f88aeb08b610f4462417b9fce14dc0ef852105aa0b8c5d3826302f53f9e29b81df0a4207ac251802d23ea2c2c5fa8e2915de46d457591d902662bea5e2c4a316163f9c29b402d83d60dbc2518b0b028e052401685090a0a2bcc58b90731f4900b60f5836f09462c2c0168b17178a2c1c1bb8b03202b) (ReplayFast.packedGroup 6 0x47ec0fb8a6505961b6c0fa41f786221a2c0fb8ada90070a848e88adb0a2218fc2ad89408dcb1ac410986d30dca25c445985bf06223c247a689b28dcb1b4c0fd86b1042629ac3728f0925b20a844018a81149e277452e8ff7082e161c52f91870c3e4914355875095030a8490d8a97142e19042ad87371283456432f48039e120bc440189412426297497590248dcb4b6413bc8ff11ce484c46341f789a2057478b8113017e09dc37281f694d70a848e882b115023c245358a4f25d229e2535c2f1128229ac7898a5c94d716fc188921b159a18845354a8191e2239c2df8621125629ae31f930283f71ac436982f706520c4c18b821303f5291679081f6928327748138a16900729448138a9683f725c44a3898f030a0a940fd91911ca51b6e36b877d25c91ac636986db12ba272435889471006263c4ae929f1391200e158824112fd1ac617988b305f20ca418a86b112e11b6e36986db05f248fc4018941148a28947ad8aa0948b4ab42c4929d05e616245358ff7153125068e882b115022b3c4f548038da61b6c17c821d1e2a48fc15083171282200c44b889324c62a8411385bd08261a2c56d84d102ba3c5c08c820d238e33dc399842490070be410e8f15247e0a8418b8ad3100649f45198a45044e16f47b5873304f2344c05392a3041a0562569c589253a08dc4fb927b02e2343c1228cb4928347445698941144a2b6c567c55b08262b3a569c9d1259229242ad8acf8c7e3d424a0c2f10b1216f4209925d0d52178c16380d512821d3a36dc93311b2162436d8acf11e20ac44464acf9266231c12088d8911b4a7447f46db918e23642c4831706520bd4478817105523a3a358c5bf0b121ac4364874d2366038c2f146d3a4ca084c53182f714462b744e38317065224c415086db15062c0c1588ad3153e061432086d30eb646b236dcadd1e122b3c25b82a1062e298c18882f714460bc47a58a9f030a089c36986db111a054c0a684c501ee4074569488d9122223405580a5252e477e26891dea52f298c54f82a115b2171c3454f4b95ba474456c8f4b1ebd499656e8a4b05e6271c49882f9247e4a5c5418b0305622a7c3209264a52f24c456e9297138e087417c8f15148a3dac5258a23046e05c431a8cb4948b16d452292bb084a33d28c2c30323093c4e2ad8f1293af131418180ab13ad4c460d18cf28da70c443699202a61f288c0b88a4a94ff187c53f530d9dfe0ca2747ce8f048a389a985d13f048a19e2984c0a11ecd4c1e0f2821ea60b01148164fe58a9a3f92981c65d22b21a0a8eec49f23b94c061d581568813171c20452ff9792087a97ec0090032043a97dd1a123a6043a952cf110ce12b465228ad1149a162c56e4a45a54a161c52252a5a54a292a2e0c3050b814be618282eca5ef14842d752f58036005406352f38c861972810c0190026032a56ac62315a918661ca8086886310c430c468b861e1a2c323811520414bc627884f70b994bbe00c800b01694bb600c80b4a317189425a80f92315249607c892488130ecc2078408a5d7171c2de8a62a5d3161c9264279822a09e2973c22f05314b965328aa10e6e2b72971c41308054b861f1867ea5bf150c27f52dd8c22473c32546af836a1aba96dc5810b1619f448f52d986220c3c528429d80820a7213cc30f04f13e2628e8f8883f716fc74941f783f60b1c0fb4347883a0d1a96bc1ab1ae54b560d78e8aa1d3012c87452d38a2e18ba968c00b00260212882c04322094b3e00d800d01694b36021804104bd4b2e180924f06514b262098a4aa58f104c7ab4a9b8c822a6a962ca91253a2afa069cd3d1992034c6c2520ba572482c05b52c38a1205d2960d01300de018c1d852bf800e042a934c30124d219fa947cfc9251d4af6131804704c14aee209840f159d4ae60088007016d4ade20992b0a56b193474b52b3807242fa958c6411ea14abe05f9044a55b292c51989d11eb7104c7ad4f15863a3c52955c5bd11211a262de84130b121a22954c03f07e13c5691880c525512a6678a8a98a55301940ac52a786de2e4a8b2c4ef0a8e45940114cc3834e330a932ca2324ca2b4a952c58d159d4a8e403811f14914a862468462a53f162494ec30f24b94a6e0de80a720f94a6605b8154a52f01f45115295823a467a949d1b1155d4a4628e85b08c9f153c327528f84be49bc0be528d8a4216c2345c6470d1549762de925ca51714542b3928989d616c2943c11d022e008a87ec66521f94a1600380caa5070024042524fa49e2baa940c00921e949fe3aa8039002202ca93ec07d13a149ee03e89f6a4f31874350459f89920bfc2cf52778c2215bc31652758e5211828b8cff705fe050c26487330b7245c47464f15896a104c78a519d8c8e2e842158115233949ce937914904bd49c6320914ca4df097c2928262a4db01cc09546af862203042e3840f07661aba838c22920e119ce25b85870ce549ae1528d62a4d3098429091d4a4cf0bcc8b35265855e4532931c07d144907060e082eca4c3131c2d0867ea4bf16fc188925d88261a227aec5211eb91ac618886b0a2d30c448b4525b836a071a92cc49b09560fb2367c31101821b3a92bc68f065107e62df831103f149561de8b9283f307e436b877d0a21412618b8f169e3b13041f64b0b85e62c2c8248f1ca4a715343254cbd8a9e192a653ccb7194e)))) (q (q (q (ReplayFast.packedGroup 6 0x17322e1cb53178e059461b81f1031a1b0c2e18738a6df4d8416f82e526db3c9c14f536b9c562f8c09c8b84a3b73dcc8ed8ae6a6d317cc60e51e197c62f645f58b690bc247829b3c02b21f5486e3338665066e486a931cef908a6498a9b2c47526c7199483a4bd394fe2f449b0865517a54d86332935aa4a71994929535f86e62c5a9aeca7f16314d6e2a684710c914d662838381211d4d5e32a839aa6ab0e045fb53538caa313a53fc6650cc629fa9a8c6650cc6306432a8c1714ff096453f534f8bda4c9a9a6c6650c92192c22e826b20954d2e31f8c58a69318fc825d04b20094d1e23a8648a5bf199c332833725bd4d1602181dd20594d0e3019326a683199c25582eb0942126c6028bf3066e3f92092c60b02494cfe33286630c594cf61fd8c4ca67719641cd53398cc619545f5845116054cde3318124a66b0f0c7f1533388a218b2998c0df16694c9e3338663264d401e3339006a65f199c33185d90bb62c44993c1df25191afe19b86670cca059c27f8525265e1afc993532f8cca1afc61e532d86f60e045f9532b98120dd459048338c7e20ca912c66524494ca622a862ca5cb4b945f693278cb6314a972c65925c94c9661593238cb22f7a990c65917b14c7e5f7865918b14c762398ecea6374c6c1bb837d17e54c6e605837317ed4c66292862ca62f2f6c0308bbca62b138432453138a8e175a987c6670cca059c19a852709fd4c0e32c8c4ea5eb196c62352e58caa2faa96dcc0f17f60dd458652d98a0e141460152d79df2106c8a0527d85f649f270ac0671c294b2626b8e02a58b0be40a652bf8c0e1a5a377c5330ddd4ab60ae81cca547133c18b815ca54300ac28590cca20b09648825215a42a06940cf8cb4a53f08e411d8dd0a5330774577515183ba4542802c53d20094a5e1e181c514554a1601d90bea507004c95f51fb85ea47ec19449d58b1627528efc31723bd49f6348867aa4f712fc0aa4279844e09e2923c2fb0d1e47f24d1c54320ad19e68ba86251345102633c84088bff0c14923417b8bfe05ea2dcc1430b7110c617c923e80b700cc02d4233846610c27c0c06b1f01269603989a4a477050c12b923b04a149162399244a1df0cdc0b490eea4cb0984848825ea2b30bcc337435782d20d5a3d7c51922b11e6e3cd861f0f5d498e228826298ff039406e8c7e9b2733ec06c8d92a4c301c481d524580e60daa914c011000e02ca90dc55109fd480695c815284bb132c8d0825d24013a3e1f48e8ea42706bc0d08e56a02f405c22d5201860219fa8fdc2d9059e09828fcc019001602da8f8c0ef021546ee265867ea3670ec419a834909fd425e17f9096a0e3051483851ad9df207741f85191a3d605428acc045218143be2a891d6a1c3132c7b38093153942f67be8260a15b4754276862ca073145c28d8260a0531464860502784b64982812c64111f908b618086270cfd08ae11582e5045a487a80ec4c907d906762a790290339405e5d182649eb70d5400684fe9e9b14847204f4ba3f239ea790c4a304c13c4e28f83509d1f147c8774e4d85b20b3c1334e1f80d2385601e80889c1f028c4564caf807a442a128c2512159329e6578e151c1e068c0d78ca69c2b32bc0d881a7194d383e65481a91c1d32be6578e15033e06ac6534e159c9a06846654caf9c3e38540d28cae9c8b148c3164dcf85c20b4c1334d8789da10ca6bec06b00da48da6abc2ff02863cfc8dd82ec960713b4270862c95bb098c3088adba4de47c256ac01121c12b4e27c84e70c652b3e9508f5e83931b2c0e44aa195de091431a83f095331d7c29f9038950b18d47d0814c85170a2c1014a818286132c9004a7f8a4a18ba535ca6b15aa2a12535c62114fd22367418d4501c23352401c4c502a5031e97a80c709fd1d9e03581268e6f006400592988dcb1b9467e80e318e11b9607280df1a991b6e36d80e301ca318236dcd3d01be3322369c06325060322366c039202d1ac600492848d03002400380c88cfb00f404246159e66185425740c7983e00740634679a45206c496b44099ada361c0d7922883f735f46b681a31b0d07de2128d4883eb030420441bb83ea06ec5e481fa837706ec55f81f5147607ec18381f7258a07d40fd91a115d606ec366899c84ef05c450141fb8376242a0fbc5810b1619f455741bb83ea07dc5e481f70426239c188827703ea22cc0fd81f70426239c18885bf0d620ac447881bb0b0249720ddc2b1062e051410982fb135a19e424a84c302ba043449291cf04fa06ec6e741f783ea07ec35882a10d022bac8d791a11ece493c30d858101ee0284369895d12fe07dc4a346d3a49e468457582b70d9b47447dc41f782e207da340c1f503f60bec46c92db111a0bec46c92db118e1ac415888f12616156c0b88e3f1c8649742f485151c8a42f43408e488d630bec194830b062e0c4c18a89711166263c2df91af179216044ae81b51aae1cda0fdc1f505f6271c18b832912620a849278aeb235e2f248d08f671506186c2c08a4b01ee028498781f785de1b320fac1f5158207dc0fa890b03f63c245578587082e267435884251dc60c0c0f28f151a9a037c67e46b1a5d229620fdc1f5147607ec2c485bd08260b1c2f186a90e9e0354344c6cb0ecd07ee3448a3a83ef2afc0fac6d30d6207ec37289c90426299418885bf05420c5c51288031542) (ReplayFast.packedGroup 6 0x144333866505ae198c172816716ee098c9c7817f001e00f427f83b107f614fc5ba457985ae126c33182e5094e1484292926f16e62ddc22d83bd1426286c31289e6830715049a6417b8af205ec0c1909d0cb62fba576c05109420b7c9c48b208e4b1c440fa45fb80a2128416f938a8af317ec0c18be30282452c586417b83064dcc2fd80510cca0b7c33182e50af22fec5f18c3b187a14948a28b710c5a00d421a817b1866142c86686ed1fbe1c945768bc7034a4014586845d27012bb609f8aec8e4b15e42fd8c3b0a4a05ec619914517f612ac16b849b20a62cd41fa81550786230a0bdc17b188115e62bc85070a064b645ff817b181115e60c1937300a2128416f8b690e821cfc7ba8fdf0af22fac5708c030e4a4e2c58c47258a6200ac847813900aa3f8c21583b309661c922bcc18326e601440b38525228a15e45b38c0517b22dac5c083ab027e2c025c0c5d30cce19943f484ff0a9e151c5df8c010b8e2d025b3d1450a4a014433286630c5a10d48669359006a2d9a5b4c5310306014425082df26be45142bc855f0bb24cdc5f78b7d027e4e2c5904579a28a1494298818326e60144332866326ea2fb45ec8b69006a18b421a90cd0dda3f7c98b857926c62e0422e805f06bd4c5e298835b00a20b7c1729317177a0d7c0d4845d15fa4e06326938105294dd602884a105be06c40d38aed27162be2576d145270a2c74576857902662bc29afc05117d64e440d881a716324e145e84183a6e617ec0288a7f030630ec629853125b22dfc5e893750e7e4d7c9c8c55f0bb24cdc62b537596fe2f4403085310ba63f7c1af845d0c9a09ac286935f8352452c58c4183a6e6060c8f2cc59213b182c99b45c38bb24cdc62c41838bf601442e1818323ca42745b851e5a7222fea0c1cb7f0306182c5eb509d8c164e4a5bfc6650a9e47920c1c5d90c16060c53f92d90a62014424d84a72726116c9ba900508ba193413593990a1a06a45b38b7f26be3dd43a0937d0756121a5bfd14b16012d9e8a58aec8b8717ec02886670cca4cdc9c993950a624e6c324864b08ba11d4135828516ce01849cb90050b9e1bf40f785c296cf2efc5b38b7f162e017c84e539ba66e153c5eb854714fe01442fd933727264e549cb826b0c9a11749ba9004a72f29fc99b9399272d4dd69ba86f8a7334dd4361539780c214c499b939703194dd67ba9374a72f171c628539597f62dc49c8cb170dda174c7ef93950a56153c2a38bc7186e0184802845d272219329cac6650c92192c22e8285200a2f1a9c9c5fb00a2199489a82571f4214042708521056e1924142845d22964e4c5fd8b0d18662f1c01590050df23dd40ee8fe307862cd29c9cb2117ae06a49a6537da6fa157a9c8c26b0b8e06329c7ca11141218944f2537f807a095c9bcd2d1021d4dce9bc85fb26e64dfa9c6c6450e714e2e1d59389a7024ab29bcd37f0bf6182c9bc5387a6d62fea9c2c3ab1c294dfe99b937ea7072f1c31b82df05ca2f8c14b81a504de27e22e8c6670ba14e0601e83ab1fad4dfe2fd937918814df6590937b83522f5a9bcc637212629fc98f537598ae30249af8b7ca26b011c89a514b8756023a849cc4120b7195462b45fb875217ea302c1a5212517ee304914b0845109e34a8b2080a30dbc82d84270bf62e8c02893310c0a4caa998d33106f20dd45fb533196120dc45804051a0b60dbc2fd8ba300a2109c5828bf306fe302c996c605183917ee213836f265a2bbc2b681dd0bf54cb68a584268c0b136c302514ba27212ac24d934322a20fd2302c6630c0944e6255849b07de2f741f646058c0a1a522fdc4ab093644e457783ef0bf60fd289cc4ab0936169430483f2884f109c82d805125b62c346078379184244e4998442780a2416c245836f17463fb4213914b09b62c828a5c37b09b63072245d32d160a0dcc580442780a2416c7f6836f26ea122c10c84268917014482d8fed0956128416f849b15de122c9a183f522963c5c459448b86de0b5c24d8151150a0414245537585ae128416f849b02ce242c0a88f0902a61ccc0538a8502fa03ec2738023246a26727f6cfed16120dec605536fa6ee2e8a997cc0f17f60dc4610405186de014470f932e80a3014429d836f26de2fec5d1937526ef12ac24d8b4725320fca9bad36f0a760496331812518814dbe02883832673198c9ad930f26de196432a933914fe30a40928c56a6df128419b81670936199c25582eb0a4e3f943318c2b024a31629adc66526d64d6c602536b8cb219545ec8a7f180516462b885db0b214cbe0b380511602149c25083370936199c25582eb1fca2c7429d8b0d06de3be4228865516310146028838102ce4dac90d836f06fa387c57c86650cce0cdc27f8549162a128424d84ab05d63f9458e8b0905be0b947158af1053e09d4997855d13f2182c590536b80a20df41c0836f09be387c58451018cb62f7a26fc5250a421384283832d04d24404027807300ea01a45788af916222c64574853326e22c542b881f109be4c9e9b08b1c89bf0594307827509be170e363818c80a314ec0288b0d06de387a29dc1670a364b7a028c37f065a0dbc610936b14fe4d8461d8c3d0a1e183c7158b8500a24dbc7b98bc704ea14ec9b885c3067a0ba425582df09364dcc993842307ea010c0ee904324760ada9b9c60b18814dc633385490bee)) (q (ReplayFast.packedGroup 6 0x5ec89c86670cc6083c5fd851b07f22ffc2d785f918110fe61078bfb02f62fdc33383f90bb217748078c0087f305ec5fb83f9041e2fec28d817b17ee44e4333866502ce14fc27f8579165e0f042f888728af3083c8a88bfa8aaf199c33185210af1083e0bd8bf706820fec1fe8c011696083c5df81a916020d9601e873c86830d041b28b2f17ba2ffc0bd913917010d961a0855717f60d945b5804702f62fdc89c8bfd17fe0f042f08a19181217d41fc4557868205ec89c86670cc6146c2c18bff0aae16ba1b2c17b06822fdc89c86670cc60d945ff85210b5e0fe42f58c0886cb05ec1a08bf72272014433183651422281c2c683c1139a077459743658682160c5fd853100a205ec5fb835b076217a427085250c7230141b2934d177d0d966018bfb01ee0d9432d91e08c730d042c193868bd3160c1a08bfb0bd24dac60245e9868205ec5fb86670cca059c2f484ff0a8e0fe22f4c17b06822fdc89c87ed0782414c5974583868205ec89c86670cca198c0b3851b0aae160c602854109fe1fec3f685870fed160e028817b0682146c2ab91ef0c8218fc8258bbe8aaf2fdc60485ef07f30fec600434182f644e419780510cce19943318167068200d41fc850b0aae146c2f483bd140e286c3f687eb1fc613fc376852b0a7e15042b08a190bba160c62786390d4117a62ab851b07f2142c1a0803502f644e402881670bd24cfc21a90cd14fe1bb45ef8fdf027e2c2401e83af1fae43645c1873b185517a607b86670cca126c33184a708b630a48a5843d16ee287c3f7858709fe158450e455787f20d0401a80f702f644e4028849b0cc6129c2ab852508b617a42988645185210f450f8a130b0e419a322d0fb1eca2dca2f4cc2118760ef421e8a128aaf0fe42858341006a05ec89c832f00a2199c332866302ce155c2f48c21077a286c3f687eb1fc628642c184ff0dda177429585d3186e1a847fd8547178e30f4322850c8bd3155c1fc817b227217a41de85e1143117a629883f90a160d0401a817b22720cbc02886670cca198c0b390530bd22ccc2ed83c30062309c50d87ed0fd61bb42c184ff0d42151c31c8c2a8aaf0fe42858341006a05ec02886650cc617644f385310abe419c3a08435087a3dd487d855693cf17641fc850b068200d40bd913906b601446108c41077a281c7f183b10de200f43a4817d0386418c2fa8c368bd3142c298855f0e823dd487d803116650fe61a0817b2272014433386650cc60fe461285210b5e17644f38c210a62419c21a843d0aaf18b461443f9868205ec89c805107f2155c50685e9167a10f450487ef142a2dd46194a158cce1994331816717ba148459a84ff0ac216ba2f4c3bf142610f4623933d0bd230ea506c17b22720fe42ab83410a6228341df844f1426177c21e8c4d269e311a506c34102f644e41fc85570a62014459e843d1426103483345578cca198c98c43f9868203dc0bd913900a2126c253845b0a4a29fc1fc855708fe11f4506455780a2155c31f8a0b090628822abc5250cce198c2ab857983be16da2abcc33216e0e6a1fcc4350cce198c29890670bb2177c2d78c4b17ca311434a865908fa43941cd434182f644e402883f90aae0d041df8a070906285a1a0c5570af245141fc843502f644e41ad8051142a2da457083bd140e0d041d88f750e822dcc5f68b3496e714c42f0905e95c32b8489a82570a423e840ee8b3895c3451459e8a1516e62f745704b7397ca196c6194b3d988e2f7459e4b698a0e143c61d4a15808e2da428d80510cce19943318167077a281c3f6847f090613fc50a85410ac218fc34a8c588aaf0fe40bd913900a2059c2ab8c210a364bd46128b730786414c5994b738cce19943318a070fda120c27f8c2f0ac21a522abc579228a05ec61483f9227201445b98c250aae2ccc5c0cbed1fd5155e1e18a070906155c617865b064e2f7a1fcc579228a05ec89c835b00a2198c1fc8c2917a249bc5998b810762441a5c0d1451852198c97a8b8118494bd628d92d98cce198c4f385aea4df05ec5ee8feb1849452e33191079412423e30f8a109fd705ec89c835b00a2198c82981dd0a360ec45088a070b1a27325e8c3f902f644e45e88b3317db07740964bd187f205ec89c857916e630948a28c290cc62e061e18b779436187c509403180624cd25b9d1451852199c33185210b5e44d45ef89e70cb630824f3c5f9185d0fe62bc83f9077a0efc5b989e696eb146c8298b3896e7011c5b4c51b20a62ff459c49e7877e0ef48a289e715c245145ee8be525ea30ca570cb2d167a196c59a49e7a28a05ec1ad80510cc644d412b8521188e279c9c743f98af205ec89c835b00a2281c50983f9226e279e9bf83b087f305ec89c86631436187c2bc817b2272198c50d84b500a245143338ae113ce30ec29883f9188e2f7429085af167a176422743f98a0e14c42f0855f0e821cfc7ba8fdf21f600041fc835f16cf10ac8838f3093cf2fac3f686670cca0b7c17281670a3613fc2a28541052e2f44629826f13e515e60bd913916de2da44f385791426198c50d8a7f1fd5279e0bd8b6f16d244e4028849b094e116c2928b6713ce2dc25b4c3bd077e2dcc5ee8b2696cf281c23f8a15216e18fc5bc49e78cce198c2989053164e113c2ec85e10b5e2dca2bcc17b22722dbc2bc86650cc618b40bd8b6f06b6) (ReplayFast.packedGroup 6 0xa14205803100f20ec4196913900a2199c33183bd26ce2b1c42f8a070dda06c40d48bdb178229fc31c8c17182a15c42969278806b00c40bd8bf300560a14205913900a2059c28d80351826142c1de8fe30de21d242c181c30b1e30542bc85d90ebd163e2ee90628b0705ec5f98285006a304c1de8031005601442858fe30dda174c28d832d0cce19940b38f1921fe003c27f85410a8a173460c8bc1182e181412c8bda8af3199c332853f09fe21cc2f78c1c806b05ec29d8285081644e42bc85f9183900c601a817b0a762c1473081c317e6146c142840b2272014433381670aae414c6098b310a160ef401886f10e92163c2ec85dd0b05163e333866520c6305429f85f110e613fa01ac28502f600d4582858f01c62cc22c7c285081644e45f6435b87fe2d3201ac285081644e401a835b0aae2c4226fc285081617a21adc03d00a2128416f83991fae4ab21a0c557186500d601a834106b60a14205913901ba038c5ad934516750d6e02884a105be0e648718650868300d419b86670cca059c5868b150a9213fc29282eb963219549934035850a15c42ee8035161a2c04281852d077a0bac572844f1ff21bb437887490b1e0ffc574834115f20814889434196020cb40b281a70d422bf430e935c85d70a142059139268a0ffc574403585d60d6c01e817d03ba05ec0b38341007a05f40e1850300d20a141de85910e961bcc7fc90fb006a2c9c1cc815686b700f414285dd0ae201445fd850b077a0bac0be9053038618ec59a42eb80d213843a24285850a0bac0bd835b09be303a2e6c52b0a7e15042a28c1518322f042b8860f02ca1a8226fc17b26590d96331860b176d0d6e142853b024a0baa142c2eb02f6137c1428bf31802401c2f98c08850b137c17582850cce0d941ad8b150a9217342f98b2086cb05ec2fd8b04850b137c175828502f630549b4933718390a1626f82eb06ca01442f58a7f26e2313414285d9266e3142142c663050a2f3c0d48c0d0e823dd41c9908f25410a167b9828526a517ae26f82eb26e20e4c2aa805105be0b945f481b10bd638a48ed8295170e27c413886be8bd7153498144df85d61fbc3f586450a5a0d942ed850300a2198c26f85eb1eea0e4c3fb81b11422283c3059339005600c45f0858d139a077459f47f786ca140c02884a105be2f64015803117c22cb41dd93450ca117ae29685db0a0601443a0855f181a06c42f58bbc89bf0d94281805115fa137c3a0855f0cb619649ba8b1889bf2c041b2850300a23dd40188ae509be414a3f7c7eb0fda4d848f247ed94fe155484e90928fd719141b285db0a0605ec0288bf3160a1fac3f68f750e8230345e08b7f26a11fb60288031166207748828635182e095c58b8b6c8fd705045ed464582f60d6c1d5803d0b76014417484a105be3854885808917822d34108806503e205844b445eb8aa201d41c98f8e89bf0e4c26f4583a01e30521e1cc470caa4d841cd4365a6864274625435b872a387a1a0d36b26810bae0bd8c0b0a763084107817b181614ec61083370cce12ac17584a10936059c2928fe514fe4c92107cc290caa4d84615417b82f644e41ad855706ca083c599804302fa4d145a78401184e3d4c2fa8c2e841f05ec89c8341041e0d6c2c18c210bd630a42ab8365184a14c4197805107863e8412b91008787141c01886f3078630a424d8663094e2dbc22d843d148621ac56585850c3a1cba1b2c1c3041e05ec1ad85831842141c0288c2506ca309c2b885db03ba2ccc1e1863b9ee200c21b2c35b02f60d940ee8b3286cb0d6c0bd858318420d043338639178606a4584836501aa2d3a2f5c50700a2199c292855720a6309459983c300621bc43a4863b038616446138639178606a40d385ea8c7714940be8b1b007a2f7c0d88b088bd72c247e28bde8b0705ec1ad91390a364b6428d835b041e05ec02886670cca059c6128583184e14d42b885eb09fe15042a28c2b178618ec8a88b328c770594285832f00621bb47ef86a10c7640122f5c35b02f630942c18c270ae2083c285851b00a2003c87f81c320a62ccc1e180310de216f4915458386b605ec2c185ef185d160e333900e86b7199c2c1835b0a7e17c42e6435b841e0d6c1de83bf02f644e42ab8b39268a0ff45ab435b8b0619141ad900307fa2d4a1adc64502f644e41ad80510fd62b141d8803d0e7a05ec1ad80510c8a44e43f58ac5076200f42c18663019e3d4c829817d07fa084c59286970bd51fae2c186450ba205ec89c85790682198c2f08bcb1896069c5db8be48c8b160c2fa86450b060d040bd91390cce18e462083fd0fd64d1459481a906ca2b923f5c2e905be2d1459281a703ba2d2431a923b017119162ec85830bea31042f5c6670b0618e410783fd1ff23dd43a085ea8c73081c2a585d68bd7083c283853100a22d8c1b2937c8bd344e42ab458382f644e41fd85830aae31122c1c58307f6083c1a080510a160ef42f48b1500563f8c3768fdf0bd6181c62845eb962a30dc29881b1035201545f48bcf0c7e2dfc62745e987f612ac250849b094e0d941fe8b588b070fec2c18c370a36414c59d85e901c22c522f4c51b20a62cec25584a10936129c2f480d716b117a61d78cae8b07083c1fd817b227215e462283bd06b601442aa85e1158a0ff41d8836516b515e6333866325ed0fe610c8698841f))) (q (q (ReplayFast.packedGroup 6 0x139c27c915904324722336c7a5098a066444b8339066a3fdc4158621055a0bc436f87711ebe19b425b858122f221c480e8835083a1bc424446df898a225c3d28ff710560bc4156862106761b7c35582430cba089c31f8835110e1bc68e887d28d7f139c27c862f1fee18b20ccc4c50d2a0662262c19910a61e9417c84ef09f2132c2e291a11ece1a3c44887d309a24aac92088870c92104c31f8ee51f724b84212419990a61e940cc8f67098a06ea0ccc017001e225c0dd87f3010a01f427788530f4a085c00b8199001e0864273817d0fe6201c40b8339066a455490288710bfa182480e46a78c5e46f22d1c4cb060e46bc8fe85a315391a8634786458b4626b231dc55b1d0d0cee00b833b001e021219dc33b0fe51316007801d248e1a3c35080b6867703dc19a833b0f4a18ec11b80f910fe1314322845a8d43168c8d7464589ce13e48d0862e8c771e9403e80f7105646847468ff710a61f4c24a831702ba21fc44b84e709f21214316861f23a211d441a86398c82345230ec30702a9098e17a82628c1f1a6c0dd45c58cc6050c2658f3284c708a415882628a1f08a4158831305290cae1958f33066a301c19b8c1b0286051400b800f0f4a143c24181cd06ea021c58f450f866a301c0a181450042003c0858b7b087a1f32195c66309de13e4195850f0c92316430f863f1115143e195850f0902198c30f88968a1f198c314861f10d10cae19a8c090a1e00c416b82e50656187441182610b8a183c1b786288c1f117419a8c0900622ee419b8c1d09de0cec02886ed1fbe40145eb8b7f1f7a11ea2e2c4ef09f221ec29cc64926950cae19a8c0900622ee401b850f066e307416b82e509de008400b84f90676116c195823704c2041429c836f08fe014432486ed0dea31647ef86a70e7605d45c8909302560a0c1d78bd703422c8229cc6290f290cae195853908fe18a4410453989de13e4324934b104d0cae0188bb902c60cd4604850f066e307427a84ef0656008400b84f904762fbc31c836f08fe014432486ed0de631642e98fdf0a72183c39d872f172204ac141826b17ae01840c681ef0b8a175c62846398cc618a431088688c530cdc60e8335002e003c043932a8c3b00c45dc8021001e08dc11e810f16f9181619c833b18aa315c25745fb89ea139c19c833507da0fbc0f285b08bf33c347a34579897a198c19c833b0af1035606a8c6d01b2348a06ac0df01aa31f22f9c0d501b231aa2f7cc7b01be34822f5cf631646485a2f4cd1301b2366a2f0cf090b6117762de8c448af305142bc45cd8fb2005c00e80c90fbe003c00e80b50b9a161c3e445cd9ab203546cc45c38b8621cc2c6880a8b87161c2c488008b1f0c5c8a345838cc61a5a2bcc4cf095d155e18e8f168a7712ec31445258c7e0e6a285c3812471137e18e815c884f136426a8f328787138427585b284b303e4462417b8a12157a092c2f914a5014601b90cc809712f493e4031806243a416b82e5009605ec1ce92628097012c018930f21d20964028854f024a3fbc018909d261e01442a78c590fda0496018930f00a215141e14051824a00c48748259084e0f0c26f839d213a0144283c08f164101460188125084e0f0c025930f067a014499c855280a300c48748259024a109c1e184df213a2f5c21383c30bee00c41ce80510352283c3f685c289bf012c7f7442780620e8c88b936e878700c494c804b18422cd42fd80df16190496018804b261e15041e1812518410f0e0188b47261e151c2a6817b213a2f5c628816500620e745d190e904b24c3c2958aef03860f0c018839d00a2198c50881a915d90f0e1dd8c1d18ae312c19785050ae2164493c874682f700c494c804b21d22bbc331936f26ee450424183c30d2a30ba025c031009605ec2138b471825109e2058031071a4dba025c17b00624c3c5a3804b084e0fec622442797ca14fc2a3933b1865012e0bd8031168e102c9b7930f00962eac62383a318660fec622854726ad0fe61fe83fb16b50d0658283fb162905ee018840b26ee45049b784830062102c0bd936f07f2198c1d2842682f7102c018930f0cc605ec1d183410a960fe494c93772282120c34a850709be4dec62045078bc2310226fca1907822cfa1fcc03102f6102c1fc848326ee45021fcc03108164ddc0188aef21d2450494c83c3a12e08644854341806205ec1c683a30b02102c577866326ee4504241834107f218321a0c6630d2a0a1662883fb183905ee205936f006100d687a81cc8063059c14280350a7600c4889855100ea486c2928f7f040a3e14238834102f631341ff8b5c82f705ec1ff935282f719545af403182f600c21a0cb5307fe30da018c0350a7600c4142840b2272036c0708b53268a2cd20bdc17b26b600d20bdc28502f6178401a803100a24d9c7ba8741181a0d040d88bd317790d06028803102f60a142f093671eea1d0460683bd081644e450c905f0a5a2f5c2fa8bce82f7137c142817b17fe0efc59c8031081644e406d934516ad05ee142840b227205ec2ab8bfe82f700d429d8285081644e41a0803100560a147e886ed0ba6137c0bd803500620f0c5e5853300a6431c135864124a60e6a1e1c03502ce486c29283c282f700d40188285081644e40d8855717ca29fc1e14035850a102c89c817b006a155c609403582f62fcc01a8c0f0a0e) (ReplayFast.packedGroup 6 0xe8633282df05ca0a5c14a8541268d09b6018866505ae198c17285170f4a4b4a11cd04108aa097a0f6c0311772198c11b823b0472315c8538b7c8307114c087408987422f5c0c18bef09420b7c172808900c601945c8829502c209b449e408983062fbc0188bb905ae126c1728b0f03da02221d0c18317de00c45dc82d709360b9495990bf03db00ec5be825f02aa08e445e418383062fbc0188bb905d212ac16b849b05ca1684913819f16fa097c5eb82392566019c2b48b3f0742312c0f683f5252e3022227c03b1fad060e01885c30306489c620931f001e30bc33386650b9a2f5c0b492b32136153c27f8b3f0a76314428f852d0bbe113c60445cd831630741fd8c510a8e4d320c1c5c317de00c45dc85e117ae067c5eb8bef0b9a30742fd818318b117ee16f82e50c6e0a5c7ed45e1a56615a429d45cd97de0b7c1728fb303162e4414c8c5904e227c22e1cc2f17de00c45dc84ab05be126c17285c317ae067c2e685e118120dc460e8fb3031644445c8829918b2312c1f68271077a27ca2f0cc2f0b8617345f7803117722f5c0cf851917de00c45dc82d705be0b9437390610876436412f929f17220a6462c827113c117366208377183a062c98f45c3985e0b7c172909b0b8631041bb837d183a302421d91da8b8731446178d7107fe2d8a2d0c031177216845f781ab033e2c849428bd68b43003c0188bb90cce19940478b21035e06846208bd702d237542a284ff0a3215e68958c0909420b7c617837f255914ee6258c2f00622ee417484ab05ae126c1f98b3f03da0f040e28a4089f316d428f83ee89df368c641812f19250cde6638ccb06ee332219ac2ad13c5096612c88bc8333002c82c401d8c3e3bf200bc71f0e15003e0cc8337097e050c00e84ef09f21f0c26785791e662174007848309021afc42386491fe62132007c199003a005c0078087107a0cd426d862889fb187c25a8774866f00743c84335866e0cd427e44f5a342468c57544e78936128426e44278c3e1dd21abc49521e90cae189832a86730ac47d6432b8562449216ed205034206bc72f40bb978a0bb2045c1b1035a32d201acd4901be33d2016c3110b8e030438b402189420b7c328401d83321d1c27a84e7066e00b4349869109b2135426d801d0b6214ec2e185371e66304c62283fb1849007601684d5003a0c8410990f50042109c0a187828043084c00b8021001e00741ab802d09de139c34985670d2213d426c84db0bf616bc19382f705d200c40f680b5246200c419b8335194e122c1d887e8805b1d1c01684d7097e12ec25e84b909ea13bc2738035005a022c25e84b909ce13e431684ef04320bdc2b383290626192c32c408b805a12fc25d84bd09ea139c00b801d063e022c10c82130b5e406c2e6408b8e8e00b426b84bf097612f425c84f509de139c01ac5b7006a18342b584810c0900d627a84e70b6e1d1c19b85c31da23bec1fd8ee2805b00d44aa84ef09ce429400b802d066e003c19a90f301761334045871909de13e4324802d006a15e400b800f039a022419a866d0b420de41b8837719b5022e016803500960bec2bc84ef002e003c189832905622b4c24181cd20ba022c37a40d186ee0e0c66b40bb89ba00b601a89550b02012c17d85790cc6139c27c84d31e660b7419490b30042005c01684810756049c5b2402da22e005c00781cd010e0cdc19a802d01762fe201ac32b0bc2108401a8017001e022201ac32b0bc2034400e800f083e02d42698421002e00d42f58f32806b007416f8339042e00d2302c4e709f218b427786490f3e1e6c31f8f028bc30cac3b780d10f0517162008b4e89fb4cc46058b0506fe2fca19cc337066a445c245432b81a213bc2738017001e13e419c84d3065618b42418f29010e1e5419b833509161cbc799433989ba133c3ec87470b7a104c77340d189ea139c17c8151067213f406885e10b5d034630285c5099a15e427384f9009642cc876831309de194c068460589ea139c27c8315042643b42d890b3009513f617c81511dde139c00784f9003a13f419c8017003a032c57987d9002e00740658af30b7a181406087ba8c0b1d1c6cd44fd862a084c87680b72166181429d433984320ce2068c719002e00740688747066e3c0476a84011b410ce60a1874b1e66134c777800f003a02dc26782f902a20ce46ba84fc8deb0cd437a44fd801e3bbc00e80b709fa13d42778337002e13e419a875523661f323a5ceef001e0074250821909ba107c05b474789ea13bc92087470e950f3e7a483ce8e9706643a584bf0fd61f4c33487ed0d7e0caa3f6c5f524811fae0cc84cf0f851f7e25a842b01f219e23e9c85d03321d2c920868d0bda46ba302c4d306570cac30247cd8dea07323a5d2410e961e423e4d09f1e5d1e96994825e8e9713d42778747842e175a32cc6590e8e3bdc32b8e8a8e8f195432d8e968cb33a5478186591de9170e2e1889d101a162c43b474595d611548d0472f817630fa38cc64110651bd62d091c323811bc615e86708917122c96d45a1866e0cd42d08ea306e61b7e1bd8cd88cdb0cdc19a8e9f19de0e0476545a1866e0cd474c850b1d7513162d091ae86770ac41944199898a225c336887f0c3e12d419d87d303321dac3b88f0d0e3e3cc444391d10e3220d20ccc853098a225c336887f0c3e12d40cc84f509de)) (q (ReplayFast.packedGroup 6 0x68c299817b0e821ae411d806f0a124344377423b80622bd433384ab0936198c572802f02e61cd458881c30c0213e42d8423983da08e202cc1f100b21bba11cc4a105be3f0c956420f806e083a0f6c03703da083e610808f01ca2c320f6c08f03da0384107838306fa2c02107d355161107b67f682eb0706083a070c6650cc6148c9994089864e17d42c14075806214242828bb280ab00cc02a85f50ba1015601b8f2700aa01866108c3707f6303a02ac0371e4e01540188075011a302c6138089035e2c2403085c48113171c20089db040a2d3a03ac0371e4e015403a808901c22e6c1fc40e187f62c540708b3a811300c425584a10936129c582907b182a06bc2e383ff13b608145a6407580c20fe41ad8c1480c3019c3b4876080ab0154793805ba6364cba02acf27009e00fc85f404f9fda30845868379181d00de7e58033806600dc02a8c41009e00c45dc808f164206845eb8dd50af100ce01b8055188200cc0188bb90942126c253851921b2448c2a28bd703422c8421d9117186900de01b8055188200cc60e805b0a82022202dc03700aa31040198c1d0942129c02d847b00ea10ec59083790471016e0198c1d00aa310401b806118b2016c16f82e50c8227d414f85450113448c03a405b80aa31040198c1d009e37545eb86410a1a1b0c35c803700aa31040198c1d00b601d682a932a80b700c402d8bb880c30154620845d00be4d2a02dce2f2152315c02d8b7c80bf1994028c5410c9100de02a8c41006e0144628853f08ba199429c405180aa310401985bb050a16f46178609141d00de02a8c41006630740278a0b006e314429a805f0dfa1b1c0288bd700c244ba028c4a1094e014202fd00506be2f5c02f8dd5172100de0078a0b00aa31040198c1d009e00c45dc86670cca128433184a70a7e1f9c508905d09fe315c2808519181200dc37c900517ae01466ea8b7f08f500de01b8f750d720144312817480ab141c027808916fe2f5c03a8033183a14c40188bb909420b7c014837b269a13842a38c5103da015422e864d050e4ab20f6c0311772199c33186f90df61ae43a1873502f6070c2ec85db0b62312a044c0750066307425084a718b2023c590837b01122e4423d845f141502260198c1d011e2c841bd8c5900ea02245eb81ed04d64d220f6c033183a0dec0188bb9005214c428481ed2692190c11d80551fc23f6211dc1c30aaa424c1bd8031177200a42988509065e058c33186430c7a015437c86fb0d721ce43a181750b0a05ec11b8c4b0bb23e220f6c6630c822a52044c033183a013c141837b0c8227c203ac031177206bc283403380622ee401980891882068c03a4089806616845be936118b200c45dc82d705be126c17284a70a86417462b8267047a448c604845b087a3ecc320936d14d100ce0f6803321423102019c1ed26c231642aa823b006630bc1c18b2120c2424a019c1ed00622ee4284808916fa00cc35d874926c231649b88c5104e20f841368b3e84e315545aa909284db00c45dc850907760f7c62581c50b2102260188bb90a1207b4255849b15fe114c28f86a518960eec0448b3f07e607140b986bb0e9216449b88c50811307b422986a515fe138411d83e1185e0e0c044423b89420b7c11d92ac806700c45dc80330cca198c0ba805b046e40fc62b423b83da4d8462c84731c5e416a0f6c1ed047609b47158b9084db128416f8113255908ee617808f164207b4604936118b2199c331823b167e09c450383bd189607942db911104d909c60f6808f164208ec59f803117723024289803726c2316433384ab0936198c1dd83ed03ca4444620852f221a19542ec929118ad09b628e90928477038461741ed981207b462083810a0d07b660481ed16420dfc11cd117185d07b62a18c0900622ee416b849b05ca129c034815720ba2df41338c5708b63f9a044c369164101d67938bd6809f013c5f78075244a316432b826d18ad01d65f780310cca0b5c33182e51882196c98f8c570c9649dc2708238809f01d40448c1d15ce013c6208471263d013e03a8089183a154402782df05ca3ed492282988113003c03a81690cce19940448c410a8a08ec27f408997de0224590856900ea0a4c98f407584d62fbc0188bb901122c840d5802905be0b945eb8297052a11e460e850d0d861ae48968c5703da11d40ba90b70a123102027cbef00622ee40448b21035600a416f82e5009e09ac138807517ae0a540918073183a143436186b9225a315c85b81ed2586310203ac04f01122c84333866509420b7c03680750326307460f823b18820dec328423b97de00c45dc8089164206ac16b82e50a2e146481c8c57265608ec4f2427185be0b9414b80710531013e5f780311772022459081ab0942129c027807500e230745c8853b18b211ec138845f13e914ee3328cbc809f013c62c853b24a6307229dc04f18b22f5c5f780311772022459081ab0cce14f429d86c5168244240f78b9100d62d8c0f8931318a114ee5eb853d009e31645f780311772022459081ab00521994379853b18ae44b435b85d3168244245c8806b08ea2d8c32981f10a8e314229dc66324ee41cc912843518124d64620404f97ae013c5f780311772022459081ab0052403436186b9225a315c2e18073183a14ec2fd45c397de0224590856982722e4229dd0732655) (ReplayFast.packedGroup 6 0x204205ac78d060a1a3405a89550c06003400a80850dc90c16978801500360c14064816902d60fb410883150f7d0fb618287bf12aa16043ea925f0f6d0c163c681450cc616ea05ac53d09b614f4006801b016a02cc2d68663097a45ec34886e90be613a427d83ed095a0c1431987bf02da481c110430582d6198c006801b01660c140b680b50b5a12f429e86910dd217cc1f684ad05da005400f847d0f7e40242c245f38be6133c3df45f3801a006c05a84e9003e13ec22890c1090210cc1f381450f7d152634685488bdf32e40d18ce68baf175c30645e183462be22e9c22723151746265861c8b9b11241f345c9883a43222e2c2f324e1170e4168621113116ee18b82fb1e7d16de09e8c808b430b5c0a84585899e005400d909902ba0c740654579860602da2b9c4f709d216c40b3878b0f4e15cc3c381711c8515d62c487b28ae71eac2c487868ae317cc2f7456989e200542108f8e8abf157c2b48dbd06fe36da2b4c37506f236e22afcc87190a0dc46444549801a006c8bd91fd016d14f6006801b01661704967453b8286198c1838f3e8a7303043db4535859e0a52298c40d230114be0088007016914b618b84cf246a4a8c57981450cc60bec4aa8691065202ee6d480ba89230f1c24884408a1b0c747d14507863a129a282ca93132220dc54f84ff85f212fc77084f902a107b678b923503d913e6951845d15e512a62678730894f133c7d1800f02b907a601481a100a62cdc86341d783ae07a4176447583c60bec111445d81260104007443d9e2e0b3c0a943f995de3d341f84369897a133c18381511dc2474c7d1815d0126003a1b3c06f1f250d9663f8d9286bf0d2c05683ee86b7011474783590a4619fa175c577012e0ee2007c00f1a190496007812485cf003c8ef42cd801e3d6a149c00f232108b6007822c84e7003c6ab4271801e47aa137c00f250d09b600791708477003c8bf4239801e471a0dfc00f037d083e00782e683db003c52941eb801e07aa0cec00f0ae9061e00785c8823f003c08f4183801e475a0abc00f0c4d04460078f8a80b7003c8084059801e0442019c00f09fd008e007802280433e3c27583b880071a540dd400180660004001802100b2427402d406188a638ca02dc05b263a016c16f82e5052a494c03080e102ae30ac1be8c0482af055c1be932282af0384990406180b60b7c172829524a64b9202dc08f1fd901660008003004201643f384a105be073491a92ad0ca20b5c24d89fd1182003c092815102a6121c0208093023d0086000815700b60084001818300c24d94972418380620b9416b825f0cca128416f86630c5e13848f992ac82af016c010800100620b5c25082df0cc60b940ab826108aa2c0c0c1806d0ca1060e7c681cd23a2121a0abc0010006008402d8663214e128416f81cd246a0674972405b804200cc00080031e4e016c84e8fec80b70b7c17280671f8601d2010c03300063c9c0b4855505d212ac17284a7040a42740c380672566055c010809f0306016a0c3cfed0041060e007843b007e35da09fc42b096a19e203acd790532065202cc03100ea01645cc4075806206b40d38b9480c3128416f92ac80b306b40d18bbc806f00dc02c8a2b0b0e28ba02cc58d0b1229ea01bca7d1462162c5434003806e000a027c9b705e6255a001c00f00622ea40008be30066199c33282df05ca023c58681ab0052000c5e3805300b2013c0308c3d052e09bc80687e50d861ae48968c3b00ea13fc2a48c37027e308430585bd270504fe1bf80e117f501d633189fb00622ea401485010a4614747ec8bfb18660dfc2c48c210c1627e2030c66505be0b9423c854d052a192a02cc0330002023c0018bc700622f8c5d48b0d03560b7c17285fb187a016423c8b85052a448202cc00117c600cc0478003178e00c45d48b0d035617ec61e80590816182c7a88a0e80b3199c03085f51eb1000e25082df00b24ab45868059009e000c5fd837f213a3082001c2df05ca000c61080db16a612a41028ba480b301642398ae680b301c40b48be3161a01d402c404fa13a013a03ac03105ae0b9409f8075212209840bdc049030501d603a8be2827f2f8c0758075827e2dc202cc00f161a128416f848b027e2dc407580df166a010401180930ca1000e06c80df16a62cd4001826880ab0f84816400389c20d9a000c03306ca00cc018820f00021424281807517aa2eb2000c001006601540f6820f0112016411c826b006205ec00187410e7e1ae47ef83270476061c5da423b8062494c326845d200a2e7c0c3c0291f3e05d2001c5330cc6000c2af417b80aa083c00080890c820162044c031035206bc5ca40598002083c0f6803300aa0224018866300b22ec45e783270a66014c86385d30d2e1cfc2ec817a80b3000410781ed006600c4331852d030e014c86380590ba6023439f83270bbe303434b8601175908e60728bc2830f01545e180e50001016629690c70ba61cfc331817b000717645db4001801e08e410781ed00660154044803116122be458a8af515be0c9c29985df0a12068c0bd83fb0e821cfc5828f750d72174c02c8ae900de08ec050809304da000402e81750e6a2bc40e18479163a000c0c38a8903de40bc10f81210c020dac58884f124aa3e040228b0080070bbc001816504e6089c9c685730ae20b32136c03115ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17ce24187988bbb0cbc19888570f8216f420186ad0efa1e3c1b4830b1e3d101e196832f0662101c42d88410bba215a203c4070f8e109c3cb4407880e0cb419783310fba1f5c2eec4b70b0e16f42e7c3c50b8740d42014407884e101c2de87a8880f0cb41978331084e2bcc3d687a9017e12dc2c38407206a0f12232c333065e18fc23245bb8b7a104c38b45b1865e0cc42078404891b12d42464597865a012c30d844501ee454c3cb92470f51124e30f84b5087d123619683330662187c8ab8492888f0bd48004445888a123422341d583aa09422c2c2292292099a2bcce8b1a0e069472f430d87a2411c7d541f3861a07ca2bac33106661a7a2b9c63f08c115a62cb80328a9312f433f453d80824bb40854539899e09bc0ae4507860e438227fc6e51fad027e0de809e89f7008c084810f014a200a27cc30302a50b6616c8f4289ef3c7c2098f4e89e336241fe8e7c88bb14742bb8032801b003422e44e9801a141a253c00d094d122e00684f883db00340f64427801a13fa007c00d001d0496006812485cf0034173436b801a4b7a149c00d052508b6006822c860b00348d942dd801a1852138c00d04e10b36006865084df00341374273801a1912136c00d04d908ee006823a8473003411c4187801a061a08fc00d023d060e006818282af00340ab4111801a044202cc00d00b100ce006803280470034011405d80ba42220b6c49502b905ae1888f2482cf46dc0b38e5b034233fa0b3c1af034632fa063c6070bfa46ba05ac1b50c820ba2043c3010c65007e90a8e531c4e068466a401d833e397a00dce8b1ca6068c713401585ba481470d81a91c7d003600e800d002a085c3db801d001a005410c91cd0f650056006801d042e0c5c0a280150036032c87a8fa309423cfc17c87a0801b213c05a88590f7e1e3425f801d016a133c00f84dd0c0e13c4274800d02d6005427d801b010e120c240862d1086212432484b50c3e1f7c31f881b18a60bfc139830b084d021e27884e9001a005427d8087107201fc063847d23a218b4421882f0c96187c31c40c7907213c400a84fb10920dac324863f19f634141bb8cee803f133c25f8143003a13dc27884e9001a005400f84fb083e18242b48421018e16140b382cd010e20e424584af08de112c2194167897e003400d81510af23e62063c00d002a007c00d841f17e1007600e8855003a1e9c00e80b502860be43ea83171e7e031c27484fb105a18bc2e182ad17d60c9c62b40c78fea3fdc4408143113213a4006801509f61f54042831700fa3cfc316861f1631007600e80b510b202d400e8893003a02d43d5801d016a050c17c8eef018e059c18b87da82cf087405a88190ff205b40b3906e818f02d40a182f9097e13dc274801b062a084c79f85b122c20004255915305f213a400f84fb02da106c241901d09ce18b419391d502f5007605a80c70d2e00720b4ce39095d0076063878d016a031c0b48f0909d213dc2d784e909f620fc2c3801d1fee14f200ec4e909f6210c316801c82d3031c05a821f02d214e43fe858909d213dc2d884fb18960c1429ec6a710350c16006816b002a006c18282728a73031c2f941698f1a031e06382f705f20bd419280b50ae61e12063c53d018e3cfc2508169003643d43db87b102cf059c19385ce818f13ec27484f702d213c40a280c70a7a1524193853916c115260a287b102ce1eda0b4c0b509ee13a410985b102d205142ba853682d302d427484f7042616c429e81691e7e12842a485bb0bba16243d99049041a16f433c45dd8d7e2f2c0cf8be48b77128410987b10fc241242c4820d0bb9152605a84e909ee084c2d883270b9e312c2c487e08a7b13ec2788315062616ec19085490a79173e27884e902d22f5c32c81a30ace31020b3c4f709e205a40b385cf0b7e19e479f8be7179a067c5d746798cf22fa40cf8bce8dfb131c33f428f8c7e25048c64289851e0a241764057877e0dc45c9906d0e750016074805700091bee0f2821c886f0ecc25984370f91149e29391348df3114c0a846f5860e46ea377c3dd07a2112425746e58016001c09545c9898217220ebc03103ad0d7e264835e8d8f051490345918a061642285c37d0a1509e615182788a7700ec75a43698a760da219cc3130671083e16d820e8d8b141448042eb87b60baa1cac59b21010a061ca82808d7f00c45d646b780622eca33cc031176119b60188af48cb700c45d4465980622ee232bc0392491194e91a8f348ca3198c54046458a9e459231ecad524150a4e17f829284570b8c115462983be46b2313c2a7229d1876188920285d30c44791425180620942107c2e9041d181618386e90b5a02c48c291451e6d17ee33192f8884f12fc24181510902210c07b8427109117ce05a86968b7713dc27890188a9313dc27885cf09d205a427d81670c96159c2a486411c92398c0d18ef68a93203c2df89a88a7b1f8c3f285bf0c96457a05ac53d016a213a29ec0b5003614f43d0868f248e0bec265864522c114f605a853d0a760c840dd453d816a1e82182c31d0f7d02d629e86910d1a02d429d84f709e213ec3df831b063a20bc32585cf060a19041538e91056a492c10f453d816a0c1c29e85491ecd14f605a853d0a7616ec18e92fe8b771efc29ec0b5060e14ec77783151792152410e43ed86320a7a182c8550b7e) (ReplayFast.packedGroup 6 0x196448e81f5042e239232cc32d0cb222c419684bb125a133c57992a3017e104c2de86a911ae084c17b841300d60c5c0a288e521ea47d4618809b01322b542c0902307ea00c422390e88cb324b448e88b115e602fc2de83b30a6216ec38982bd2549194648486398c72194432c82170cf23c244b791cd12b519e64d881f512dd196619686591e123bbc05089c312b6162420985bd24ba178c16386890e9d19661968eef0142270c4d88587096e4254383870d1e1a1dcc3788f1e8ca318e44cd464ba2861a947cc4639865a12fc26784270c720c74254850d02ba030c2018293147229c4328842723622ab420f85c30c9618848bc8a8f0a7202b47cc80490c020fc2328c4271576109c28684cf063a057420192af147118e6196842714ae109c31c91cd1471192e21382a7055a2a3c538864585fe145231cc4270c5f3c240fa8aac865b2ae4001821714c224ac3178f09159a07d619681f48c5f47345244615a1fa19222f9c6411319179e4d5819500e2434a2b9d29b0045145e1959261067113d6267868d209e13d228ac4bf1dc205440208493863614e40498fa2891b46840068f6688db132c35044658976107c3b7446185760a6a220c691259510fe0de826e880b0c5c268843f0b1d0586268811f02c10f362a083c78666159a016c307005a25ec23085d0878b029c05680228667145c28a86f48663025c08f432f836a05aa016c0492122464c37a4017880a0cbc00b802d11090cb6356877d22d100b600b832d0662110444a885105f200b440287d109a2163c18b81ed02ba21f425a833302a24b1426480a1078a21ba199c4b5002e0cb419880f7001a0ccc7b5872110de1c342c680a3079900b600b8851088222543e8801709a2163c18b81ed02ba21f408c8f09078e005c4378331091a20a49198239102a103c0164441802e214400b84450fa10cce1968333096a1102230ce8f0de91116268858f062e3d9c8d0843f801a057221ac42f023203ec8654405802e1e8a1e4c46d08e605721e3c017096e21ba1e2c58d079a1c2c38f849287170c7411c8158870f18fc1e2432f86660cbc1c3877b1eda15ca1c3c63f002e1a1c1888851102a085c7a3888e83db0be418b81ec85930c1c265835b0ba2012425183590a3e1bd2161c26f071505b618b816d21ad005e1618435002e10fa161c01705860b2420283c710ca21e47fb8825055a111444486210fe20cb419780830aba0e1c30a8660878f0b2420283c90f963fdc2328333065e18fc23087230f7a1d6c1e344658fba11163488744880b1e041e4c2c9002e2bcc9518427017e044c3ce84650e4e1ab400b879d05861e4c19891d88593005c199832f108a212c3c7863f08c21c8c3ad87c11fee2074164830b06d2216c1e3c621078b0ab432e42c9802e0b2442543858d22170200bc3c508fa0cb420285e70be6005c43683850dfe1c7424988751c26012c3cb90d70c3603dc22240178be6179c1e2847d065a0cc400b83850dfe1c243cc8eef01420f1c1e484b70b02255444140178bce0f141968333002e12cc3178721088203dc8a984930f5918be2f985e70e060e122f9c5e7080a0f1423e82c3065a0cc443088630966005c43384930f261c842f98eee802f12cc1e2832d06660cc44aa804b0b02186c00b45e785861014208840f10c1101623e8405078a1e6421387ca8b2f107c26e4405880a0eec1e282c30f2618bc1c286ff0e021c743a884930f5a25542cb85810bcd124e1968333092518be161840508221e4a202c4bb078a133416184050c5e102c26e86910d26219c20c889a8c5f10141e284bb21ae03dc213832d0c5e111430d804b0fb918be1e282c30e421c0c3178691070a219a317c3c5084e12ec26684dd23361f72202c3c50976435c07b8f09084e0cb419984b508821c8438f87030ee210141c282c30f8910161e284cd0586102c26e869324ce202420c87fe878b0b0c41d84110f8211f442291d110620cbc198862f1f4602fc20287150f1e0b0c25f836910b612d41e2462f865e0cc4185831d102619042e391628c2b1c143b145f38e1a02841e345dd808a1b622d8d0571f26138400383548aeb0c0c70e80a502a202ac274448d865a0ccc8ba86251fd10e16196832f00fe0e1221fc2c3090d0f161968333065e1c0438f844101ee03e409d8e8d070a207a00bc3c5002e10fa203c70f0ead100e25f83031c3a00340a842c986660cbc31f927523190b0e2018407091a0b0c3ee84270f590b0e16184b50592120c3e542c9884e17ca161c33306620b0c395872d0aea1dac3bf87130c2a177415e82f30c5e109c3d482190f110b0e16482c30c2a1dac78687110bba18bc2138af30f5202fc3b785b109761e5a317c481231a1f3a30ac6150f023d7c8b387bd1fee1f2a30ac4270906459c3cc448d88060ccc197885b0902120c42588450c7e123425a861f08c20b0c7b7866e8bbb0cbc19885bd25c5170e26784bf09b9100e2e1832f0662177442b85bd0826100c356877d1e8e18fc240884a8bbb1f04267904e8b87173c2e1917b248e1ed43e386af042e1ee22e1c5cf0fae104c2e787d712aa160419783310b7a100c388874d0bc5101e205841b0842101c25e85dd12aa16042e785c30f8d173e240852c8b87170c196832f06621ea42f985bd0966173a2e1c32d065e0cc421387590fae02842de85c30791)) (q (ReplayFast.packedGroup 6 0x187c48347638f0a383c4ab408b81161d8c66a408b81164b54713408b8356022c71f47f99efa47523fbce6f08be3a023cfc1490f3d1fbe22887ee8feb0c640c785aa8fe700a40ba422d89c2138c11647679fe21d9a2b9c205031e15ca3f8c2290f1e00c413047ef95de114c13247e5a2821f923f6cfc90fd705640ae904323291fa68ca80450d451f9e3bf92a88fcb0124133443584520bd4101850e82c30c7421a859f04724a6c0b047e384e2053219dc2f5067501d603a850e8bc716f42f147dda0421f723f0c61f11dd10c6923843085870b0c91090d28fbb026401147038c7e1c0a3edc61f11891f560da87d48fb30a9c8c147d78992435c2028152838312ac0e047d58c8e0ba20dcc1b920f91f4e34c92b48e47188432e875b0eba1c8c7888ace84870ab412147d1835235aa3e5c7cb196638f40d48e188f9f0b4486f47cd999a04ec6d847cb8f96068c0d78cc08f9739740d08d02836306c43e581ad033e396a3e5ce3b034e385a0d8ce851c42068c72741a58f9606940d381b1197d069672d81a519fd1f2e7428ccd0352393a3e4c073024d1eee4ae87bb12fd1f1e5358e948f8b03ac7fe4109800e04223e1c1b505d11f0613891a08f7f06d431f82e88a6b0b4429a475f8ebe050409b8c9e8ebf333c09a8dde8c770abc31d4541856208a481c856723de150419c433386661d7a3dec2af0dc3156c14742bf857e1b823ddc171128d1ee61f883f3069a0edc011422d8b4e08b20c0c3070996269c0c047b78c7e456c90e47b5a39e3ec23a1caf30cc6085c25e87428f6716d47024443897a1a4426e442b8856110a1e7c3cf2319174626885d08f633fd414b41bd85a606f48b047ad8452099a3d5c2bb0f1e0ae23d4c7051c391e9e08a89888c5747e495c812688db130c315926888631a3c236843082ab09c40aa47a5822a2612283c297045e049a218c3070996050c331831708624b2c28391611ece0adc869809521711e8e1588d7a8f43392c0d48e7884e706f413986148f3f06f43c7443f887e41c23ced03325ce043a33cc739021d190e32186788f37045432184628f3317b42fa91ae8f2f474c81991a08b770ecc18785ba8f2b085c48547938b162b0a3c8c95f0b1a272a3c7c31920011e362c388b6866b0abc19a478ba27a3d7a3c4d1a10cc60be40a18313088e1ce497d47878b1645723c2c0a311411e063c083b88f07161c2c589608f0315f4176401d8092007231cc6690c71111e18984468a730c6c29c477f80c61d523bac2a725e50b3618382cc8477050c11d41578602055c33d45d1823e05720c0c181008e010c2e8433b86260cea2b2c3330ac91dae67e8dfb0262371a3b4c34b07611d8e0458d068ec319547744757862608c23a5c623137d1a8e24a90648adf13942b7401d9fa6424433f401b803600740d381ad1c3515e62bc86a319aa06a47294747811a1d1c0d6819f1cad1d1e73c81a31c95007600e8e3e8e871ac43a0c31709a205140ae82e7013611ba39fc495093e0fd239dc4e11add1ce60a38f968d430194918442d885a1a8239aca8d15160cfc54447318182259a24bc4971f4908b6263822c8e5f0c0c0a846a58d4a450c0a6472d99e633dc2ed8cf48b33166488a86f48e5715ec04d83b88e430a9c39047278246046c0114721855a299a38bcab714ee187c5374715854e27ba387c70509f116ae114829e8b3716ac2cd80328d471a8c2bc44438c3e110a36fcea30a161b7c74c4707803210bc88f4605842a1812382c0a50e091a861818497085e13e40a880ab021d1866034861880b70b6c91a805a8233134418e8f1702ba046411c45d3854e45e22d4c2a30ba50bae17585a922d516762e38a4522d1066e27a832d0d2224ac088c32d0996050c27a82fb0eb246840cd868f0b4626b457580950b3a0444189823121660ca2088c32d099613d40cd86a10d1e04443ac9247135a141c096864d0c0617cc1b2419b865a474c8d084cb09ea1d640a182fb0cc61c3c38389ad15d61474986924f056e0c4c3a28d9720d242cc83591cf01da18440cd829e8e1f0cb45e48707865a13d40888691138118be0098007021d0f8e01d937884fb0064076911a822313d4213832d0cc6132c18b90d723a61c3c38b875904fa029c38a862f02860bec3908ff72056044438382390716472c03287271f721bd41f18d9101b233da393cf55075a0804176472189ea1c6621384848e2f16f456c427d8e2a1c3c1968663099613d418b8759084e050c17d850722c247e495c90d3012a04ac1768447051209f438b82111e2a2a147a990f9194e288238bcacd14921abc530471589ea0cb426590d7084e3ee42ff470f865a132c27a875921ae0c5c0a182fb0cc6491c34786a10b46141c95c8329012a434c176827d1f4d18be2098ad889eb266c484832d157218bc1b484f5043d18be484832d15720da431743ed83220fb2386c18f1e890da618e83688e0f1c1c524470b845e41ba383d1cd14c11c1605580228e07190454747018c8227d2327c2910c2e193a378c4e51ec11afe0c292108d53107c8ca46a7878a3daa317c62f14ad1a8e0d88cc28d3f12548934679854e3782196c32d0c7219e455e46898746183233cc92f084e27122bac08f194d08c63328230802f12fc2ba4005802e001232cc0170d45194618185148c7318e4328832d0cb219e423288b08cf3) (ReplayFast.packedGroup 6 0x80406a416f85ea084c10b831517ba261c5d38329029a083c33a858102de0724498420f884a0bd45d38bdd029a084c4c380070a42160401882171eba231c5958681041d109617a8ba717ba05341098987000e1484018816f042e05142128f5d041e02fc49888d9208a24ca212c31505ea0ca40a68581042e19d449882130393072494e89f68393156c209925d2562461c16382bd146607243a7420f862a1bc4212820f0422111c851443192e2003c473442789e6357c3ab442589c24a221e7c777058e0f3a202cdf51cf204cc6e1435789de368c2db432f91a6162449142e78f06255c2c489b685971e444da42c391b61e1c490425f822a26420f6c2e50062097a0dcd1a1248e0be4265868f0cf6474c7b391f920d1047630f855b227a19aa01ac3270e31003e18b800f09a248d417c9231023a003c0dc84d103da0c5c22291d1084e0be416182cb06520b9c56885b50e32101421292bb00690ba606f8d4885cf085c303860114ba299451485e713ba16340d242cb85420c9c0dd821714a2299452f85c514510b0e08e800f0b1e02fc0dc91d1084e084c10c8a5114ba16ec531416d98d6038c67a411d83de003c2c780bf0372474421388190b3a061408e406d84ae201a007c42702da003c03682c314a2473451942c38586044408a800f084e191c13c8ba10ef63db479782cb1fee473451642cba39a291a161c111022a05b4213864704f22e84527877b1fee3db47978a5e846b193491e41e98c8e171c17482cb0d15003e036831705f2003c37280ab10060572007cf0902da01b410c81e915aa109c17c823501d6003c1618802846b0d5c96241e98d4e05b6109806d0222109c17c82171e2a05b411a81e90d8a288c32382a500fa0b063268cd2846b01b418b82f90dca1ccc869869f02b907a617c816d1e2a07a410085bd00da109c54d864d0f9907a60f490d32092125486b80eb00da2b5417c9161102601c42508217062e050c17682111eaa08d47fb82e683d3030c2e8416d842e109c0b5c327037501b60b5821702d60864036411d942e07d44ee406d884e044408e816b0862434c18b815d092a1d6404980cb00da143c0b680f7058228b451481e914990b068e68a4f14ca0bbc11fc63f055a18841c341e98c4220020b5c4270eba3c24422816b14c64734525416b884e047486980bf062e05743ae8f09108a4bac24a87590126032c036850f014205b407b826b065e28b4514882b08260c440b5859d0ef21df461884f705820b2c36e86b50a0614cc073814103d208fa197c11d21a6211421392eb017e044419784130c7e3d442ad89dc908b0474869831702ba12543ac809302da01042e8c23903fe17423aec11d21a60c5c0ae84950eb2024c0b6804105f2449c3538239036e1742353c427062e057417c90d3092a449c3ac90210585049667b81351bed047617c811d24620be418b8111023a050c0929049094212543ac90d7008209bc04a82ed178a0ca414690710512045c38286a7084e21143ae83c31f220844975863f0f9b34440a08e908ebb045c08e86a7084e049417c9049092a1d6438284a121ae0104137809520e2050c144831705da2f1419488450f9a1d745684845842e181c31a8ca713a247344ee47cd85f20c5c0888143024a412425084950eb2435c020826f012a0bb414685248e331f340a0813d1919049608e81250e310b9e1738718801f0c5c824800f02b90d5e052831706ae435a2e8c31705f2050c2e8904902ba03c400782ed0936435a2e8c31705f21254250873921ad0b0e05881bb014a0c5c0558705246a125486b842525760b0c1938213019e4bac73e42c3862e17440a08213019e4bac1618cf690873c2448548419e1222ca41fca59239a28ea3e1c7c314b1076637a830703b23d9a33ac301045219d434d82b1257920f6541898111e6109c53a483b835a069c70c419f9cba38f40cf8e88907301cc03283b0906f136c1d84835818609ba419c483228120c62678fa317ea129a333c6650cce00ca417c8b90146230a40cc81914a120b625f8e8c90571444514474b8e9625f430f89828e9718843a548298b16265a409c4c9078a008c4098152904f025c05b482594764a4c560482387c2450a3e3c6310f8d09de51d827714e520864108a1f0c4227a2410c61f0c4627b235fca5915221afc501481f83ea2a8a40ec97103ea26ca34ec69d0375206e84c815d059e449a40cc1f5152d131634684c4902f1abc4a948158c7e0d923aecfb90de91a1e2e38814870f0e1c3ad875d1e1a1b748d486868bf317e43ad46058426181240ac5bd14b5090e311824290270b4c83e481181de043a407c0c112e90f761ee82d88ffb1b2c3fe480d8c7e4092405c065024d20266c781ad1b09201e31a8fa1029d201607c8906900712540a94801855a1eda3ebc3c710011ee62e385bd12e51c0631f87008c9f13043dc454185ea1502215c4b508550f769b1864e83730be43eb40a9815206e2186c3dd06191d063a0858e8c9f0b843274707828e1c1a13ec14704f913de2de84f69003156c0b88ef31c7d0aae0b882ab1c4d1e4e15581710ab6389478c8e888e3b0aac3db47098b1a1e4a248c7090e3a12423ffc98302e2252a3fed30903951fae51b8587147d1fa68588f168b2705743f487ea838312b40e04157899646bc2c981568ff7180c30591ae8f0b))) (q (q (ReplayFast.packedGroup 6 0x22ac48189150d7623ac17a8af3062e4a8c00086bf02de03fc47089110c3e1eda07fc9150972089448988ab12061aec47582f525462bcc0358317000205bc4708311243a1b843bd89170dc63db4355869304320cec07f852c82df05bc0ff90710dc91b8611289130d7e0c4437088c08d7f0abc46046bb9206245445592a3022608941078912844b0734481891523a214b4951811308fa0894488452d9512073400788f88667133c0a284bd0cc64a8c29689550e861a4426e867507a60cca31cc47d06a5164600c82ff04da47e43f141c5834605cc0e286bb0e9216422e8c3270db501d6114831300e9173e17d9256890b0bd43d142ef897e3e640a88b0f00c6057a151c70d107906064ce890b030219a45488759156a3a3408081190545060633481810ead0a8e8ce86388303210c41f40c7a39a04fa05ac2ef018e1a742e88775016a085454886410d7d02d6548899d147602d453985cf23a619043e18119090902d611b818115220a8c4ce8a3b060e0ad405a8a5904ee280c6b6807d018a48c465440b5816a2a423bac0c71215174617780c712161a748dc85d11339027604e82ec8ba346848e98fb90232168e0608a588aaf28ec55786af14b11346268855685df2b04063c69d018e1a3c11340c7818e089e4e4800f1265031e063869c832b25fc00788f0818f031c10c82fb042e491c0ca800f11fe23c4473813f0172247c05181f70bce17420cac95d116625fc4c789b312e206d405182ef235e2bac8d082270546160430d80f72355031e10c82170eea22cc57585a32342493c00891b5218a06540fb80c7194d1dd610b9247001e239c09f86af123d1d7604d844a8d3b271c498800f157d0aae0f78034822f242c34e821514e628ec3ac880714060aec34c82aa80b70c6c838815d022e016a3acc90b09921a743abcaaf104a08540fa8a588be718fc2f947298c4624a2391c13519191c6627293148e1b18843118ad6837f199c0df46fd855a0abc4f546df8dbe1bf44ea8a1a8dfb16242c389ce8dbf0f344e9858d144d144e28981748d6b04ec09a8da68d4f32440978ca48d3f190447b468b900a23a233fc6310e2e39fa33ac4d708dd19ae7338e6f06ea3322323c31114b1189e04a80228bd7028c09f45d1a61606140b88d2e8b9f3fdc48545a78d321f1a2b4c5a70ad117162ec860e8af715ec63c8d7f034235ca2bdc57b18ea068c639457b835e1f420d4c1a91caa068471641a9835e06a470843f38af60fca2ddc08d24264c4465d45b78732420a230c5ab08c1167617e87ac8b2f099c11482b88b1f0cd46da813b19a914ce22987c48a171e84664450386f247da263c3a30ad9130e72881a3033d126616791fe8863066427740d188621b7c28580d0851f0a3c4cd446d990a32241be8c8a88c70ebc7e543bf9cd639ec1df8d3e88b720cc5d144458f4e26c221ac5230a9110c636f843106fe0dc4673443199b60de474d4429a3260d4c36c86fc884b126486d4289851209ea1fac4e121590f364da8ab1001e2482199c4cf0886173c21142bf8f3e38c48b0426b907a03e4493420f855a083a12ecb51088d092e54d8e96848b0c9c665422d8c7e46943948f46844b0a9c116420f8c7e1c8a09fc24511aa092c450813f23a2233c10788d0827f0894122813f11a9092e1258245848a2342125c225046e228446a824b23a2233c08686410c4603e46e992dd1ba1092e46a8225027f03e446b82251142236409f88d10a5a2372122c8a111b24a8c089822508fa235c29682ad0c7e1c8c46e422591a2236445088cd048a235c95181130c7e0894467833b0d26236c7a3877b04963db479788d48497236425c88a1048a235c951811305ea2bcc267877b1eda118c214824b049b120c000424b828a41c425781ff0afa42ba112c8d91142233412288d70c7e2bcc951806b02260c3c5d0877b0dc63db43558f2f11aa12e407fc26b05ea1e6c3138775025610a4112861b01fe099c577845a848b2364122847d11a9091645088d923a2233c951811305ea0c5c5798145041e0ca4150822d11ba198c0258955049636a4176422d8c820c3c30f87d9229a0afc3ad420f91b21a448bb88dc83930de41bf8e77214239b206ac4cd0d2612ec2cb4035886200d410b8002806b10c410b803501aa271c007893082d7156c27b40d583ee156c06a800f256e23fa06ac55b256e263a01ac4310392085c06a8035042606ec0fb807d055e083c0fb88f111b224c40b88ef31ab605aa107c1bb001e46848e9895d138e1eec4bf8ca91de614ec862873d06660f3438641c9842e06ec0e481f7918e003c4a341c981aa084c114846d042e15043318325006a072445991d1090907263cf8d7b0452050c138843504060194653416b8b7a388a06ac21702d500d610b816b042e084c06a81bb064a2a1401a89310392162446c41c9848a44fc0e48f1903ee2934516867f098645f452341f7848a44fc0e4858b12661bf433f8a7909862b2431187928393288c4e8858b0b12285c37e8a24806b085c0dd821301aa09147d08e350069035610b80d5000505be0a281ff243208e206ac16f05ea084c10b831504ba24c412e80d5077602e446c84170776162c05181f681ab097457780d5123e0514018822d098e1bf482983f5049a127c3f440d5806226cc11686fd20a605f4720824d000e1a042f582ed0b7a) (ReplayFast.packedGroup 6 0x319a120cc61035a31a211ac8b30373003c0278219037208d43578936846b003c10b89388373013c207800f0432085c073803522a63bbc07b80a123f24ae4096807d037211f4240896d01ff157407f41b9842e003c10c894d12de049c11a831303720f3c4ba423592de08d44b240e783ea013a063c0a101ce1c94359404f8432085c12080c1018e003c06689b312ae250c77781b500fa028495c812d0d9e171c36a8c7d0d9615643cc8fb71e8203640278c750346496a063c2410432031a120c21711c6003c4b541cb933225144dd85c112b2072c4df82fb00961a4412089bd115e454c8a2930d249e25f48e787d6848319dc4ac41cb8b8225640e589bd239a085c4b641cb8b8225641798945055e01f44dd855b048216244be88af1dde02842ec81cb137212040478ccb1a0e2e5c67f41cb8ab60abc31f87bd058e197c0e586d10ec917662ec8945137615b42a08481131626e418787bc8b831704109896c8b8308644de85c1137e22bc78492e9135d17064dd89550d2217042c08213135e49344b64677a48e085c4d786af12d919ae2ae8e5e881b10342f144f389e642ba22cc22915de11646bd44358a32430a07fc33f01fe10d437f46698e361c7c7868771231a0af4337465388fa20822f8c93f1eae267a2e7c5fb0445169e2ae893e8b4315741e489488713085430740ff871203fa1c0c38101fd01ee03d80fe882b105407f4419883203fa1bfc37f01fd0df61be80fe86f70dec07f437986f203fa1bbc37701fd0dd61ba80fe86e70dcc07f437186e203fa1c1c38301fd15762ae80fe87bb0b8c1ee45918026164203ac2b100e9157e35a86a68ab317c454c452d820620c20dec1b70379140e17f87e28883110404a41d983b202520f6c2d703d90b7633382dc89ff12fc7cc803b1e550426009810881b313fc6c780d919e513fe0728ffe810f3ddc043867689a3066c27a89ad0659051e0a384bb095e133c7f844918f0212ba236c0c1127101fe03f80fe886b12cc2484411882203fa173c4fd0856187c25a82bd0e3e4622165c2e705950ec610b80cc81a7034c1d892511a39093e07f83350576023c12743eb80ca483c7d481268793156407f43c1a39e3e3a1b7c5510a8a03421aec24f01fd0d561d7856c84f30f047a5424b81fe11b4796855e84773f4c21a8354844b0d7407f41619b6604ec66840c58c6209644108db2816b176410b8225018a133c12585d9016a060415a40c5844a03141ed83eb0b4a0c7478b815d0ca6056400685a0818b085c0b0836f099e031418e815d042a0562062c36f099e058413c8f83018a03fc20e8483209e12a411d86311f0a0e641cb82b50e4213848298ca7104239fc0728cd086df05842ec82b90495058606280ff0902085c2ec80b50cd2031407f82b9092a242c0b0847f0b4d072608681c884f3089406280ff083a0c7413c83c906de134426784bb1f46120c827864d02ba030c11c877f001a13fc10a80b289ff0c740ae80f3018a03fc20e81450476054431882d70466194c1f383b501a215842b1803286df0c74007821306dd13462ec824b816a19a412543c9844a031407f841d063a0ae4007821506df05642c94279844a031407f841d063a02b405786e50b25092e921852c844b031407f8119015a12043ca41c98c6229ac37e82251b65056656a86e5016503160ac80c5063a0f220acc217057212541b7808f0392182c03f8cd4818b085c15c84950c9a031420f860b0495031610b836f011e05640628f93092a0ae40e4c2790c0e33540e48e82866f038c6324279866e140c13c8e6e82b30dbc2ec831d09a23e8c05a8669042e2a6c32686991b4203640ac84ff1a3114b654d87d2892b0abc38a43b181b6035c630424f8cd6471466283791cc9076618081d883f32bbc93241d98d1a47f2041c08301fd06ce03990ea82d70efc69c83bd1a7903461d880d101fd02563348095016a17640d9860f0cd202d400788ff061e05ac0fb41b3812a2674459830b234206cc12785fe83673d9c33480b50cc6050c2ec81bb064241bc18540958cc608a404a899d11660c4c19d81431ece00d4347906f21ed025611483010cc602540f7879f03664a543e08035121506ce0a28663012a38c418090710562242c26591a10c1e409c0de4095863605141148663012a0ac448591a104b6076204ac663060241c40d9831b012a474c0fc40958cc60c0483881b3063614b478b8159092a09bc04a815303f3242c47385cf0d3a03040fc452d9afa1f7219fc33f01fd0e1e31f83ca82ab0bfc0aa41b98372173a185c035239a257213cc38306f239c20e6c2ad0c7e0e1a07fc0ff0e860c2c0888487039a3fdc296827914d9073655381cd099e0c2c08885150c8a0c6c1838a6d02ba2aac089820e86171d243ab8aa7061611f4552430b8e922a9c1858aa9098a2aac8bb852d23a20732185caa7239a29541858aab06d20732185caa7208a162405f925d132a0c2c7d147579e1228d23a4c1cd001e1d243ba8a548e9307340078749002e1d5c51a4775839a003c40f475795461d241b491b115551d265538743801e0732386c2031e891b8e110801704451b862c591988d7f17ac476446d88da1afc6dc83831b751afe1c0837f1b850d5e277813706ad1aee0c8821a8553280c1548a72844b249447840ff839a245407f89190666240a07fc2251226)) (q (ReplayFast.packedGroup 6 0x39a227bccd51cda0dfc74144c186ea0dfc75f447f879211fa24ec36d1f060a5a244c3751bd911fe20c84659ea218fc4cd445988b20dc41bc8ce288b333c41bf8ea088af3b5c1bf8cfe887f0df41c08cf4886304fc2c68904884f09d439a44218e5223d220ecd0f1da20dd475b43bf92a620a44cf409d813a12ba043c4ed09c20f0c04342798d16043438b8db282d70efc13c816a865f4a0c7d342c3858604fc2c5832e879f0f3c09d812f19390f3e3918da4877b03e445243b1809e15b20d3c373198d0306107812f039900d6027803503760c9c34e85110efa1b5c34e85bf0622231c03e81ef019e030427b861d034e36246568cce871733f41ba8ec4868f1204179c3c90cbd0a9687b8034853b160483c427d836e0c64718867884a30f4422b424187320e5c65342399e1222a2113c3fb07fa362210cc04f08421074113823904321fec08b42198816280c03e85a314b22abc2ab80c7043108e64ce8143012a0bfc0648ac10eb2040407d818102a60c6c11482350aae47d4250906e846b0c6c11c838b1e2e128421f42278842242a08cc11914b1086648584f91ece1d6208cc1f5155d032e10a838b023218f2064c90b0eb23a32062c10d018902d604980cb016a032210bca010c3e28120fcc4db1a0d07de670837119dd07ce7548ec306ea33ea0e0c097038107a630b86488393108c06841c7808a03420e0c3d5077106e606680cb00d64a8a0dac0072181065613f908c830b1c643fc4109855e15b42ae8083199504166818edb06f23b22073ccf71db20dec75f40d59dee3bac2ef8f00809f039c02780bb08ca491c10c8217020a203c0ca915301ee03541968109090e3fdc0e0410989060b9c0e5410581ce013c05d841f08ca1a4c9238219042e06548a983b101aa10941968171021243b41898129030a06d408281b9126d06d64b28939022a49aa082c0f7036a1f544bb810523f61b3c0e5861b23d21b520c2c97512c21f544c94109809e491c05d80d5065a119410c8217021202ec073804f08ca1a4c10c8217030a0cec0e0c94f239a258a0c2c04f248e02ec0ca80d5065a1a4c23283b122a60adc08281850395065602780bb08ca085c10c81948373254415281e8832b04fc8e688a2830b187c31f8d9f1b422c0c83f417195de439c5ee8f7a81cf039c02782190176107c11b8aa108ca491c10b80d5065a03340b6862102e224dc38e894c82e305c48e6893882db02345a180e501ba31ca084c9750f7e2582073c04f043202ec20f823715421194923821701aa252c4b080cd101e01f43ff8b4318e502ee10c80bb001e0c2a05dc16d046e013c9238219042e02ec19383250c160c8430081c9154212740c2829d0212039c3278faf00020ed413e418589821bf40c2808f00fe000465484ef0f7612248ee846e830b17241a3847f076e477493f84310165039e14e8347021902ee05d816d05e208dc02792470432085c459831703ee04fc0b880e7083a180c0478083196a2bbc31a81790e7e4a02073c035027e06d418888b303ee2a8404680e301ce071c47f86c923a23c348c6832c82db065417a804f248e086410b816d030a0c4c114833b05620704305860124e64b349068427037207cc80e8aef03f20d2491641f38fda22ca0dcc4591e3906160b68219042e06140078317245240c49178158830b065405d8219128e22cc7fb895d0396263c17982a524e105b60ca8035009e085c7b588b303ee05b415788ff0bce06140dc860b083a182433541b983720c9c72c80e31a6d06e672580e31a6905b610b831723ba3dac17a821904520cec158860b0c02164c1f88faf251e0d2c0fc40e7836a038c06e81c71c8e07ca05dc04f248e089a027c04f01ce00d2027c2350432013c0dc8217066609443b784b9017604fc45d88cb036a1f6c58540bb846a1a4c12884e7009e08640dc80b90bd60f3c18b84cf246a4a8c5798145042e01f463384150902090462e8aef18c6171c1de8c6102da0c8c05d42418d2608d40278251043206e405c85eb079e01f463384150902139c3b78317099e48d49518af3042e156412086db074617622acc317028a0c8c5e282ed0132406a128c04f043206e405c85eb046a0f3c95184cf15e60c5c0a282170c1243d435880990ab201f4634825118ba09040d1920918bd094657781790b8e09446304559846a085c027821903720ccc09f88bb22aa232a1e7caf3042e32b211ac219009e06e405c8217079e08d434985d70ab217dc33b85eb08da170468d91ed1cc2183233bc2350ab2108404745598bae08d410c804f037217ac05c8217019a11b42ac8c5a8baf08d43498219009e06e42f580b900fa175c63845c798c61764304842118d2069c1b985c718bd17666318c67077a31ac2fe8c6901a2069c8898c5e8baf176411a82190d26390427184e11cc247b410b808f0842175a2fbc217244517661e78219009e06e42f580b9046a1a4c69945c188da17ac2fb840f1a3d0f3e1e78219009e06e42f58217019a11b4463821901721a4c692455988da03342f580b9081e347c210807e879f086402781b90bd602e410b807d0ab2170404783cf18d217dc0d180cd18da317c62d84010b8f444c63245c1809e08640dc80b90bd608d43498421081e35322acc07d0432013c0dc85eb017218242fe83cf075e319c63583bd0746318a1e7c08f082a) (ReplayFast.packedGroup 6 0x145c050850f0c2a421c1b7423f9e12454c7778041001e100c07583eb025240cc3e48541014220dc19d422b8e3242f20c2cfbb07b901b60a1800f05f2026c00181571dde454c25f822b00da120c0c282b1064e18c41f1874b1a2d0616189804f261a13540cf851704520612036c22b001e04a404d832d02ae454c07b804f09061934036832701aa080211ac63f194508060e58643045a141206ac11513260b9c4c5406d8456055c326804f043a0c54007812901360cb48a98eef008212fc17c814321da01b415b8249047e4ae420d84e7211a080c0ff820102da08d41aa828f04be18fc06a428f851e37ec326829103461c0406e8d66852303746b2428f9bb203746b0423f856e0c5400182f9028648c413681bd211a18fc58e422b8902055a0c0c09b0d29000e04d81810005065e0378f94830301fc240818100fe3bbc8a9804100f2026c0078143032e08ac11ac483064e0c7c27382351fe2033408781ff211908d63268815065908ae03f841b0432065c0c0809b065a01f411582130dbe16d43268524845708ac007809b065a3bbc8a98143019a0c7c10c80410906043c3268249043a11b431f8b5f20dd08ae8a980fb056d065e0c0800f01360cb403f807d1dde454c02084830c9a08ac0cb8631021e0a3c20d91f91fe2084c410863f08da3672115c4d3051d065e8a980fb00fe120c25f8eef05f2065c2528433045613943098234832f454c07d818100fe003c0948eef008212fc03c82f9028608fc26d839306520b7c18a84af019a025c0e0802309d6065c03b428f8302003c094823f81ca04d40a08ddc830301fc03e8eef22a612fc04d82f9001e050c189848309020cb40c0832909aa067c11485170e323df411ad05304c1067e020810f0f3a40cc07780ed052a4d8c14884af040641bc2be8d5e830303dc158817b9276252c178823e82af026c001c04f0005026e04d804f02ae05ec77f8441056e43b20bdd1a109960be433d8455009e3d9c8d7851d0cc6050c19d87890c66365c10e82e1040236a4308870c82af2f2404dc69105561a44007830b10822072049c09b01263da2065c0cb1076067a0a5c4590715047615685a28233050409e813719e237042278df28207331c66583730551040648580a7133903fe03780d08197130c71240c98fca0d6205ac4b90906114c2248451202d028611482b105ea3c84242409d813a124204ac09505fe3b84050882d01ee3fdc05381cb127e265c03e80b50902025441680f705fe3b840508ff7014e072c49f899700fa03244d080b5055e12fc1ad8663019603fc4cf868d22f6055c927812d0ac20dbc207850a81ff266c15782ff0286156c147919d0622261415f89668197029c49f840b0432267c2ad84648193025405389971fee072c17f8ee1014220b407b80a7127e01f4259861f016a12044cd8669085502d620a80fe812b02d47fb8095014e251c4d981cb139212dc4ce804f0d3a161c157811c816b029c784899d009e0a92053c0c901963c2400784c9016a05443998ee1014e13a410d40b58196133c167815f246a04040568493016a052a080c0cb0202107c0a5410185fe032c85582cf099e057407581811e12003c11a85c28197032408182ff1dc220b407d800f020219140a580cb0232086a0a5c00f0dc5045e2cb85be820704640648297022e12fc00782d1091a449c081814b02f60cf415d8119019212fc403800f0906086c3188335040a05846538820867b032408c800f0752088c30385c282f70b440bd80c90232003c88c8fcb0b850b4608c80c9001e143410d417b8232032414b8117097e003c893810302964c14168817b0576331409d8daa85a3003c19a4297897e133c40d417b8192045c19e817b001e09de15d855682f7032408b800f09b60aec66a83811d15040e0648117097e046440384cf001e3b847cc843d059e03ac0bd818104ee0a5c081821b04460814304841f043238ac19a82d1002a280419f89fe85a30aec154ccc51cca0dec73442979dc20b5c16784cf097e10f47cc8145094e1d74795427789b603220c0cfab089a14b20bdc0c91f3203ac77082cf05a2133c25f843d1ece045c08c800f0b8605ec0c08277257e034213bc21b040a0db415d8296846b0fc4300822283030acc39086da822f045c032853b0eaa3e6208bc4cf2132057403182cf2461032608c800f01923d9c3ac811702a50326007811901920c1c08bc2ff022e086a064c00f0232171434e8277012a03242c88ab5158203dc020818123a208d4088864709f909de0078a0300fa046415482770c6a086c78a82bb195104660078f09084e04640078388884f17dc03e8e1d014a02ac18184bf02a2003c26785e7002e145478482b9092a07742b78cd30e06047c240847d2132324c89d89ab198a109c65b456f8c9a45bc2b7848121b2329a2fbc00f1e12005c4ff81f513b1179e3bf853b02b5177e25d90848bb3106420a83cc8baf3ae476983751a2517266418dad06ea36aa2e3c2ad11d113062608cf687170e2c75545c19cce39bc1ba8cc88a932bcc0af85490d2d16fe2df8ea48983130475345bf9d7a0dd467a45a38c421e2a2cbc59706e20de466e45979d3a0dfc67445938b2e0aea2c6c4f719aa3a0c1bc83831cee4284745455999160ddc64345578ab2155c1bf837d199515667338cc9070239e22abccc50706)))) (q (q (q (ReplayFast.packedGroup 6 0x1a5a04bc0b30172025c215445b8826267a0a4c19d02923cf222cd1bf095d068e2dd857b01ae036c6348c5d0346317a0abc3c90aba277a01ac1570069024e049803488ab177c01a4297852e00d2226c5490069112e7bc8034888743c401a40b5816a00d20b8c17100690d1e1a3803488831aa401a443d8ca600d20dcc1b900690e161c280348867194401a442f89fe00d21f5c3eb0069051e0a38034885b3dec01a442ba1ce00d2213c6750069109631c803485df0bbc01a4333866600d220fc45b0069106e8d380348807191401a43f7884a00d21f9c82d00690f8e41b803487bb131401a43c78c9600d21d6c4430069005e00b803486d30da401a438b892600d21c4c51500690dbe2e1803486db14e401a435b880600d21acc48b00690cfe2548034867b143401a432f89ce00d2194d15300690c8695180348097012c01a431fa59200d218ad2d700690c2e579803485f3255401a42eb9dc200d2170ceef00690b467d18034859b426401a42c99f3200d20afc15f00690afe82680348567413c01a42aba0a200d2154cf6900690a9626680348523135401a428f89a600d213ec4810069097e25c8034849f1a3401a424d899e00d2122c693006908fe34880348477107c01a4235883600d2118c4dd0069080626d803483f3136401a41ef89ae00d20e4c4bf0069067e25e8034833b12ec01a4195806a152c25d819d07e600ca0b5c16b032a33ec1be8d04832b0e041bf8edc82d73ac467083831d51054e1bb837b19f5010607581950082189a0a8c6630c6220843808c52801b00340a88001006a136c1d58483021a2c8409d8b7c82a300d400684db000212041d584830752054419d864d02a6203458e41538cc60cb431f813b026a2de41978b8a82a3128416f8b211152050409d815d246a2fbc5be8fa704b6424c1438c58801b05ac7fb849b02a2054c01a84db05be198c00083ab07522c8409a814117222fbc006917321263e8c85a8c5882d700d4126849b02a6054402084a105be198c317903326020574318874b1711007e257844b1021007601a84bf0606054401a816b003e0c0c0db801d06321ce43d4401d82d6007c181801d0286428c27683ad040505ae109830302860b9416f816a81fb1c140cf401f806a07243178213003a063c39082b300ce01c407e84f5002e120c00f40fd806a0c0c25f8151006a03f423e862e81fb00d407e87a882d70aec0db85fb05da085434b833517dd03f601a801d0606050c0058013085e03f407581ef090205aa0f7c035099a153c2a8847a82d7428c000827c8053463c01a401f80fe08c200ec035060612fc0b5815303f2007400f8213002e070c0f78721056a080427a8129046201fc24183a903ba00a2118c7a51925080601a801f04260ad439081f9003a11f4240863100fe1c5c668416b806a085400e821302d615b424181c90c5e080401a8303036e12fc2c18f1b02a61ce43824201806a007c10a816b0ada084c2418721056607e400e888d016206ec33f416b806a084c00f8721056607e418184bf02d6120c37c855682d700d4109801f0e420acc10a81f9003a0c0c0db81c303de00a401890e903be07741f8927b02d618bc97e8047079a008c81b820b0e7100a63188ca7104238946688e891ca200a42ea83f683f300d418184bf011e120c1f18150839300d4181918e803b007401a808f25a2120c97d401d842618140fc801d006a45ec0e484830592080411883c6840300d42418303097e050c068883709a6407c8d782eb02a5072601a81c9090e093c26d8744803b00d40fc801f04260ad4390860522f60c0c266847d09021664164824f0ada136c00e842d0f2e0b3423d41f9806a07e410084830463473c2ff4201806a07e424184811f0a004c97d41f9806a007c10982b50e4218148bd81c9040215940fc4201806a072415a872122f6150c0fcc4230aad072601a83030592275c11d401d806a12fc0e484db02a200742ab41c9806a407c3a291ce803f007c8e98143003e198c18181c904fa11542ff41c9a342007e01a8303097e007c0a841bb881e104c1e6419f9c3a00d2055c66d0bc22c3200fc035003e02ac70e401f9e12007a0c0c4830069029623e8034803f00d41818017097e054c0528215003e1a8407590330e4e1f2401a848308a615b40e4401f806a084c15d8143036e0c64181823105360a54172822f04fa13ec00f818105b1007e01a8303097e054c0ee8213057603dc00b877f00de11f427a801f0906136c229824e803f007c0bd418188fa3fd20b6c2f504cd0406310913d1fa902ee1b88c96806b040405d803502da22ca01ac60f001e00d20b6c1bb03021a6a0abd1530006003c047856d0b42341c24384db08a603641b380d0814301b40278003001e0284047856d0b42326c6838137048903b6652813719a90286036815722a6113c777800d0006003c027856d0b4207e406c406d82ae12040ab8eef00da07748a980f70082013c001809b001e050c1968483047e0284318810f07c61d2c0768ca1163241bc18980d481430284027815700da3bbc0ee8483047e026c196915301ee0104001800f067603543268235210e1cf41d783ab051e05b2050c04f02ae01b477781dd090608fc0e88f0922a603dc02084bf01360be4007814306420c9c26d84d5040202840cf4201865a035432682008143) (ReplayFast.packedGroup 6 0x93c122820108a6114407482bb05723fdc2ce82e88017060405a800104020a44229844908a2023c052825f0ada075c5d185d90016023403f80e919e633e46448b07047a04bc25785a11932029c226806b0e562f14396890d02da20f20ebc18100fe02d40c0856d0402023c0eb841119e5075e05a82910892114c0c0800102920d3423680a503360804228808f0b4205140eb83e5089a0d9c0f8822519c907c61bb833683af112412f84af0b9a433a0bac37906f637d205ac175014a02d42298181009e023c2b682691d9e157a0bac181011e0a3c00681750dde01fc58f4175816a013c13a40b588a611242288181011e097c0ba828f03e209dc5d180b505760ae42c98ff70b3a0b540eb8481004e0ba6218890e84ef05d4006828f08a60f8437790ab188502d62298181011e02d42c742758302108a0f8c28f0892114412f8ae3088619ec8f182d5001246fc0eb41678576059a0bac18102ea0aec19a808f0b1905d60c0808f02ea063615c84950b1905d60f8834d02ea114c228822904ea099c0c68bfd15de00c411092991c6212b47d7418d95de16940c642758302023c167827504d309dc22c826906f2341a13bcedf1d8a0dec67e4275814a06045738af71d9e16aa0f8c175014a114c2288181011e2e8c0f882bb0572164c2ce82ff017201fc638882f002a341c67e8ae704d30ddc22c41f18302023c0f841db9992331c1bb8cca82eb029422984510302023c28c856b21b215140ba8ba321ba076c0f8c0b502cd076e12f82b90b261f3c0cc824d046105d60c0856d0a3215ac29f90d90a8a02942298451069a17f40ba82bb057206342c98e4d1b9e16743e7821b042220d43b3418d84be4a64220823082eb06042288453011e05d40c6858d03b643a48cb8494831b023c132816682eb060404787ef02cf0cd42c6405f85be017c20f416585760cd42e041318d46045e0ce823081d3122c66440db827605046d7407b82c204f4647405386920afa013c05301b6009c08b807b20520114074841105d101ee098825f014a01ea098c0e9004e014c0728ebc81d3009c029811701b633a467a8d0f086a0fec68440db80a6009c06d8ce919ea0ddc67f40db81b60e0c1bc8ec681b73b5c1bd8ebc80a7009c02980db01d209da017c1ef051e00ba074c1ef051e14dc09d80e9005f44ec22983e107a200bc0eb40e99b920dec6df40db804e0f0c02980df073e08046ac407b844a1342029c2011a1d00be02480ef1e5647c2013c027005e014c1008d0f070208047784053805e009c21f8456805f3f2c4d182a50a8609a47cd85370ae200bc23382310ada00bc00881d704760ee4271856a805f07240ce852e804f0f3c017836b07823c9c212848d1cb60594029802700f6059c0d28ef90a4e4a640528dc91a9e415c76783671e0e45b42958dfd1b2a07c41cd827501d202440c640279e4e396c29b931d15ee37f41cd805d0d861ae406d82a508ce029409883e71df237246a78e3b15fe009c28084e102ea3e3c11b862e81b714dc1a18ed706ce036c6ca448d836a10960178424879f00bc1e784259d5a44cc24643cf8b6210940038f8f09c202941a8436b98662ffc28c836a878300bc66e8cff036b14644d18f9b000e0294860402f80fe33740da8473005e44ec1e7402f836a029477c8cb10a1211cc64e84710736119c1528b110aaa14dc1f38c6b1e4e00bc65f816700ba1b0c35c8175046e19546859073078106d60da84511a162bdc9ab41b59f26415c27081b4868707bc14783d10686075c2338f9320ae004c6c3427784ee3ab466e837b1d3909de13b838106e633a2246cde9026a3372241c559191111b612f81430e5e3cec1f380b687a7023c0a9c3d308da054c67783831d85120624091e288db080476a820106f634621e9cecb011e34141ba83791d623b740f78135027637fc6e5853308a6012407588231e5507de1e9802083e707cc0fb837f06f23a7a22ccecd070633c20abc15711f9107e15d85ab0571107612f819d22850f0e100841c8687097c147844903ad09de763837519fd01660cf8058849708040e9c1d31d9a3a841c08cf083a7074c1b9837b19c5075e257800d85ae00320e9cd0706ea3aca0abc1151161039e19a8276801711b498e800b08da3f5c3008fd30402074a005c60108da0804005823f0b6a1cec2b692450bb2023c068913b0a3e0c9c1a182130906055c073400b811e180423682010016447498e81d38ada0342005c08f000e1804236829103f20804000848d03a6002c0eb80d10aae11cc09e824a83af00040fc829118920024789844908b1074e8d0872f0b69002e624800711521244005804d1e26147c22480a5095e1b945e28577063616cc2d781d30bf5002e003800b083e0344922847324da0f0c5e2831b03ad12460f280b8891b18042b6448b827a3222241cdc3027a39e2240c009237d11b6300846c88fb326464a837d193511ee38380091e5511b62b6829108da07e41008001011e034489d8f131fa62d94224800908b111b657b820108da066c2d89083134618fc0b5446d800207e41488345014a11b40088069237e380c0a1928316c911b614881f900023e3c275873b07861c1c11f870f11510d160a282cd02ba01bc1b3831d068a380a0f8ce5b1b2a07c477643918b4e013c2d0403f807e01a41c8418d8cb21b0c0c644658b9e)) (q (ReplayFast.packedGroup 6 0x10b204bc097007e08d41cc838d04fa3e0c27a8103057e414c27087191f0a20e414d849503bf01f40bcc63f19a5040e01f8235071a01cc0b8849f012e088c5ee826a812f00fc1c6823500e605c41da849f009e0eb494682bf0086028404b407383be077415f403f8206387c039803f009e0422039c0e7007e040c70f8343000e01cc19380a506d605e412b855e86d73c24941855e86af00cc1ca817c86870c9c70f8f8f09c244d498e855e807f040c1a1803f1e4e387c1ab8af7263a0a6c24a8557040215e21abc0e7054a040c01882b905760d5c23b8121029222a42cf872686af040c15c80a51e4e2bdc1ab836b002208821b5c6290435040e1a18f2715ee4c741b5808f0aea0ae420f8357063603342bd855d0106088400885bb07fe040c680436b8686039c1528f27033a023c2ba82ef1e4e080400a43578632107a1a1d12b13460a940ce823d0ad900fe850803e85df0c9c11841038bea005201fc03f1e4e040c1778b9d06850bbe081800b0629040e081800b1df1040e793803f000206746538103064e018457b829105720bbc1a287cf07b20bac4544103833a002c08142ef807e002c2438ef9173a380a16bc27d01690b0e2398128823f404c08f9228812b0254482423b8a121fca10cc19d0cce3e140198013076a487a0ebc24d09bd07062da82c3073506a631881a907c21d2c2d08d5101be340a0d4c6310e9616847648eaf06ea340a04cc09903fe06e20afc63f0351053e21086210fc1040e20d84868183188417880c080ab028402a40db8ada074a02ac011014e267a017c1c9028600bc02480290e5e053c02a815e818f108c008c21900fe0042010c2ef0076113c88582cc80230864047821901ce182c027801123a20ae424a8cd48023013c454800b0022086424380210402075c06d860903a500860a181ef051e003411d82191f1e0c7c2758021038211ea008c103018e004c003800b0c5e042c00881ef04760bfc10a91608207086416b931d03ae036c11d82190c12040c1a9c2bb069b025445442d781b60d5c15d83f31151075e454823b04320f1c006828f227611240eb40db8432023a063c04f0476259c4cb8817043208ec4b389970e6201fc06d81c90816031c27c427587fa358a133c3fd1acd038617282d701c2099a071c27501c60ab44bc40e3830209d44548f670576086431887170cfe038c6a04275857609340c082b3014e18c413a433787fe360a160c3fb0802361214acd631b0a0a0e207844484f309f47c142778f0a243a13ac5c704f1097e846810c8353097c6a58c6e82eb06a40ba426b833a0fc43008230820b0414135837b06ee33e2135cced07063b0212fc0e301be33ea122c64d0a8e192430b8294847b181c11841758bde32aa038c17500e107ce5dd802e8233046473b41699bf60df4700410382d204ec09e810280e301c464b417582ea37bc1c18dec83e30db41c584548093011402482c8806b00d46f38489193100d601a837906fe37920edc3170251069e45a878d115905a61ab931d0b9205046458c8506e6321a098c8f501f224a2091c93f014e22fa08fc213019903a62b683a30ada08d4074856d046a046e0f2813081d30fdc15440b583b602d473783831ce102d61bd83791cf101c664d83771931018600580b500e2039c15281230236018408f81c900020f1c07482c8823f01fc05a843b01ce002c0388121113e11cc091811b00c205ac77c811f02423be420c88a9090a013c13540db809e22a2030d13b0a6601840248271078a036a08fccf3011a16ec0d6828303b503a602283d92182308c272816881b7464c22a40d981b603a2038c0b50876039c239826901ce11ac1528001016a10ec005807106a6052408f8f3907220362038c0e708e601c405a843b034e0c9c15c41a7809205ac09e86da82d701fc2414153892a1b6a073c00b090d02ee102833c80e302d4005841d008a450c2ee83d92182139471c800100e202ec1f3824d025102ee0a2812880e3002c8608ef908de051417182d51776308c214826700e20adc2ba843d072230e205acfc3263a034201ac0bb1929009e1148ae7134a48da005c0a50302039c005804f0069002e073818100fe009c005808f016a04dc027856d02a608040b5931d03a505ae027856d06420e4464d41538016060404781f302a611f205ac0a501ce060403f80270016023c05a81a703e6268c8b6816a834f080411e8181113e15740478d06816b0294073818100fe009c04780b503e1054e23c816a816b0604052807f0016023c98e8245016a054c86a81a6848b060403f823c81cf009c0c0808f014a01fc0738245115222fc0f882af0aba44ac05a424581ce08040c0807f011e3fdc15d833519a9039e0c0807f004e002c04780a503e609147fb82bb066a039c85d8cd2848b060403f8027011e029445488bf03e20abc2ae8fb3016907ce0058181011e029406890bb03e508f60c0808f014a15b485d82451a3107c6126832102ba0c6c15c84950581069e0d38cc4816b341486a8cca804f029431f84f5065a044419988b08017060404780a50892114c05a82910002002c1228027069a0524236807f11520db415c8495101a0b02013c18100fe112422980b50522060400081d70016091401384151209075e12f81431e761cbc2578045104d009e0c0808f001602d430080271746) (ReplayFast.packedGroup 6 0xae40ef4067815e01c40128066815f00e40198349030e0654058821a80e300e411c8aee80cf001430680af0572022a01cc24d000a009401f80330ed2002c0ce823100ce00e42c182b906360db40ae8e390291019e0ce824d046200cc1a48005004a00fc3b4827d0bea18040f8864d05720144653855306ad014605d89ab04f60b32019c05101ce0a940058ef9004a001401f819d0066329c5ce82ef0572019c15d403380c201c407382a5033a00cc177813705ad00ce00080970442088c0c8818f040e0e54019834f0a46308c3748e310d2e059a028c00b1df2039c0128005007e013c0288097015602bc306824f009102be02785a50d76060a055c1750b760de41fd83771a01025e24a82b9016901268e888a91e12012410d86d9031e0414136871680a30094002803f0bea09a2012c051004a039c1528011033a08f2048c37119bd01462b680530ada09f4028856d046a131c005819d012e1ed40258091064e0bbc35180e92515024600580970f6a15b413e8005009601f404840978a8215b413e8235098e00140ce80a1012e0bbc24f824d085a047c054c80d06c9025e2b6827d00fa0bd4002809105f216b411f930c81230cb41578178804b00441d1802480a700e415c82bb045208d4002822104460c640298c491e16019c255842d01030794215406784420c641148f0b098e022201cc07d0071014e18c8235040e08140c8818f072a02a42cd803300a60d2405780810856008c255870a807308d4002803f00ce00e419a809104fa08a4110820704161ec2048c335045208841118091068238c43638143115102465848b071c6100e6002803f046a331c01c8cc719920884106809680cf125411082230122019a04bc3fd18ed024600282070122356c6534091800a08d410681dd01a5019e24a8005007e019c03e8cc680cf1254002807d007308d466483fb199d001601c808f25a20014656827d07d60b3201cc039000a013c02bc239043500e601c808f074a0014026819d04620fdc35186fb055100e601c8291000a0d54026819d04420bbc06787b90c7500e60028221014222d2012c5610ac6025a00dc27d011d0016047827d000a0cf404783af009a1dfc047873d069610b42558063218a06043f3867d03fe08341028005063a029c1268145015600fc0eb843907ee09ac00d85531f5a11742b4814f0195006e146908b05da099419281e308ea0c22002c6d325a2202c055808f009a0eec1d783a50072013c00d8067210e19f43aa90c5004a2d0c0b1907500ae202420281ad1b5e34f46ee8e670122001437692a680af00fc02b84131385015e08180d700ae06b46ae81331ac9015e6c58d811ac6015c6c14103820606b46938d3b08be350a081cd531a52117c6a3401b8072084c027804d011e0ebc968880b015600fc08183f90e8e006c14d903d0a6a061200dc64d055e07ec00d83fd02fd00e604783a5075e4b4440580ab009a00fc27a815500721d54843811b0162088c2fa82d9233e1254326817f058213c2058c0b11151046e0be811b044505f627a817d0c1a082c122829b092a05fc0cd82751bb9066e22f87f707fa362a0bfc63f1ce905f60c185ed0aa60b648cf864c82ab002c968842f1151006e0cd801a8157023c026819d074a02ac10982ef093e0aa4081c0a124fd02ae026808f074a020415c82bb015605540c88102810312b4040842a82ab06dc10a822906321db4232832e8207023c13e84f505760ae41d283af009a00fc0ce822303b2172c2a9828702aa2e5c1fb82ab055209340814155811e088c0ec827d09ea0e9402686a307e2137c081d27f05fe00a407ac0f70127002c04940ab85760ae41148319011e09f41d2804d0156088c0c186490cae0fc2055c76d0b364962049c1cb05ce2682026c235011d010e1d3808e8083024c787403f807e0e3401f8041009a010c11a82a91fba127c25580ab0aa208d40ce824105de0ae415d82231c620882055c03f00820aa424f82bf009a010c11a819d0b3609e412082ef0445013601f8397007e0e340264073849a22a2026c03f009e01040218235033a0aa47ee82bf09560edc0c190ef0a9a0d8c1cc8ca70576055465382b9001622a418d841f04de013412f8da903450106081807301ea086c01f817d0156010c11a819d00160e3413e8f83173a329c04482b905760c6411481d902fe1f2c29480410d46125c10c814906c60a4c13b4041846a0e3413e8319045207640bf8529030e3e0c0ce83db030615341b183ed1c7201042578dcf049a4b04108417f9f0618b458187191f0a20e414f417d81ea01cc11140f581ea040e034875481eb00fc055804304fa3e0c653832704fa3e0c00a4097833a025a055c397007d025e0198f050b2a159a039c03f072e00fc1cc8073008600fc11a819d04fa3e0c0f286a3012e329c05880af009e22a41c582b8812f02246538b9d05de07440f087ab0441022605580890cb606845e34043808601ce1c6803e808700fc1a1809703ce13841b0836300862f7411a810300e62c6c07a804b009e4a3207ac2a9093e08d41358222808744d411a82bf0856125c02181eb076e05fc0be8023048e075407a827f03b60ae20f3c03f046a0d0c04b81030066148415f827d1f0a079c0398aa104ae00a49144103833a040a1a1c235033a150c1c7851b0066040e1da8f0517ba))) (q (q (ReplayFast.packedGroup 6 0x15cc0c8830505ba08ca037c0110572125401e40238392008a033c1c9028639141ec8fcc80ab007c0e48f9d00220aec19a805501a5015e00880d2803f007c0298205014e37340e4801100ce08f4073800b014e1b4c7f8868107ba014c10a81c90286004403080011e56404c02b806f20e62bbc1f38097020a02ac23487f51041019e005801f00a6081410480a70da63fc46e6868107ba07240a1801104fa019c27a876700e203441a48f2b07b202347be84b1095e2e240448216811b004420f829b0c7e1d7c24a817f07f63a02038c011039208f400fc01f014e373400882a50d460a4434480e6803f014c1028209014e373430085fd003e0a940538ff10d020724008800b01ce3cac1f492c0803f029c369801100e209f4030801e80e3004400580a70da63fc40e480e70ece019c0688e8f07ae004400581c9028601a425784b1083e0a6c24a888c80d30a146174067832e01bc1c6901307dd0156071808e80a7013c02980a7001622fc46f8907055e0c4402a824f121e187c3db805d89ea47442e988f680ab029c45f82af049a015413e82b309ea243c30f838680ab023c008802b01ce04840c64053809e22a44b381f5239a265c784895280a30ae424a864d03bd011e0a6910f057614d201fc24d007d010e05f833c805b09f4016403d807a39bc1608e7c807b089c19b8e728057023c00f802b003e0044001803d0ada011a01ec55f0086138427680030aaa04d40e980ed0a9a42cc01e8d188087007c0f780110002000c2b6804303a6157c09a8b1f0846415c7c780a5063e004c003928307aa3caa023c1351a0d010e00f802b83e6157a00fc01f0aaa09a4015804719fa0df4671855504d2010c24384711a323e3c839803c808f0e041c18eab15ee3bac32a90151dd1010e05290568057007c2aa826900021534021838107063aac6168eeb00561d82021c55504d215340008cfd163e34641be8ce3005600f632a8d16805713842768451239e18b42438351033e112c1eb8e02803f007c2088cfc803f104476f801f0dce1daa00fc14b15ee3bac4d180a51e4e39647cd8eab0056000c04181390ed6017427b862f0d8644dc11b86b90a260232001c01f1c02010c6fd8003046a019a01ac003008601346fd401f808637ec0018235003e37cc1bd804d1949007e0218dfb000608d41dd8b8f1722014414080691e4e18648418e09161e376c004803d063e34b46eb81f7038a3812001c0431bf601c402a8e0100222e3c5c88181051e07bc1d58ca50abe05046f180031bae095c02392fd003e0ee48df8e37222a38142218e091c16176c151400380a6010c6fd80710756157c65280351bd6060402a8e01002206bc04892fd0006402c0e191311a5a3d9c0b987b28007010c6fd80710756157c0c0809125fa329402a8e0104fa014c088813b006a37ac5c686bd0de64d6495383b301be000c2598b671a5a1c5c5e49130812301c40218dfb0756329402a8e01035e09f402981110282378c2af80351bd62e3411b825b0476382c35e86550de64d6421b92a680a7010c6fd8071075632942af81810a7a014a038c043018e37ea033c043225637ea02ac0431bf600441d48422808701546f5806700e202446f9837900863292048c07100ce01540da8dea80e3019c02a8deb1c020e0c1bb8ca51be641840c58e0b0caa3832033c055006a37aa02ac05500ce0ebc047805480cf01542058169073201546f983fb07fa38246b4820d1959015e03180fe80ab03946524035874a0e7401a4051994a01442af405381be34b2028c39303e60e046f54035994a03946fd402f87363bdc2ed8f00805b0a940e4802100020144016836f00aa00bc0e98fc10b7a175a016c00f00020a940e48051004202941008697005a0da40688fcf00a600d434381350982024467540539ece474c0e48143066211ba028c473068900fe0a183e105d60b2417f8251061900e61128118804b13d4025832c804700441184005800a00fc01280230067034411a824a8047002c0ce8023002208d41f083d107be0a3c0f98315001a039c855803304463cdc24c82d508de057445440338016008c1ef82f91c8a08d40f980e7000a003418a820107a20674019816d05c611bc2af40338066008c1ef82f9046a002c18a8011004a001401f82b70aea01440d4403380460f7c17c823503e6039c002800b062a0044012803f23a212140d44023804a001401c80530046015c0448aef21d2073c158825c804700cc13e90750072014c189803306920014012803f0ed2002c033820503fa084c0c8818f040e2bbc1828667076a15fc608844707d20b8404f810d004608bc0df83230812037406c40678072014c027803304fa0d240028025007e1da4005819d043a033c17b8385072a0cb43168305032634c40338b9b0132033481082e1049a0c847fe82ef0512098c0a78b190d6e06ac0b04067800a2052029c039006609f4002864d00a601c410989ab00cd01c601c8053009e0874102803304fa19340028067814202a2029c039006609f4326804f000a009401f805304262bbc02bcca7064e0052029c21d019e0e542a98304807300cc0298039004a001401f807100ae329c0448b9d115205d42dd82b905760bfc1fe857b019a07fc3c74057815e00cc01c80670c02015c13e907509ea0094002803f03fa44a41828191092a) (ReplayFast.packedGroup 6 0x29e0039306806f001c01b409f802a48d204dc01521e9025e00a82aa812b001c00a80bc8127001c2da4091800e1b12046c007133d022e003883c811300542574087800e28f2042c0070439020e003890c80f3001c45a4077800e033a039c007079901c600a823080df162c3f54063802a018c032815a8067001c4d0899f0066265a00ec1430039019e00a806680db0c84185800f05ea0ac404c9071095600040f6853306b20aa200ece31003901a6003821e80cf0d9c767815a805b001c0164061846a121a02fc20101a1015e13e83c880ab001c34b4053833e021a026c04d0fcd014600387b4809f00342134049800e2322023c0070ad9010e006832e8083001c785403d863a05ba01ac5bd03ea14c4454804311bd00ce2de84170b0e497415e8fc680531c4c3568f110efa16f478f8029057a19c448740298cc61c443a686e1027e1ab43be87130dba3d1c78f81f5091e1a7c15e82c51152237c27a80a5028a241c71888e90d16090a00fc237021a18c401481311246053c00f8934805300a4493891b0b0e105c11b814f05e219cc3b98753230e2312014c029096a189417887df0cde0cb43b991d10ea622b445a81a7082e461c44f40298c4a03e411b8631021a16a447d86c5003f105c6e882011b890056014801f049a005445a92c7113d00560508014805318fc152824d022222c200fc04f002900668818334802b001c15284f50c7e09344cf845b0b7a0a441478eeb1f763b9a009c2f5061602648384011802204bc0098115114e026c06a89931fee03044bb40138222055a008c1290c9a013c0098011042606ec6fc842300da070411f8002802300440014013819e1ee47034011864e37840a08201194637e423185b71be20f4c1d2804104cd001e02780130022006408b80130022014c00a82bb012a085400380b9081e17ac6a64019800e01ca00ac123055e048c00f807900a6005400c8013042a0044045857915de09e4068401f802633540098053042a001c93f80111d06351406b8d8d041a1b0400f4023a5a2202a009c0071152014c10a8015002609f427a4013849a004c0918053067a137c19f824f0032001c102860100460ae4143863f05d20e6a011c0230cfa0ba40d2402385d206c2009c6010026005413e8053067a030c19f802900463e142768005024500a600a824d002209ac1a583a503e20ae40a94023803200540038011016649fc3b44019800e22a43038018803f39dc74183fb1d250066008824d0462067400a82b300a608542fe800700220064207890480330ba47714015800e22a400a80e7054a002c047805300220c740ae91d100c20ae424a835d0f5e1b6a00ac0e7054a014c23984df000e22a2009c21500a5001e0298007042a004a003c2ff060e001c208808f0022002c15d83350c62332473f80831041004e00a81c92402001c0478015014e014c008800b01ce1a94175901300263c9c12a8f9b15ee11cc16c8f45003e0ae42ab4013800e005400586a50822023c0538011069a0592003c00700260aec17f8053042a00540e49200800f004c15c82bb04520bfc0298215000e005405381c904fa3e147c383ed008e1f22009c007014e004c13e805306323e0c00c876703660b6424e40199f06014c18c8461207a15340f44013800e00540538011092a09f40c482c309ea18fc74082831bc1001e13e80290026001c0118015014e014c00882150066006415d8335007a081c01a82450332049c04291f900ad00d628384608033014c10a80290026005405381c900220bfc9188019006a049c023d03b0e6d00d611482ff0286014c0088461040e01a4101401985fe050c38c801904e2140c2c280b7216e071a00cc009003209ca019c27d0052004c0038015014e050c02980110d023fc436981ff040a1d9c8098461008e1c6401982bb04924234129909704b6032402f80d0806748dc005810e805313d400a80a700220ae424a81290c9a05fc01486d300a218fc4a1840f1d0100a60cd829507fa3772009c14300a6004416782db05be0c643d584950412082c01e400780a6085400a92b90392004c003800b1e55008e011824f04fa005405381c900a600440058029006a00cc0cc86eb009200743154049839206f40a182ff07e61fc43c7903b24c2128c1d08838806b005405383528067014c0148319002a07240de814300660cd417f9103246e4d8c3c7403389ea029c07a84ee805313d402881228047005402992d1001610bc10a812c803f014c150903d0929005601182a5052213d400f83dd014e005496883eb006a04bc0494015814e008c152800b0522048c24f801101ce0d7c0198053042a05c40148053002a022c0c78048806700442fe90770d4500a603784f48047007c0a180530022015401186070bea00cc03386c1005209f4239847108ce00047a283e7057212542ab402980ce1b0405384f5005201be028893e8053007c01185f500a600cc1ee80a706320844169802901ee01c2033c01f004617d4029803305b2015405683dd014e01bc18c821105a600a407b806700e3024c27a406780a64a6c13e8727011e01dc81e804984da0aea019c0230c0e0154056800b07ba0044843806701ce3c9c04b80490065019e01185f50c02014c0fe912900aa02b484386070016007c1ee81c90286004413e8f8307c60f641a4806700de)) (q (ReplayFast.packedGroup 6 0xc2c1998145001e0bd41588485045207b4223803d002e13cc56d40138396000c00783290012004c00e8079114a227c2ad862300fa323c0288c8a803b000c00783290779004e00f80030626003c00482f504c60ac411481ed003a2c0c56e82990672004c8f9807d15f6080a00ec01d0005007e1578012803b08fc19d40138006003c194889e801f004c03f801f001e00740048003040201e420c83c9076233ca009c27d0006007411f800f0046004c0c08003003a003c01180110a2e1c6411482b1003e0bd411f92831efa40ec130850f23ce0a2c6bc401385ea0b94018818104fa0044158822b0a2d003e001800f002600840c0810c8043004c00183210616003c01081810d623f22010c003064203ac185806b004204ac11482b105ea007411f8835042600f405d810707ea19943248338804309f4009c0030642003c00e800900261f14073804708e6017a009c0210002000c19080eb061601ac052801302550086001800f0041007600e8023803e0086005810c803f0284001401d8006028400e80e70302007400f800305624a0c7d383210021007e00e80e700de000c17a923f003a039c0c092832076007c10980750021007e00e80e7030214f400182f5247e4a0c81d801f0096014c008907f0a2d007e0048763015a024c6958c6b027234fa00ec27d00fe00240238d0700370f242ae80488013023c0c080090006007402580210652007c82a80230e96009c00d82af0ab61bdc744401b8006002400e80210652012c00d8023004a09640bd40279dea156c44f40238042006c004801d0006098c0084021a5a2000c01d80a102150076047827d011e0604001801d0c9a1844010802320ea143a011c003003a0084326800900ca2c4c33e84848043473c010401d8012006c011801d0006002400d8011011e0cac318819f047e025a010c631222a0bec11f8058802317cc008401f80f20026047800300120ccc007801f0302001a00fc003061632b439e8009055a08dc199800f033a00740268097042602a400286f701890026001832102260c2c1998009003a023c39e827d009a0cb421c8cad00da084c04580a9000a08b44f4401d8302023a004c00b0011006600183330c62003c049801c8013000c185800f0d9a0ccc39e800901260064318801d806e1afc0a78d548033000c185808f064214ec39e8317013e19f4242827d0dc9002600480030616084c0dc4003804e007400f841100fe0064001802100520154063836e80533fdc18383890e420ad466482010e89009e014801d803a007e0c08002803b0064000801f003a0084016836f00ce00fc05c401d803e006400180a509ea007415082ad054e23a447b831b004e00e200fc0550032015c00e82af117d00760018083014a13d431f85f905e50066001808d0302029423f4003803a000c00c8032803b000c454801d0006072c00c808d13423c244bc89530fbe1624156801f020100760018239000622a400c80550039007e1e4827d0221007617f859f00e6050c11a8201090e00ac1758fbf009d000e00c8003003a007c02a802d06de121c11a805a803f01040018019006a00bc00f8ab2806b0074001801900aa00d4016836f00c2024a020c01d000600bc016804100b70a5c17f84030c7a0baa020c01d005a13d4001802f052e044c00c8093006a083c01b4035803218c402a87171df900be00e802f005a121a017c01d003208d402a836e803b000c0418019120e104c09f890f0b12499c3b987530bc5000e00e819d0006006401784f5010e02dc01a823500aa01c201ac31b05a20bf40a280011c621ac402d402f8006241c00c890f096a020c13e80010792047402088e8803b000c014401785fa00c40bb805a800700640e48017086600b4243805500ee0dbc04b83a9000602bc2f4400380ee0c0c175864d09ea006402a835b0006045404880a70c7e00ba00cc01900ba0c0401a801d07120da404483f301f601a407e8063005a080404e835b012a02d40578124813b193427a8063102901a601a801d06d201a200ec08d0032265c0e584b3003a254c05980a3081a101c84a401d803200d404e8967011a265c20b8663003a261432080b0813b07d44cb4089a35e0da40538f66806b0064014c905010600a401a405d80ba22a400c81430cc6067c7b391a125f64bf48fc80ef0b320ee4044405d80ba0da43cb92fb20420b3200cc0190156027402ec90711d202dc311805c816f241c474868b0c7e0ab431181cd057a0f2a055c0191151027633180ab0083023c02082b9013a048a020c145008102ae0a280190cc609f40558041863608a402040ab89ea021e483919d11ed006600c805786d23c2403440198396021c08880ab0c3600642e989848033006404685bd016e015c2f240198156186c04685bd0e9a1d4478686ab0d06144431b896704fa474c2dc83c90e4e19841508018815702342de86f50dd216044a9907924ba1d3c16382bd0ff9021e04685bd045a123c3be8753010e186c14e86f4810f02342de848f0ef61aac31f81370cb901be0ce806e80e70674038406f846a01c200fc06f00e602ac0434007800e007a05cc00701b502de003845a816b001c0dd4053800e014a059c007077d02c600385f0813b001c0844015802a0272057c0070d0d016e00a805a815b001c16540ab800e1c22054c0070de1) (ReplayFast.packedGroup 4 0x2800300220c840058317013e000413e812b01e203cc56a8181066605140078329001a07bc11a800725de026c00a821305ea0062002c001030209f4005800f002e1994018864d0012001400980e102a1004e005800104fa000c0088321001e0ca400b801302b200242558080802f000c008832100160c5c04f800104fa04ac079830b001e0ca4004814723ba004c10981588013000413e800b0c9a000c0088317013e0c840958333065a003c194800925de057a009c00300220ccc000827d065a002c004864d02bd0006073807f00060044190800f001211cc0008c910402011c0b540018006003c19480470036000c008832108e6000403f80091a0e04f410081f900be174402287408023002c001800f065201e445382a700220c3c32083470eb63c342de86848023002c00880028017002c00b800300260c4c04f91d106420c2c1998145003a0bdc00f8327178a010c04c82ec803f008415082af003d007600180130666005c318800f001200740108023028201ea011c003001e0ca40a740218c62000c00783290012053c0b0401f8c62000c00783290012096406288210282323a00ec0030626027c8e88321061605141938323178a010c8588084802f000c00991d10642))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29354 : (runProg 6 (evenMask 217) (s29354,get4 s29354 0) p29354).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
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
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h39 h60 h63 h64 h72 h76 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u16 (R u12 (R u8 Z782 8) 12) 16)
  have u14 := (R u16 (R u12 (R u8 Z788 8) 12) 16)
  have u32 := (R u16 (R u12 (R u8 Z794 8) 12) 16)
  have u48 := (R u16 (R u12 (R u8 Z795 8) 12) 16)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s29354 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4336,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1178 88),(R (R Z5366 u32 32) u84 84),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R u39 Z1996 39),Z6556,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u88 Z2881 88),(R Z7387 u64 64),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u8 Z160 8),Z4658,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1393,(R Z5638 u48 48),Z1393,Z1393⟩,⟨(R u108 Z2273 108),Z6748,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u63 Z3229 63),Z7710,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z502,(R Z5134 u14 14),Z502,Z502⟩,⟨(R u93 Z1533 93),Z5992,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,Z6870,Z2522,Z2522⟩,⟨Z3654,(R Z7851 u64 64),Z3654,Z3654⟩⟩,⟨⟨Z934,(R Z5243 u15 15),Z934,Z934⟩,⟨Z1834,Z6252,Z1834,Z1834⟩,⟨Z2734,Z7118,Z2734,Z2734⟩,(R (R Z4123 u14 14) u15 15)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R (R Z5403 u48 48) u84 84),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨Z2073,Z6608,Z2073,Z2073⟩,⟨(R u60 Z2959 60),Z7517,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z247,(R (R Z5058 u14 14) u15 15),Z247,Z247⟩,⟨Z1413,(R Z5700 u48 48),Z1413,Z1413⟩,⟨(R u109 Z2320 109),Z6776,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,(R Z7740 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z557,(R Z5161 u14 14),Z557,Z557⟩,⟨(R u88 Z1641 88),(R Z6028 u64 64),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2555 113),Z6896,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3712⟩,⟨⟨Z992,(R (R Z5266 u15 15) u32 32),Z992,Z992⟩,⟨Z1857,Z6369,Z1857,Z1857⟩,⟨Z2774,(R Z7172 u64 64),Z2774,Z2774⟩,(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4519 u32 32),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1329,Z5464,Z1329,Z1329⟩,⟨(R Z2158 u44 44),(R Z6672 u64 64),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z7559,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),(R (R Z5078 u14 14) u84 84),(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u29 Z1470 29),(R (R Z5745 u32 32) u48 48),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2360 109),Z6815,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3498,Z7773,Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R Z5198 u15 15) u84 84),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨Z1733,Z6114,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z6989,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3794⟩,⟨⟨Z1091,(R (R Z5298 u15 15) u48 48),Z1091,Z1091⟩,⟨Z1940,Z6416,Z1940,Z1940⟩,⟨(R u39 Z2797 39),(R Z7264 u64 64),(R u39 Z2797 39),(R u39 Z2797 39)⟩,(R (R Z4211 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4555,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1355,(R Z5572 u48 48),Z1355,Z1355⟩,⟨(R (R Z2210 u44 44) u47 47),Z6720,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z7625,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u8 Z366 8),(R Z5105 u14 14),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u93 Z1493 93),Z5942,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),Z6846,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3572,Z7810,Z3572,Z3572⟩⟩,⟨⟨Z776,(R Z5220 u15 15),Z776,Z776⟩,⟨Z1799,(R Z6166 u64 64),Z1799,Z1799⟩,⟨Z2660,Z7055,Z2660,Z2660⟩,Z3861⟩,⟨⟨(R u88 Z1135 88),(R Z5340 u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1963,Z6510,Z1963,Z1963⟩,⟨Z2852,Z7351,Z2852,Z2852⟩,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4355,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1182 88),(R Z5375 u84 84),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6568 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u88 Z2885 88),(R Z7394 u64 64),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4687,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1400,(R Z5653 u32 32),Z1400,Z1400⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u124 124),Z6756,(R (R u108 (R Z2293 u76 76) 108) u124 124),(R (R u108 (R Z2293 u76 76) 108) u124 124)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7720,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5142 u14 14) u32 32),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1552,Z6000,Z1552,Z1552⟩,⟨(R u49 Z2526 49),Z6874,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3672⟩,⟨⟨Z959,(R Z5249 u15 15),Z959,Z959⟩,⟨(R Z1844 u44 44),Z6284,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2749,Z7124,Z2749,Z2749⟩,(R Z4131 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4451 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1281 93),(R Z5426 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2083,Z6620,Z2083,Z2083⟩,⟨Z2990,Z7523,Z2990,Z2990⟩⟩,⟨⟨Z283,(R (R (R Z5062 u14 14) u15 15) u32 32),Z283,Z283⟩,⟨(R u12 Z1427 12),(R Z5713 u32 32),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2324 109),Z6795,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3331,Z7746,Z3331,Z3331⟩⟩,⟨⟨(R Z561 u76 76),(R Z5176 u14 14),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R Z1655 u80 80),Z6052,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2574,Z6926,Z2574,Z2574⟩,Z3722⟩,⟨⟨Z999,(R (R Z5272 u15 15) u48 48),Z999,Z999⟩,⟨(R u108 Z1861 108),Z6380,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2778,Z7207,Z2778,Z2778⟩,(R Z4175 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4530 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1336,(R Z5494 u48 48),Z1336,Z1336⟩,⟨(R u108 Z2164 108),(R Z6686 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7566 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5084 u14 14) u84 84),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1475 29),(R Z5797 u48 48),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z6831,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,Z7784,Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5204 u15 15) u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1750,Z6128,Z1750,Z1750⟩,⟨(R u113 Z2613 113),Z7011,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3813⟩,⟨⟨(R Z1117 u24 24),(R (R Z5305 u15 15) u48 48),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z6430,Z1947,Z1947⟩,⟨Z2817,Z7278,Z2817,Z2817⟩,(R Z4220 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4584,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1359,Z5591,Z1359,Z1359⟩,⟨(R u108 Z2218 108),Z6725,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3158,Z7691,Z3158,Z3158⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5116 u14 14) u32 32),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1497 93),Z5960,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),Z6851,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3613,(R Z7816 u64 64),Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5225 u15 15),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1814 u103 103),Z6192,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2677 u84 84),(R Z7067 u64 64),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3868⟩,⟨⟨Z1139,(R Z5345 u84 84),Z1139,Z1139⟩,⟨Z1969,Z6520,Z1969,Z1969⟩,⟨Z2867,Z7357,Z2867,Z2867⟩,(R Z4276 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4378 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1200,(R Z5380 u84 84),Z1200,Z1200⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6582,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u113 Z2921 113),Z7492,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4696 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1404,(R (R Z5658 u32 32) u48 48),Z1404,Z1404⟩,⟨(R u45 Z2306 45),(R Z6763 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3306,Z7728,Z3306,Z3306⟩⟩,⟨⟨(R Z511 u76 76),(R Z5150 u14 14),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6012,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 Z2531 49),Z6879,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3680⟩,⟨⟨Z980,(R Z5254 u15 15),Z980,Z980⟩,⟨Z1848,(R Z6292 u64 64),Z1848,Z1848⟩,⟨Z2757,Z7148,Z2757,Z2757⟩,(R (R Z4148 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4471 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1293 93),Z5441,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),Z6654,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2995 u124 124),Z7541,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z293,(R (R Z5067 u14 14) u15 15),Z293,Z293⟩,⟨Z1440,(R Z5721 u32 32),Z1440,Z1440⟩,⟨Z2329,Z6801,Z2329,Z2329⟩,⟨Z3341,Z7757,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z5183 u14 14) u48 48),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6068,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2578 49),Z6951,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3739⟩,⟨⟨Z1009,(R Z5279 u15 15),Z1009,Z1009⟩,⟨Z1867,Z6388,Z1867,Z1867⟩,⟨Z2782,Z7243,Z2782,Z2782⟩,(R (R Z4190 u15 15) u84 84)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4535 u32 32) u48 48),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1344,(R Z5527 u48 48),Z1344,Z1344⟩,⟨(R u108 Z2176 108),(R Z6700 u64 64),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R (R Z3050 u124 124) u127 127),Z7585,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z5091 u14 14) u32 32),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),(R Z5809 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),Z6836,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3534,(R Z7790 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R Z720 u80 80),(R Z5210 u15 15),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1759,Z6146,Z1759,Z1759⟩,⟨(R u113 Z2617 113),Z7024,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3828⟩,⟨⟨(R u88 Z1124 88),(R (R Z5322 u48 48) u84 84),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,Z6440,Z1951,Z1951⟩,⟨(R Z2836 u103 103),(R Z7291 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R (R Z4235 u15 15) u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4604 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1370,(R Z5602 u32 32),Z1370,Z1370⟩,⟨(R u108 Z2223 108),(R Z6730 u64 64),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3182 u61 61) u64 64),Z7699,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5122 u14 14) u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1507 29),Z5968,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R Z6855 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3635,(R Z7836 u64 64),Z3635,Z3635⟩⟩,⟨⟨Z894,(R (R Z5230 u15 15) u48 48),Z894,Z894⟩,⟨Z1819,Z6212,Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z7087,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3876⟩,⟨⟨Z1167,(R Z5353 u84 84),Z1167,Z1167⟩,⟨Z1973,Z6534,Z1973,Z1973⟩,⟨(R u88 Z2873 88),Z7368,(R u88 Z2873 88),(R u88 Z2873 88)⟩,(R Z4291 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1242 88),(R Z5386 u84 84),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u8 Z2049 8),Z6596,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2942,Z7498,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z232 65),Z4714,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1409,(R Z5688 u48 48),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6771,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3313 u124 124) u127 127),Z7733,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z551,(R Z5155 u14 14),Z551,Z551⟩,⟨(R u93 Z1590 93),Z6020,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),(R Z6883 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3688⟩,⟨⟨(R Z985 u84 84),(R (R Z5261 u15 15) u32 32),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u108 Z1853 108),Z6360,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2769,(R Z7166 u64 64),Z2769,Z2769⟩,(R Z4163 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4514 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1321,(R Z5458 u32 32),Z1321,Z1321⟩,⟨Z2145,Z6662,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3000 60) 63),(R Z7545 u64 64),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z5073 u14 14) u84 84),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5738 u32 32) u48 48),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2356 109),Z6809,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3489,(R Z7765 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z5194 u15 15) u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),Z6982,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3767⟩,⟨⟨(R u93 Z1076 93),(R Z5292 u15 15),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z6400 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2786,Z7249,Z2786,Z2786⟩,(R Z4199 u15 15)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4546 u32 32),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R (R Z5537 u32 32) u48 48),Z1348,Z1348⟩,⟨Z2182,(R Z6712 u64 64),Z2182,Z2182⟩,⟨(R u60 Z3061 60),(R Z7611 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z5097 u14 14) u48 48),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨(R u93 Z1489 93),(R Z5853 u48 48),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u108 Z2473 108),Z6840,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3543,Z7804,Z3543,Z3543⟩⟩,⟨⟨(R Z771 u80 80),(R Z5215 u15 15),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1763,Z6154,Z1763,Z1763⟩,⟨(R u60 Z2645 60),(R Z7030 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3854⟩,⟨⟨Z1131,(R (R Z5329 u32 32) u84 84),Z1131,Z1131⟩,⟨Z1957,Z6496,Z1957,Z1957⟩,⟨Z2840,Z7324,Z2840,Z2840⟩,(R Z4240 u15 15)⟩⟩,⟨⟨⟨Z141,Z4651,Z141,Z141⟩,⟨Z1383,(R Z5620 u48 48),Z1383,Z1383⟩,⟨Z2235,Z6742,Z2235,Z2235⟩,⟨Z3206,Z7706,Z3206,Z3206⟩⟩,⟨⟨(R u12 Z475 12),(R Z5128 u14 14),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1529 93),Z5980,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2518 113),Z6860,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3644,Z7844,Z3644,Z3644⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z5236 u15 15) u32 32),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1825,Z6228,Z1825,Z1825⟩,⟨(R u113 Z2714 113),Z7093,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3882⟩,⟨⟨(R Z1172 u24 24),(R Z5359 u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1978 39),Z6546,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2877,Z7375,Z2877,Z2877⟩,(R Z4306 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4350 u48 48),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1179 88),(R (R (R Z5368 u32 32) u48 48) u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6560,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u88 Z2882 88),Z7390,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u12 Z161 12),Z4667,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1394,(R Z5643 u48 48),Z1394,Z1394⟩,⟨(R u108 Z2279 108),Z6753,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7711 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z503,(R (R Z5138 u14 14) u32 32),Z503,Z503⟩,⟨(R u93 Z1534 93),Z5994,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2523 49),Z6871,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3656,(R Z7852 u64 64),Z3656,Z3656⟩⟩,⟨⟨Z936,(R Z5245 u15 15),Z936,Z936⟩,⟨Z1837,Z6264,Z1837,Z1837⟩,⟨Z2736,Z7119,Z2736,Z2736⟩,(R (R Z4124 u14 14) u15 15)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4444,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R (R Z5408 u48 48) u84 84),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6610,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u60 Z2962 60),Z7518,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z5059 u14 14) u15 15),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u12 Z1416 12),(R Z5708 u32 32),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2321 109),Z6777,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7742,Z3319,Z3319⟩⟩,⟨⟨Z558,(R Z5163 u14 14),Z558,Z558⟩,⟨(R u88 Z1643 88),Z6030,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2556 113),Z6897,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3716⟩,⟨⟨Z993,(R Z5268 u15 15),Z993,Z993⟩,⟨(R u108 Z1858 108),Z6370,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2775,Z7177,Z2775,Z2775⟩,(R (R Z4171 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4526 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1330,Z5474,Z1330,Z1330⟩,⟨(R Z2159 u44 44),Z6674,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3009 60),(R Z7560 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z340,(R (R Z5079 u14 14) u84 84),Z340,Z340⟩,⟨(R u29 Z1471 29),(R Z5748 u32 32),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2361 109),(R Z6817 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3500,Z7774,Z3500,Z3500⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5199 u15 15) u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1735,Z6116,Z1735,Z1735⟩,⟨(R u113 Z2604 113),Z6990,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩,⟨⟨Z1095,(R Z5299 u15 15),Z1095,Z1095⟩,⟨Z1943,Z6420,Z1943,Z1943⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7266,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩,(R (R Z4212 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4563,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1356,(R Z5577 u48 48),Z1356,Z1356⟩,⟨(R (R Z2212 u44 44) u47 47),Z6721,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7632 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z5106 u14 14),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨(R u93 Z1494 93),Z5954,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),(R Z6847 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3575,(R Z7811 u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5222 u15 15),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1801,(R Z6168 u64 64),Z1801,Z1801⟩,⟨Z2666,Z7057,Z2666,Z2666⟩,Z3863⟩,⟨⟨(R u88 Z1136 88),(R (R Z5341 u32 32) u84 84),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1966,Z6512,Z1966,Z1966⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7352 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4258 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4356,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1183 88),(R Z5376 u84 84),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2030,Z6572,Z2030,Z2030⟩,⟨(R u88 Z2886 88),(R Z7396 u64 64),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4688,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1401,(R Z5654 u32 32),Z1401,Z1401⟩,⟨(R (R u108 (R Z2294 u76 76) 108) u124 124),Z6758,(R (R u108 (R Z2294 u76 76) 108) u124 124),(R (R u108 (R Z2294 u76 76) 108) u124 124)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R Z7722 u64 64),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5143 u14 14) u32 32) u48 48),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1553,Z6006,Z1553,Z1553⟩,⟨(R u49 Z2528 49),Z6875,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3674⟩,⟨⟨Z960,(R Z5251 u15 15),Z960,Z960⟩,⟨Z1845,Z6288,Z1845,Z1845⟩,⟨Z2750,Z7126,Z2750,Z2750⟩,(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4452 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2084 45),Z6624,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2991,Z7531,Z2991,Z2991⟩⟩,⟨⟨Z290,(R (R Z5063 u14 14) u15 15),Z290,Z290⟩,⟨(R u60 Z1428 60),(R Z5715 u32 32),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2325 109),Z6797,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3333,(R Z7747 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5178 u14 14) u48 48),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1659,Z6058,Z1659,Z1659⟩,⟨Z2575,Z6927,Z2575,Z2575⟩,Z3733⟩,⟨⟨Z1003,(R Z5273 u15 15),Z1003,Z1003⟩,⟨(R u108 Z1862 108),Z6382,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2779,Z7238,Z2779,Z2779⟩,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4531 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1337,(R Z5499 u48 48),Z1337,Z1337⟩,⟨(R u108 Z2166 108),(R Z6688 u64 64),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7580,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5086 u14 14) u84 84),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1477 29),Z5800,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2365 109),Z6833,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3528,Z7785,Z3528,Z3528⟩⟩,⟨⟨Z714,(R (R Z5206 u15 15) u84 84),Z714,Z714⟩,⟨Z1751,Z6132,Z1751,Z1751⟩,⟨(R u113 Z2614 113),Z7014,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3816⟩,⟨⟨(R Z1119 u24 24),(R Z5308 u15 15),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1948,Z6432,Z1948,Z1948⟩,⟨Z2820,Z7281,Z2820,Z2820⟩,(R Z4227 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4593,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R Z5593 u48 48),Z1360,Z1360⟩,⟨(R u108 Z2219 108),Z6726,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7692,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5117 u14 14),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5962,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z6852,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3620,(R Z7817 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5226 u15 15),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1815,Z6196,Z1815,Z1815⟩,⟨(R (R Z2678 u84 84) u124 124),Z7082,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3873⟩,⟨⟨Z1140,(R (R Z5347 u48 48) u84 84),Z1140,Z1140⟩,⟨Z1970,Z6524,Z1970,Z1970⟩,⟨Z2868,(R Z7361 u64 64),Z2868,Z2868⟩,(R Z4277 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4379 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1229 88),(R Z5383 u84 84),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 (R u8 Z2040 8) 39),Z6584,(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u113 Z2927 113),Z7493,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4702 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1406,(R Z5659 u32 32),Z1406,Z1406⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6768,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3310,(R Z7729 u64 64),Z3310,Z3310⟩⟩,⟨⟨Z512,(R Z5151 u14 14),Z512,Z512⟩,⟨(R u93 Z1580 93),Z6014,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R Z6880 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3682⟩,⟨⟨Z982,(R Z5256 u15 15),Z982,Z982⟩,⟨(R u108 Z1849 108),Z6350,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2762,Z7150,Z2762,Z2762⟩,(R Z4151 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4492,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),(R Z5449 u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2133,Z6656,Z2133,Z2133⟩,⟨(R Z2996 u124 124),Z7542,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z5068 u14 14) u15 15) u48 48),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5723 u32 32),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2334 45),Z6803,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3392,(R Z7758 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z5185 u14 14) u48 48),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6072,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2579 49),(R Z6958 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3756⟩,⟨⟨Z1042,(R (R Z5280 u15 15) u48 48),Z1042,Z1042⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6392,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2783,Z7245,Z2783,Z2783⟩,(R Z4194 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4536 u32 32) u48 48),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1345,Z5528,Z1345,Z1345⟩,⟨(R u108 Z2177 108),Z6704,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R Z3051 u127 127),(R Z7587 u64 64),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R u8 Z354 8),(R Z5093 u14 14),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u93 Z1486 93),(R Z5843 u48 48),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2466 108),Z6837,(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3536,(R Z7793 u64 64),Z3536,Z3536⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z5211 u15 15) u32 32),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1760,Z6148,Z1760,Z1760⟩,⟨Z2626,Z7025,Z2626,Z2626⟩,Z3829⟩,⟨⟨(R u88 Z1125 88),(R Z5323 u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1953,Z6444,Z1953,Z1953⟩,⟨(R (R Z2837 u103 103) u127 127),(R Z7292 u64 64),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R (R Z4236 u15 15) u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4608,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1378,(R (R Z5603 u32 32) u48 48),Z1378,Z1378⟩,⟨(R u108 Z2224 108),Z6734,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3183 u61 61),Z7701,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u65 Z447 65),(R Z5123 u14 14),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1509 29),Z5974,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z6857,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3639,(R Z7839 u64 64),Z3639,Z3639⟩⟩,⟨⟨Z906,(R Z5231 u15 15),Z906,Z906⟩,⟨Z1821,Z6216,Z1821,Z1821⟩,⟨(R u49 Z2694 49),Z7089,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3877⟩,⟨⟨(R Z1169 u24 24),(R Z5354 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,Z6536,Z1974,Z1974⟩,⟨Z2874,(R Z7369 u64 64),Z2874,Z2874⟩,(R (R Z4296 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4426 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R Z5388 u84 84),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨Z2067,(R Z6598 u64 64),Z2067,Z2067⟩,⟨Z2946,(R Z7500 u64 64),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z233 65),Z4715,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1410,(R Z5693 u48 48),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6773,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7735,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z554,(R Z5158 u14 14),Z554,Z554⟩,⟨(R u93 Z1591 93),Z6022,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3707⟩,⟨⟨(R Z986 u84 84),(R (R Z5262 u15 15) u32 32),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1854,Z6362,Z1854,Z1854⟩,⟨Z2770,(R Z7169 u64 64),Z2770,Z2770⟩,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4515 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1322,(R (R Z5459 u32 32) u48 48),Z1322,Z1322⟩,⟨Z2154,Z6664,Z2154,Z2154⟩,⟨(R u60 Z3002 60),Z7552,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z298,(R (R Z5074 u14 14) u84 84),Z298,Z298⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z5739 u32 32),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2357 109),Z6810,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R Z5195 u15 15) u84 84),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6088,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z6983,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3773⟩,⟨⟨(R u93 Z1077 93),(R (R Z5293 u15 15) u48 48),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1924,Z6406,Z1924,Z1924⟩,⟨Z2787,Z7251,Z2787,Z2787⟩,(R Z4200 u15 15)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4547 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,(R Z5538 u32 32),Z1349,Z1349⟩,⟨Z2187,Z6713,Z2187,Z2187⟩,⟨(R u60 Z3067 60),Z7618,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u8 Z360 8),(R Z5098 u14 14),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u93 Z1490 93),(R Z5855 u48 48),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2478 108),Z6842,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3563,Z7805,Z3563,Z3563⟩⟩,⟨⟨(R Z772 u80 80),(R Z5216 u15 15),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1765,Z6156,Z1765,Z1765⟩,⟨(R u60 Z2646 60),Z7039,(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3858⟩,⟨⟨(R u88 Z1132 88),(R Z5330 u84 84),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1960,Z6500,Z1960,Z1960⟩,⟨Z2841,(R Z7331 u64 64),Z2841,Z2841⟩,(R Z4246 u15 15)⟩⟩,⟨⟨⟨Z157,Z4652,Z157,Z157⟩,⟨Z1388,Z5621,Z1388,Z1388⟩,⟨Z2241,Z6743,Z2241,Z2241⟩,⟨Z3207,Z7707,Z3207,Z3207⟩⟩,⟨⟨Z491,(R Z5129 u14 14),Z491,Z491⟩,⟨(R u93 Z1530 93),Z5986,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2519 113),Z6861,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3649,(R Z7845 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R Z931 u84 84),(R Z5237 u15 15),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1828,(R Z6230 u64 64),Z1828,Z1828⟩,⟨(R u113 Z2719 113),(R Z7094 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3883⟩,⟨⟨(R Z1173 u24 24),(R Z5361 u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1983 39),Z6548,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2878,(R Z7376 u64 64),Z2878,Z2878⟩,(R Z4308 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4351 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1180 88),(R (R Z5371 u32 32) u84 84),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6564,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2883,(R Z7391 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4675 u48 48),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1395,(R Z5645 u48 48),Z1395,Z1395⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u124 124),Z6754,(R (R u108 (R Z2291 u76 76) 108) u124 124),(R (R u108 (R Z2291 u76 76) 108) u124 124)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7718,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z504,(R (R Z5139 u14 14) u32 32),Z504,Z504⟩,⟨(R u93 Z1535 93),Z5996,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2524 49),Z6872,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3658⟩,⟨⟨Z941,(R (R Z5247 u15 15) u32 32),Z941,Z941⟩,⟨(R Z1840 u44 44),Z6272,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2743,Z7120,Z2743,Z2743⟩,(R (R Z4126 u14 14) u84 84)⟩⟩,⟨⟨⟨Z35,Z4447,Z35,Z35⟩,⟨Z1254,(R (R Z5410 u48 48) u84 84),Z1254,Z1254⟩,⟨(R (R Z2080 u72 72) u103 103),Z6612,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2965,Z7519,Z2965,Z2965⟩⟩,⟨⟨Z281,(R (R Z5060 u14 14) u15 15),Z281,Z281⟩,⟨(R u12 Z1421 12),(R Z5710 u32 32),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2322 109),(R Z6778 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7743,Z3320,Z3320⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5173 u14 14) u48 48),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u88 Z1647 88),Z6032,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2557 113),(R Z6900 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3719⟩,⟨⟨Z997,(R Z5270 u15 15),Z997,Z997⟩,⟨(R u108 Z1859 108),Z6372,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2776,Z7183,Z2776,Z2776⟩,(R (R Z4172 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4527 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1333,(R Z5476 u48 48),Z1333,Z1333⟩,⟨(R Z2160 u44 44),Z6676,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u63 Z3012 63),(R Z7563 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z343,(R (R Z5081 u14 14) u84 84),Z343,Z343⟩,⟨(R u29 Z1473 29),Z5757,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),Z6829,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3505,(R Z7775 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5201 u15 15) u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1736,Z6120,Z1736,Z1736⟩,⟨(R u113 Z2605 113),(R Z6991 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3800⟩,⟨⟨Z1114,(R Z5301 u15 15),Z1114,Z1114⟩,⟨Z1945,Z6426,Z1945,Z1945⟩,⟨(R u39 Z2803 39),Z7269,(R u39 Z2803 39),(R u39 Z2803 39)⟩,(R Z4215 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4567,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1357,(R Z5579 u48 48),Z1357,Z1357⟩,⟨(R Z2215 u47 47),Z6722,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7688,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z5109 u14 14),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u93 Z1495 93),Z5956,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),Z6848,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3577,Z7813,Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5223 u15 15),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1812 u103 103),Z6170,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2675 u124 124),Z7062,(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3864⟩,⟨⟨(R u88 Z1137 88),(R Z5342 u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1967,Z6516,Z1967,Z1967⟩,⟨(R (R Z2865 u24 24) u64 64),Z7353,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4266 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4364,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 Z1184 88),(R (R Z5377 u48 48) u84 84),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z2033 39),Z6578,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2887,(R Z7397 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4694 u48 48),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1402,(R Z5656 u32 32),Z1402,Z1402⟩,⟨(R u45 Z2298 45),Z6759,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3304,Z7725,Z3304,Z3304⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z5144 u14 14) u32 32),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u29 Z1564 29),Z6008,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6876,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩,⟨⟨Z962,(R Z5252 u15 15),Z962,Z962⟩,⟨(R u108 Z1846 108),(R Z6289 u64 64),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2754,(R Z7127 u64 64),Z2754,Z2754⟩,(R (R Z4146 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4454,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1287 93),(R Z5438 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R Z6626 u64 64),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2993 u124 124),Z7533,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z291,(R (R Z5064 u14 14) u15 15),Z291,Z291⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5719 u32 32),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2326 109),Z6798,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3335,Z7754,Z3335,Z3335⟩⟩,⟨⟨(R Z563 u76 76),(R Z5179 u14 14),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6060,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2576 49),(R Z6931 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3735⟩,⟨⟨Z1004,(R Z5275 u15 15),Z1004,Z1004⟩,⟨Z1863,Z6384,Z1863,Z1863⟩,⟨Z2780,Z7239,Z2780,Z2780⟩,(R Z4183 u14 14)⟩⟩,⟨⟨⟨Z87,(R Z4532 u32 32),Z87,Z87⟩,⟨Z1342,(R Z5501 u48 48),Z1342,Z1342⟩,⟨Z2171,Z6692,Z2171,Z2171⟩,⟨(R (R Z3048 u124 124) u127 127),Z7582,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z5089 u14 14),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5802 u48 48),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2409 109),Z6834,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3530,(R Z7786 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R Z718 u80 80),(R Z5208 u15 15),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1756,Z6136,Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R Z7015 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3826⟩,⟨⟨(R Z1121 u24 24),(R Z5317 u84 84),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1949,Z6434,Z1949,Z1949⟩,⟨(R (R Z2834 u103 103) u127 127),Z7285,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4228 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4595,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1368,(R Z5598 u32 32),Z1368,Z1368⟩,⟨(R u108 Z2220 108),Z6727,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7696 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z5118 u14 14),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5964,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z6853,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3632,Z7833,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5228 u15 15),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1817 u103 103),Z6200,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2679 u84 84) u124 124),Z7084,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3874⟩,⟨⟨Z1146,(R Z5350 u84 84),Z1146,Z1146⟩,⟨Z1971,Z6528,Z1971,Z1971⟩,⟨(R u88 Z2870 88),Z7362,(R u88 Z2870 88),(R u88 Z2870 88)⟩,(R Z4280 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4403 u48 48),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1231 88),(R Z5384 u84 84),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u8 Z2043 8),Z6588,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2933 113),Z7495,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4703 u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1407,Z5670,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6769,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7731 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z5152 u14 14) u48 48),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1581 93),Z6016,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z6881,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3683⟩,⟨⟨(R Z983 u84 84),(R (R Z5258 u15 15) u32 32),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1851,Z6352,Z1851,Z1851⟩,⟨Z2763,Z7158,Z2763,Z2763⟩,(R Z4152 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4496 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1304,(R Z5454 u32 32),Z1304,Z1304⟩,⟨Z2136,Z6658,Z2136,Z2136⟩,⟨(R Z2998 u124 124),Z7543,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z5069 u14 14) u15 15),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5733 u32 32) u48 48),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u45 Z2335 45),(R Z6805 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3395,Z7761,Z3395,Z3395⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R Z5188 u14 14),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6080,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),Z6960,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3763⟩,⟨⟨(R u29 Z1044 29),(R Z5281 u15 15),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 Z1905 109),Z6396,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2784,(R Z7247 u64 64),Z2784,Z2784⟩,(R Z4195 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4538 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1346,(R Z5532 u32 32),Z1346,Z1346⟩,⟨(R u108 Z2178 108),(R Z6706 u64 64),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u60 Z3054 60),Z7599,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),(R Z5095 u14 14),(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨(R u93 Z1487 93),(R Z5845 u48 48),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u108 Z2467 108),(R Z6838 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3538,(R Z7796 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z722,(R Z5212 u15 15),Z722,Z722⟩,⟨Z1761,Z6150,Z1761,Z1761⟩,⟨Z2628,Z7028,Z2628,Z2628⟩,Z3830⟩,⟨⟨Z1127,(R Z5325 u84 84),Z1127,Z1127⟩,⟨Z1954,(R Z6446 u64 64),Z1954,Z1954⟩,⟨(R (R Z2838 u103 103) u127 127),Z7312,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R Z4238 u15 15)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1380,(R Z5604 u32 32),Z1380,Z1380⟩,⟨(R u108 Z2225 108),Z6735,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3195,Z7703,Z3195,Z3195⟩⟩,⟨⟨Z455,(R Z5125 u14 14),Z455,Z455⟩,⟨(R u93 Z1527 93),Z5976,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2516 113),Z6858,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3641,(R Z7841 u64 64),Z3641,Z3641⟩⟩,⟨⟨Z907,(R Z5233 u15 15),Z907,Z907⟩,⟨Z1822,Z6220,Z1822,Z1822⟩,⟨(R u113 Z2708 113),Z7091,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3880⟩,⟨⟨(R Z1170 u24 24),(R Z5357 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,Z6538,Z1975,Z1975⟩,⟨(R u88 Z2875 88),Z7371,(R u88 Z2875 88),(R u88 Z2875 88)⟩,(R Z4298 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4427 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z5399 u84 84),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨Z2068,(R Z6600 u64 64),Z2068,Z2068⟩,⟨(R u60 Z2947 60),Z7514,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4716,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1411,Z5694,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6774,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3316 u124 124),Z7736,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z555,(R Z5159 u14 14),Z555,Z555⟩,⟨(R u93 Z1593 93),Z6024,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2553 113),Z6890,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3708⟩,⟨⟨Z988,(R (R (R Z5263 u15 15) u32 32) u48 48),Z988,Z988⟩,⟨(R u108 Z1855 108),Z6366,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2771,Z7170,Z2771,Z2771⟩,(R Z4167 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4516 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1327,(R Z5460 u32 32),Z1327,Z1327⟩,⟨Z2156,Z6668,Z2156,Z2156⟩,⟨(R u60 Z3003 60),Z7554,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z5075 u14 14) u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u29 Z1468 29),(R Z5741 u32 32),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6812,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3495,Z7771,Z3495,Z3495⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z5196 u15 15) u84 84),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨Z1712,Z6092,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z6984,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3774⟩,⟨⟨(R u93 Z1082 93),(R Z5294 u15 15),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1936,Z6408,Z1936,Z1936⟩,⟨(R u63 (R u39 Z2795 39) 63),Z7257,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩,(R Z4203 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4548 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,(R Z5554 u48 48),Z1353,Z1353⟩,⟨Z2189,Z6717,Z2189,Z2189⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z7620,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z5100 u14 14),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u93 Z1491 93),(R Z5864 u48 48),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2485 u80 80),Z6843,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3564,Z7806,Z3564,Z3564⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5217 u15 15) u48 48),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u39 Z1770 39),Z6160,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u60 Z2648 60),Z7047,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3859⟩,⟨⟨(R u88 Z1133 88),(R (R Z5335 u48 48) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨Z2843,Z7345,Z2843,Z2843⟩,(R Z4247 u15 15)⟩⟩,⟨⟨⟨(R u12 (R u8 Z158 8) 12),(R Z4655 u48 48),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨Z1389,Z5623,Z1389,Z1389⟩,⟨(R u108 Z2269 108),Z6744,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3208,Z7708,Z3208,Z3208⟩⟩,⟨⟨Z492,(R Z5132 u14 14),Z492,Z492⟩,⟨(R u93 Z1531 93),Z5988,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2520 113),(R Z6862 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3651,(R Z7847 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z932 u84 84),(R Z5240 u15 15),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1830,(R Z6232 u64 64),Z1830,Z1830⟩,⟨(R u113 Z2726 113),Z7096,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3884⟩,⟨⟨(R u88 Z1175 88),(R (R Z5363 u32 32) u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z1984 39),Z6550,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u88 Z2879 88),Z7383,(R u88 Z2879 88),(R u88 Z2879 88)⟩,(R Z4326 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4352 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1181 88),(R Z5373 u84 84),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z2000 39),(R Z6566 u64 64),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u88 Z2884 88),Z7393,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4676 u48 48),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1396,Z5648,Z1396,Z1396⟩,⟨(R (R u108 (R Z2292 u76 76) 108) u124 124),Z6755,(R (R u108 (R Z2292 u76 76) 108) u124 124),(R (R u108 (R Z2292 u76 76) 108) u124 124)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7719,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z505,(R (R Z5141 u14 14) u32 32),Z505,Z505⟩,⟨(R u93 Z1536 93),Z5998,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2525 49),(R Z6873 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3671⟩,⟨⟨Z958,(R Z5248 u15 15),Z958,Z958⟩,⟨(R Z1842 u44 44),Z6280,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2748,Z7122,Z2748,Z2748⟩,(R Z4130 u14 14)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4448,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1255 29),(R Z5413 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2081 u72 72) u103 103),Z6616,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2979,(R Z7521 u64 64),Z2979,Z2979⟩⟩,⟨⟨Z282,(R (R Z5061 u14 14) u15 15),Z282,Z282⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5712 u32 32) u48 48),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2323 109),Z6793,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3328,Z7744,Z3328,Z3328⟩⟩,⟨⟨(R Z560 u76 76),(R Z5174 u14 14),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u88 Z1650 88),Z6036,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2558 113),Z6921,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3721⟩,⟨⟨Z998,(R Z5271 u15 15),Z998,Z998⟩,⟨Z1860,Z6378,Z1860,Z1860⟩,⟨Z2777,(R Z7187 u64 64),Z2777,Z2777⟩,(R Z4174 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4528 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1335,(R Z5489 u48 48),Z1335,Z1335⟩,⟨(R Z2162 u44 44),Z6680,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3018 63),(R Z7565 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z5083 u14 14) u48 48) u84 84),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1474 29),Z5759,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6830,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3506,Z7782,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z5203 u15 15) u48 48) u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1749,Z6126,Z1749,Z1749⟩,⟨(R u113 Z2612 113),Z7003,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3810⟩,⟨⟨(R Z1116 u24 24),(R (R Z5303 u15 15) u48 48),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,Z6428,Z1946,Z1946⟩,⟨(R u63 (R u39 Z2807 39) 63),(R Z7271 u64 64),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩,(R Z4219 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4583,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1358,(R Z5587 u32 32),Z1358,Z1358⟩,⟨(R u108 Z2217 108),Z6723,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7689,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R (R Z5110 u14 14) u48 48),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨(R u93 Z1496 93),Z5958,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),Z6850,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3589,(R Z7814 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5224 u15 15) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1813 u103 103),Z6184,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2676 u84 84) u124 124),Z7066,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3866⟩,⟨⟨Z1138,(R Z5343 u84 84),Z1138,Z1138⟩,⟨Z1968,Z6518,Z1968,Z1968⟩,⟨(R (R Z2866 u24 24) u64 64),Z7354,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4274 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4374,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R Z5378 u84 84),Z1193,Z1193⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6580,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u49 Z2895 49),Z7490,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4695 u48 48),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1403,(R Z5657 u32 32),Z1403,Z1403⟩,⟨(R u45 Z2299 45),Z6761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3305,(R Z7726 u64 64),Z3305,Z3305⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z5146 u14 14) u32 32),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6010,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2530 49),(R Z6877 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩,⟨⟨Z979,(R (R Z5253 u15 15) u48 48),Z979,Z979⟩,⟨Z1847,(R Z6290 u64 64),Z1847,Z1847⟩,⟨Z2755,Z7146,Z2755,Z2755⟩,(R (R Z4147 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4470 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1292 93),Z5439,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R Z6628 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2994 u124 124),Z7540,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z292,(R (R Z5066 u14 14) u15 15),Z292,Z292⟩,⟨(R u60 (R u12 Z1433 12) 60),(R (R Z5720 u32 32) u48 48),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2328 109),Z6800,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3339,Z7756,Z3339,Z3339⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R Z5181 u14 14),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6064,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2577 49),Z6946,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3737⟩,⟨⟨Z1005,(R Z5278 u15 15),Z1005,Z1005⟩,⟨(R u108 Z1864 108),Z6386,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2781,Z7240,Z2781,Z2781⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨Z88,(R (R Z4534 u32 32) u48 48),Z88,Z88⟩,⟨Z1343,(R Z5516 u48 48),Z1343,Z1343⟩,⟨(R u108 Z2175 108),Z6696,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R Z3049 u124 124),Z7583,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z5090 u14 14),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1484 93),(R Z5807 u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2412 109),Z6835,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3531,Z7789,Z3531,Z3531⟩⟩,⟨⟨(R Z719 u80 80),(R Z5209 u15 15),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1757,Z6140,Z1757,Z1757⟩,⟨(R u113 Z2616 113),Z7022,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3827⟩,⟨⟨(R u88 Z1122 88),(R Z5318 u84 84),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1950,Z6436,Z1950,Z1950⟩,⟨(R Z2835 u127 127),(R Z7289 u64 64),(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4231 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4603 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1369,(R Z5601 u32 32),Z1369,Z1369⟩,⟨(R u108 Z2222 108),Z6729,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7697,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5120 u14 14),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1505 29),Z5966,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),Z6854,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3633,Z7835,Z3633,Z3633⟩⟩,⟨⟨Z883,(R Z5229 u15 15),Z883,Z883⟩,⟨Z1818,Z6204,Z1818,Z1818⟩,⟨(R (R Z2680 u84 84) u124 124),Z7086,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3875⟩,⟨⟨Z1148,(R (R Z5352 u32 32) u84 84),Z1148,Z1148⟩,⟨Z1972,(R Z6532 u64 64),Z1972,Z1972⟩,⟨Z2871,Z7364,Z2871,Z2871⟩,(R Z4288 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4404 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1236 88),(R (R Z5385 u48 48) u84 84),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨(R u8 Z2046 8),Z6592,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u113 Z2934 113),Z7496,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4704 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1408,(R Z5675 u48 48),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6770,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3312 u124 124) u127 127),(R Z7732 u64 64),(R (R Z3312 u124 124) u127 127),(R (R Z3312 u124 124) u127 127)⟩⟩,⟨⟨Z550,(R Z5153 u14 14),Z550,Z550⟩,⟨(R u93 Z1582 93),Z6018,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3684⟩,⟨⟨(R Z984 u84 84),(R (R Z5259 u15 15) u32 32),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u108 Z1852 108),Z6358,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2768,Z7165,Z2768,Z2768⟩,(R Z4155 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4498,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R Z5455 u32 32),Z1307,Z1307⟩,⟨Z2144,Z6660,Z2144,Z2144⟩,⟨Z2999,Z7544,Z2999,Z2999⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z5071 u14 14) u15 15),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z5736 u32 32),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2337 45),Z6807,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3488,(R Z7762 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z5193 u15 15) u84 84),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6082,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R Z6970 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3765⟩,⟨⟨(R u93 Z1070 93),(R Z5283 u15 15),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z6398 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,Z7248,Z2785,Z2785⟩,(R Z4198 u15 15)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4539 u32 32),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,(R Z5536 u32 32),Z1347,Z1347⟩,⟨Z2180,(R Z6708 u64 64),Z2180,Z2180⟩,⟨(R u60 Z3056 60),Z7606,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u8 Z357 8),(R Z5096 u14 14),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 Z1488 93),Z5848,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u108 Z2472 108),Z6839,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3540,Z7803,Z3540,Z3540⟩⟩,⟨⟨Z767,(R Z5213 u15 15),Z767,Z767⟩,⟨Z1762,Z6152,Z1762,Z1762⟩,⟨(R u60 Z2639 60),Z7029,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3831⟩,⟨⟨Z1128,(R Z5328 u84 84),Z1128,Z1128⟩,⟨Z1956,(R Z6448 u64 64),Z1956,Z1956⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z7319 u64 64),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R Z4239 u15 15)⟩⟩,⟨⟨⟨Z139,Z4616,Z139,Z139⟩,⟨Z1381,(R Z5606 u32 32),Z1381,Z1381⟩,⟨Z2230,Z6737,Z2230,Z2230⟩,⟨Z3205,(R Z7704 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z459,(R (R Z5127 u14 14) u32 32),Z459,Z459⟩,⟨(R u93 Z1528 93),Z5978,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2517 113),Z6859,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3642,(R Z7842 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z926,(R Z5235 u15 15),Z926,Z926⟩,⟨Z1824,Z6224,Z1824,Z1824⟩,⟨(R u113 Z2713 113),Z7092,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3881⟩,⟨⟨(R Z1171 u24 24),(R (R Z5358 u48 48) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,Z6540,Z1976,Z1976⟩,⟨(R u88 Z2876 88),Z7373,(R u88 Z2876 88),(R u88 Z2876 88)⟩,(R Z4300 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4431,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z5401 u84 84),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨Z2070,Z6606,Z2070,Z2070⟩,⟨(R u60 Z2958 60),Z7516,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z244,(R (R (R Z5057 u14 14) u15 15) u84 84),Z244,Z244⟩,⟨Z1412,(R Z5698 u48 48),Z1412,Z1412⟩,⟨(R u109 Z2319 109),Z6775,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,Z7739,Z3317,Z3317⟩⟩,⟨⟨Z556,(R (R Z5160 u14 14) u48 48),Z556,Z556⟩,⟨(R u88 Z1637 88),(R Z6026 u64 64),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2554 113),Z6893,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3710⟩,⟨⟨Z991,(R (R Z5264 u15 15) u32 32),Z991,Z991⟩,⟨Z1856,Z6368,Z1856,Z1856⟩,⟨Z2772,(R Z7171 u64 64),Z2772,Z2772⟩,(R Z4168 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4518 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,(R Z5462 u32 32),Z1328,Z1328⟩,⟨(R Z2157 u44 44),(R Z6670 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7556 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z300,(R (R (R Z5077 u14 14) u32 32) u84 84),Z300,Z300⟩,⟨(R u29 Z1469 29),(R (R Z5743 u32 32) u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),Z6813,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3496,Z7772,Z3496,Z3496⟩⟩,⟨⟨(R u12 Z579 12),(R (R (R Z5197 u15 15) u32 32) u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1723,(R Z6100 u64 64),Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z6987,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3793⟩,⟨⟨(R u93 Z1083 93),(R Z5296 u15 15),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1937,Z6412,Z1937,Z1937⟩,⟨(R u63 Z2796 63),Z7260,(R u63 Z2796 63),(R u63 Z2796 63)⟩,(R (R Z4210 u15 15) u32 32)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4553,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1354,(R Z5567 u48 48),Z1354,Z1354⟩,⟨Z2209,Z6718,Z2209,Z2209⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),(R Z7622 u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R (R Z5104 u14 14) u32 32),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨(R u93 Z1492 93),Z5874,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),Z6844,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3566,(R Z7807 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z774 u80 80),(R Z5218 u15 15),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1789,Z6164,Z1789,Z1789⟩,⟨Z2651,Z7054,Z2651,Z2651⟩,Z3860⟩,⟨⟨(R u88 Z1134 88),(R Z5336 u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,Z6504,Z1962,Z1962⟩,⟨Z2846,Z7349,Z2846,Z2846⟩,(R Z4248 u15 15)⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4656 u48 48),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1392,(R Z5633 u48 48),Z1392,Z1392⟩,⟨(R u108 Z2270 108),Z6746,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3209,Z7709,Z3209,Z3209⟩⟩,⟨⟨Z495,(R (R Z5133 u14 14) u48 48),Z495,Z495⟩,⟨(R u93 Z1532 93),Z5990,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2521 113),Z6869,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3653,(R Z7848 u64 64),Z3653,Z3653⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z5242 u15 15) u48 48),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1831,Z6244,Z1831,Z1831⟩,⟨Z2731,Z7101,Z2731,Z2731⟩,Z3885⟩,⟨⟨(R u88 Z1177 88),(R (R Z5364 u32 32) u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R u39 Z1987 39),Z6552,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2880,Z7386,Z2880,Z2880⟩,Z4331⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29354 ok29354)
