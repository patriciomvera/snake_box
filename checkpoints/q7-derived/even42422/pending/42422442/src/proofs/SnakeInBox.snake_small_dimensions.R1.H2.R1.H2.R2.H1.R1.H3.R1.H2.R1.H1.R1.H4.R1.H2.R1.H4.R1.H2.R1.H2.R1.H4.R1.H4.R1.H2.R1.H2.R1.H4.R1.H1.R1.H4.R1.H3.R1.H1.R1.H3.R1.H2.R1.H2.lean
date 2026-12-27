import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39355 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3457321) (lf 7969885242734605287460) (lf 90119)) (node (lf 15771984011) (lf 1117002666804314179) (lf 15771984011) (lf 15771984011)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 1117020816129425608) (lf 1071986464089030764) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9740205152082650513412) (lf 3391835) (lf 1107994367903711280) (lf 9740205152082650513412)) (node (lf 12282405043) (lf 9297942731852075089960) (lf 12282405043) (lf 12282405043)) (node (lf 16443482309) (lf 1044920334828765192) (lf 16443482309) (lf 16443482309)) (node (lf 1657384043480219696) (lf 8707836055084459556872) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1237015) (lf 963862690173468712) (lf 1153030369411907652) (lf 1237015)) (node (lf 1466539) (lf 7527172396562072010796) (lf 1466539) (lf 1466539)) (node (lf 1007699) (lf 140747555692566) (lf 1007699) (lf 1007699)) (node (lf 9372063017957162926262) (lf 17181032462) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 99517413499013) (lf 900827139937992756) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 9372080992216517935150) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 15973179502) (lf 1990885) (lf 1990885)) (node (lf 141304224751809) (lf 891795194289455126) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1089541) (lf 3424565) (lf 1107976775717486630) (lf 1089541)) (node (lf 130303739125925) (lf 1117004865827602499) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 9371864833728054919240) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501035) (lf 6124994647185017716744) (lf 8389501035) (lf 8389501035))) (node (node (lf 3020005387) (lf 3309923) (lf 140753326932016) (lf 3020005387)) (node (lf 134702322573477) (lf 7896107275837910876200) (lf 134702322573477) (lf 134702322573477)) (node (lf 103366625961301253300994070) (lf 85221546786828) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13724936103172250681396) (lf 8560027917512914272268) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 963870385950048390) (lf 878307491996762156) (lf 8560262136579375169606) (lf 963870385950048390)) (node (lf 8389107757) (lf 9298167914032467279916) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1071946881670430756) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775456473) (lf 675621311187435540) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88858040197222780681601030) (lf 1135006070465912884) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14430052551) (lf 9371846808334429126708) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1071964473856475204) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 7305793441184017317910) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 891803991053746214) (lf 11074117765)) (node (lf 61026184060943) (lf 1144031964036055126) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040648847) (lf 9298167931624653324364) (lf 16040648847) (lf 16040648847)) (node (lf 1135037413930598604) (lf 8781397851398063046664) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1215997189164187654) (lf 3539321) (lf 17181491270) (lf 1215997189164187654)) (node (lf 11437512780695877238806) (lf 9371954888128416448552) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9076798002144061571270) (lf 747682759824424974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664461493) (lf 1153029266142167052) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 156136825651212) (lf 1135001672419401772) (lf 140753326932048) (lf 156136825651212)) (node (lf 516143) (lf 7527091332868290822190) (lf 516143) (lf 516143)) (node (lf 8523620447) (lf 1130534359494672422) (lf 8523620447) (lf 8523620447)) (node (lf 14020088513050138345532) (lf 118757188632596) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 8486322021408760414342) (lf 1135007169977540662) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 7527136373262611120182) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1098987171132375110) (lf 1892455) (lf 1892455)) (node (lf 3162383) (lf 1153052356557783062) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4765048839) (lf 3457353) (lf 15570108464) (lf 4765048839)) (node (lf 26941189365801) (lf 1144050653250650179) (lf 26941189365801) (lf 26941189365801)) (node (lf 1990867) (lf 698136016694919176) (lf 1990867) (lf 1990867)) (node (lf 17114718383) (lf 129751499767816) (lf 17114718383) (lf 17114718383))) (node (node (lf 5570224147) (lf 3539327) (lf 134155988795496) (lf 5570224147)) (node (lf 499755) (lf 9150395803058917769260) (lf 499755) (lf 499755)) (node (lf 8120901705) (lf 1044920335634071572) (lf 8120901705) (lf 8120901705)) (node (lf 140204444672215) (lf 6124994650483552600078) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1351717) (lf 918829986596020270) (lf 1351717) (lf 1351717)) (node (lf 175926223011888) (lf 9298059828740921819182) (lf 175926223011888) (lf 175926223011888)) (node (lf 1585320401457315920) (lf 138004682096688) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304358953183) (lf 1153049057888632852) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 128104447402121) (lf 1116998268757762112) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502125765) (lf 8265105215404137693238) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911015) (lf 1044953871208480856) (lf 16040911015) (lf 16040911015)) (node (lf 3359007) (lf 1098968476816900132) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3457325) (lf 8560262117887677497380) (lf 1335429)) (node (lf 24741897609229) (lf 1135017070347386952) (lf 24741897609229) (lf 24741897609229)) (node (lf 1925323) (lf 9150548936441364922432) (lf 1925323) (lf 1925323)) (node (lf 1117020816129196200) (lf 140754334695542) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 13490004101) (lf 3539291) (lf 129749620490288) (lf 13490004101)) (node (lf 16308953267) (lf 7379517376979811090472) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854691524) (lf 1071941932593037320) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 16577896691) (lf 639588118269378572) (lf 16577896691) (lf 16577896691))) (node (node (lf 450583) (lf 1008913530189774888) (lf 1098986069003206724) (lf 450583)) (node (lf 2056363) (lf 9298059827641410191404) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 137999715532836) (lf 1810635) (lf 1810635)) (node (lf 66528440295513) (lf 8560172033800502018062) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 6641602578041397330052) (lf 918841538447507508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 112713432342661) (lf 9371765743541136310324) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990887) (lf 2097307) (lf 1990887) (lf 1990887)) (node (lf 1157564759124410560) (lf 1098960780235505686) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 118758396592166) (lf 4630585349)) (node (lf 846771849111306380) (lf 1135019269370642508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121509793800333) (lf 9371909869724328706120) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389500973) (lf 675614716265152520) (lf 8389500973) (lf 8389500973))) (node (node (lf 5167751181) (lf 3244397) (lf 1108019656671526960) (lf 5167751181)) (node (lf 846776247694688404) (lf 9371846801737359360040) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311441748167) (lf 882790748511567884) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712114419) (lf 891789696731316236) (lf 16712114419) (lf 16712114419))) (node (node (lf 5972860937) (lf 918828892922937388) (lf 1153049061244076102) (lf 5972860937)) (node (lf 16980123837) (lf 9372080991117006307372) (lf 16980123837) (lf 16980123837)) (node (lf 794717) (lf 11141341222) (lf 794717) (lf 794717)) (node (lf 9445854497302812360920) (lf 738671705970737172) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 100617059377319) (lf 1144021519816441908) (lf 100617059377319) (lf 100617059377319)) (node (lf 15503909063) (lf 9298077846437966217268) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 140754334285892) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 1153029266813255702) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 1071947978161913894) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 1117015860944044099) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130856783528078) (lf 9372081008709192351820) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298226494919463764140) (lf 882780298319101960) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1171591) (lf 3391869) (lf 15972810832) (lf 1171591)) (node (lf 135801968418967) (lf 6715398563727063498796) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061472918) (lf 891797947900542990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023543) (lf 972854491232206860) (lf 2023543) (lf 2023543))) (node (node (lf 157236471513102) (lf 1144021519279570988) (lf 1153049062452035672) (lf 157236471513102)) (node (lf 12953575599) (lf 9297978763947629002798) (lf 12953575599) (lf 12953575599)) (node (lf 1040479) (lf 107762541953072) (lf 1040479) (lf 1040479)) (node (lf 9445872513900345131228) (lf 135249863294996) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 22542605918217) (lf 1144021519950659638) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120437257) (lf 9371810780636921724982) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986864231) (lf 118757658394704) (lf 7986864231) (lf 7986864231)) (node (lf 3326223) (lf 91270471270436) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13355786375) (lf 3178833) (lf 16509747248) (lf 13355786375)) (node (lf 3288719401) (lf 6420241649148895789096) (lf 3288719401) (lf 3288719401)) (node (lf 16309182611) (lf 85221278351368) (lf 16309182611) (lf 16309182611)) (node (lf 7449976881) (lf 882780299124572168) (lf 7449976881) (lf 7449976881))) (node (node (lf 12013723795) (lf 783718705078321192) (lf 134156257230956) (lf 12013723795)) (node (lf 1007679) (lf 7896026213243641315372) (lf 1007679) (lf 1007679)) (node (lf 123709622509769) (lf 140747421474836) (lf 123709622509769) (lf 123709622509769)) (node (lf 136905775308983) (lf 738668407435853838) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 29139809902597) (lf 1008901980485607470) (lf 29139809902597) (lf 29139809902597)) (node (lf 1597507) (lf 9150503890549486485550) (lf 1597507) (lf 1597507)) (node (lf 141302345474265) (lf 13154607172) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106334) (lf 7231862349700968775702) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1044928033423917192) (lf 1144019869408149568) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119310502125705) (lf 9150593966940080570422) (lf 119310502125705) (lf 119310502125705)) (node (lf 1908841) (lf 1130534362850115672) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 108862657576996) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3457327) (lf 8781695104366632828964) (lf 1335431)) (node (lf 59926672416781) (lf 963882476215304227) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 9371954901322555981888) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449960491) (lf 7969624018563054534664) (lf 7449960491) (lf 7449960491))) (node (node (lf 2885804043) (lf 3440993) (lf 1044953867785797680) (lf 2885804043)) (node (lf 64324987412517) (lf 9371765736944066543656) (lf 64324987412517) (lf 64324987412517)) (node (lf 1098999269451923604) (lf 140754333794312) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880243) (lf 82472767504396) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838921751) (lf 1144021519011135528) (lf 1153040265016705092) (lf 5838921751)) (node (lf 4362575925) (lf 9150503889449974857772) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130511269615927332) (lf 1827019) (lf 1827019)) (node (lf 1693419988264583256) (lf 1071934784022380558) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 8412526040113556504708) (lf 963877534721294388) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758931077) (lf 9150449850652492824628) (lf 13758931077) (lf 13758931077)) (node (lf 1925315) (lf 107762542051396) (lf 1925315) (lf 1925315)) (node (lf 3162371) (lf 10066984982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3473723) (lf 134151559610406) (lf 2483200005)) (node (lf 8707709974640019669132) (lf 1008923970718318659) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 9298276015816687157320) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824868412175078228012) (lf 90169080578056) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 11610988677) (lf 3482023) (lf 118760409858116) (lf 11610988677)) (node (lf 9002857884217955877012) (lf 9298077839840896450600) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881943) (lf 1044920335097200652) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662517) (lf 107761535320076) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056275651919880) (lf 963864889196724268) (lf 1044953867785797712) (lf 1261056275651919880)) (node (lf 1564735) (lf 7527082325669036064814) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 891803996086911014) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 91269397528596) (lf 1040507) (lf 1040507))) (node (node (lf 127005875314855) (lf 918834384642531382) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120453701) (lf 9298122882434240004148) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 972886381565771846) (lf 15638241477) (lf 15638241477)) (node (lf 3178761) (lf 1107967979624726550) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1153049059096592422) (lf 1543577607)) (node (lf 105015105872015) (lf 1135030264486920288) (lf 105015105872015) (lf 105015105872015)) (node (lf 6510223437) (lf 9298276023513268551766) (lf 6510223437) (lf 6510223437)) (node (lf 7449927727) (lf 1044909887320358920) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722761) (lf 3506557) (lf 127557845188696) (lf 9597722761)) (node (lf 135801968320663) (lf 8264925065921484406828) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 1071941932995690510) (lf 66526963769431) (lf 66526963769431)) (node (lf 69827109511223) (lf 1107962482066587660) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 303139) (lf 878301994572759086) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 7896071250339426730030) (lf 17114325167) (lf 17114325167)) (node (lf 1827031) (lf 10402529328) (lf 1827031) (lf 1827031)) (node (lf 9335178535360133824700) (lf 8560172037099036901396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57727112241161) (lf 918839888039215168) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333810761) (lf 9150485880549023481910) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798631) (lf 138004279394384) (lf 7986798631) (lf 7986798631)) (node (lf 3473689) (lf 9002758795676143108132) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11208417415) (lf 3277139) (lf 972885277557686320) (lf 11208417415)) (node (lf 4362477613) (lf 7895981175048344272936) (lf 4362477613) (lf 4362477613)) (node (lf 16443400389) (lf 882790748243132424) (lf 16443400389) (lf 16443400389)) (node (lf 7315726417) (lf 891787498379329544) (lf 7315726417) (lf 7315726417))) (node (node (lf 172051) (lf 864783498371137576) (lf 17181818990) (lf 172051)) (node (lf 1548467) (lf 9371765739143089799212) (lf 1548467) (lf 1548467)) (node (lf 16711950553) (lf 16845553686) (lf 16711950553) (lf 16711950553)) (node (lf 140204310323415) (lf 747675608838094862) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 88255274414891845003001860) (lf 1135002771931029550) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 680003) (lf 9150548926545760272430) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 1269840) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 9408965512754617893054) (lf 8781388851895389683734) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 3154485291) (lf 918844280247222339) (lf 3154485291) (lf 3154485291)) (node (lf 128106595131529) (lf 9372080996614564446262) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807751456828358694338600) (lf 140751984877656) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3227941) (lf 129753378816036) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597579) (lf 3277107) (lf 9076897052742051069988) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 1008918477656555596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 59928551661581) (lf 7896125307828606435400) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 81372987424776) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3539297) (lf 1062977062656868400) (lf 13624270987)) (node (lf 11363716799950764785700) (lf 9150449844055423057960) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 738675560435449868) (lf 48934106488855) (lf 48934106488855)) (node (lf 68727597867123) (lf 90169349013516) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 117657878806662) (lf 878300894926897196) (lf 972886377069412422) (lf 117657878806662)) (node (lf 4094074925) (lf 9150548925446248644652) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1044925283906158628) (lf 2056403) (lf 2056403)) (node (lf 136905775554793) (lf 8707836058382994440206) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 56628003282983) (lf 1008913530995081268) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027664485213765386246) (lf 7896107282434980642868) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8929278100447367282850) (lf 1130522266879852612) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 130851950936086) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 882796791798988838) (lf 10000343173)) (node (lf 26941189349391) (lf 1135024764781297750) (lf 26941189349391) (lf 26941189349391)) (node (lf 13624729743) (lf 9150548943038434689100) (lf 13624729743) (lf 13624729743)) (node (lf 139104127590605) (lf 7231871349203642138632) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828891447050372) (lf 3252619) (lf 13288210502) (lf 918828891447050372)) (node (lf 65424633258007) (lf 9298122875837170237480) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211661586583) (lf 1071941932861472780) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114405) (lf 17181016076) (lf 16712114405) (lf 16712114405))) (node (node (lf 1269899) (lf 1008913530458210348) (lf 1062977062656868432) (lf 1269899)) (node (lf 8523358271) (lf 9297969756748374245422) (lf 8523358271) (lf 8523358271)) (node (lf 2072797) (lf 1130531060959739942) (lf 2072797) (lf 2072797)) (node (lf 2056427) (lf 1098959680723877908) (lf 2056427) (lf 2056427))) (node (node (lf 127005875298439) (lf 1008906378532118582) (lf 127005875298439) (lf 127005875298439)) (node (lf 48933703852103) (lf 9371954894725486215220) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676901) (lf 1062958374113345606) (lf 15906676901) (lf 15906676901)) (node (lf 3178765) (lf 8781623039076013375510) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3293511) (lf 13153894448) (lf 2617368583)) (node (lf 1071961176664260774) (lf 1135043456478969976) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7718232147) (lf 9372063005305799114848) (lf 7718232147) (lf 7718232147)) (node (lf 16040943791) (lf 108860778528776) (lf 16040943791) (lf 16040943791))) (node (node (lf 9530605704) (lf 3408255) (lf 135254426697816) (lf 9530605704)) (node (lf 1107986125593821334) (lf 7379508371979579588652) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901719) (lf 10403086356) (lf 8120901719) (lf 8120901719)) (node (lf 140204444672243) (lf 1153049057351761932) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1351843) (lf 900815593925050414) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702576) (lf 7527172397661583638574) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12986944728738600517712) (lf 127553751547952) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544902398014) (lf 972858889278717972) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 57727649128457) (lf 963875879145463872) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877828) (lf 8265060179407863906358) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 138004682096720) (lf 15638257863) (lf 15638257863)) (node (lf 3440925) (lf 891802890870849572) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1122313) (lf 3424599) (lf 108857020432432) (lf 1122313)) (node (lf 3691421747) (lf 9371720700947792756776) (lf 3691421747) (lf 3691421747)) (node (lf 14832836757) (lf 85221278613512) (lf 14832836757) (lf 14832836757)) (node (lf 1657385143260479568) (lf 972852292208951304) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3556941829) (lf 918826688060915747) (lf 7969885260326791331908) (lf 3556941829)) (node (lf 1564851) (lf 8265006130714777223212) (lf 1564851) (lf 1564851)) (node (lf 778333) (lf 972862741730230294) (lf 778333) (lf 778333)) (node (lf 9372063017957968363734) (lf 972855590743572494) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 125905692598437) (lf 819754099167117364) (lf 125905692598437) (lf 125905692598437)) (node (lf 1728707) (lf 9298167915131978907694) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 15570526312) (lf 942187) (lf 942187)) (node (lf 141304358969569) (lf 8707610882799672016918) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 1044945627757707400) (lf 9150485886046581620800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 136904835899593) (lf 1130534363923857512) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211559) (lf 7305793448880598712356) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244331) (lf 8560181053094384680996) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1117002671837872200) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 9150503900445091135552) (lf 1679563) (lf 1679563)) (node (lf 1117020816129425576) (lf 1130534364192292972) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11342520455) (lf 3440987) (lf 140750776483888) (lf 11342520455)) (node (lf 12148170899) (lf 6715425583125804515368) (lf 12148170899) (lf 12148170899)) (node (lf 14832672917) (lf 1130531058946473992) (lf 14832672917) (lf 14832672917)) (node (lf 7986913395) (lf 8781623031379431981064) (lf 7986913395) (lf 7986913395))) (node (node (lf 188435) (lf 963877533915988008) (lf 972885277557784644) (lf 188435)) (node (lf 1466523) (lf 7896107278036934131756) (lf 1466523) (lf 1466523)) (node (lf 12765696389844770111562) (lf 140754333909014) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2039929) (lf 7305793436785970806798) (lf 2039929) (lf 2039929))) (node (node (lf 125906229502117) (lf 918833285130780707) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 7084369478396991160372) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1876163) (lf 16846274670) (lf 1876163) (lf 1876163)) (node (lf 141304224555201) (lf 972859988790083606) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 872488965) (lf 3359031) (lf 140748628820006) (lf 872488965)) (node (lf 103915460010125) (lf 1117004870861127756) (lf 103915460010125) (lf 103915460010125)) (node (lf 130305886871749) (lf 8265105225299742343240) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 675614714117668872) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 5167489035) (lf 3342691) (lf 1099009158747635760) (lf 5167489035)) (node (lf 134702322573461) (lf 8265042157312772997160) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 137998104920076) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13724918087124272316468) (lf 1153011673955860492) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1543675913) (lf 900814494413422636) (lf 8707836089169320017990) (lf 1543675913)) (node (lf 1024061) (lf 9371954890327439704108) (lf 1024061) (lf 1024061)) (node (lf 1810525) (lf 1107975678689460260) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 82473304375316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88859811084653856798556166) (lf 1144013269854748707) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503794375) (lf 7896125296833490157620) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1107993270875504708) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 882787995705966614) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3522881) (lf 7969885243834116915238) (lf 13221601413)) (node (lf 25841409253391) (lf 1144031961552699459) (lf 25841409253391) (lf 25841409253391)) (node (lf 130856783528134) (lf 9371954907919625748556) (lf 130856783528134) (lf 130856783528134)) (node (lf 1135037413930598572) (lf 9002758780282980319240) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11745222795) (lf 3187075) (lf 14496235600) (lf 11745222795)) (node (lf 11437512784544503480342) (lf 9372062974519473537064) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8191327264458147414166) (lf 85221681004558) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549813) (lf 891789697402585100) (lf 16980549813) (lf 16980549813))) (node (node (lf 157234323701774) (lf 1135014320024813612) (lf 140753461166160) (lf 157234323701774)) (node (lf 8523341871) (lf 7896026214343152943150) (lf 8523341871) (lf 8523341871)) (node (lf 794719) (lf 1269808) (lf 794719) (lf 794719)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8486322024707295297670) (lf 1135014320695902262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259986953) (lf 7896071254737473241142) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1107994370387132486) (lf 7449944167) (lf 7449944167)) (node (lf 3211535) (lf 1153055655092715542) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9597689991) (lf 3391821) (lf 15838576688) (lf 9597689991)) (node (lf 35737416622125) (lf 1144052854756982908) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728659) (lf 738675560167014408) (lf 1728659) (lf 1728659)) (node (lf 1144045712696983726) (lf 130851011411976) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 109964249595939) (lf 135255500439656) (lf 10134659219)) (node (lf 1007677) (lf 9297969755648862617644) (lf 1007677) (lf 1007677)) (node (lf 15101272279) (lf 1071941933398343700) (lf 15101272279) (lf 15101272279)) (node (lf 140204444672183) (lf 675618012652552206) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 29140078370853) (lf 918841538044854318) (lf 29140078370853) (lf 29140078370853)) (node (lf 17248559295) (lf 9371846805035894243374) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401323098192) (lf 138005219033136) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141304358953151) (lf 6125057705276382412822) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 128104447385737) (lf 1135012670153392192) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595147973) (lf 9150548930943806783542) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 1130531064315183192) (lf 16577781959) (lf 16577781959)) (node (lf 3408159) (lf 1107975676205858852) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3506477) (lf 8707836070477622345764) (lf 1597573)) (node (lf 33538393350181) (lf 1144024267454660680) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663115) (lf 9298122889031309770816) (lf 1663115) (lf 1663115)) (node (lf 1117020815994978472) (lf 630578717843881992) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13490266249) (lf 3318163) (lf 130849266335792) (lf 13490266249)) (node (lf 16308920467) (lf 7896026211044618059816) (lf 16308920467) (lf 16308920467)) (node (lf 990910679371776148) (lf 1130534357481406472) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16443662547) (lf 666609713886167052) (lf 16443662547) (lf 16443662547))) (node (node (lf 712727) (lf 1116985077504344104) (lf 140750642348100) (lf 712727)) (node (lf 2056347) (lf 9371846803936382615596) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 11007123492) (lf 2056413) (lf 2056413)) (node (lf 66528306077785) (lf 1153029266276384782) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8412526040113757855906) (lf 963869282075574307) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369576645) (lf 7379562419573154644020) (lf 15369576645) (lf 15369576645)) (node (lf 1892547) (lf 2097403) (lf 1892547) (lf 1892547)) (node (lf 1157564759124213952) (lf 1107967979624464406) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 127554489745446) (lf 1409392645)) (node (lf 1062952877763674276) (lf 1144026466477916236) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130305886822541) (lf 9150593976835685220424) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315497005) (lf 7969669054559328321544) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270128132100) (lf 3285391) (lf 140753998102576) (lf 9887797121270128132100)) (node (lf 1098981675319574692) (lf 7896125290236420390952) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119311441748119) (lf 891797947766325260) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905641320629) (lf 76971183046668) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 153933104447496) (lf 918828887084392492) (lf 1153051260267364422) (lf 153933104447496)) (node (lf 12685058221) (lf 6715425586424339398702) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 11141079078) (lf 8389369933) (lf 8389369933)) (node (lf 1153058410315284696) (lf 90169885884436) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 96218610196615) (lf 864791194952532022) (lf 96218610196615) (lf 96218610196615)) (node (lf 14430036103) (lf 9371864822732938641460) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 108862053679174) (lf 6778560549) (lf 6778560549)) (node (lf 3514795) (lf 1153030366324899862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 3227973) (lf 1098969576328790054) (lf 7231862348606289805445)) (node (lf 91277957943850287122169894) (lf 1117015865977405536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130856783495310) (lf 9150593984532266614870) (lf 130856783495310) (lf 130856783495310)) (node (lf 1135037413527748780) (lf 891787497708060680) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1433743) (lf 3416479) (lf 16375513168) (lf 1433743)) (node (lf 105015642742935) (lf 7084333445201925619756) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 85221681266702) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827109511283) (lf 1044912086343876620) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1288081174635397134) (lf 810743601377476654) (lf 8781713156148537688168) (lf 1288081174635397134)) (node (lf 17114341567) (lf 9371765740242601426990) (lf 17114341567) (lf 17114341567)) (node (lf 15101321431) (lf 138001863180336) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 17181081620) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 57727112241189) (lf 900825483422752832) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333745221) (lf 7527172402059630149686) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449927751) (lf 138003205521488) (lf 7449927751) (lf 7449927751)) (node (lf 3375385) (lf 7231871364596804927524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3211601) (lf 2097200) (lf 10134610055)) (node (lf 4362477615) (lf 7084324435803647606824) (lf 4362477615) (lf 4362477615)) (node (lf 14564352197) (lf 137997836484616) (lf 14564352197) (lf 14564352197)) (node (lf 7449944145) (lf 7969876220142187741192) (lf 7449944145) (lf 7449944145))) (node (node (lf 14161207443) (lf 878297596123529256) (lf 135255768875116) (lf 14161207443)) (node (lf 417835) (lf 8264961094718503436332) (lf 417835) (lf 417835)) (node (lf 136904298930391) (lf 747682760361295894) (lf 136904298930391) (lf 136904298930391)) (node (lf 140204310421719) (lf 90169483231246) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 88253503491431971867082756) (lf 1008913530592428078) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 565315) (lf 9298077843139431333934) (lf 565315) (lf 565315)) (node (lf 15101305049) (lf 16845930564) (lf 15101305049) (lf 15101305049)) (node (lf 9445881521099734106302) (lf 7305649325995941199894) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127554691580040) (lf 1144019866924638272) (lf 127554691580040) (lf 127554691580040)) (node (lf 128106595147913) (lf 9298167919530025418806) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 1098997066737025112) (lf 8121032777) (lf 8121032777)) (node (lf 3522847) (lf 11006509092) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3211569) (lf 9076843009546522525732) (lf 1597575)) (node (lf 59926403915789) (lf 963882476215304259) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 9298276011418640646208) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 7231763262812585050120) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3473761) (lf 1062968266563715120) (lf 9597722763)) (node (lf 64324987412501) (lf 7527136365566029725736) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269854576788) (lf 698136016963354636) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 16309182643) (lf 675616915288408076) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 783720904101576748) (lf 8707908145663846449220) (lf 118209782145171)) (node (lf 4362575917) (lf 9298077842039919706156) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 891802896575283236) (lf 2056415) (lf 2056415)) (node (lf 1693419988264484952) (lf 1098956382189256718) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1368103) (lf 1008905279020367907) (lf 1368103) (lf 1368103)) (node (lf 15369543813) (lf 9298023803242437673012) (lf 15369543813) (lf 15369543813)) (node (lf 1925283) (lf 107760394567748) (lf 1925283) (lf 1925283)) (node (lf 3187075) (lf 118757322850326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3506491) (lf 135251071254566) (lf 4630683653)) (node (lf 1062952877763625100) (lf 1008923977362178134) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 9372062992111659581512) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 9002749773083725561864) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13758472325) (lf 3178869) (lf 127556503011396) (lf 13758472325)) (node (lf 1098981675319459988) (lf 9371864816135868874792) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 135804250415303) (lf 1130531059214909452) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 9395896332) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 153937533648904) (lf 1008900880973791267) (lf 1062968266563715152) (lf 153937533648904)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 91269867634726) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 9932505108) (lf 2072827) (lf 2072827))) (node (node (lf 127004935774343) (lf 963877534855512118) (lf 127004935774343) (lf 127004935774343)) (node (lf 48933166964805) (lf 9371909858729212428340) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638241445) (lf 1130522267014070342) (lf 15638241445) (lf 15638241445)) (node (lf 3211529) (lf 140747555340310) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1153051258119880742) (lf 2617319431)) (node (lf 131404458746023) (lf 1144037461594194016) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223433) (lf 9372062999808240975958) (lf 6510223433) (lf 6510223433)) (node (lf 8523735087) (lf 1098953083654111240) (lf 8523735087) (lf 8523735087))) (node (node (lf 1171597) (lf 3539325) (lf 129756868477016) (lf 1171597)) (node (lf 855784546461073558) (lf 9150368781461153497132) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510288983) (lf 1130534357884059662) (lf 6510288983) (lf 6510288983)) (node (lf 66528440148023) (lf 140746884251660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 319523) (lf 864786796906020910) (lf 319523) (lf 319523)) (node (lf 1144019871287656622) (lf 9150449847353957941294) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 17114587351) (lf 16844980272) (lf 17114587351) (lf 17114587351)) (node (lf 2089087) (lf 891794095449096212) (lf 2089087) (lf 2089087))) (node (node (lf 26940786647049) (lf 918839882200670272) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933703852041) (lf 9298059833138968330294) (lf 48933703852041) (lf 48933703852041)) (node (lf 6912794663) (lf 129752774836304) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 1153012775078117412) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13355901063) (lf 3342675) (lf 1044942872669356080) (lf 13355901063)) (node (lf 4362477609) (lf 8264916056523206393896) (lf 4362477609) (lf 4362477609)) (node (lf 14161584277) (lf 1130511267736879112) (lf 14161584277) (lf 14161584277)) (node (lf 7315726385) (lf 7969885227341442498568) (lf 7315726385) (lf 7315726385))) (node (node (lf 3556941843) (lf 864783491928686632) (lf 135256305746036) (lf 3556941843)) (node (lf 1548459) (lf 7379562415175108132908) (lf 1548459) (lf 1548459)) (node (lf 16711885001) (lf 882790749182656534) (lf 16711885001) (lf 16711885001)) (node (lf 140204310323383) (lf 1153012773601722382) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 88255274414894044026257412) (lf 1135014320159031342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 2056272) (lf 843877) (lf 843877)) (node (lf 141304359002361) (lf 747680004737122326) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 3154468875) (lf 918844288233209928) (lf 3154468875) (lf 3154468875)) (node (lf 128107668906121) (lf 7527172407557188288576) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 1062977065811017832) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 130852890460196) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335443) (lf 3309875) (lf 11140464678) (lf 1335443)) (node (lf 90673421238057828838834188) (lf 1008918473160097859) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947140) (lf 8265060189303468556360) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 7305577260705321746440) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 3162467) (lf 1071984262045827120) (lf 13624500363)) (node (lf 11363716799950764785684) (lf 9298023796645367906344) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254295) (lf 1130493675819008012) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727597867109) (lf 7231862344203410636812) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 117659959222418) (lf 819749701120606252) (lf 1044943972181082182) (lf 117659959222418)) (node (lf 499765) (lf 9298122878036193493036) (lf 499765) (lf 499765)) (node (lf 1728667) (lf 1130531060825522212) (lf 1728667) (lf 1728667)) (node (lf 136905775554777) (lf 1153040261392826382) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 56627600613383) (lf 1116991674574110772) (lf 56627600613383) (lf 56627600613383)) (node (lf 12027736542807803314182) (lf 8265042163909842763828) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1876069) (lf 1044942876092203076) (lf 1876069) (lf 1876069)) (node (lf 3260675) (lf 134150485868566) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 7969876236634862157862) (lf 11074084997)) (node (lf 61026184060971) (lf 1135024762163740739) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681615) (lf 9298122895628379537484) (lf 16040681615) (lf 16040681615)) (node (lf 139104127590573) (lf 7305658325498614562824) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171471) (lf 3375481) (lf 118760544075846) (lf 1171471)) (node (lf 65424633159703) (lf 9371909852132142661672) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 1130534357749841932) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641205941) (lf 882782498147827724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156134677839884) (lf 1116987276527599660) (lf 1071984262045827152) (lf 156134677839884)) (node (lf 4228309039) (lf 9371756733043346669614) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1062940781927301158) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 107762072190996) (lf 2072701) (lf 2072701))) (node (node (lf 6715398561535624495238) (lf 1008913531129298998) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57729796874311) (lf 9372062981116543303732) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547845) (lf 1130533262130511942) (lf 16443547845) (lf 16443547845)) (node (lf 3195149) (lf 1153040261929697302) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3342663) (lf 13288128560) (lf 4764852231)) (node (lf 1071952929991475342) (lf 1135043453861691459) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839151123) (lf 9372081019704308629600) (lf 5839151123) (lf 5839151123)) (node (lf 17114718439) (lf 9127460872) (lf 17114718439) (lf 17114718439))) (node (node (lf 1204243) (lf 3441023) (lf 17181638744) (lf 1204243)) (node (lf 1107989974220062870) (lf 7527082324569524437036) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 66526963769417) (lf 16845537300) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775538391) (lf 1153051256375050252) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1368227) (lf 900815587818102830) (lf 1368227) (lf 1368227)) (node (lf 175926223028284) (lf 7896107279136445759534) (lf 175926223028284) (lf 175926223028284)) (node (lf 12986944728738600517712) (lf 138004279394352) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 14093884496544365527102) (lf 1044916484390387732) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10920940892388331929636) (lf 1008911876090257472) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 99135754491495030974873608) (lf 9150503894947532996662) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638257831) (lf 134150821412944) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 972867685371478052) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2751537159) (lf 3490135) (lf 972886377069330480) (lf 2751537159)) (node (lf 3691405331) (lf 6715398561528040243240) (lf 3691405331) (lf 3691405331)) (node (lf 16443449541) (lf 137997836746760) (lf 16443449541) (lf 16443449541)) (node (lf 1657385143260479536) (lf 1044909887320621064) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 12147925139) (lf 918826693899681832) (lf 8560181070686570725444) (lf 12147925139)) (node (lf 1564843) (lf 9150449846254446313516) (lf 1564843) (lf 1564843)) (node (lf 761939) (lf 1071941933532561430) (lf 761939) (lf 761939)) (node (lf 9372063017957968363702) (lf 140747018207246) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 99517145063557) (lf 864790095440904244) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 9371954891426951331886) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 16846225512) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969537) (lf 8781397859094644441110) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15772000427) (lf 1008916274136809507) (lf 15772000427) (lf 15772000427)) (node (lf 8560262138234951729288) (lf 9298059838636526469184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899561) (lf 1130538761970434152) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227943) (lf 7969876235535350530084) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 1106053) (lf 3375405) (lf 8707755005684329529380) (lf 1106053)) (node (lf 1417261) (lf 1135017068199903304) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9298077853035035983936) (lf 15772262603) (lf 15772262603)) (node (lf 1049465172316979368) (lf 1130537662727225452) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13490004103) (lf 3473755) (lf 118753162035248) (lf 13490004103)) (node (lf 16308936883) (lf 8264952085320225423400) (lf 16308936883) (lf 16308936883)) (node (lf 16443482261) (lf 1062934733338279944) (lf 16443482261) (lf 16443482261)) (node (lf 7852679251) (lf 1153049057083326472) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838659603) (lf 1008898681950502947) (lf 1044942872669454404) (lf 5838659603)) (node (lf 2056371) (lf 8265042159511796252716) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 747687708499165220) (lf 1827037) (lf 1827037)) (node (lf 66528440393833) (lf 882783597659455502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 125905692565637) (lf 918833290969448500) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940561512599404548) (lf 7527091336166825705524) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131)) (node (lf 141303956119745) (lf 1062931982679670806) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409359877) (lf 3408183) (lf 108862791794726) (lf 1409359877)) (node (lf 130304812884133) (lf 1135019267223158860) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501029) (lf 82472499068936) (lf 8389501029) (lf 8389501029))) (node (node (lf 3020005381) (lf 3211625) (lf 1108016358136594480) (lf 3020005381)) (node (lf 103915996881045) (lf 9150485872852442087464) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215052822) (lf 10403020812) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724936103172250566708) (lf 747674507178983436) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 5972877333) (lf 900814488306475052) (lf 1153040265150922822) (lf 5972877333)) (node (lf 12953559221) (lf 9298276000423524368428) (lf 12953559221) (lf 12953559221)) (node (lf 6510321741) (lf 91269867372582) (lf 6510321741) (lf 6510321741)) (node (lf 136905641238745) (lf 675621313334919188) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88859811120682653817520134) (lf 1144013272338382900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490512007) (lf 8265060178308352278580) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 140750642962500) (lf 7315693605) (lf 7315693605)) (node (lf 3416479) (lf 7969876227838769135638) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 972868784883367974) (lf 11074183301)) (node (lf 61026049810447) (lf 1144031966183538774) (lf 61026049810447) (lf 61026049810447)) (node (lf 122059348295822) (lf 9298276018015710412876) (lf 122059348295822) (lf 122059348295822)) (node (lf 1067481769849749676) (lf 1153012773199069192) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1171595) (lf 3219847) (lf 15570108496) (lf 1171595)) (node (lf 100617327796375) (lf 9372080988917983051816) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061571222) (lf 10403037198) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 7969885229540465754124) (lf 16443547829) (lf 16443547829))) (node (node (lf 157236471185422) (lf 1144008874291871788) (lf 140753998102608) (lf 157236471185422)) (node (lf 1040447) (lf 8264961095818015064110) (lf 1040447) (lf 1040447)) (node (lf 8523604055) (lf 1007664) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719085) (lf 129752305074196) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1384489) (lf 1144014371850010678) (lf 1384489) (lf 1384489)) (node (lf 48933703852101) (lf 8265006136212335362102) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274567) (lf 140750777180230) (lf 7047274567) (lf 7047274567)) (node (lf 3244303) (lf 1153056754604359702) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134560903) (lf 3457357) (lf 15972810800) (lf 10134560903)) (node (lf 3288719405) (lf 1144052852273938499) (lf 3288719405) (lf 3288719405)) (node (lf 16309215443) (lf 747682759421771784) (lf 16309215443) (lf 16309215443)) (node (lf 7449976937) (lf 17180983304) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 774711505823563816) (lf 17181769832) (lf 12013707411)) (node (lf 516147) (lf 9371756731943835041836) (lf 516147) (lf 516147)) (node (lf 14564384969) (lf 1130537656821645332) (lf 14564384969) (lf 14564384969)) (node (lf 136905775440087) (lf 8781325797102559870990) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 24741763391493) (lf 963877534318641198) (lf 24741763391493) (lf 24741763391493)) (node (lf 17248559293) (lf 7896125293534955274286) (lf 17248559293) (lf 17248559293)) (node (lf 15101321433) (lf 17181138992) (lf 15101321433) (lf 15101321433)) (node (lf 141304358887647) (lf 738672805482364950) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 92919873962120) (lf 1135012667535679552) (lf 92919873962120) (lf 92919873962120)) (node (lf 110514274869385) (lf 9298122883533751631926) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781927) (lf 1130533263338471512) (lf 16577781927) (lf 16577781927)) (node (lf 3440927) (lf 140748494602276) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3359023) (lf 9076770951952484466724) (lf 1138823)) (node (lf 26941055082509) (lf 1144024264971190339) (lf 26941055082509) (lf 26941055082509)) (node (lf 15772246155) (lf 9371909865326282195008) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 76974940848136) (lf 1925227) (lf 1925227))) (node (node (lf 900812293645844612) (lf 3375457) (lf 134148203872304) (lf 900812293645844612)) (node (lf 8929043885775664726162) (lf 8264961092519480180776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269854691476) (lf 1098963530357309448) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16443662515) (lf 81373255860236) (lf 16443662515) (lf 16443662515))) (node (node (lf 5838921751) (lf 1134999476013858856) (lf 8560262135479863541828) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 7896125292435443646508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 16845668388) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466164312) (lf 891790796914212878) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412490009117514285188) (lf 963869287243235380) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490495621) (lf 7527136372163099492404) (lf 13490495621) (lf 13490495621)) (node (lf 1892515) (lf 891820488761327684) (lf 1892515) (lf 1892515)) (node (lf 1157564758855778496) (lf 140747555078166) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 129753513033766) (lf 2483134469)) (node (lf 1062944631225090188) (lf 1144026463994478659) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472097464516) (lf 9298167929425630068808) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 8559964864919107715080) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11610988683) (lf 3408241) (lf 108864805060676) (lf 11610988683)) (node (lf 1098981675319574676) (lf 8265060171711282511912) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 122610110881991) (lf 85221547048972) (lf 122610110881991) (lf 122610110881991)) (node (lf 16980549875) (lf 972854491231944716) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056275651919880) (lf 918841537910636588) (lf 1153052359779008582) (lf 1261056275651919880)) (node (lf 16980091061) (lf 7084360467899201519662) (lf 16980091061) (lf 16980091061)) (node (lf 761933) (lf 16845684774) (lf 761933) (lf 761933)) (node (lf 1121531563521933528) (lf 7305649324896429572116) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 127005338443943) (lf 900819991971561526) (lf 127005338443943) (lf 127005338443943)) (node (lf 8486466154191170060422) (lf 8265105214304626065460) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 108859906195526) (lf 15906709733) (lf 15906709733)) (node (lf 3547567) (lf 972859988790345750) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3260741) (lf 1107976775717748774) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1135030262339436640) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770662473870) (lf 9298167937122211463254) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1957999) (lf 74772159791112) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3441021) (lf 16509747280) (lf 11745222795)) (node (lf 135802505322663) (lf 7379481350381815316524) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 972862741193359374) (lf 1777753) (lf 1777753)) (node (lf 69827109511271) (lf 1062926485121794060) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1843393) (lf 819750793317302307) (lf 1153051262549065832) (lf 1843393)) (node (lf 12819292335) (lf 7379562416274619760686) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 108862053597232) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 7305793440084505690132) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 26940786663433) (lf 900827140743299136) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166948361) (lf 7896107283534492270646) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927719) (lf 127553751547984) (lf 7449927719) (lf 7449927719)) (node (lf 3408153) (lf 7305658340891777351716) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3244369) (lf 891820483057057840) (lf 11208351879)) (node (lf 35737416605737) (lf 7379472340983537303592) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443449555) (lf 10402988040) (lf 16443449555) (lf 16443449555)) (node (lf 7449944113) (lf 8560172030501967134728) (lf 7449944113) (lf 7449944113))) (node (node (lf 7748434236364146507923) (lf 810740302842593320) (lf 17181802604) (lf 7748434236364146507923)) (node (lf 11585104751533025017898) (lf 9150404810258172526636) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 136903762043081) (lf 10403102742) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204310421687) (lf 7305649321597894688782) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044227608610) (lf 1116988376039227438) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 581699) (lf 9371864819434403758126) (lf 581699) (lf 581699)) (node (lf 17248821469) (lf 13288824902) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099733975230) (lf 8560027923010472411158) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127554691563656) (lf 1144021520621748288) (lf 127554691563656) (lf 127554691563656)) (node (lf 128107668906181) (lf 9371954895824997842998) (lf 128107668906181) (lf 128107668906181)) (node (lf 8121032745) (lf 1108004265991782488) (lf 8121032745) (lf 8121032745)) (node (lf 3178789) (lf 118758262374436) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204363) (lf 3244337) (lf 1153049058962374692) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 963882483530252364) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 9372062987713613070400) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 6124985639985762959368) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3490145) (lf 1108004263508508720) (lf 11476770955)) (node (lf 64324987297813) (lf 7896071247040891846696) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 698139315498287116) (lf 1761367) (lf 1761367)) (node (lf 9224480056519836713138) (lf 6125057699778824273932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782145159) (lf 878297596391964716) (lf 8781695121958818873412) (lf 118209782145159)) (node (lf 532541) (lf 9371864818334892130348) (lf 532541) (lf 532541)) (node (lf 1826971) (lf 1130512369127571492) (lf 1826971) (lf 1826971)) (node (lf 1693419988130267224) (lf 140747018469390) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 30239724216359) (lf 1008905283517022260) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412634141899923931268) (lf 9371810779537410097204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 138001863278660) (lf 1990851) (lf 1990851)) (node (lf 3195139) (lf 127553416003606) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3522875) (lf 17181229094) (lf 4630814725)) (node (lf 1433647) (lf 1117010366271782998) (lf 1433647) (lf 1433647)) (node (lf 1062970472097415308) (lf 9372081006510169096264) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127639725) (lf 747672308155727880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13758734477) (lf 3277173) (lf 129755526299716) (lf 13758734477)) (node (lf 1499191) (lf 8265105207707556298792) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1062934733606715404) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 118756651761676) (lf 16980582645) (lf 16980582645))) (node (node (lf 153937533632520) (lf 1008900885470511148) (lf 1071975465952673872) (lf 153937533632520)) (node (lf 4362592303) (lf 8264952088618760306734) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 972868789379727398) (lf 16980386013) (lf 16980386013)) (node (lf 2089211) (lf 972858889278455828) (lf 2089211) (lf 2089211))) (node (node (lf 100617059360903) (lf 1008906378532012067) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259987013) (lf 9150593965840568942644) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443613413) (lf 1044943975603830854) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 8560262110191096102934) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 1153052357631524902) (lf 4764803079)) (node (lf 131403384938639) (lf 1144037459110920259) (lf 131403384938639) (lf 131403384938639)) (node (lf 1513262256791060552) (lf 9372081014206750490710) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718443) (lf 140746615554056) (lf 17114718443) (lf 17114718443))) (node (node (lf 1171593) (lf 3359103) (lf 130856380121176) (lf 1171593)) (node (lf 1107989974220161190) (lf 9297942734051098345516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882121) (lf 738675560972320788) (lf 66526426882121) (lf 66526426882121)) (node (lf 69826975260727) (lf 8560262104693537964044) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 352291) (lf 864786790463569966) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 2089183) (lf 118757658394672) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902529118) (lf 8560181044298291658772) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727649128485) (lf 918841539252813888) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 9371846809433940754486) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 138004547862608) (lf 16040927463) (lf 16040927463)) (node (lf 3375389) (lf 11006246948) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 1062957271447273520) (lf 13356032135)) (node (lf 11215908654132681343016) (lf 9150359772062875484200) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16443400341) (lf 891797947497889800) (lf 16443400341) (lf 16443400341)) (node (lf 7315529777) (lf 8560181037701221892104) (lf 7315529777) (lf 7315529777))) (node (node (lf 172037) (lf 900812295390167080) (lf 17181868148) (lf 172037)) (node (lf 1548443) (lf 7527136367765052981292) (lf 1548443) (lf 1548443)) (node (lf 136904298930377) (lf 891797948437413910) (lf 136904298930377) (lf 136904298930377)) (node (lf 140204310192311) (lf 882783596853985294) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 99517413531813) (lf 1144009973803499566) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630403) (lf 9371909855430677545006) (lf 1630403) (lf 1630403)) (node (lf 942181) (lf 14496784472) (lf 942181) (lf 942181)) (node (lf 141304359002337) (lf 91269531746326) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 90068884478223274941366282) (lf 963880282359513160) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296258756) (lf 7896107289032050409536) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835915945) (lf 1130533264412213352) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 135250937036836) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 91264834207782) (lf 1597587)) (node (lf 90673421238059478307602444) (lf 1008918479804039244) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 9150503904843137646664) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 666607517010395144) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 140753058463792) (lf 7453250302387237781643)) (node (lf 11363716799950764670996) (lf 9371810772940340330536) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426780905495) (lf 747682759690207244) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867061) (lf 7305649320498383061004) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963870385950048390) (lf 864785697394393132) (lf 1062958370958999622) (lf 963870385950048390)) (node (lf 8389107765) (lf 9371909854331165917228) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1062939682415673380) (lf 2056395) (lf 2056395)) (node (lf 141303956300009) (lf 1153049057485979662) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 30239724199943) (lf 1116991671687995444) (lf 30239724199943) (lf 30239724199943)) (node (lf 98531217821732469624815622) (lf 9150485879449511854132) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 1130531062973005892) (lf 7047258181) (lf 7047258181)) (node (lf 3293443) (lf 135249997512726) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 8560172046994641551398) (lf 13221568645)) (node (lf 26941189316623) (lf 1135024766928781398) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040845511) (lf 9371909871923351961676) (lf 16040845511) (lf 16040845511)) (node (lf 130307497500845) (lf 747672310303211528) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3154239499) (lf 3424633) (lf 127556637229126) (lf 3154239499)) (node (lf 11437260579116744491030) (lf 9150593959243499175976) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122609976533143) (lf 1098963530625744908) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712114357) (lf 7969876222341210996748) (lf 16712114357) (lf 16712114357))) (node (node (lf 156136825323532) (lf 1116987273641484332) (lf 140753058463824) (lf 156136825323532)) (node (lf 516151) (lf 7084369475098456277038) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130533259983028262) (lf 1826911) (lf 1826911)) (node (lf 14020088513050675347548) (lf 108861583835156) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8486322024707362447522) (lf 1116992774085738550) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547813) (lf 1071965573368102982) (lf 16443547813) (lf 16443547813)) (node (lf 3244301) (lf 1153049058022850582) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3408201) (lf 655408) (lf 2617434119)) (node (lf 1071961176664260750) (lf 1135043458626453624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 9372081032898448162936) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 140203773452463) (lf 118756383326216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1543675923) (lf 3473791) (lf 129757942218856) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 7896017206044386557996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288969) (lf 882790749048438804) (lf 6510288969) (lf 6510288969)) (node (lf 136905775538359) (lf 81373390077966) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702576) (lf 8265042160611307880494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1585320401457348696) (lf 129752774836272) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 115457101795695841518534718) (lf 140747421122580) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 92919941079177) (lf 1008913531800387648) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 9298077847537477845046) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577847527) (lf 17181139024) (lf 16577847527) (lf 16577847527)) (node (lf 3490077) (lf 1044925280483147812) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4899020807) (lf 3539287) (lf 1044943972181000240) (lf 4899020807)) (node (lf 7717969971) (lf 7379481348182792060968) (lf 7717969971) (lf 7717969971)) (node (lf 14564237461) (lf 972862740790706184) (lf 14564237461) (lf 14564237461)) (node (lf 1657385143260282928) (lf 140746615816200) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12147925125) (lf 918826688061136936) (lf 8707755023276515573828) (lf 12147925125)) (node (lf 1564827) (lf 9298023798844391161900) (lf 1564827) (lf 1564827)) (node (lf 1007709) (lf 1130538756467507222) (lf 1007709) (lf 1007709)) (node (lf 9372063017957968232630) (lf 9530114062) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 125906229469349) (lf 864790088998453300) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940561512800755778) (lf 9298276001523035996206) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581)) (node (lf 141304358772929) (lf 1153012774138593302) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745452171) (lf 1008916274136809539) (lf 11745452171) (lf 11745452171)) (node (lf 1044953874296258696) (lf 9371846814931498893376) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 128108474212521) (lf 140753058881640) (lf 128108474212521) (lf 128108474212521)) (node (lf 3309863) (lf 8560172045895129923620) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1204357) (lf 3391789) (lf 1153030367264423972) (lf 1204357)) (node (lf 26941055131685) (lf 1135017065582231619) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 1130538762373087342) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11342520453) (lf 3490139) (lf 127550328799280) (lf 11342520453)) (node (lf 12282388627) (lf 9297969753449839362088) (lf 12282388627) (lf 12282388627)) (node (lf 16443285653) (lf 1130533257969762312) (lf 16443285653) (lf 16443285653)) (node (lf 7986896979) (lf 1153056753664835592) (lf 7986896979) (lf 7986896979))) (node (node (lf 188423) (lf 1008898686447255592) (lf 1062957271447371844) (lf 188423)) (node (lf 1400987) (lf 9150485875051465343020) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 90170355744804) (lf 1810643) (lf 1810643)) (node (lf 66528440393817) (lf 7969876223440722624526) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 125906229436549) (lf 918833285130903604) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758963909) (lf 8264961099116549947444) (lf 13758963909) (lf 13758963909)) (node (lf 1925351) (lf 16846340214) (lf 1925351) (lf 1925351)) (node (lf 1157564759124410592) (lf 1071939182068629526) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 2483101701) (lf 3424567) (lf 11140726822) (lf 2483101701)) (node (lf 130303739076749) (lf 1135019264605519939) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629957) (lf 9298122893429356281928) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501005) (lf 7305586267904576503816) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167489029) (lf 3309929) (lf 140753461166128) (lf 5167489029)) (node (lf 134702322458773) (lf 9298059825442386935848) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 16845471756) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028083) (lf 9395634188) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5972877321) (lf 900827139401121836) (lf 8707908146763358076998) (lf 5972877321)) (node (lf 12953559213) (lf 9372062976718496792620) (lf 12953559213) (lf 12953559213)) (node (lf 8389402717) (lf 137999849750566) (lf 8389402717) (lf 8389402717)) (node (lf 141303956185305) (lf 7969669061156398088212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88859811120685952352403462) (lf 1144013269854871604) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 9150503893848021368884) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 140750642700356) (lf 7852564549) (lf 7852564549)) (node (lf 3449251) (lf 8560172038198548529174) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 1044926379995037734) (lf 13221666949)) (node (lf 61026049777679) (lf 1117015863829921888) (lf 61026049777679) (lf 61026049777679)) (node (lf 130855441318030) (lf 9372062994310682837068) (lf 130855441318030) (lf 130855441318030)) (node (lf 1135037413930401964) (lf 9127198728) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 11745222791) (lf 3375485) (lf 15838576720) (lf 11745222791)) (node (lf 135801968418983) (lf 6641611587432091074604) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076770979996205891734) (lf 882790748645785614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9298276040563618513076) (lf 8707754992490189996044) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 157236471513110) (lf 1144008871808360492) (lf 8707908156658962727000) (lf 157236471513110)) (node (lf 12953575607) (lf 9150404811357684154414) (lf 12953575607) (lf 12953575607)) (node (lf 778327) (lf 2056240) (lf 778327) (lf 778327)) (node (lf 141304224653501) (lf 130851816718356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 26940786663461) (lf 1144014369366499382) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 9298023804341949300790) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274535) (lf 140754334302278) (lf 7047274535) (lf 7047274535)) (node (lf 3293455) (lf 747687701318516772) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208302727) (lf 3490125) (lf 16375513136) (lf 11208302727)) (node (lf 35737416622121) (lf 1144052856904466556) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 1130494775062216712) (lf 14430134419) (lf 14430134419)) (node (lf 7449976913) (lf 7305793433487435923464) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161191059) (lf 878296496611885096) (lf 130857722298476) (lf 14161191059)) (node (lf 516139) (lf 7527091331768779194412) (lf 516139) (lf 516139)) (node (lf 16711885015) (lf 1107970730417373204) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 6125057700878335901710) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 55528357437477) (lf 1008901984982138926) (lf 55528357437477) (lf 55528357437477)) (node (lf 140750441922748) (lf 8265060175009817395246) (lf 140750441922748) (lf 140750441922748)) (node (lf 17248821471) (lf 17181925424) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887615) (lf 90170020102166) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127554691580068) (lf 1135014321366990912) (lf 127554691580068) (lf 127554691580068)) (node (lf 128107668906183) (lf 9371909859828724056118) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 1071975468972752984) (lf 15503777959) (lf 15503777959)) (node (lf 3473695) (lf 107763145932836) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3408175) (lf 8707908128071660404772) (lf 1204359)) (node (lf 59926672416805) (lf 1144024269602144328) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 9298167925027583557696) (lf 1679437) (lf 1679437)) (node (lf 7449976939) (lf 630578719991365640) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 3408225) (lf 17180524592) (lf 1006739467)) (node (lf 1482805) (lf 9150404808059149271080) (lf 1482805) (lf 1482805)) (node (lf 1098997070428668052) (lf 140747891343368) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16577880275) (lf 6051207673089068548108) (lf 16577880275) (lf 16577880275))) (node (node (lf 47832446984211) (lf 1144006675268616232) (lf 8707836088069808390212) (lf 47832446984211)) (node (lf 1548349) (lf 8265060173910305767468) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 882795697320525860) (lf 1827027) (lf 1827027)) (node (lf 1693419988264583272) (lf 972855590743834638) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8412526037914533249156) (lf 963869282075697204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369609413) (lf 7896071253637961613364) (lf 15369609413) (lf 15369609413)) (node (lf 1990891) (lf 1130512371275055172) (lf 1990891) (lf 1990891)) (node (lf 1157563659344150720) (lf 108861718052886) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630618117) (lf 3440955) (lf 130853024677926) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1144026468625399884) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 990904631520952460) (lf 9371954905720602493000) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792233005) (lf 1153003977105915912) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758472331) (lf 3457393) (lf 13153992772) (lf 13758472331)) (node (lf 1098977826827436180) (lf 9150503887250951602216) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804653084887) (lf 972862741059141644) (lf 135804653084887) (lf 135804653084887)) (node (lf 139104664576181) (lf 140746883989516) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 153937533648916) (lf 963864884028997667) (lf 1153056757825585222) (lf 153937533648916)) (node (lf 16980091053) (lf 7379508373079091216430) (lf 16980091053) (lf 16980091053)) (node (lf 1024093) (lf 882796796832153638) (lf 1024093) (lf 1024093)) (node (lf 1024123) (lf 8560027921910960783380) (lf 1024123) (lf 1024123))) (node (node (lf 100616656707719) (lf 918834384642424867) (lf 100616656707719) (lf 100616656707719)) (node (lf 1646665) (lf 9150548929844295155764) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 138001997496390) (lf 16443580645) (lf 16443580645)) (node (lf 3383707) (lf 1044917583902015510) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 140748629082150) (lf 1006706695)) (node (lf 131403384971431) (lf 1135030259721961539) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448841) (lf 9371954913417183887446) (lf 5436448841) (lf 5436448841)) (node (lf 7449960495) (lf 972852292208689160) (lf 7449960495) (lf 7449960495))) (node (node (lf 11745222791) (lf 3473789) (lf 2097232) (lf 11745222791)) (node (lf 135802505322647) (lf 7527055302971760164908) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348809) (lf 1044920335231418382) (lf 53332287348809) (lf 53332287348809)) (node (lf 69827109511255) (lf 1098955282677628940) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1835200) (lf 819750800632234030) (lf 9076897093423981297774) (lf 1835200)) (node (lf 17114325175) (lf 7527136368864564609070) (lf 17114325175) (lf 17114325175)) (node (lf 17114603743) (lf 138001997414448) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 882786896194338836) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 57727649128487) (lf 918839882200645667) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259970569) (lf 8265042165009354391606) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986798663) (lf 127551604064336) (lf 7986798663) (lf 7986798663)) (node (lf 3424537) (lf 8560036937906308562980) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3342673) (lf 107757508788272) (lf 13355835527)) (node (lf 3288703017) (lf 7527046293573482151976) (lf 3288703017) (lf 3288703017)) (node (lf 14564352149) (lf 16845438984) (lf 14564352149) (lf 14564352149)) (node (lf 7449747505) (lf 1153029265873731592) (lf 7449747505) (lf 7449747505))) (node (node (lf 1220629) (lf 819747502097350696) (lf 134156391448686) (lf 1220629)) (node (lf 1564861) (lf 9297978762848117375020) (lf 1564861) (lf 1564861)) (node (lf 15101272265) (lf 10067337238) (lf 15101272265) (lf 15101272265)) (node (lf 135805995245751) (lf 8560027918612425900046) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 88255274378863047984037892) (lf 1135002774548742190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 614467) (lf 8265105211006091182126) (lf 614467) (lf 614467)) (node (lf 17248821465) (lf 16845946950) (lf 17248821465) (lf 17248821465)) (node (lf 9445881521099197104318) (lf 8707601875600417259542) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1400875) (lf 918844280247222307) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9372062982216054931510) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047028777) (lf 1130538760896692312) (lf 7047028777) (lf 7047028777)) (node (lf 3195173) (lf 127554355527716) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335435) (lf 3195187) (lf 1153051257985663012) (lf 1335435)) (node (lf 90673421184014633310388236) (lf 1008918473160097827) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162573) (lf 9372081002112122585152) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3514795) (lf 140751984590896) (lf 13624254603)) (node (lf 11363464594523139899412) (lf 8265006128515753967656) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254343) (lf 698140415009931276) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007157) (lf 738667307924226060) (lf 2007157) (lf 2007157))) (node (node (lf 100065692762246) (lf 810742501865848876) (lf 1153049061109858372) (lf 100065692762246)) (node (lf 8389140541) (lf 8265105209906579554348) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 972867689868099620) (lf 1728715) (lf 1728715)) (node (lf 141303956300021) (lf 8560262105793049591822) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 25841275035655) (lf 1008905279020490804) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630279) (lf 7527172400960118521908) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 972885282054144068) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 129752439291926) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 7305793449980110340134) (lf 9463472261)) (node (lf 26941189349415) (lf 1117010363385823299) (lf 26941189349415) (lf 26941189349415)) (node (lf 16040681671) (lf 8265105227498765598796) (lf 16040681671) (lf 16040681671)) (node (lf 130307900154029) (lf 91268592222216) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112711552835717) (lf 3309941) (lf 17181474884) (lf 112711552835717)) (node (lf 65424633258023) (lf 9150548923247225389096) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 1130533258238197772) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104933028021) (lf 129751768203276) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 1008900880973979692) (lf 140751984590928) (lf 1269907)) (node (lf 532543) (lf 9150395804158429397038) (lf 532543) (lf 532543)) (node (lf 1810637) (lf 1044926383417786406) (lf 1810637) (lf 1810637)) (node (lf 2056435) (lf 1062930883168043028) (lf 2056435) (lf 2056435))) (node (node (lf 127005875364007) (lf 1008906383028650038) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676933) (lf 1130531063107223622) (lf 15906676933) (lf 15906676933)) (node (lf 3326217) (lf 8707836062781040951318) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543626759) (lf 3227975) (lf 9076897053841562697766) (lf 1543626759)) (node (lf 855780147877691534) (lf 1144037463741677664) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1728595) (lf 9298276029010826690656) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 107761266884616) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1155209) (lf 3383707) (lf 134154915053656) (lf 1155209)) (node (lf 1107989974220161174) (lf 9371729710346070769708) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973401673) (lf 747682760227078164) (lf 5973401673) (lf 5973401673)) (node (lf 69826975031351) (lf 8707836057283482812428) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 417827) (lf 878307492130979886) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 9371810776238875213870) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 138003205521456) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 1153030366190682132) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 57727112224777) (lf 963875884313002048) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745161) (lf 7896125297933001785398) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577798375) (lf 130852286480464) (lf 16577798375) (lf 16577798375)) (node (lf 3391773) (lf 882795691481890852) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7305658333200028598407) (lf 3408215) (lf 140750642249776) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9297933724652820332584) (lf 1466419) (lf 1466419)) (node (lf 16443482329) (lf 1130512367248523272) (lf 16443482329) (lf 16443482329)) (node (lf 7047094321) (lf 1153030365385375752) (lf 7047094321) (lf 7047094321))) (node (node (lf 434197) (lf 900827139132686376) (lf 891820483728162884) (lf 434197)) (node (lf 2056381) (lf 7896071249239915102252) (lf 2056381) (lf 2056381)) (node (lf 1117015867454570696) (lf 85222218137622) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 135805189939383) (lf 78070694674446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 95119098552453) (lf 1144021519413788718) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663171) (lf 9150593962542034059310) (lf 1663171) (lf 1663171)) (node (lf 843811) (lf 16846094424) (lf 843811) (lf 843811)) (node (lf 141304359002305) (lf 7305658333195195957270) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 128108608430249) (lf 1071984265065775208) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162407) (lf 17181212708) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 7158066364012550996100) (lf 3391797) (lf 1098969576328527910) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 1117004865827602467) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9298077857433082495048) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 8559955857719852957704) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3260771) (lf 1071986461069115440) (lf 1155085)) (node (lf 99517816152213) (lf 7527172394363048755240) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215151174) (lf 1130494775330652172) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13724936103172250681444) (lf 7969732107153134878732) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 117659959222406) (lf 864785690951942188) (lf 140750776565830) (lf 117659959222406)) (node (lf 499757) (lf 9150593961442522431532) (lf 499757) (lf 499757)) (node (lf 1663131) (lf 1130533259848810532) (lf 1663131) (lf 1663131)) (node (lf 141303956299993) (lf 1153052356020912142) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 56628540203047) (lf 1135006073083625524) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 9298059832039456702516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1062957274601717828) (lf 7047258149) (lf 7047258149)) (node (lf 3318163) (lf 17181098006) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10000375941) (lf 3473729) (lf 1153029267886997542) (lf 10000375941)) (node (lf 61026184060967) (lf 1144031961552699427) (lf 61026184060967) (lf 61026184060967)) (node (lf 14966907023) (lf 9150593979034708475980) (lf 14966907023) (lf 14966907023)) (node (lf 139104127393965) (lf 7969741112153366380552) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3154239495) (lf 3449251) (lf 130855172161606) (lf 3154239495)) (node (lf 11437512784544503578646) (lf 9298167911833444024360) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980549861) (lf 8560172032700990390284) (lf 16980549861) (lf 16980549861))) (node (node (lf 156136825651220) (lf 1135001675037114412) (lf 1071986461069115472) (lf 156136825651220)) (node (lf 8523341879) (lf 7379517380278345973806) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 1071947981182058534) (lf 6510338135) (lf 6510338135)) (node (lf 14020088513050675216444) (lf 9932767252) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8486285992611741450374) (lf 1135007172595253302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57730333745223) (lf 7379562420672666271798) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369543845) (lf 1130534361642156102) (lf 15369543845) (lf 15369543845)) (node (lf 3293453) (lf 1153051257046138902) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3424585) (lf 14496235568) (lf 4764917767)) (node (lf 1071961176664227982) (lf 1144050655733727352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761491) (lf 698134917183275016) (lf 1761491) (lf 1761491)) (node (lf 16040911023) (lf 127552476479496) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570207763) (lf 3506559) (lf 130857453863016) (lf 5570207763)) (node (lf 516157) (lf 8264952087519248678956) (lf 516157) (lf 516157)) (node (lf 8120967257) (lf 85222083919892) (lf 8120967257) (lf 8120967257)) (node (lf 140204444672231) (lf 6051207674188580175886) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1466531) (lf 918829992434565166) (lf 1466531) (lf 1466531)) (node (lf 175926223028272) (lf 9150485876150976970798) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 138004547862576) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304358953199) (lf 8560262109091584475156) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 128104447402149) (lf 1116998271643877440) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135754527527676485861384) (lf 9371864823832450269238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040911047) (lf 17181925456) (lf 16040911047) (lf 16040911047)) (node (lf 3522845) (lf 1071946878650023972) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4899282953) (lf 3359067) (lf 1062958370958917680) (lf 4899282953)) (node (lf 92487031301390908245950482) (lf 8264925063722461151272) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443449493) (lf 1130522262853320712) (lf 16443449493) (lf 16443449493)) (node (lf 1657385142991847472) (lf 8560262102494514708488) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 98966046916740) (lf 918841537642201128) (lf 8781541999571487998020) (lf 98966046916740)) (node (lf 2056383) (lf 9371810775139363586092) (lf 2056383) (lf 2056383)) (node (lf 1007711) (lf 140747891458070) (lf 1007711) (lf 1007711)) (node (lf 9150697582724241866934) (lf 134149948997646) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 125905424130181) (lf 900818892459933748) (lf 125905424130181) (lf 125905424130181)) (node (lf 11953832472922519257092) (lf 9372062977818008420398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349)) (node (lf 141304224751841) (lf 10066722838) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15772016811) (lf 1008916280780783688) (lf 15772016811) (lf 15772016811)) (node (lf 1044953874296242312) (lf 7896125303430559924288) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 136904835670185) (lf 140754334580840) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326247) (lf 9076680879959936892964) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p39355 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2124462806125754b5e1798256a57b0fc495e52cd86e6010c96652d588061122946c5d906ea0f9c94652d38b16163400f52a1a5422162968c56f07ed4b3e1ba85ad00860f8c966c42b072910a621484250a414ade2d892b6a597154429052c98aca13da1c1c36b070548061ba85d707ce4802963c5cb07354b1636c8598a587015495352c18aaa1dc2163c2c7059a0c3295fc573247d213e1f186048383056c0e0479f8f3e213a95ec5b10c0d4aee42a9252a573005405c52b787c6180295ac5d3247d4ace25e8520a5631f5c3f152af83fe0c32920d24110914ab601484c8834b054c2e882bb03494aae0a985d303494aa611e81a2a54f0db42e7849707394a9622f84caa54746fc42a52a191161ff294fc51108594a762ee875f24ba12c62c78662895712c42558520a53708fc0d144c986d6169c1c1439986da0e62263c4c70a1e132294cc45f09894a5e34485bb0b314a1e15d9286a52b222c3da529380ca023216dc5e300d20eb216cc2d905f20b6a943c153250d4a4601d806901194a3e3fd87c591721f12946c4b507594a2e0038005022d4a260028118a50f171c02e81a4a50b1b84371811a856705ec07e82af85660bc415752838e6215041a287592503457c0a351cf8aa20e8426051bd80ea46f208fc351239d046e08f800f023549fe0ac8041031149f619b8543242949ee20184448c97038c07f46478c9615fc3235279919e202645888088be317142f852778b7e064293ac4730a4149ce34486c6a4e31a242dd86c6a4df0d34169526d8b2e007a935c0e3023149a62be92678afe198a8b6c24d0e6245b2429c5b7234d1c064618853073505be0a8802d042605ba37ec6fd0b121c02332d08921161994843523585da48d4463526582b6070e2f281c2a4c70d248ea526191c220d617688451069497e15f88db104f22fc413525d8bba1d7c37d47678ece0d24331525b88c21a5292cc15d03f2007a92bc75f0cc548fe02a923ea48b05442d4802700aa491292ac0110b31494e2e9839b86da0e6a879d0f30e164362928c36d00c20e7245ac8ab1169493e140830ca49b1c1c868524b82b617842cc52498fee1ec2923c54d088949160b7924381021fbe3f79241918a1eca40ac8b9102921a69178868a47f0db41cd808110a6230c3d8523d87aa0eec63b523b83ee095a91cc3ed0c0148de2ea8602a46b235c415523382a246cc0b948c9866a0d623d2c8c90f4a48c6447855c917b0c541ad47a78f4e22f21c0c36b070148be4618852a45b143428f842ea45705440b7473d8e5e1cf2914c36b0b3a0f1c1c052278f7a1fc2912c59d079617c2911c6c30e99485690a855ca44314dc1c3842ea43f1cd42a986f50ed9487619e8109028d47ce19a91f2a4371afc3568598a4330c843178740a42f157c90ac35d112a225c420521386961dba908c4a3241f46d43f2474f8a761d3a3cbc7330e9a1d3c34485b50b311e5600187970f29483639a86d90eda143c34a520b8abe1d6c904c8d511191f3e45f87cea40f0d443b852058b66077c30252038b3e05ba900c4b3075947fe23884810a4147f62d78602a3f70a2418651f98a6e10c28fbc6bd0e5947d614082d4a3e70c5c1ae50cda186431438490cca3e3005408c47718e6a1dc2669c37302b2012400f48b78a6e14823cfc79f116d33466698cd10a4147be2df8049072947b6445884ea36f23143f747f581ca0c323d1c7a30fe9027609c809ca35746ac1c147e1a36e1f828f5c53323d3100c21751e78a5e14a45904121802a04828ebd1d70fc14796326825c8f5f1f843d791e3911a157a8f0c735038617842f28770a3bf17940e051dd82b6070a8edc0e9022d47660718116a3af235c44651d583ee09728e9c537091547468dc855ea39f1cd42aa86610edd47360ad85e70385472e3bc877b0ee6303a8e4c84b0f7b22e43de51c78eee1dec62248a9917222a28e2c533085d470e3bb863f15f14706399874ea37f231442451bd8bce070243ac8d710e946ee3eb888e900f232c40351b9a2ca223a8dbc8d7118d21ee44b887aa36b1e9c43c51b3909e222c3f951b18a7610ca8d7c327233146b641088bf0fb11dae39a876aa357212446288a4a3531a7418e873ea34f184c32151a5904222fc46651a383ee09628d0c5d70c01182e2d786c70b121802304c6090afa182a8cfc36111a122be04f861f23311ea63d488aea2fb0c7c8be519d91aa231a8c8c31b2321466e0ae815f061946660fb822ea32f101c29051958e660cbc31f8750a32717b433f516f8e5e45ba8c8c72f0a5e1a7439f518fa2ea0d6a8c6c83b0faf232c3eb518ba2ea0d628c4c175230f0cac11451859076207e465881ea3070ddc1bc8520a2cf459c340518181de1a5c246517f8c5208628bec52f0c521d028bdc28122f307dc195830ca2ef14bc09f5175a2ca20ea8b9c7af10ea128a8b8c279057d45be297873e91371fb43fbc8c30fed210e3d5835e8f5b1eb442147938f26226c2bd516d8eb62374408c8b11021203646b880ca2d7038c00f516988be12328b3c8ad22cb232c46451639072458646b87e0a2bf237c3f4c8970fd1235646b88d4a2bb027c117515b85e20b528acc32b0455455e1ae87ab91aa235c41c43618f561f721afc36105be0d7a8aac529062a04fa2b1c543066e051a2b0c56309f215828a9c61d060e14828a8c4090885) (ReplayFast.packedGroup 6 0x43e16d915326763fac97e935100ae4c940a990032682035c8bf932f268e023c11e836d01821f1442b87fb073e069c0878799005611f47965341a0063fac99d935100ae035c8bf932f265b023c7e550038b8e174c80153259f9a0eec7e7517f9d420eec74e42db9fd64cec16d4fcb847a478216dc069075a170446582db1ece015c0f3808d007a00dc7e59341265a023c11e80c10f8a1fec99281a6a2a73fac9aa917f007a01a4465915301194dae7b180591ed63db47b281cf24314da67f483b11fcd4d9e2eb871925c94d960ad801ea6c73fbc7e481cf1fa94d863e28798a6bf4a8c1ce535d89164cfe28b842ea2ff45fc03488cb267e3fec1e39008a6b70e542dd848ca6b316dc989535780d2232a9aacfe907723fb29a9cd131a2a14829a8cf6d07763daa9a7cf67264b0aec7fa4ee7a64a3b9c99492530ba6216c3ff8269034d4d3620a8380a37b1f0c3e291bf10ae46f41c0534b8e4a124299dc0652676001c08c53499546114454f5347a0063f340e78fd8a68b019408c53439fce105474c52fda5fa400c1e38ff8a6833a841e38e9aa67f0f441e28ffca67b46fc1c1533b80ca02340329339119607140f08fc91dd63f547f485d3047a01640d187fb0f8a030404780d71d314ce67f58fef266f19dc7ea533580b208f42e381a2a667177c1d653319fde0eec7f4532f9fb20eec7ee4fcb9f9e0f1c7e5532d9fba0f1c7eb532b8cee19bc8085329a4a64a84955515ba2b60d9a98ec56f0e4e13da983c41524514bf61dd83b11ff94aa6015841506fd4a5e02d9218a387470c929528f8b6e0e52926c02b0f2948e62fd87210e4a1a542cc52238a1e145c222515383ce235c8a95219a4a6174c11e91c2a407459444251e181824a3c0d15153a2a640041dd9008a387216c3ff81a2a35317840df517fa2fe40041d88ffaa2ff0f141dc8ff8918b1414462517d8a9a49ea797c2b502353cb679783bb1e59454e1e883b92005235e2f383ac919717641d648c58a121112461c3e5263922fe3ba91c29173177498348b182b64782455c73922a5228e190917e9143013c97e489f80a64aa244ec373252d225e382924c912b0544901488b8e5e4862444c7332445221e2d892388e871cbc3a1416d82a205b20b9c15102e505ae0a8816a82e305440b8437d86d60df21bfc36b06fd0e161b58384834f054c0d341a182a606821cec36d0739068e0a981a28eaf1cc43ab475d8e621d723acc7310eb11d563988754910b1cbc8be48458e5e46a239fc72f0e7d0e7e1b6839e8e831cbc3a0475b8e621d6a3f5c8450fd51f7e42287de8fa721143e94831912e20c2433c897112920de44b88668f4320dc3d047c9906e1f223dbc8370f6d1e76445879c90b3222c42c47c791161f1a3dfc88b0f7d2196458886490c322c443048019162200242fc8bf10bd208645f8820905f232c41748179196205a431c8cb10c520ce46b88329047235c411482d915620b23cdc8ab0f3507d645c81f490db22e44364803918a200a3ddc8c50f751e4646187908af7228c2bd4881914215ea43fc89f0af521ce44e857a8a0722242814871910a140a419c87f0a0520c64438502905f2204281445d90e61172416c87108b90bb641982ec903720bc176481990620bb240bc82d05d909fe40d827e9007205c13f479b903209fa0fac80303e9000e3cd80028f331e6400147918f22000a3cec79d00051e863d08002a64f163c32152c780b64b1a955c06125550b6e1ba82daa5870f04961527782b249da92dc73724b505be2d2816ea4a70184929474f8e661d3a909c735242548162ed920481db04dc07646958e6e1a52101c15d04051da639a87688edb1cd43b6476f8e6a1dba0dfc15b037d06f60ad81bc832305640c8418f82b2063a0c5c159031506360ac818c8377056c0dd461d8e7218723a6c7330e991d2e399874a8e931ccc3a443ad86ea0eb2146c15f051906260ac81888ea31ccc3a8516f864645ba1cac3730729477e03891dea5ef155497b44bf8bc612fa90fc34f243d473603a91cca3df0dcc8f751958a764652992c05b00c23b9a991c30105f60b52990c01f0b1606fa98fc45f098108ce3e08846845b08b41798232a63b00f41ba85bb072a120423892f0a637023c060531987d20dd425982daa62f184c32052cd8b6e4b328bdc34d22f51f763ee82ed112e20ca98ac0d5088d1ffe41b87fea627100c21853058bba4c12988c61322a1477e0ad82d123bd4c3e28b84caa61b1544262530b8806110a984d18d06ad4a6e1b6929aa60f12c437c5275890649d2982c75f0df1070e038815b05a2070a981c2b523b14c06066801ea5ff14c42b8529b89320e72441c153253521e624f850310f222fc44152fd8b8e4aa297dc0970a414be630a8520914f229c3dac88b0f6a02028d5c36b005246aa97bc661240d4a36039928c88df11bc29052f5887e148225fc37500e612fc1d652f38a6e1232905c54124154bc62018520889707840464447888e144422552ef807a02323e0c8c30f814bb601c808ca5d715548c1482b91ae20ac17644358a6e10d2974c5fb0b314ade2ec92b6a553054c0e692a8a5cf15342b852e58d121be2971c5ad0c2619128dec5730735124e0ad91bc891f123c2838492a5bf023c96f52e1864e08a296fd2db254d4b761cd92db81824b663e28856a577145c28884c09093)) (q (ReplayFast.packedGroup 6 0x174c0d15397a4864caa9cac57303454e4e072828ca6ff4dfc186539181ce03fa9c7c5d50e46180a9c6c54f0ed91c2e036870aa71700941e683828f6b1ff41d787b49d1f16ac74753898b7e01247b65387808a16f4153818ea70b167c995538381024cf699e87b2a70320ec1ad537f8c36080a9bec023009e02029bdc4b507c2235a254c4ad0952148221fc439087e49d27eec1df1fb94bd621c92f49107173444153798b5e1c8c3005377881e4dd62d58380a6e70edc1cd534d8b564d329b8c5cb004648fa9b7c4050c394db614082d6a6d702049b4d24903454d862e5923ea66f46fc1bf53318bce06fa3dcc7910f7202aa996c05926594cae016820d24554c1e1f9803b03c64a4a96fc5bd031d4b76140834d05ad4b6601d808ca59715f40c652c78656466294dc0b508694936033808ca02716cc0c6500d8a6e100c06b8430a00f117c9654fff8a6e4c4a7fcc20d1ff13ff62ea86009ff316ac91591b307053f762ed85b31edb07040df818f22f606327b5c5bf031d3da617d822e8f331ef43cc4f658b7e0632774c03b03113a862a892d49d3715442604e8f806a0e0a68ac5c703a2068a3e0c5d300c208fc8e147bb8bce032c0df4747a3d2100c28284428e1709548d4446f88f211ba119c05f2535043e775870b0f82078403380d70bb606fc11a810f07e20fac1f983af1fd61d1c02d82330f76345474f808f082a00bc7744d1580ce07842ed81bf046a035c3dd8e9900b6023c01780c11d1e1f1424c885707311eee02d8ea11eca4b641cc42338e8e016c7f5870b0f82078403380d70bb606fc11a810f07e20fcc1d791df04663a7c806808f0b9e4b72119c7bb1d32016c11947bb80b63a6c96f8ffe8e8f1c2c3e0810f07e20fac7fc81e100ce035c74e802f1fd6105404785db037e08d41d78447049e3f643dd90050c261d1c7b5805720111d1e2d681e100ce035c1f58e9d07e23fe468a8d130bb606fc0e0834d075e3fac162830d005e10541bf884b200e1ef43a380ab040a190a750cffb09323da23e0cfeb021e0ebc38580670f823db41f793371fba3ff402d932b0bc23a82808c34706cd403e2ae882f111d3a8604580d7037e3a8411a8233811e00bc1195009811e08ce20a82329edb1f0402d870b00ce043c1d7900f20123f7404580d71d42023c92690110bc206fc0e0823501821f1442b8399254e126480982d11ed9493602d92c704824b6a807c7c1021e016c3858067075e17141cd88570f8a403c2f0808b01ae06fc11a80c1011e3a62807c397088d3fa614082a89fbf17940df4fd7890e0aaa435c28924b51f067f4870b260e124c03385e7037e0d3408783e506ea056c1d78feb0112035c3e08d1b1a323ff47ee8ea1005e10543dd900f265610dc12786590cc2027400f8287061a40541b287470f16155c8f584550c8221ac2cd91bf07011f06385810f075e3fac33b87c09ecb3da474d805726351f061a682351fae34246838e97011e3b7c20a884710961f0443680c108aa015c2ab866b1eca053c7f28fdf058a0d94127830ca44b07fc2cc51c98a1e145c2244fe38a2a147c2224fcf8b0e19027e6c61b1f970254101470b9dd61c2c7e44f2f81fe229635e84888e171c2c02d810f075e494c42d87ff0ba6229411e81a702121c2c02d810f075e494c42d87ff0ba6229411e88570f8a03040478f2f26612296385810f075e22947b28fcb07e23f5c06b925310aa054c02d836d1d2e023c01781030f293f2e08783af0e16494c42d87ff0ba6016c1cb8fd5047a069c797810926d52296929885502a6016c1b6806501ae3a5c047926b02323ca406d924c8e17043c7f5870b1f8e3f341f586771f9d1eee2d1808f005e084405591c907011c2e7f5810f1fd201641d783e907d60f9406b870b1d3e40247ed808f0b8e073c7e5470b8e1619dc11e80591ffa3a84047802f082a03043e191bf0f760e04055857304de3f2a385cfdd1fae3a5c2e388a50e121c2c7f148a59fba3b7c8df88a526c648929aac557029d3cbe79781a6a6a317549a3c5ad0c054d0e29b9341880610b299dc34f06194ce629a8748a65f2314973532590661f52983c08b021d46f6298848aa2ff14c42904fe38cd619dc7ef8fe31fc23f947b8c6890e2e4c12777c53308593bb629b91e89d2b100c910410f9dd63fac99d810f1d2a019c46b933903c20234010803d006e176c0df82351d1e015c11a8feb1fce3a649a1808f04670304119837e9d1f3dac7b48e8f00b6023c20a8ee9a37a0302773c0fb01d93b7e01793069d2b3a547748eef26ae3bb499d8edf021e3b9c15a8f709d2b3bbc087933b265e4c949a08f631f8e45fc06b8e95011e016c085839910ae1f1413480c0a6834c9402d836d2676043c777932f26ae054c2e9925310aa216c3ff934101ae04240818447034e175411e80bd1d2e1e540178fd70b6218129a0d25310ae1f1402d8f65047a0304047933181ae3a3a992d3251ddd4cbe0e293251f92016c90c8fd4a64b4d5c7f44f71821604245e64eef9ee23bbc77486771fd53dc6087933b1ee2079c992936a9ee3043c99d8feb00d24ccc0f38f71264b4d8c8bfc10b1541454e11e81a29ee33db43358f70821f3bac7f5810f00ce235c8a981e1011a00f49b45153821e019c46b93311fd5400e17782dc9e5b4d8406047fb807a0b6e2d88394821f043c8a9931d1fed) (q (ReplayFast.packedGroup 6 0x844a6c8914a9870bf417a8307045e52e43808257190a147c09b850d0272535410894c3122a007c1b9843329b3532420c94d79a5e08f466354d5993a324c64c823d041e2452a61cc8504220bd4183822f190a1c04a5c94d311ca161428f85150a1a10c422294c929865302a69d4b90a3e1434a6a843129a5533609b8139299953560e294d48e03321417a8307045e52e428f850d08621c040e294d329ab32740e381cf1932404c65854d3826e04e410894c92982105c6698d3329a3071c7f54701888204dc09c94d104225324a60841706e6334c6998dab003e3fac2e980610b0a05bc1ca87ed075e1c02a68c6751959533e9248080a99b06340ac8583003d532e19b835aa99304dc09c8929125a007aa60d4c1082e104c65454c1995a10646c84dd39ba6071c0e98c649ba734140e68c629b7336e40ea81cf1a0936e668c81c71a6d321617a8307045e52e409b8139196a34ec6e9801f02b2161468e820d038e2394a608d9f298636e42e98cb502b2347410688e5005a1614a638395075e48fc0458c84a98f147c2868430a987147c28694c308620e52a61c3e507c607a2a60c2f5060e08bc0ac8d1d196a083428f850d06f610cca5f89289ba70bd4183822f297232d428f850d06e610cc6cf8dd3298234726e9cd3b06ea36e42e983731b3e00bc2c1818d038a374c6f981e3190a0edc91f4dd38cee374aa5cc51f026e143409c815b003e0dcc1ba8583086652e465a8d9f1b7200bca618d1d031a07140ee81df190a37cc1e794c58b8a48faa61c3731b3e5306106892d297f10546e954b786e6367c2d5820d005e0dd46dc88e703c232141db94b6a97b0dd46dc83731b3e0ed40ea8895124e239c3f9808b252a3214a5dc055010152e6286851f06e610cca59850d0a3e0dcc219820f125a52e46548413195952e61b994b4a96f01549cb54b38b060dcca598211125a52d620c84171b2152ce64c818d03be19cc6584915826e04e448a8913003d52c61078c98a95f042c0a248898a720cb444453898bce01d49c454ad81520502a55c5b70b6a1222a54c739294f186429054a582ba056c12b54a38a524f4aa50c5410e6214a4417549f88be1394245549d83fa0972a4dc37306ee10b2a4cc6af0d821662a4bc541277e48242ae53bf867e4efaa4ac5170a221312170c149043b475c2ae4217843a0b8410b549391aa45841a2945b0292193405d844ca61f1544987844ca507117c2a883a109ca473c26186c902024a0aa48d1051cf60edc88d548f87620f2472c548d87920f1c742548ba21639bc1ea9116a91303241d58446a81f1cbca07548789521112a42c2652907194c84f54818cc2096a12fc6e10aa61db212dc25f05f6096aa3fc6e125ed51f60d482d8a81f503c3a0547b835251e69918258a8ef16cc0c854758f5a140aa39c3510edd513629a944ca8e30d2412c546f82c208520dec5e5037951b62938844a8d7119c0765469875649eaa33c3292381519603681baa8c702a410c546183e20654125545f8926111aa2ec65328b70d142a4875aa8b309e415e54578bda1c52a2ad0630e8a419aa29c40b013951462dc818ca89f14bc31494370e814f8e07793e2a89b1e0c8e044b18b1212c2a25c52b0e81512639886d104f249843ac53938d224e4a8f2c0bb23c9511e2aa9212a88b01c40dd54439fca42840c5c5b903155106371876ca87f205c41282bca87b065412451a5a34a0a62a1dc6c90e251d5e3298756a87309e414c543783e2231c467880d10121ea41258215039619eaa1ac18b0b7a16e43a853bf8a824efaa19c1f104ca0862445c52b111550c61758207053150be3bf942d8d6e1d32a15c64d0eb550a620580c50139509e0da926ea84b1e7444053f18a8a4fc2a11c3390eb150860ba828305514fee29a832f0a9e1dd41a791c10eda1dbc31a93faa82b02c4a0a541d83ee032c330941ca83f07dca0ec35104b9506e0ba82a8a833176c30054178ca61d6aa0ac0ad003d504e0ba81e4a8230a0415654058d6a5012a07c83111a1462e8c5873ea81b1b2408082d8a81715249e0435986b250268ba8740a80f123428b8430a80b0cbc3bf94038a6a1d3241bc8370835500641387e4a7ff06f48e6865b088d4ff62f081bca7f717743cb53f991aa1d6a9fbc28708c603b29fac1b5018e095a9f9c7ad11814fc63678758a7df08a42dc818ea2cf459c39e53ed864614bc30f8740a7d705d49f4874504554fa60ba82aaa7cf117c26153e5875216629f1c69705594f8607782aea7bf01b400f53a38b024e8a9eec0cb24c54f6e11e82bca7b318a444292790429206613c81951032204412553d7868a1d649ead15f02914f4e07b813ea7a30c0411553cf88be12229e6c2fb04554f2e15591ef09114f268ce873ea78f20c446f53c586920972236c46d0a414f0e36b8758a7830cfc9dfc6d10eb14ef6148821aa777176c0de53b98e1e1e9c46653b7a75e04aa43dc87b11bd20de41b88d0a76b16f40c553b3919a4ec63d38714a75f1f5c3e653ad84524eae0fd8640a753123424493a7808e4a3a9d2c5b50d8e4e8e2c78640a74301140c4539f82021b2416b4f778352095a71dc5b3031538867bb8e3b00c2017c7104e3b9eee38ec02e8e269eef014402980551eed4e762d5932aa73716cc01d818ca6af0fac9ab484f8b62213a9c7c5af271d45ae035916aa733) (ReplayFast.packedGroup 6 0x53961d78d43190a147c286842f29ca53a4a75805311061fe48db94ed29e20f24a6a8feaa9e319bc6c854ed826e04e40ac94ed003d53be6b883c91b4953b61d785ad0c0a18040bb864726fa19bc6e483cd1b2153ae69983c91a5d53a66eb83c91b41539664285ad060e04dc17a81390c261914302822902ee056400f52a99a86538c2ec8c850b5a0dd428f8307026e0bd428683030a3604e4a72842f2552184c32286410452056400f859902ee4d449cec6a70d2a1c743a652a980460dd409b8139273a056400f804529d2014c04087b30f6246fc3fb88831bae36849548ce2a9d34e7409c813706ea056400f804529cf335c091812919d64a3469a539d8046539c6998d2f1a0a4e749a6d1b32699539e011805301021ecc3d891b70fee220c690939d1b4153966a194e3060e04dc17a813919a60f8c114924129ca014ca7354e5a9ca539e699866f1a7d539601180810f621fdc09c813719a6220c690820d03ca29b2a71d4bf1a86373433792411bed3fe601181d31ff1538601180291951537e0e98d0aa9bb489c05554dba9b60f041db8d96a9b736341e68db0a6fb0bd4286937ca9b3009c0118c98a9ab074c9ce54bd875e53541db83cd1b6a36c42ea94bd0c0153561d78d8d1b360f042ea86011b2e1c9c6d24e019c020f3c1ea8d909c0331e41e38c7099f7338c0918cfa99e738040918cf2a9a7147c28a8442a70b07549c254c7808e192aa61c677195952fe6a186771ae152e6309924a9c0304dc700459f8b3a167c6a480491a0d52d61c18d48a4db04dc09c859524d94df6392937ca9671ad43a652d3826e04e4969533781024cdc3d952398012002c2d683030a36184c30092390c094df6393874c873f1ff442c839ea46716f42484c858002350a0b9c173190a1fca6cfd233070100060008d7c9abb00f401c848a8e03023c055400185ea0c1c11787010002357433a8c789abb329428f850d007a10cc6ae803d0072337410894c114dd3576286851f007a10cc01c8211083229bc33a8cde94df00e401d82f506060aa46ae47258b5e1c943004001994a01e45378d9f0002105c6d5924188820362000cd9f0a3e1434218800100f229bc38082f5060e08bc06c94b3042201e46f98b011bb611041fc4df387aa11046da4ddb871a2c026cfc51f0a1a10c4000821100f21c0417a8307045e0e5c6ed8d9f077a2c041c683f89bb7105c6cfc6731b9900061088a6f0e02008417a8307045e147c28683031be605840a885a503a64cac3f694b9086200041b68055272e0edc1de8d911bb6011c1588cdf052a2b6c05180f10f210006a5c85d500f2008400080d90882367a000c1d30b4a4cac3f992950fe21ef4108939726fa000405584172969367e0e985a526561fcc8f680212482367ca5ec7271b89367e4438d9f1b194906286851b1b620f349208d8ca973074c2d2932b0fe21ef41088021297202ac0009397075e16bc03c80d9088252ec3928ffca97752ec6d583d31b6152ee1de83c11b9152e6a608047082e11ec66f94b782523722a5acccb296711046d54df384221c0417a8307045e147c09b850d027237cc9b28cd3008a05ec21994b515b652c607b8cd8a483011c2465219a48202026f9cdf324324d9633a8feaa4330bd4183822f0a3e04dc286813919a610cc1088d291ad20734a584df39be6077c6854df394de1c2c69dc07901b129be18382fd14de032c12e42e18a860b8268ecc950246325a537c70105ea0c1c1178d3b0cd2486428f850d197234846f99365191200f42198da1083229bc0ea81c71a394d966f98cb90a3e14340e9936519c6011c2198da1296310645374df38b4a32e40e2816f0fe647b46f9803d008e322467193658a3e04dc28a81290246379c67d84431c0312d408c4df3997200846d08d9f88320e1269dc70105ea0c1c117851f026e143409c8cd30076011421986691b4232e46448ce30832084469d817b1abb03dc56d4d3b94de07340ec8d1d9a7e37dc65ac5db037d32168f683848e030bd4183822f026e04e43808d1d02b2334ca668c85003e357465a82110cd232e265ac50d0a3e10cc18382fd196a38046cf82591a7608fc05489629b3f077c3368df29abb0bd4183822f1a3a04e409b850d0a3e334c21994c91b3e0bd4183822f0a1a147c09c81371a3a334c21994c902b2007c64281610e020bf4a59825926ca52c268ec70105ea0c1c117813705fa04e46ae94c72432532468e825902b6007c1b994c106e6367e65a94bf1b3d347690c94c9026e04e448a94b126ca380468e823f005a34ec0ad801f0b1652f40df8df3038a52da9b2c9152992147c09b85150272105c6eb8443047e0dd49b28d32a963245409b8139196a32e411f8c9d02b6007c1b994c0a4334864a588cb4a43308341088d1c99a33344120823d1a7d334628f85150a1a146c660823f19a1357617a8307045e147c2868d5d24323282380c2f5060e08bc28f850d0e0235746508c85243310c468382132992105c6a84c859942357417a8307045e147c09b850d0272056466994cd003e10cc6a481c506ea10642d1802f1a9a32144f983810116214463487b7297532161da83b71ab2078c634470185ea0c1c117851f026e0bf4286813929723214380825729a6530c0ac8cd3299a007c219837529aa32746498ca91956016490c83b5076e32c40f18c5ea9ab)))) (q (q (ReplayFast.packedGroup 6 0x3b7ca6b48bf8b6e00f4473808b072a103c3808cc9007a4b4c65485b707ca22fc4914c89999e08f469b48bf8c26190c331867704d6114c45f8dfc94d3341411e8cbe8f8f184c28f82f50a2a14342d692e30baa48b43218663088a34a495b40a19a86317c17e830704ae31d417a8cad0452321428f85150a1a29a42c2858d0b26244c10680a90142344c6828cbf12be0164916844901821f1c3fe8d751a0a36e499a8d1894d324546a18c5f05fa0c1c12b8c7505ea32b41148389190a147c09b850d027232a42178c931912007c64c8db914d2083468783c71a3129a60438a689933147c28a8c98995304dc09c8373007a007a649c9151a860bf4183825718ea0bd465682290712321428f81370a2a143409c842f1912007c6498db919334b8c2244c938112021c53e4c5f860e31d417a8cad045224541c48d43190a147c09b85150a1a04e465583750892317c00f803d085e4b8c33b8cb098bf321428a851f0712245417e830704ae31d46558cad1932350c64e81c7192608f4224861318be0bd4114850d0b0a23a40458959195219dc6588d75a56e190c3318d298d6a334e3b9874c9953147c286842f19524b8c1e38cb0997b0ec46cd4cad8712147c09b85150272056401d801f06ea1114646c0d5071132261ba83891a8632ac6c6841501aa0dd4698830705fa095c664823d12c524561c48137027231d46d58375122a056401d801e922b34cc65683891a860c1c17a82fd04523fac10681c701aa095c665823d14d2021c48a4c75872e0e24638c51f0a2a318e06a844491cf04dc09c88e511ce007a62fcc850c260e2428f830705ea14342be92d3007a00ec21782290c8913261cb94d287130e2463c84c91b5601546318d43195a52fc6bc851f0a2a110c2228c5f18ca34cc3858d29038a32f47f54c5f89920e246d58c79297e35e46428307026e0bd409c83af29760edc6628d9119a608a21c4cc851a8652fc2648d790b5a147c183813705ea145409c8389081e317c6318443088a4b8c1148cd3297a34a465284151b1a34bc632c1cd2569318e09b813929b2334ca704c5f8712103ca5f84c91af2321428f8307026e0bd428a813918be10546388cd3045235d21c4cc85297e13246bc85ad0a3e04dc28a850d0272322462f8c750712318c669842f18e200bc1d894d30c2619042228c8f0e8a32342d38381108e48bc9298c651a53077c3854d0b819603621c4c4c90a3e145422182f5060e05841148c85297e35e42d6851f0c2617549718643245a0e249108cdf83ca1812662c5ad19bd322664294bf099235e42d68307026e0bd409c8c89075e0ef41e494bb1b1a334c1148cc51b7a337e30985d50c864df43004cc58a3e14543268442991332946a194bf099235e4642851f060e0bd42868023198a05840e98c890452337c2178d8d25c64dc46d04cdf9a16331417a830702c208a466f8ddb2991337e1b982f5060e05841148d43190a52fc2648d790b5a04dc09c8391003e056c2c9864319be074c0118d311b8a014c3a293970b5237023f7c7ef02d5337e0e9802300aa32f2662cd43297e13246bc8c850a3e0c1c17a85150a1a146c662822926a6537c02a80230b5a4dc40408d210f62184c971922f248133162648d6d0046350c2648055198a216c3db8081038a073428f8515088611143858d28998b342c6a194bf1af23fe402a80232492073469492a910961ef43808cc50e16337a954c139026e334c1bf8d68a49304e409b8cd3266e35a27fcc1df24a634a2685cd43190a52fc2648d79041a3fe468552418c8648b41c492531a090e261b985d5026e0bd428683030a3604e40ad924b003e0e249ce86009ff3081428f81370a2a143409c8cd3085e35d69718442997b4afc9cb44c9a97e13246bc4c8987924d34a6a44c9827204dc1ba84c902b6007c642830705ea0c0c28d85ad1912184c925884f03be08a43228643245a0e2495b88d70db61a9c34a484f8b5a0dd4309924b0bce147c28683030a36124c42793510dba10bc34a86a70c811eee99887bb04b9322665e8c850b5a13242f38c89075e35d430087271a3a31f463c83c518e135d665e8c8929de323a68ecd1d1b2e0f246e44d1d879a0f4c6c84cf783be180a66fc66f1b0132266a18cdf18f219bc6444cdf8a2a147c22484c919be077c3dd4cdf9a8632f46528d0b1ff235a266bc54927ad32f609c813706ea13240ad801f1a860c1c17a830319a60f8c0238229197a0aa46528cd7041a342a66bd4b115b11fe62f387f90196477265ec4c918da145428f8449027204dc1ba815b003e011c65e8cdf296e4a340918cf6997b0f4c06591cd1aea1fe617e830324024a3416b44c998da350c26481cd1a5113266a194e30bb232142d683750a3e0c1c09b82f50a1a04e43fc8c9d00a6335c68e842f29c232a404087b30f6246fc3fb88831972184c322864104520564264801f0b3232f40bb86a726a1347666b87f9193a014c6a181370272334c92094d9197233ee04092491105335e3fc8cad29c60f241e98ca9195e11f49468d1c8ff3538c2ec8375255253943fc8d3307a634d423e928d19ae048c67547f9a5520dd4a7185d929ca49043fc8dd707a6379c23e928d19f51fe602982f5060e04e409b8cd30452008c6a182fd0c9a08fc44182590ff246dc3378139026e334c7f5820d02d6245407b804719bd) (q (ReplayFast.packedGroup 6 0x8c04087b10fee31942ea8fe300da01ac6988cf51b8a32840d28dc298cb19bc6de43ed87da008c6328ca487db0fb4632c397195d2256009925487db0e5c6be80250b5a02840098011112a184c2ea859907da132664e861305ea14348f0875f0f2d0fb60508d7d004a0e5c26488951fc601ac03685ad0c26015463a80810f6248bc6a1864100aa31941cc922d19d612641f68d34912b31d444a44c981420e5c0128d7d0992330e00880130b5a184c2ea85990c02327465cc51505fa0c0c28d86d90eda4de434a4c9d8a3e145464e866299630e048d9922a995f147c28a8cad81a61112650c51f0a2a474464ec0cf0889171e11381e48467103c65040b79a86008463a8233016e171c6b68895a6c236023fcc0d3014102de6be80250ff2176c28a851f000a028405b8255046611123fcc7f9046600140508d7d004a31d418382fd112a175405b8c978196095a44ac0050142010c6978d31076e00849b08d3e8ff30014050804304662254a6d8193008235f401285ad00f231d43fc83f70baa337a44ac0530466001405080211afa009463a85c70ff2175405b8235112a22846e185d126d522862e991c2912b35f463a8233004a064c2e380790ff2001405080410e4207949a847f98042014c04087b10fee48bc44192531b79171e00280a1008615ce2b983b7079236aa2b9cd8d077a3642119c005014200946be851f0a2a17643fc823307ce48e42e3423380a61764020803f008600840028d7d18ea3474119857319aa020466887b30f6208148df87f726ea220c20792e319c515ce0218d1d00a601040108c751afa02043d987b1237e1fdc441857327160e0468b8de7081e334410292e28ae7010463a8d7d0ae616ac0d18d21046a02de004800b0b5a0bd428686130b32198c9208641016e190a3fccd7d004a22543fc851b0a1a00140508043007e122a3fcc5d9000a147c28a83e724721fe42244895804a0014050803f29cd171e0698448846733740948cf31b2d009603c8d7d046600941d792cd1c0200941198d7d075e4b346cd83c91b99167e0ac8041003d00966bc82331afa04e42cf8025004200a40138c97193900962cf80250466171c44a88a106ea344c0218d90912b167c44a48a19a66014c6a88c750882332ca6788a08b8f31d4012859d0b3e4cf404085c7088222566eb866d1aa1171e0278cca8b3f19dc11985c7112a010c63a8d490b3e034c661804f2705225611985c7112a00941ba8d1318ea32bc6be87b3237e19dc6584895804a0dd468985c7046631d409c80b9040a32b444a87f3252a32be0408053009e034c6604cad9afa04e405c82270cee341a2e3c2331afa19dc2e34025846601e46be8caf195a00840148027004a32e42158d68997304e405c82271a1e3354966847d07f932b633b8cad1b5532be63a8d7d0272353402a85c701021ecc8df91b7195e32c405c80430b3e52d2658c40f085635449148d48995f31d46be8205044e225468345c78272171a656cc752989328610280b8993b02e41138fea992f10ac6c845c7804200a40138d491a0e10ac11380b8846731d40508ddb1bfa01b41198ff90b8e327469893711a7d171e63a80a11bfa01b41198ddb1ff2325c2e38023194219b465c45c78b8e02840268c7501021ec43fb8d151b0208fc91f8d4c992f02840268d59196234dc6fb802319f508ce0508dfd00da376c65682331ab236d46588d37192b008c63242339bb637f465680a100d6013463a92430ffa4a5442c808129c2008c0128cab192e325423e85c5046632ba921cc751bb637f465692430b8a48fc01194c31941490e63a8ddb1bfa490c6be80a100d601b46988cf5250e370c2ee91d11b89490e06380a0995b32b46e683c31b5549068f091d10f2d478628a82fd0606146c34a87450ed9474630992569ff33fe41e183bd1b993fe66da83d51b5537f67f18ddb80f202846e9c06f01b134968e8874098eb35f40e28d2518ea34a60208dda9a4b34a46368d2529be341a692c1d31a8531a66e98d251a0e07246344df388fe1d3265eccbd1b99376e2dc8227031937061e283cb1b9932f665e8db48f7704dc09c87ba9b7304dc09c85910b26007a694cd291aeb035c0504d298a3e1454630c06318c134661d783829a2704dc09c815b00ea007a670c3e31ff933462d58035199f490c9154cc9848e17348f04cbf8a920522656c3bd1be5326602294cc992735446eb88831a65323629783230e8132268b1835a990b01d49984c758a3e14540508c7518c2036263ac0c901413186034844498bf147c28a844894df1524a05915f2439248e050892301923182491c0bb01b124562d6860491cf1b8426047bb8b06161400f43898b8e4cb2050cd71071202840ad8ca91a8604dc09c8ca50f7607140f081dd11ce19dc6cd8d191b6a1054017820d0b5648ac1d891b30701213e1dd83c71b191eee6a18677190a028428f850d0712056c654842f0f76213c3858d43194a0c1c09b82f50272366c20a8fe306ea007c01d803904523464670820d14dd213e385851f0a2a213c22247bb871202843dd851f0a2a110c0ad81370272239e1ba8087003d1eee050830705fa1eeca6948bf86ea110a3e3c6e905ad02866468c7505ea0c1c6568229122a0e246a18c8505fa095c62f80a119a21f1c6dc8a69005a083464493850fe21fcc3de91ed117e) (ReplayFast.packedGroup 6 0x195430e54ad832a52b2a5ec3a107ed52ee8c18796a96f187c3a28215296b058415554af8e8a0abaa56d01b27764182a3fd24111c151361d0844699f70be41808cfaa73f34849cf8146a89705841575431866e4c22a0bc15f26794796a2d91e5197d502e20c90aea7ff0be415453e98e7207ec18646bb8656060c35d82aaa7c7193405d8ea0a7bf1b8c9b553d98c5207c410a53d786020ab29e9c3c321894f462978740a603033c98053c3826e0a0c8bc539d8a5e0c8c9cc813ea73751949ff5399a33e45ba9cbc8090fb54e561c3949ea71701c40df537d860209629bdc6970e2149be29b926ea6ef0cdc6448cdca6eb458c0a4537386560c0414f8228a5830d3c9605371821a04ba9b5c5550ed94d8618082f3060e48929afc30105e60aaa9acc10b17c14d4e1428694a6a30aac1568045031924e649a89390b314d363148b0ea67b0a0c00f5337865645e48cd82850b314cd629b83872417482c24452498de64922998c53708594b4e28b8442a59f0d4439a86f30dda48968cd922506194b1603681c0a56b46341af52ad850a0c328d9d1b305614aa6186919b03f6166245fc377117d4a1e03888b08d1f1a3c2cc527785d6092a937c387085949b627293e6a4cb060411652558cba1662924c6ed0b31490e2308488a3a313cc8e852418f5a0d6a91cd16f01de1a5c2475229866e052290cc1112423151c0a3520b8a2e10b2900c627289547461c3848ea387166437381b705a946ce18082308dcf1b743738598a35705d40f651538aa21122879c1f70455435e0e993969ff30c8c9ec4f778e62482a66fc54d19bd0b0e1da82c2999301646644f65863250c2682c343282d33862018d048f6716a43d94cbd8b6233821f6c3ed197937f602a93729bef151ca574de786364f4a6edc32b27d1375e03581189ba701648a9482d86e220b222ec37108b909fe0ab827e8f37055c3cd480382ae200a0fac15503e9370e18f8d329a4315246904d15867e34526dec54d25a936d62a68cea99630c8c65846df8aaa1b7a6d5c5332625368e01a93749b4317748e84d9780c24e626c6c3cd25593606032926a9af301cc9bd4d6d839e4cd26b4d0f30e0a1c2486b44278b72109a689c3751a2535660248f649aa30ca4a264d4d83c64e6a3fdc3f10ff5235e03a88d69a93012493b4d3f868a458446a85491a42051c3648101098934de29284510abd34ce29694ac9a6314b41ad918d295934be294831b09be15748dd94a29a4747bc96682289a430d143ac4d1d864614bc3eb9165027e4f8c8b74d17835249ba68ac5452785343e2a7834f0ed9341e35e848c9a0b4d642174cfb8506330a67ad47f0f1e047a679c53f0a521572675c5330ae1338e908814699bf1124284857099bb151c085814699ab09ac4644cd18a861cc42af920b111a19348b0926301760522665c55d198f48243ac4cc5869a3dda661c25904ba024c9ef4cc186564f441554cb9865605d49e893e8996314bc0a046df8cb61b7c3b44caf8212050a655c1410fbe234c3a04ca580da4992650c63f0e9d327632a859899271ebc0a44c718dbe4b12213c041044e0642211c423084e1482632c5b529710b0e2e280290b3a46ac2f884d926be0e0a160c2c305ca0b0262fd3570aa20fac3fd8a698a6e117c97849238a6e23ae20190069143175c3908606909f138426f84d91845167e09b81390b3d1ece14a81708f630e1c1ff45c792ba198450744c9899236c46d583c51b1913262648d9707723642264c3b3076237220d1c5ab0345009601284c900d235d22b9c0b50c8100960128c6c899331c40128caf12450fb64278dab076a3642119c0630889069603088a0834700d465841a181ae079205bc0350b5648aa027c137027223a4475801e804b35f402780b7004a01e40d1806d01b20ebc0d041a3875e02840d0d2cd0ae500966be8025009e02dca5d83af0b5a01e40d085d51986331430285c701410686a6980b7816e00946be851f060e145417e83751a260684050806f04ae319422441a181a6013c1d78d7d259a0dd405b8d13004a17642d683070a2a0bf412b8c5f0c26319433186011a3a1c9c900876c809f013c65781a4809f06940698375016e344c0d08053009e33020d0c2fd06ea02dc689830704ae350c09c81371926007c0ac926d034a00946be92cf18ea13240d08cc71a5e343c11e802712b223a404083a10bfe1ec46d287f7260a454c2e88da2834305640128d7d259e0dd405b8d131a8631d401480810f661ec48df87f7046606842079375070229a49ca41a198ea02dc1ba8d13004a35f49678159046600a404087b10fee0bf418382570bb2350c2d68079027202e41028cdf19a20e8453488e9034606842ff85d1056a1bfc6914233827234141f6823319a1324e0d280251afa4b3c1ba80b71a26350c63a830705fa04e4026806f04ae319426482270172103c6b48029266d319600885d906ea16b430986630b320e9465c8600899313243378d91192600a4a6744c9827234846d0802719a2020410287b3017246fc9bb43ed9a0a34bc013921926e906966ed8c751a860fb40508d71034a013400880131afa00942d68cab004602043d887f71fc601b469888831b7a184c2ea8641099216620d2c0a100f206946e980a107da350c0128d7d198631920d2d22d014201341f68d43004a31d46be83e31956))) (q (ReplayFast.packedGroup 6 0x1f5c09d562b8a7658aab19c547189d58c630f9466ac5f208c41582bd03de064c12b562d86521d32b15c6390d661d22a6ac34f29a958a62ec8598a72f1ad43a44d33a8664e5c69956278a721e5ab12c8211035588ea9e8b45067e2deab10c61f0c561d3c5d2561f8a721d32b0ec1a9198a096cac0c3012b01586e1a681a92c361fa446f8d2128b61b243269478ac370d142a48cbf028e02ec0809613ac263312b0cc77b0ed9585e34b9546a6fb0514080947d1a2e1d7c9be515b868e1dec371915aa7bf0d3c9ef5615867a208c8b082bd0286064c05d8256ac270c0468b536b869e1b8c3bd936aaad355a43ec5425813e5092b08c2d50326092aaeed5dd2bb1583e3bd811ea4bf0cfc36b925f1a291d5632686c90ea9583607b829a86af0cdc1ab55f78b7257dab05c1b504ad58261628256ac0f0a1c186560583ee4664b01c22b008258062d9818eabff0a24afec6a924b557ee330941eabf3458465f55f78076063aafad16111aa4e7c18091e4abe707dc45788d90fc64792af8c65321e157be07b93b6abdb180caf5c5af091d57a62d786030b121b1aaf3c5b3045957964918bacabc7199c3a055e18c3e10d2aefd1d30a2e4882124c341049157763ef88d32321576e2978b772b864642aecc52f1bcd4b162ed92c4abaf20eca6d55d388be574a457c3230a5e1f5c8b288aea3cb0d148f255d58c523f540c59062aba71b2426255d18faa379aae7c7d90fbe208446982970e82058430f822aa4330cf490c48af996222bc3a054018fae04fa7b5c0491ed546163ec8821052d0afe0888547057e50040a3429986ae461414c55cd90421f92ae5c5af0d8d57260f7882aab8f0d241b355c5a2de14bcae1c8d106c2379aae0c6b90b311d0e29783230e8632c2adfc22f0456010496f55bd83aa074c72f55bb808200fc1545551aaa231643698c4eaaa31b4436b8c4a8d4b4ac46e146a1aaa220e22bac6a50aea1a82adcc3130429495632b9254aabb0cb4aae8750ab6f0cb400594992b6b0ab402282aaab6715241a28146ab630cb436195af8a721d4265fc345197d56b629b84330a2e1242ad5c03d086956a62c48602ab4f0d6c8b194e6ab4b100c3308448a7c31a5c9f0442186f61082ad1c5b30b5e0abaad0c3a129c31544a70559f8c9a02ec12d545fa8be096aacec4e508be474e1c391d2ab3716d43214187830e0abaaccc5e50dfd565ea3f875aab031d7cac0545383fa514aacac15d02b60962ac9c1b5284e01ac12d55918f5219eaac7c409200d56362a987709d4f418c7ea82131d4d562ea0082bca7ab516c1a2854927a9075e0eb8e46ab130aa4ab2818cab0f29bc4dd558595d62c8c5378b1eab0716e432152af8e724abaac0c24f05a955fe32c865f0b3155f622f84e52af714dc1c38488aaf3248c32355778b5a180cabac5870c850ae646a95290e620cf48b088d5197e0ae405d882b03de0972ab9c5372a8d0ae619f85491a420ae40a352ad8e6e4ab2669c25d04ae17840e046b7865a1adc669557188be124424684e5259955be2338520aadb0c4c1ae4249a2c220340a182490202064c169556b8fca55a63e7812ea7cb1124223840927c9286650c8a1d003d559e5bd94e716894e7e2a4834522c223549cf5441869e5102ab2c2a90b7a0ab2ab1c6c909955586039811caabf0aac186816103de0852aaec2ab0b724d42aadc7e50f9e04aaaacc1e703da019c8ee5557867a2d12aaad0650cd64182aa9d3f111be1fa466e555191aa348210cd3970431553e04f861f23f1509630f8ffe833f0ce41ae419d833e0674a12554d80d6045aaa5c0fb055955262ed91dcaa8f139c8b4544b81de512aaa2c7310e5e316aaa1d17522dd368e2098da2aa83194c126553f8bd61a02a9ec33b06862fb23a1c7df0e8554ee28c850b091554462ea9510aa7346341ad55378a8e338a9d7d3af026954160b0950485430c04150822aa79b4f341b3475786761d5a72ace55204607247f254f586560604a7a55358eee2222a99c5e10cc554c62f69060aa5f15543b7876d0caa4922a96c5db0c0554ae0ec81cd205554a6326945aaa4f0c8c8bb552591b61e9c38755238746111aa90c5db03d94d4e23286db0d564d4a940c3450a924a04a2d551f876a39c2a75c34529d554767228e55039e3a12a8dc28105a553ee04f94fa99570c8c2978caaaa334e64658474391a61d0a936c6ff0ec249b2a8bc6bd055554560328116aa2748dc30195118bae1dc2a87c3a12a1b1544221550b860208a2969c55125a554263268446aa0f180c91b85d70ed5541607782a8993b175c37d46df8aaa1b7c64e876eaa072d145b78b7b2a03151c1a28d1502224a029dbc323276e45daa7fc29f061953f641187d4a9f70d8465854f980ca0472a7bc5dd09621beaa7ac037045153ce46f87e929cd53ae0fb8257234602ec32694eb197d53c60c18cc0a9df019c7ef54ed80ce07028afd15f1a0953ae8af945aa66f0d4499b54e982120afaa6fd3fd29bd539e2a4921ca9cb14ac20b8740a9c701c498754e1a446130aa6fd1cd28ca111aa67c2810d7645ec39b94cea9b70ccc1ad54078a6e501aa6cc28301c60aa2a6bc3170e7d535637a8770a9a71b2469047578da21d5aa67c28122f60d3439c91c2a99b1af415654c982ea08b299bc65d0cae4cdaa62c3a307ed530e326867aa5a74b4c26154bf8812) (q (ReplayFast.packedGroup 6 0x35965db8adf04de18a44428d671aca4284463864722c23374af2544f8ca60c7ca2755cd8a1a58c463a51e7ab9a0a4c8088327061e0bc41a395f123ce2b045918c5b02c609bcaea51e7abb641ac13795f523cd58f69d08f32ac7701e4b13c09f01b1576e18d8a73157e03dcb5d55cd868e55e61948366aa0714e490d874ca9e706dc32f825aa7b70ca407b831b0e96519c34b8523235a0a72942c27901ee1e6407c81c92ab51e6613c831b01ee539cae6829681f30d1408494f281e7194c18d945b11b2237c3eb91650fd232c48bb9201197e023c07c80f3015602fc3cc5267a46e17549334293852615541a5876d2426196c32a811f2a0626644ca8b350682576c5c38109250a2ed49ed8b870212047c59a8341132a2664364865b0caa1cd45db95792c4e1bac2cc817927a21f8c4128143058208f483553d186461f5c8b28cb127a2027cb35562786462e1c0848bad0236136490c8f8d0fc61f948b287a727a219cc3895579976e2e1c0848adf04ca18a47c68d65214255e408d5285a50a598c7bf832704ca2b7aaedd21f20222eb4194832719ba2edc56f9557a4061f8aa81c293105315541a5876d2426196c32a811f2a0658f441483292bb60d04aab55db8d92576c13c94e910461d5aaedc9bb136e589a414c6c92bb62fac5bc833b29d258fc41484f90fd24872aedd5db06821b24297963b2c7f59b4a74563d8d920d2c12f92852cc64d641938f7f2d4e0994b568aeaaa07047c2aa944120220ca4b1e85552882487c1a0950318ae3134b0bc0f72c2b13640859567aad63372a81c3410aaa510490f852f1bce1f543ef916111a633748c88c4aa7b70ca4b1347e18fc2337292fcd05233a48023eec549168a341446c88df0fae1fa4ae78cbf08061d3c05d927b089218cc2ef86628eaf1f5440e925e85275ae4149832906ce0d243ee8bb9170e2cd4a7387e911be1d5ca598bb48fbb0ca41b3834906621f745bd8bed01ee09e4084950304ca2c8c6508c430a5a379c3ea916110464f6c0a155039e6659747bf47dd86520d9c1a483310a921f7465095671a0a23643eb95032b9f2f64ac5c52d1bcd559eab38b670fc6551618d80f70a5a5002a81c2790652539c3f187d7103e497e18d80f71bce0a6c29186970e991f76a81925f2d161f7292fcb4504ca41aa3eec7dd2d1e52cc5bb47dda9662c7a149c29317722edc5c383232cfa539ca8087e3175a1f5c8b29177240245bc077961717490a4e14982ef061e0bcc17a83270fba032c12e864d24be316c5f680f704f204248bb96150fa953ceac594e6a4bf516c2a4965111be1f54b1f47ddaa8a588c92f8c5b16f62fb459180f704f207c43ee9176852755141b3833106920a4c62d8b7b17da0c7407b8279021245dc3ea8243a2c2208c415814304860af2149c2fd24be0a4c5f58b790a9253ca149c2fb0a9259ec682956722c203dc14995ceacf7236446f87d72c7f1fa490e963ea4bf540c92f8beb2d1e2de2a81c54915a22baca79d4f31a09497e314925f2cf6540ab47c6530a9209e419f873104ca5a0c0f888d90fc65a3ab5ec45f1a7d5aee8bb919f11095ae6808834705e20c3c1798329064e57c4b5bc1a9192d57c6af88bb9176e2b7c59a85490a5e18a468296b5a33a1d02af8d06b2d6a57c4591939f23cf479cae855f184ca2dec9cf95f0ad6b2de41328b20ad6714bcae18884ad1f203c3ae968f04955ac613c9682ad5f0e2c24456a7966a2d14b538b6ead5b09e415f8b16a6b304249ac5689867a5a228d3c5ad234d4dfe00a828726fd5aae338908e8d1f460c347852085bb057c00d801102320b72359c63b0d661d2ab54c55328e55a9e13c82bf867a0afaaf8c8c71109497eaf8925f21d95a960849614ad47074481156a180e2476ab4fc10915195a761a695f4ad374ed40c5927f1a924e84ad6555b867e1524084955b028d5a663748118ad2f0ca41a39642ad2b0ca4a595693848e408ab48c5511a7d5a3e15d8146ad1b0c5c3a04237846e0af2b45d4e70da25a263f29687904e53a2b42c33d068a2fb2b41c1f10632205aa74c27929d15a062be85b92ab159fe2048644aaa70d14aa9567daca62ee2b3dcd8b2af243b2b3cc807102e0a4410a525fa34e184c92f5677a69a31043158b20a69b189c9a64ca1865e3282353c32f0d4e1d32b3ac32f061959ce0758520ace316e4320566f869e1554b3386550ee159063709640acdb20943eb8de6acd7187c116537189b24dc2b12c0f7063659a414b84fd2c491a3634686c6a35b46b46f35669863603dc8c2d1851bcd599e2aa85992492196c3b85665807e03fab31c34b0ef60d9ab30c8af10751a4e34984670519597eadf874aabe70d2419395f2acbb4a2c32556178a6e585aad3c3452b4d596e14482d4acb306a41a694eaab2f0ce4acb565788d21a52b2ac73705160c32b29cbb514de2e1ab28d16111aa4792b27c30324b558fe18d963f17d558eeb1d8be88f6317fc27987b0ac9b0c44b1c564b8c961312475c8eb17c159268bb916f01de585a14cc2790531591e18e9200ac8b54e46f3561182b2056c0f354b38a7252ca175c2eb04ee5842b21c78106cd497e2be8662821b043492f564189ce4a62b1fc0f722ed0a4e46387d5063645dc149916eab9f0c6c29795cf22ed58f6aed8b78ac7757745f555f9abf220e2b1cc33906b558de085812eac6b) (ReplayFast.packedGroup 6 0x45a28d9c32b02ea46caaf0c88f0fae45946588c8d013e578297cd4ab0c821ce497c52b1aa4e4ac40a3571d9bce4ac466e410d84f20432afcd5f906bd55b6138956ca483490444c4cfb850a55fc67d5409862e09c431494092ad95c6e3c09466ae3319f43d48892ad2b1e04b4a57178cb6155422157158c664dbab89c6390d7e1d42b88c34527e15c3e188835aae1b1ddc90f52618e6207c49308d04acaf14fc268855ca0fb01b465a47b3a0fa0f3c1e1906c8587015416146b3865e1aca018c0310f65528e18d94a2a8a70334a29428b8516595aacac307004a187c17a822e99a30d14668543784d250da661d5951985503e18b940ea90f1544a4354938a92524aa24c33f28914fae19593eaae1701ac9354d258a4e3492b7bc3152ded5c260ea81c7208d595609b9654a9e316bca785707868a4fe62a093f90ab95c1625a96e4ae0739ac1e38e7eae03137c2698b18adff0c8439f47af81fa1ebab7ec31f02815bee17782d6adf3003400280b8a643056c99056f7aa720502b7ad06f1c9a0edc83c56f38a2611127ebcfd705515bc68cf888aaddf0cdc66e56ed80e249aa8aecd1d19620c048ae48bd866e22f2b75c55108995ba6ac88606adcf144c28e84488987154426156e580e60eb2b71d1d70abd5b862f38598adbf137458556dd89be137461956c58402187283ed073076e41f2728d6c31cd65b1473f4e4b9ca239241da8e4a8f5f1ebc24856db8a2e142424656d9863e04fab6bc32d0ea1331e663855ea7f34fe444656d585f20bbc15556c782b25b1aa95d52b1a8d5b4e289851d08855b46003828301f65622773c4631dcd5b3e03f8132a4b70a1492d56cd879e440a698c31f1a6154ae63781d91af5513ea95944ead970c540a056c3ad8644341db9120ad9339e47d681231eb15b1e0ae822aad8b0ed473956c387860f3c87c419f862e067ab60c61f00493b36107820d1d995afe26f8c1cad7716bc2d982aaad73040426156ad86723f6ab53cc3d10062c72b4fc34706924732150c32b054159f619694990ea1462e282918a99971504665552baa5659f40e78e36acfb54ac72f567b8a7610b2b36c1c3098159761a09460ab230564ac847afa3de0aba0a2c5430f5e0512b1fc17b009558c6add80b8ac5f48644eb40b38166007a773c2831dcd58962c285930c9129de540826314ed08762a1821d02890a9e8f782a6ac471b14155562188da0aba92dc6b124b54e6e036939aabeb137c26984dd184957c66ac82a789160a9c24455e58b62122223bc6b1055911b623b846caa971ac4aa552a986564aa2a05d40b218d576e3eb8140abab300c6e18afaab9f2f1c90c8c0aab9b1664ae0c01b022d56460ad81e4aacf1f5c6e1553fa23244c41e18e78a73715549cd8fdf069e1dc2a60d4c11af9535e1a786ed2cb5475e8eb8146a8c3150c10e8146a6eb0cdc9ba533b8e6a0a0499d545f89be1374552544fa036391c0e89060a88701ac036951aa883149ca6b542b8a4e1494602533da3364cf418653dba2ea0d7a9cbc5430abd462e28484429fb70c5c8c54ead9d5a084c7ed527786820b828f3d05f205208fc86a4f359f06393c0918f34a3cb137c3895177a0be391c0948f328dff16542c586fea2af23548b081f7069a4792699d2b12431090e1a0824299c71aa4ae04829880602d48fc4819889e54fa407c4490a421184abf48039b864634ab647e78a724e5a149d1571a09065e054862b1a6503ce14980f3105214040cb8ade8a030d2c8bb4197823e2cd41a08a85132a26642aa92130cb61954326834b0eda0c7c0cb8b87032a2064407880722ca22145db83292c421e5ca19853b01522e920cbc34b0eda1b24909864d056a487ca208bad0a8e2ed40f8831f06822a1408584d919ba338c3f387e50fd2140422d845910221f3c8da82ed1006206409984a510aa065c0cc807f073520a641480f2a2ef0c9c1b34d65821613641a0956699430d0466e49b5871e3bb240cc261103123aeac888dc903b064ca7540f381e6207456f8bb905262a146b28b872d0a1524a7387e911be23ac59a80cb2856498a475d4e70fce20443298269032a49dc07c481d81e62ee41498a851aca2e1cb42854929ce1f9c3f4881111be207459a80cb2856517a40ec26f0ca6518240cc1f1049503ce6b2829301e62b045f6968510320c9c47582790212207415e48eb832606545bd8349019648ea40ec0f70636209441187d70eae45dc62d481995822c8c0b18bed04f25a1418d88190692032c07b8109052e59a440e84fd2c5d1f7603884c281e723ac94291e7064e571c6b2968523ce23ac0798ca12b9e1f548b08cdd17c2154419387dc81e74a1410289b513722fac07995f31689479e4758d65052620641a49579250a2fac575862902c609bca214819903209a41378ad091d7359414988eb064e2a3413c831b01ee539c3f191610fae1d5c8bb8abe91d70a4c6b28a8d04f25a1418d873123ce5a7caed8349019658bc19487569033588c40c8ac116462dec5f6816303e209e4b124819a3ce513caea87310ca620649428aea90335734399831b02c607c440c93db0c3e0854402880b22c20d8466e95cf0a7623aaa27d44f2bab4a145a2544fa89e2c84499893701e5513e329831b0e62513c0f8881917d5479e5398a7f2d1e2a326b2c34723ce2ee4abc834505262a146b283272021))))) (q (q (q (ReplayFast.packedGroup 6 0x15ec1ea8d952416177c6ec866d1aa517c62bd8c732416177c64582c3190619ac63d457b8be20f1c1e783af034a4a4463d41a782a61a0c15d857b0ffe069a2f8c1a505864cfc64183af25210b0e0ac85b30ff906966b981a503be17c416185b91afd0b0e16181a502b235bc453c7390e6e0dd4b7045f18cea19c46ad42c3a42e31bc0d281df1af6069416187390e6e16fc1b9924b1a8e19b46c142c3878601540e28d471ad60b0c45385f10cee1c0c94b8d8a914f00a445353cf8e6e1cd42f286f8a79b19dc63d4db79b6e0ef46e8533f87923742961d20b0bbe37e46ad866f1ba14a5e9958dca992332446e347fd8e721cdc1ba9628834b485c0d28d6b24161ff46b788598bb207aa3fec1a51ad6482c90b8c6f038a0e5c99f8d7b0bea175c2ea8d471b0e4a5c3fe8859258635dc9958d8a834b485c0f5921718de4f346b783b71a5a07146a381a50baa4f3a0d2cd471a5a07140d293cf8f82360a0d2c1c50e721cd4331823503494f3639c873702b20dd499f8d7b0b6658a299fd2170bd207aa648cda9076e324299bc2bb19e14cae39987350ade1e1a63bcc7718fe36cc1db8d9898ef31dc63983c11b1d31de1d983cd18ed4a5e6968d83252e220a981c0d52dcd1c263848d86a5df4bbc1dd83c71b1d4bbe6d783b51b294a5e6b780611a5949463848d76a42f351c0f18dd31af5482e39c873702b20dcc2df85989ba719dc6b9489b8ba6071c6e9889b016d4496194971ea1eb083c9154e9f841e3a7a86dc5bb22d1435e22886271a4917c62ce83b50be13dde2ea85e103d13c062ea86049d7314dc6cfd33f0921363618096089b13194c7bb48b7866e150c90b48b5864218a4692489f8e6a4cda426c327115d1ede1968535285d1c861a596188af30424ab5921c8707100c45b41738b5605ca1bec06525d905a615a92aa80a3014488f9101078a4492028c05107064442028c397077215e2018c03100a21c7439090db075e05a473283c1218212fc6cf41699b12362c62f90c10772433a018c0510e321c7487a8d891b161c841be8e650ff6317c86081691f3e01943db81c503c607847fb906b206a16a401880e3109a3ae499587ed0fee48bc95588b5056a1254a7c484d9b16362462f90c101a24a5c78040318a6e43d47a592f32a8e00c4231811d0fda0ad43fb92aa8f6f01941f892ee82d31c746c580511b120df47328c5f218205a439090db0e3243d41f885d70c0a12640e281e303c23fdc83590350b52174c45a885510b646dc3ff932b1ba63ae40688f0086fb1c8438e90db1b3e014438e837d21820f8c25f437d8e3a01543db837d20691ede02887190e3a43d48ef85ff03be41ac7fb85a9004e435c75c92cd0f3f433c33a90ec86fb1c7439090db06fa216c929437d8ba61ffc1be8f01113e41aa1bec06b0ffe0df40e6906a86fb04a495593031e95014638e906b216e1c8486d871921ea0df47328d8d10a21edc014879f21e240d4426805500a243047cf84bf0bfe477a426c081038a2132878c053039a02026cfc1271f3d22a6022848e909b049c8ef8f9e86fb1c74835879f0e321c7487a90b70b4e1c8486d81690bae433c06b8eb9082a0df44238851245e1e8c42688a91b3e430484bc3eb0c09367e017866f21e222d481a91df00ce06fc3858f9f046a3c0402f9008916b174c92848a9892a4d5c86084991f3e477c9299034909b07140f1932b1fed1e7e38e90b70e424f3486d469fa17218c61d990ae8af3442c1d9911e8aeb19d484b4383876244da0b4d3cf02d1068e14a8f3e82d3068c2fd85ad0bf21c740b487e7154d05a638e85b31fee1c7438c85b30b62068c2ba816902c6068c2d885ad0b361c6438e870321ea42dc87683831096213445488b50d3e15e43188413219d15d62cd870321ea42dc7fb80350aea1e7c1c141a38e3a16cc2d685b11b3e42dc8768ff70c4e18a40d14d9f8e3a1c8438c85f90b6616b42d8920b1b3e5994139906aaccb2e2c87a90ed1fee189c14a8bf31e965ce429b84890866039cb324d9f851e166c6cf5743a2ca32326cfd0b721da3fdc3138629006a367aba0d30922a951fea3f9422a79f1c7439085b121b642dc9e6c3c5219d482e2d885ad0b6617e438c87210e3a482c9e793ccae7f14c4244555b8a86157c9048d20a79b5c949e6955b161209bcb988b9f2e7b058c7ea555baab65cf40a693cd2e4a5c9cb98973f08a644dab9fcb21176e31040b1844f1fd5556eb92814d00fe137426b8c4d0dd21b842478beb18b603bcaad573d80fe3972b9dc7d72a4d5ce628b850909115cde2a593e6ae6b14c424497338a1e15c2869cf4521a604a47305731864a5b541b357299cc2418c0e98ff0ae4f035c21a53cf8e3a16b4876871d0e425cc438c85f90b6616b42d893cf2e51331e2a08cc6a79f18a4b9697272e662c1426993cf16055cce26e84d7279e2c5ab98d7290b5a16cc2fc871d2e62053431486272e664f3426e8b00ae674f349a657318b5a1c74876572b80ce06fab94c7210e3a436a9e6c3272799482e38e87210e3217e42d685b10bf65cacb94853724155cbe28b9330ae5b02d41165729829a5ca431390ecae532a7cb948aacae571c642d6871d0bf617e4390814d2e4a2a9c55f972989ba436ab93c533253e15c29e7c537279d5c96194874aae47137c2b0572182120cf4a30571f8f061d328b4c53109c6) (ReplayFast.packedGroup 6 0x4594a93916f01de1a5c248407b800612542668a9113e62a94297872f13fe157444787d722ca549c6588dc322de3234077802b013e104405189270c3e10643168623105e116c22c869711c60da400e801300160dcc00c84f71bce1c0c4c086a323664b1c45988f7264202343c9807b0f21000e2668a9113e62a94471852f0e5e0da400e801300160dcc00c89f909c627fc2ae888f0fae4594a938cb11b8645bc64680ef0056027c20880a3124e1a5c30f84190c5a188c417868501be20b443f80031bce26048d992c711ee4c84046807b80f6066c71c4aa58a8e27e42718aa495232a445478533154b150c4ff4a918a5e0dcc547853313fe57842ae4a8f86ee0dcca4d842f0c3e2a2e04f8caa92230ddc1b983790a6e1224998842f0d2e187c04f874292070dd41b983d3078243da47cd095093a3e0a453c0d711433b247f5820d21092126309861704b91fde2be85870c891f0602a8027199d1eceac888f08e131ecc72546d7864218a429387408dab1c5c2da874524e5168e106802d082e05bc9138700874f4d6c245437f83aa4172161c3b11092368a119c233157a17bc61542338bda17ac55141a58a6a4492068c0490066344c9c44033806635ca031c6e5098100ce01981a50092147428982c300c60fbc630808c80c700cc90580630bc61774b694063846617a4019920b034a3dac03185130a3247dc068837f0b462adc55283a70981168e92887091bdd0dfe01982332416168c1bf85e72da51b2e191918f1919168e1198033241617841bfc57b1a8d03461198033241603441bf86d701a208cc01985bf02b21b2c6b088a70af50dfe2ef85e10af6168a068c2331aee1c240d280331ed617a48fb82c301a2018c55283e5070e0dfc36a46d78c9a4c0c16146d59b76125c87546cb9b7e381c24b8de88b47353c6b184971aad15ee0e78d2c84670b0c019823307e235ea119c033058615ec0d280490a3a144c119808c8af700cc1f28c72858731bc1618033241615ec2f38d6e8af70b0c06881a51afe34a46b780332416170403185df0af6351c6c185a31a590b0e1cb873900660dcc39b85bf155600cc90582c318d64f343378c830baa322a161c0d100c606946a386770cde1b547018d41058634a464a86ca8dab00cc9058063034a17546fa8d391a52325465946cb99461f0465d457b8046329a161cd61039a3502068c033241619c433a86671ab617546b04033806615ec1618d7301a21b2c2bd45a3847e168a2bdc57b06fe35fa019c0331add1b2e3388d728b470734029936921e100ce6b983970e721474289873518ee00cc2ea866303a3032c22240338af60dfc0198df501a319d46ad40338af60dfc63b8d6b072e018c0d281690e1600cc76f8847245e494c3388d3c806700cc0d2870b0b46074469381d901a2319a0e8c03303a2073c0688c6a8b47328c0e78c9e86ff1ce4399967082d31474b7940339ad615ec1b68063034a1ce439b87330e6a05640b4803306fe168c36a85b31ae6104c54f8ab111fe23e455983810b32211c2e085f30baa175c55786670c42381c36587928dab05a4077850b0a3248cc1bf85a302d200cc2bd836d00c6069439c87370e661cd40ac86d71ba2104c55888ff11f22acc1c086210b32211c33385c10fee37e43c9924b0bba34e46fd86d525551b5e1bf867106fe19cc6a9437f8af61ce4399837f2ce237521bfc16901de54ec0b480ef0af6018c0d2850b0a3212442de837f1516240c36b8a9f09e62aba36bc5130a3a0e5c22185130a3a069403183971516240c222870b0dae13cc27889108daf069417f8735060a228455b8ac30d921b5c16a8a8e9517139427193489223114455149038b7a0e5c0d287390a3a1cdc28982ff0e6a0c1445086c91222240c55d86d115160b54925844292231b2439c873705fe1cd418286cf0da6244454882d51557492cb6948a18b7a1ce439986410e6a37d49b390ea86ff1ce439986770c82357a0b4c57b00c6069428587330e6a146466d9387091235cc450802f082a2a7c47f8ab306fe13cc27284ef108e2abc55587f70d9e31ec63f81690cee1e1c6b34c7f8e721cdc39981590b6616642eb864121d531ee3388c9102d31cd46fd93cf0dfa05a469c48a19ae6069466d93870a32142c244857b00c61ccc39a88a118f6104c54f84f309de19c43c38dfe98f706946bf8d29194d22860d29387072e32444508c7b18fe34a42d38e04914316cc03181a50a260bfc39a83050a320fcc9838aa91142132c16b8aa11512042c36b8cfc98ff018c0d28c7b1a5231fc6434c918b66018c0d287390e6e1ccc39a815908262a7c47f8ab309e613942778599155e2aac2eb86cf0f0e382263fc05500524e0a63dc5b30e721ccc3208cb698ef0e5cb69457b834a1474285842f1a5210b2031c0630af631ec63b8d8f034a0ebc3048727192131ee63f80630af611f463d4c7f9b1e0ebc0d28d990c1131ee6b78daf18f60ee463f4daf877a0f046e54d999b1e018c2bd81a50a1614646cc8f6b269631da6ccc2f7060a53326c7cd8f00c615ec6db8c829b1f15ec031923d18f60f0c6d740639b1e018c289857b0a3a11126cad2ef1b3a0ec46e84d8f875e069496c45f18be2363c6d983b11b95363e1e283b31b5d17c66c78d95077236622bdc3af0af617c4639c1a5252115ee2bd82c318e6367416192c298e7)) (q (ReplayFast.packedGroup 6 0x17c61ba83730be101461ba83730d0a01421efc37506ee0dcc1bc83df00a215b42b385f1099214821efc3730ade15942b58da91b4a460a1c2c00306ea0dcc1c283df0c620f14856463186ea42e21efc00306e60ee4318438580060f7c1c28755078e0ec41ba90bd151e43023aac3df00060e141d883ed86ea42ea1c2c3df0eaa000c1ba838507da44641db83b51cf244c40f181e11fd6411484280d5114e226c78743ed80060ebc2c5858306ea0dcc1f680d7105a524442f83b7143239f242fc09f19621f7c4698c8d0c3e45bc34b87550a5e0dd4005837706e6006488f8727149621144cc9331197202e2416c3cf2a3d0fb63aa80030b22162c2c183750b2a20b41f687df11a63234445861f083224e476183b7076a08b470781e31d950fb641687550a5e16442c585830b2a549c6e180ef1272379c4cc81750656462418082a8870b0714001837506e6158444787d722ca239ca938cb122de3234015809f0b4e187c21a838510a21e8c0b78feb2bb226240ba892d042241e4b7a83b503c6421a1efc37307da442c1ba90f72206000c1d7858b0b060f7c73483c3143244121efc37307da41bc03c800313ba441c42f87db10c20f7a42fd52701de0dcc1f689dd220e000c03c906f10be45bc34b80d506ea0de4462849090bf233442f83df8ce60f7a4eec73b0b22160c30f8641191a103c46888670ac220b21f6c37506e60fb44ee90fb0cee41b24eec3ed06e60dd400190f9151e44021f6c755038a000c1b983bd07760fb4737911701ae078406a8ec1207e41dc78585d326590fb600189dd07760ef41ba837318c20fb47368d9501aa114c1ba801d00260ddc1b988c5290e0464519810b1f4d31860018a8f13b92a460698446951f160c1d7858b14331c9c30049dd86e642c247fc0d71d791d5600183af0026002c046800306ea0dcc3aa88ff1206399c1dc8e6892070f141d98e7091ff0ebc2c5858306ea0dcc47f8e791cd239f473883b5143123fe1d7858b0b060dd447f83b1078e39cc73b89dd1ce923fe1d7858b0b060dd41b98e6f1cd6399c1dd89dd1cd91d5600183af0b16160c1ba8373151e1d5444788ff0ac20f241de83d5220243e44ee90fa91ff0f34481475580060dcc3eb91650eaa32c4646809f0c3e10d403f88fe951f000c03f89088eab000c1d7858b0b060dd41b9875511ce240c88590f70786440c50cd49113bb1c9c303445b88b6549a493c2810656506a488d6f11b8522b61939662906f223c2b046ff82aa055c40b445984d647ca208c52f106e323206fc7a90cf101ee2b785650ad637746ef91828007000c06f84ef00f5037e22c85910b160dd41bb80df0a0a111422180cb0cc5037e06f845914ae000c20884f3124e1394aa98a3288b31554009845911a20d84658809f0142000c06f891109e6249c22c88d106c232c404f88ad2a4e03bc272873506ee460c23686fe915b0ddc1b98537085d11661bb8373191a187c998916f0d2e1cd422c88ad1ae2460a456c0df00062444279892709ca11e437fc00b003a006400980df14320c8c37f88ad13031f7c4699200915b2a3c005801d0032004c06f8a1911ce22b441d95dd13321164191873b0b22162c2c185951962370c04f8419127226044ee834b0ee219343208679236617b448446ff8a1a28cc39a86ff152225ac191852f26ee27741a0971d19ba266455bc7e315570c94552c2811a392a4629785910b16160c2ca8aa511a20d846e18de715212a962c8858b0b0616544458845152324e48bd899892231044282891088230dcc1bc8410943b1a5c9ce491180060dd41bb837315211a8e06a83f681bf116435180df143a15842668910943b1a8c06f83732bc11a8e54786a3111e239e3eb91651962106464646a388b214bc9cb462387ee188c1fa40df88b214bc06f8a1d0abe14f447340df80060dcc446888f22c2037c35148e786ea0de42b0855f099a14fc2a08a1511ce28ba548cc6307ed2a3e22c8373215d2876b918a22941f03bca9348e382323e8a459c56f2215116600188b311c620b422c88e30eaa13943f1840f0a5e1cec2c8858b0b06165427789ff11a20d846588dc31bce027c49c8999146616442c18ca112d6190496349818a1a142c4c049ff864648024c0d4db06b626ec19a917b12d5249e2778a4a91c71164266852f11c61d543c9c88f0f25238e22c852f124e223c47149278a5e1164471888d22c20dcc3eb8cb1013e4594646861f086a116406fc37509ca037c50a88c511ef02ec6fb48e3899a1e4a459c4ef08b120b650e8537151d1e4e2a1855c8c47022c301445988b201ec39d85910b060074009800b06e6006448886411432188c31390b48d0b159c2b6918288b30dcc2a187930a5e157422c891108a2134c50a44598a5e157422c86848eab0c8c3eb916529ca32c2342c37912221a148e786e108a228ba342c45109be288a22cc3730d4623641bb8379239e1d54a87400388b227fc001852f06ea0de4342882d0ac2157c29e853f0a8227e450784c10dc2137c501482d80060dcc3c9c88f0d471f5c8b292392a4d1a1622c89ff00062444316c45113e5104620884888c4710542098caa88b7467c6464459800601ee1b983790a6201ec208c48b06d31a5c077939c80f70dcc1bc973e800701ec001853101be1f8c0a696ef1399066e39a854f2305037e1b983790fae) (q (ReplayFast.packedGroup 6 0x74330895692bb02ecb134957803a24e419f872107da1334326858b0b060dd41bb8555088a02ec4ab860101aa31d44ae852924ed255e19f855512ae13342b0855506ee0dd422289ed01aa355a4f6c8930f5222348b080bb06e617a433c861f25360d2c2a181490682171c6a0495786ee0dd422280bb067e13342b0888d22c2150c0a4833712ad277604f91b0929309a48c9419b8a6a066a49cc01d07da153c1bb8375088a004c069856b0142066a48cc0b523d50746b8c8560803b00742c585910cc60fb432681d08e375a540a741d1899a0dd41bb837301962314222842f0aa2153404f80b5067e0744522894919e60c7c29495db111d07461a2852927f100762c585910cc60dd41bb801d0a9a07422cac0330455007600e833f13ba0fb4266864d2e0e188a146d48d291500762c8858b1272153419f85510a7a1454282866307da1334326871b029e0d2419487810a52157444787d7067e14a42c585950df21ccc00e84f713da528c48c81f7061a0a346459373142b03bc04f813c923316442c186452b6224624f6c01d002604642c58583001651f416b82d925ba180c1808f6d1aae035c11494a312311c6e26685910b06288c50a94b3065e191429487490e3627b2511c3492af128562c585950df227b42928a2f1446554c50a49ed86ea1574446916111aa516c51789ed08a2447a4f6c9ed145e29142b18451093a4512501c32d285924e62c585910cc60ddc1ba81d086f30ddc1b9837908de11b46434197863e065a311c00314cd171e194877706cd0fb66b0858b0b060dd41b986230c9a358449c833f07da280c2a18d7f111a23546b7945b0682171a6bfc939067e14a46bbc4df0ab935be46a916112720cfc1ba837706f2150c0a3814928b6040405d84c3088a155466e8a449ac324e419f85910b161c84331837506e60de406588c51ac2122a6b1c53b0c85358600e800b06e60de47974d5786ea0dcc1fc4d4192c6189c4b94cfd862e48024ddc7d7294526ce29489ba9323458ca6549578682255a390c72126a9254626985272e411c863bd811f26d61c8419e89508e43150c2aa87210d921dec1a5825f19fa1f948b08827236a2234694899109a6042c25184fb0ab926464d994e9132134a6192836699fb487466e89b299cf14a418a88b6994f000c4b94a3d800628f263ac37506e631d4a4883b518ef0f0c7344c7586ea0dcc87b882d223529761aa814e94af21944494a5189a6042ca304a4b804a4baa519d567111d26260018a5c86ff0dfc86249199312370c48c49dd8a4e14945144951868225424ddc55b2376528a4ccc3412e3925ae13c966892134ffc1b347c78da243aa3abc0331ed90cfe19f814e89571ddc079433f895603cc2c585910eae294419f896b0956329c00e800b0eee295c331865301fe3d1a3abc73b13b91d4e64684afa33a516a19fc33f14ae31d419f811f14ad0cfe1a484af067e15241a284ab1332329c1b382f10652294429792b12e3a04040848a330f8e26ea19fc9dd149612bc3a98731069212ac4cc831b194e162c00e85950e660ca480889bb051a1bec4848279067e1b44673830d2b921d5a484c01d001603fa257c4ab194e162c2c1801d001612bc4848c771496180c2f680ff1e8512be2558c772c36292c3a98ca70b160074005859513761bec36880ff1e9112ae19284ab121233f452b8d29095e292cb0d95869a5333f452b8325194e25ac1a08d29202226ec2a48109256222245284d3d83e209947fc4d2992d633f452b85910b160dd41bb8c7714961524aa98a330cc6341446f87e9197e02ecb754cfd864a0d2c1b38c758eee2772257c34918ee0d9a255c37306f2000c52887332d2a14e444495b10d861ddc52584890c3e31d452b837706f214845379553137628cc1408347095612bc16b4ca781de329a667d3f30e2932ee1889376994f03dc653899899670c5c9bb4ca79916277264fc6d31f39325619286bd28213246192941099170dcc1bc86c3190f14e42484c8384f21b4c15f4c7f8da206548194c7b9fc23f440e68e3298ef1e044ee4c7386ee0dcc31f80b52361319e8c6813e98c70c5ca6d4c61850220de1a382d28c93000c51485910b06002c1b98019017219244a180a91b863b0476d87d7082620da547d1bb0ac128661a193f8941304042b149f9a41215620c7c1e3031d24e62a683ed0b22162c1ba837706e624e422280510196198c3bc857101aa0fdc50449f38a5a5c7249cc9390b16160c1ba83730c02180c04583f6939b14d42a787750ae124e61ba837307ea0fb449c814d139924e61ba83770a9a111418a80bb0a9a0fb41ba837306f2034c8f5833713e614b449c87d522c25bbc0a196b913f124e609f80ef1271282629a8003141124b63138629125923e647c907a93cf41fc7ec82131d511a7e00189e68c630d2491d43ed87da0dd41b9863107721a7a318c63106ea0dcc856463187da0ecc1e2863093bb000c528493986e60de48de45a58b4a43d245fc54b0ae10fb61b988bf07d9239e06a8f0e917f42c41d890c29117035c762485f869e58723aac0d704591a161068ed68be35b0c1e083d7079a43ea264c5530a410f7e1d983bf1cd905ce01a817280f7150c19e96e280a3153445f400380060e141ef837506ee0de4028807b0ade15942b583b11b8a371c290405186ea0dcc2f884c900a1) (ReplayFast.packedGroup 6 0x48e146e780021b9a6a9c0012931353e00094149a9700049fd4d418002496269cc001249534b6000921a8f2f00043cb45998002166200fc001003d2426192890899cf00f403483e5075a248c1ca418f8076063a66dd3371a59192629385410c9132de7ef82d7037505a60b48dd31a8d328e8ce8d20990f23441b094a298eb1c5c938848a949700cc68641699af6362c0b48a4b0e661cdc6c58ca31522142c28c8c752bca321a637ccb718dd321e39b8739190e336c2c6860499b71cdc39c8c871e021ff4b694cb78066074c6864c87800256446434c758e661cdc6c58ca31522142c28c95e5000200cc39c873718e9328e00080330e721cdc17b830505565aec3918c7598ea16642ed81e50c1131d62c696e895231c8cae544bf806634346c2829519b50df60198a911a12328c1098d5e82d300046bd8d8b0e721cdc285851902d2292c25f815b0bb607842cc837d0b62122a25fcd8b02d2292c18482f70066035c11487390a3a1cdc17f850b0e660c1428c8cb705aa1c7425f8ffd0c121614b5d8c74897f362c0b48cb7060a0bfc16a84bf2da52a3e5478d4e996f1ccc39a8cb70f0e32dc3998735029a1e2265bc7390e6e4a2c0008065011a17d42fd95cc994f00e432541699b1605a4525c727265505a66c582ff060a05a438e8a4b05a607843044c9d8bb60784a76416981aa05a2645c1c71a5905a62898519098a4d5c0b44c75800231d4643c5f525d131d6ae584890b621fec321843094971c745254c7383aa071c69c4a91806631cc5488d1e98e7083c1068cb698d7035c1144a918422326a547cd271aa6357c1618d4a94cf00cc6938d09039231aa525c7370e6a3272522c57d0df128f622f84e3091128be93a91e8945300041a681f7050245ec9e181392b2a56ec00f94432c1527261a5958c93530c0417982a893134bf47f5421782c6085a059c001015e02ca4bbce591cbe0eec72d4965800216e4a5c49638002167c0504721800e4a22311c6230e423b242098ebc8e43105c20c91028c4744cc76b8415221d113618a94da86ef0a049cf40519072532a000c00100a2053a1bac7ad29950dce2a78768867f0c54b1c40038aa64f9a000c9631452014419f80030a86157c44688d506e600043118d0519a2329a000c73312c628a4028833f0006150c2af888d11aa4584000837506ee1c8422683411a0a051c0a4810b01765bac522472192c628a4028833f0006150c2af888f0fae22348b08373064e00041a4926303ee25cc66880bb028a052490e94a302020b7c4e489a9027e4db4163812301aa31e2226d16106ea0ddc4bb8345292633742a88964800728a4028833f0a8628bc3bb896300a20cfc2af888d22c20d2c39080011312137cb90844d017628f42a987710dea000a226c00106ea0ddc2264a3d9bee28f2517c001288d28a60288529067d258e028833f08a20dd40008447019602ec1bb84430aaa14f41b98a4b18e628bc51489629497188c6538a29a2be32fa226c5550899288e1a3936c93f3150468249ed89be004a4eec5411a5d27561a18d888b8f0d2c2e349c39df65a4c85349738692468a4abd14f20ae08fc8544943a042091c8524939821201ea496c3272b8d24864fc93be8007000c4e1489981de04fa3b5c77724251d1e34b87148d470d1466e462d8a4e5bfa1f6d36307da07540e3902a8b230d0c930458b8652590a2c1c34b0ed51566065825a86e71564000837506e61d1c000837515211566028833f0ab2160c229862c8b07162c86385910b0619122c5c58b0d46187c00086730cc9162e30f85590002162c2c18375125a18048c5971a8d47000489d8669210d1a7e109820d211115661ba8001088e02ec1bb84430aaa14f4a87869f099a014419f85290aba22348b08cbf0ab11a7e0008375088e0dcc35146498f4a1d022cac3090b2915ae1dd83d51ccd014600080508ab337dc52244339f923f540e68e3087db406c0e59060870b0ce4b7b4379a216447c1db8e7c83370c94808401d841e3a8a00cd015039e3f4a009ca8f2945002eb5a945a80030ddc1b9801d0e6a0004005853b2cf6187c525400b8002007449c833f07da13341ba852900061554330927b12e602ec93b4001803a24e419f800107da004c1c2800a8027155439a801306ee0dd422280d301420de2005c45114510006000856b12ae00741f6800b06ee0dcc00c8559033610cc77780b8833714d40cd82f5238115662b5855912ae0fb4266833f0ac222643d68649117a2482324c56111321eb444780030d3e1f5c4ea837706e6192418f852913ba050234fc69f128615a619b956c800315ac2ac8957003a0fb43b280010ad20cfc39085390f1d27561388ce68c9324846e189d480031cd4009800b0032460c6be949b017224b40008775067e339c490862b13a915ae00e89570ad6187c39a8a4a8ad716442c18d630c8910ce39a854f0ad616442c1864306ee0dcc8c18433125a35f22acc01d12ae1cd41f685910b060ddc1b98a230c921df43bb86430ab2460c6be842d1259156629b8523067e133400189431452150c5198558925b24b44a1862b14511926511801d0e6a0fb432483790a725b04a33464992ae16442c1864307da13344f685310a6e192419f49ed93da053419f49ed92ae0fb4266837706e64cc44f64a238aaa00724f6c5910b061914a33864892af)))) (q (q (ReplayFast.packedGroup 6 0x56470a90958866395672381c9203538560ad81590866006c00480ff02b6058c0e381d312e63852502c15902b6245c0a6899504de39540ac815b07da07140048011011a0fcc502899b09be417a502c5930b0a004400d85f112f2045c32181091f2d1e9684a907f064a01e43d2814d21e229340458529140a03dc6f384dd275d43c63d290a58a5e570c64647a5933e022c0a6852f12fe265426e85430f4a323284ac15b02b2079483fc90d0a5e0c94476814d120e379c2a187d50fbe4584469921d232223bc2f8890aa04305740af83272d8e5b041864a47948e265434e8a4c9fbf18fc19796c69c87074c0e38e429e4f25ecb2389d09ba7002400d80fe8be3056c008801b02be0d1c2f8883699f74f44aeb4aa78fae45946e9483782b6057c41b4a1d82d20e0a4ebc9d7029a287407b897b09e222fc18a898d2dde458441c8aa7067e2692553c97b1bd2536c4bc4a1d93ae05343bc80f712f6269418a8a1d1483516c1ba88e0943b056c32686530ab2252a4ebc14d0036002407f9021143a29044f1852f2a4e14c43ea9161154e1de49ce89e90d2e0d14aa3971d13ad2a9e27888bf19f6275c6f48cdd068a27a2520c31b066e29043bc85670ade532c6569377107214bc55396bd1471290619b831b0022006c52084f1117e28e408c96ef02165c743f18f270a5a1f5c26b8a250276281404f8fde917f14c445f4a41866e392c297971d20fe29042a790898a6213c42b8507f8a9613ac97f4a1da04225ec4cf85312a4e1f548b096ef131a2874aa3503f9076532a810c4f12041383e3bf8e0ea043006c00480ff0efe14d435a8fefae661232728c77f1b6933eeb1789aa99e31ad4aa34cd3953e334c00d800901fe05740088159022e04247918f67029e13c47c981291c4a035c7bf82291d2208344b94cd380361c240ae801102be334c186811702120d8c7cf4cd38022006c08b810919e132b618d9644954f14a42978a530efe298a550c5532c811c26008801b0e12045c550810919d92a8600d870900122a7c07f94b112f11c2617e815b0022006c0af8708953f057c0ac9516945318a44cf49899276245c34e893e92e703dc48b49518e3a180a481c6f525ed1c2616985f1ad320b522cfc2ef05a5166e3788ea2853f06a48fa416d826e04e400f87f92949010601f80b9085a121c6ac82aa80070d2419281f70006010418185150a3e5654154859f02da32b212ecf911e7e048c72d40cd84ba358412b4041819a000c1a4832506ce010414f8227295d0a7ead88041819a0d2481f9179064a466c0fb829f22b2060c0208cfa853f033405a8003019a089c15785b5069219040698848819b40fc8bd834922f207dc19291890452060414f8db3019a334a14fc32503ee08a41a4903f258e16e4956919b1b32498c0368972800707dc81f83250692000c9b99595061905b6037807504ad000e1a481f700064564192903f053e0c340ba96c71452034c12b84931fc5000e01f903f06924f0c0fb8cc3064a187c3098025255a000c2db80d32041000e81f861f004a45ec113834903ee41fc2be863b0b5a034c12b816d0b360704a76849300e20fec0eb814d07be1c24001908887bf17c4728890307be399a384ca89154e2a8c4a88aa08b3741fc2d681d082db07dc1a4832520fe18f406982570b5a15f42cd903f0c3e00948bd803f2786330c1b382270c9a0814147823502da074606b91aa82db15bc266835529da124c1fc81d703a209d440991b702da26249a48fea83a31c2454f8aa308a207420ebcfef20c2075c7ea4fefab7a3fbc0ec8e30a1132aa4af98aa6a0ff0d2481f861f004a45e4192919b007e33ea81fc325060a00cc155834906ce1ccc39a814d0d7a1e1a815c1e707da2392810cd3904ad40561408a290e6e00cc2ca8c6505553fe62a883a124f5322664481469fbf14c41c391c509de145c2454fd9866a098c4014fd383fe5c527e8d4e1088e040432692809f4f19849314f6d89a615727a4c7970ed93cbe37886eb0b313c2e2698cf28f570ce49f887ab067d0d6618b83589ddf0e842614edf83ee475412b919912ca08a276dc61f2b61319e18a8c67067d3b5e3eb91652c913b06077973a9d531234a63848894af295c20d4ea38aa61da2725c3391c670c4429796449c1f14d49734e09aad6051a703c7d722ca549c8c0873e9c0b153c29a876d0f2e1dba701c65b0caa1662112c221044a0c326ffc5312e6a15c428794c7091937ee2eb86910b3137e691191ce910707344414def842202aa049c093007e0002359c629110a233c468880906c256e4a2595268d4f0cbc35386b3238218d42cc47978bba470430987969bd31b8c6874ddf8c26177c2cc4dc78a92371a6ecc7d5118e374a6e8c52f2dee37443654dd3996232346e8c09f1b57187c6d54dc7868a458446a8cbf0eb602ec3268dbc9b8b152c98f455b8a86475c2ad4dbf8aaa102432a8448800300048b54cfb800233ea6ddc001255136de000967c9b670004a0b4daf80024cf26d4c0012a05203e000880e99c700046714da58002599a6d1c0012cdd3666000957e9b2b000492a4d8f80024f9236fc0010dbd362e000952e9b0b0004980489f8002227a6c1c001244935fe00093609af70004a674d6f800249226b1c001259d330e0008cc298e30004638459f8002167a6b0c001297131960008c649aaf) (q (ReplayFast.packedGroup 6 0x10400b8349068e0d2c19889d705fe58442a485ff0e12099448b8935063a341429393c88e13005c1a4891312ce25642bdc3210c52114c692442d82961cec020801706920d1c1a583310b2616342bd89d70cc658442f485ff05fe181c489896712b2149c21642ff94a6269417f89448c0f164c2c2873b0c86152438486071452520a303c2790c0d1c263848653214e1c8c85146078e5e5a0c46c8d048af716342c285970df61b1c854815b203e004400d82bb022e3e22027c0170662013a216c4530c52459a0a5c14b0859142e0ad815904c206540b18fc6885b005c1a5834912ea2514132834b068e2714084801b0022045c7bf414b8082005c1a4814b12260d1c1a4894f12961cc4008801b022e042421687e32b6510b61a38349129e09e418c8331103e205c7b28f7e8297152400b8347029610b42858979137a053469789b68a17006c1a38011022e165c1a5858d0df60cc4285899b0da204247ce450b8e6209e4b41968b127510b60a58731002e0d1c198842d2d2a24fcb58899e885b5a544df414b8a92005c198815b11b21f8c0a480bb06621d6c1b1851c8083005c1a4834706960cc40a58041127e298c4cf89bf009e25ba020c041002e0d241a3834b06621cbc2a1842d134a25144e28975063a07c413c88170fc64872216c42d002e142c1a38349129e004400d811702123e7a285c0410a86142c682451d8c9a270c120823f1de5146626e97208a17010400b834711be1fa428594e712f1142e4dd88d8885b0d8c00b42ff86421cbc4e2897504f21b5c0d2c1f12469010602089d7002e0d241a3834b066224d452989b712ce013c4ca414bad2a0102027c2790e625a0c3f194e680831a5c00b834706960cc402781a50082251448b893b123624d436893bf2d0e236a020c697009e005c177804106c61d2a020c04f0b2e005c1a583470b1a1bec1a4861f0082266c52f89bd2d1e25b2020c69705de587c1a5834706921a5c0d280410662164c2c6815b0ece0bfc4d289c512ea0c6413c82650a8607c4834901b20ca3514176824705761fa40a542ff8e62150417f8979129e0994682831903e259e446c42ff8a82056436893bf11ba204417f815b129607c413289432a810bfe3688319289241a41038ff48083294c4db896700822652027c01706920d1c1a58989085a5894027842d0c3e0d2c1a383490a160bfc34e89a50a924f04ba188d885ff142c190899b05fe297a216c59706960d1c2c686fb06921464190850b0c5243ac216899b14be25b413c85490b211466531899f137e5a3c4b7450b937a1a744bc42ff92da07c4397833105fe0bf434e8279106a238468a8923146910b634e89a50da225e20e4c4ef25cd013e5318a59133e26fc4b780418632152400ec1f12891005e0278041002e00743998735085a07245318a5913ba267a0e4c01d002e010402781c8885b006c00480ff0b0a165c39986c7132a291c07b8ce48393006c00480ff0b0a165c39986c70e6a12fc4cd8995134a149c26f834514de51844bc8101106d013e00b801d008205a42c285970e661b1c285851909de374c2464041802e275c00e82f70e661cd42c9858506ce190c020804f2c221c24486890f120e150431488b51abe19dc6fa40418b261614399864302d2056c004859702be2a4438e85ff05aa01041be8d47039223b447784bf1b0e192c66d41c981ae31ba020c15b02b223946a38c8b1a19005e00e82f702be05642bd801706ce1c8c1554017803a0bdc39985930b0a057c0ac80172b220aac15486430d2e03bc06b837d273a24fa00bc57b003a147417b850b0e66164c2c2815b02be056400b82ab0552190c24381c90c0e01042168c8b06fa326c4948d1f08323442303c58d0b0a181c399859302b605646848a67257a0fac3218a8e8e9f057c0ac80588af7584400e804f05ee1ccc0e4c15f02b2243402cc2ab06d20aa2027c15b02b2013c6ad8d090396349a027c15b02b215ec6398d1a803b00740048017002205740af8329061a028405c850d004a187c3a8874f0a3e16340279379070e59ea027c15d02be0074194830d0a1a009430f87512e36002400b8011014202e43a787771aa2147c2c9858d02b6056406b816d03da075cb3d8663009e242c483847b09be479a00ec1c900b2187c00e893f0c4e4034494470982b60564815401d839200740ae801102be35d4186401d86ca072402c80d7003917c631489be803b05642f8801d1d5e17c60ac821304223f920e4c0590e122814ac8907f064a56442f8897302b6057463481c901a6385412b894b04c241aa4b9c5850b2e1b1c0ad815911ca26244b945f1ab220c942f888e51c2a245a2f8c3252b22056c0ae8011003641fc63481c901a6385412b85f112f2252c08b8109032a3dd2634c15b02b2084c21941c982b605640e4820f086507260ad81591d4a382c0e48e96940b0d9c384c15d02be0d9418680110142027c0ac815b18d256440a6890d19621c2448385430a5e1f5c485888f1aed01660128059233525ce63d8e43203e072472947a59fe2418c1068eb680b30c940ad8009002205643d281c506ca0fb450290f101aa035c04683af07e20fac00d800901fe056c02c816312e63cec76e8f331e62226c79e405982b605647f58eeb1faa3cac7e48e991fce08f402c802b201143c619287a506ca281470ac32502b6) (ReplayFast.packedGroup 6 0x24fe1d08df892631edc4eb491b862a14b409f48438a92210c68249178ca64a02475c5ed11d6516a422c01d14990ade15b897a8e9f007452e43758fae223c78542b7803a26544cf874f122e0adc446888f22c21f5c8b29155288203bc34b88452dde263215bcdd3056e1a5c1ba9440856f245c2948315056e246c0a042b7922e0adc48dc7d522c22114785898c908b117c27395470dd2141450484c4856f0c541ba82b719190dd61ba88d2856f14a4785898d2c9214dc42282b6922f25e41998529062a20dca6d86cb2dee1a5c41d88410c3e027c3eb886722aa03bc48b89850a6e56b41c38ed712fe26342678cf2922f0c540ac891119f6245a422c417272d1d3e00e8995133e266c19b8529062a262426f927c803b24c42718931003a24fc4a2894b02b6057c0ac89430e9e246c17782d50dea211248dc15912ae26dc48d4957862a0ccca6d8957106d252e00e89c4928b007449885850012006c2cb89bd12e624fe00e893102be056419b89bf128a0aac154848701de24fc18a835b10761f5c4d2813b013e47aa49fc337062a164c2c2893f06b634c441d8a250fae04ec04f864308692516498801d137e0cac49f82f705ea24c419b854b1a62252a00ec93113ae2a7c17a82f70656007449f83370a962514401894b94d228924a2c93f04da013c486401d93ae2a7c19582ef1262056400e825f1296250c4a2494b9262275c54f82ef0656256400ec35513ae1de400e83371295256648889d70a96056412f8a0512b209b40278ceb11f528166758a048c5b20ec34b87d70c59282e34b86a0940b28ac488894493bb20ec27c9400938b24c44dfc5850012006c2cb89bd8d8e03fc8b449898a5e0c540ac835b106e1b2cb7b883b04224f444c4494b82b225644a549bb8ef2097a4b9c32b0e9d24c64b989310a5e0c5419b93772c8a26321bac31506e924c60ae8159137632c404f9187126126ee3ef88d3191a187c0ae815922b224c619b8930936f09c49ed888492630c541ad883b22ca4ddc49849ad8ef2153c97f49a5944a14b418a815d02b2050404f822892e728e44b6c31526ed00760ad815d192e00724acc52f2d5a067c4abc69710763b04157494b8a5e50244a5874e92632214498494b865625124a1c339062a14bc41b93e118cd211652f8315207e14bc0ac87d722ca549c8b7884501de1a5c15789a49277187c41449358dea1312494c45f0dd2473a489c83922c223543e348ed862e532a470c543243922feb5e8838906f550c1ad483589be525a40dc4d90da61c423e3ccbf2b3e516a3b3c7d51b851d2e6e388388e13138c45f46d18a86137c359c5270ab91a8607791688c5b283c8b44607848e090480e45f18d924792285c45f09ce4c3215bd4a31309082e1c397392441052e7948e8b04263cda027c04f085904c6350833e809f5644b08801702b605740ac81310e46013c00e80d50295013eb0885ff02621c8c38e95910022006c06a820b022e5844098871d0e46005c0ad815f02b2013c16a420b802e056c0ae815f02b20b6417f89ab123626b410582ab2daa0cb412b89bf129e07c4359420b93ae26dc229905c8263564400b815b02ba056406a813120d600740a5c257009f5b5402741318d7a005c027c9d7029d010613890a0803b0074489827112a50076132826b1239005e020801d002e0bbc54f40418082007400b8349068e0d2c19882ef0b1a004400d85970df6013c4a2897514be04c408b815b05fd04c60f8815b02be0564130890f2b22022c15480790296282c077810909c23dd47b38f9d19de04c415b820b0f9e206a027c597002e0d2c1a3858d0df601040ad804f02960bfe8348f7f0576406a0a5c0112b81013e0ac801705de00740af82a90556165c1a583470b1a1bec020834902b6013c11d814b127631fc472423b82b605644b688e90da240cc0e38ff48297098436180ef0d2e4e74486404f82b2005c177801d02be0aa407782ab0d2e010419896110bd2013c2a4814b273a29620a5c6d12a4a1d62027c01d02b2005c177815f0d860aaa020c01d002e0d1c177815f02b20aac15486c301de1a5c9ce89be803b005c1a483470b0a165c0ac804102961cec17f804f0d8e007448d8979129e23bc13081631fc1007617f801706920d2c00e89a50a16251200ec5850b2e052c39d804f0d8e005c1a583470b1a1bec17f80410692056400e8913129625b447481630da2406200ec5850b2e1cec363823b11ca242c47685490642007211dc15b032a407c82b82610da224ea027c14b0e5e010400b834906960cc44eb85f1009e251448b8913126a0c7413c85490a4e1cfc30388c711aa20ac11d875a809f17c417f801706920d2c02789a50a1725d4285890e809f052c19085f113ae0bfc02080170692013c4a588e912ce09e40b191a50c59013e02782610c0d013e2f882ff009e23b2303c5f10296010400b834906960cc42c9858d0cc6181a2f8c2ff0082005c1a4834702b6056448d8979129e23bc13081631fca3f8439183ec85ff052c39d801706920d1c1a585930b1a161417f891b138a253c33185f10c865212216c58d0b0a5844ac8808b0c010bfe216814b0e76010400b8349068e0d2c2c9858d0b0a165c33182ff0df61b1c384894504ca25d2384c5930b0a1cec3218709122625b431487c68e13056c4ab86d104ca24ea17fc42d0296))) (q (ReplayFast.packedGroup 6 0x36122c6c0091af516160048d6e88670024504442d801231c2131c009140908ee00486e683430024654418d8012354a0aec0091a9d056e0048d4a82b3002444e404f801234b200fc0090b31005e004801e802308940c64009802e0024137823a8013056c00b815907da013c0d0872702ba071400480110866417c7ea901b20d202341f883eb075e416482d8e8f00c24a8c95341a182b6005c0ac83ed038a16342c2860282bb056c00b815907da013c0e2858d0b0a2542027d06b002e056c0ac8ff7038e40d200ec1251efd006e09281291c45005e00d814f002e056c0ac81a11a35006e00b801b126210b200dc14d0b0a165c02789d70d8e1d3c00e89e312f6098c004801b01fe03dc79c404f802e0574027918902b605640d0474f802e013c102823a85bb0d0c8b6426393be1a744bd40178e9e1ccc13188f1002e255c4a58fdf06620d2c474814d11f6243c483852508a23622131c15b062a0b7448788410476098c48988e890830b744878549062a0cdc0ad835d1072458446a87c70eb6194c47442dd8e9e0c5419b815b13ea0d7441c9161108224c43b982dd120e408c47785630576486485586e11201210619b874f062a27d41ae884110ce20e48b0890b121a1dd448385430a5249f445b84510292595c26d88fb017624047fc88f4921b243448385290a86242c18a83371a292436485858d0b0a180c48689f584e208ea486c74f213a17ac18a937713ea273216ec34f05b91d3e3a788f1003a053a3a7c90d02ba05643a780169a3f0d749e8883a9a3705740ac92e1002d345626f921485bb487c37182dc9a230bf428a876e930b023c4c2428da9160a3489e83cf1cf9343631386ca9a13139449f4cfb8a560d62679c53109de15c2678c32b267527d627784e313e933be080956299cb458446a95b3281a348266dc45f09c613124b9c54b2ba510ce0ad8159086625cc72a48a982f243ca3ddcd5911510e4e93a83930f75018e22f84e70aa20ea403140cf8356033c12d4cd38a761d4264dd3fd037a1da2645c2cb058a0c32643c159003e07f46a092cb037d31fe02b808f1e5931ee143946a98e716cc2ec909698d301d45294a9f8afa0e52547c92311ad2a1e35e872a94cf11841c14a4b8d2e5462409c223043e0b1a08ec007000a04723aec03b24990dfe09b8d4f2b290dd61ba94a285ef0dfc7f540b78b2a1ce41a691d503ee095c39b8d390b5a0bdc76f80b701ae54aa05bc2f7069a1cdc76f809f0b2a1ce48ea81f704ae34e42db8c650c3e1cd4a528a67036a2a3c3268a69198a02dc4098311097e03bc51582d70d921d746558ac48ebb0cdc2a4875d2c6a2362409ccab150d02de10282351a8e35ac13a8813236e02dc5254a8f869a0bc414382891a9e3b7a534c34d03ee095c0da8733065e29a46a781372c0d29a61978733069a07dcaca91fb1dbd299e195901494c70c5441c883b22c21f5c2b18125027d297e7a081231cb91a7e34f8eaa85330c4414c4945869e5602288c511128908960198224905b0f1c4164a5985f236324d2c2651349294e0198fdc949b14c40e4488380a6220a0afc15f1bf5291e29c8cf0947b138c6e24a39868e47d251ac531147928ae01f864a945314ecb89430985f60c22512c7791bd1063e2d9818e8b2b0bdc2ca4a0f863259e237dc3232c91067693686fa82a7054c0ce4a098e6652ea175c2e505d528161a68d5693d304dc9bf429986660a624e8c5511b1d271619e968a937f0d3c6d249bd8b5a5a024d5c0092b6d269619093d8933f0a14aa5499b8b5a53c24cac34f1b150c261848d7e9303248c7f18139026e0eac059801f072248b24bac5531e5e1db24b7c55312cf0ca41a588e492bf0a2434a494f88be139477748e58eee3d243b548458ee652ca3d9c34b0ef6097a2c9c463091515ce920855c85bb056c16e42b78eea381211dc8e50b2616340ad815d02be056442282b7064e5b1c114861f004a1ecc2b989530cc60d1c1b1823b01a6147628e8f1f047a415211dc3272d8e187c01287b302ba0564114858d0b2e25d44a780d719a6564437d823a8f6705740af873506960c322b9c3270ae51d3e1938229013e5b1c30f8caa856f239415b96c7065e1d3c0ac822d013e5b1c19789e319621f7c469815d22b202d479342b7908a23940ae81590c3e1ecc4b382ef066208a404f82b71fbe09ac4bf895e92cf187c012815d02be0adc4a9c7332ce90ade2b9832b056e09ac00e896f12ce321c64647b3908a26044a9826901ae1eca4c0c61f11ca05740ac8229065e0cac4f190a512f5211642288e502b605740ac8981064e247648e8630930305644cd89e3132a26043ef89d111a602d4b358c8c933705740af8733065e5b1c30f8025061a0d341a889ab13d2053c537893113bd26061918981132b14bc0ae81591962379c04f918712f52116472815902b60c5419b8913299620e441d884122c21f5c9e88867132a211429485430ac64554092855c932b05740af81590e660cbc7ef96c70452187c04f802512fe0c341a88a2a931b0d34b5b498986a20c3248ec0d30451239600b891d009e09cc47249139226532a2b9c5930b0a05740ac82290ae65b1a4c2c02d29ba48aa4bfc52d2ded25e60e381d520a125ce0ad815912b310cc0e381d31c6d255e8108016908709ac421494b869240824a2c517086e13024a1c88f1a6d) (q (ReplayFast.packedGroup 6 0x50244a38d7b924602d4aca4d6f866e0c5449a8a430e121dfc5328ed72701284e49a8a12917f249445f8d6f126a338c5098a271aef1dfc3844d6f917e07246b784f1126a338c7288a3a9aeb07246b7c1691ad7248c48089f181921fe245fc4cd13e2152c45f49f1899a24940e489f119c6394451d84d7140d338e2a4852f19c527c64f884d71425357e253849b1a41356e6ec852f106535661ca8a349a9f14b46564ce38e6235624e8c4d709c228da4b9c935147525862a488328d6f290c4c786b7146d249620783d9124a133449a856f0a5a0cdc65684e31112263a49ac54714d2483cb7749258392249418a840f07b2138c9bb8a3a924b14b42078627124924ae3bf94b291fb0dac1b78ce28f0b09c495a8dc288b30c549848de687b311643c281c9062a24ac4e689350efe0f6447e8731141a298422785eb06d60db46d68d93256e373a1ecc77f066e07241b5836d0a922834530844f0bd60d6c270883f10c20f6249ac3370a5a14c4444893511fa14f42b849358e6232b44d3492b8a620724503844f125624d447e873114c924d62a7831526ee28ec22f893492570724503836b06da1524532887b14b617ac270913122324adc88148fd8a5a0c541b8836f00a11e1622c8a27062a1e142a489cd14591e1619b88fd06ba20e48b088d5066e051c08089cd12e612543c248fd84d62584139827111fa24ac19789d1145a5964ad389b093a30d4415b44598a5e067e19b81c9124a189c22c819f145911664e883370392249431383170e5e0dc41b7826b1a9e11624e8c33728120724492862713a1353e7ed883910761a5c41987d70a8e04fc3508a12924b0cdca04837106de503c1ac854904d624944ad8a2d13a32584a0e892a92b70dac1b7844f082124964ad8a0d283a24924c8c83b067d21de1c389d10d2e4cd4b9c861f151648823c1c9df10ee1282131c6970e82187c99a41c984c607244c8853509de27344f5878325cd264613184ef139a26426a5c10127cd26460e4826309de153419b899119ba0c54521835b074220ec3eb93e70202051c0a184f90176379c09f8445134e03bc36196da93230c544c8477d90720d6a0e4c26303921dfc3c1877d13c21cc42778d4b1ab627623bec1c904c61dfc3be84ef1a9625c451087ab1425346e31f882892e3371c4a0c839067d0726131853503911e1666e8a128efb13bc131853525ce098c3c184ef1a961df42a4873106e20dbc4ec833f0a5a51d23bec549068a1cc4085852d094f0dc41b785030fd6051a131ca4d06e20db468d877d14ca1cc42a48d4f1476042c6ad8a5b0f0a2794b778cbb2a024a043f291611342270432991b510720a044b884a70ad20d34364894123ea0b5c2c686bb00e21c84afe8db904c5353e68d877d14ca13bc6a5c549068a32a665480bb0292335c3f486c911be54a41d08c89a576543a45fc8bf067d1df668d877d0ef2279452d8cfb191228ea67dc5472dde13643f291b514d1322622f85311a361df44f2854f09de0c54a65883b0fae24d427c813f01de33ec2464935a99620e48b08337191248740808935138133ee22f833709f232b44d091cf1a2a1b1467d4d1b829a346c6a785490a8e13bc4f583371a9518b619b88370c5a23b26adc36d09b2127c6964d4f9a36353a3d8c08b0f6135661b8836f1066355e41c88ec9aa70cdc6444973945a284c4b994229a9f1cbc277837106de14bc1918833105e1f5441c88c70fc6549c6f3873f243a03bc34b8d4f1aa6042ca65916913b1354ead98147066e27aa6a7c0ef1a9e56cc4d38c91138d353e092812306d60db485d90b107ca397268dc72f06e20dbc29783231a36353c028c83300a1353e19b84ef0a8e352e191883706b61b2c34b883b0c3e1f5c99a952701de45a43138a129a3714bc3bc877d0e5e278468d8d2d86e20dbc2a384d9105e21dc5344d1b8efa276422f85310a9e13bc1d08d1b239e4f9c204875f0dea23c4a44838b23b2527a693c8f1091a16eca4f4d258c3e46ba68dc77d13b23456a87875f239d067e2a4819e99f710244784ce38c4e10420cfc72f06e20dbc2818831281e1eb446f819f0cd21d6a660c0bb19530e847e8487b8a9e1de42b841118da60cf40889536893f127c43d971098e3151c534887d0fd61a8a534c37106da042c2504a09864a493a502c6b1003d27d62ec8446922706a448949e39bce53f48b849df86de0dc4417449f89f613e4367849e93af0c4407b95390275274629b939d22de03bc46894fb26b926fe319801e932b01bc46549818a6a1d4234fcecd0d3d25ee29c890a8d5717d40ba9159133633040fd86ab003d25d61a6947a92df4c240a048e586960ca429d88e492cf0d448d140df81be233a2c1c77b0b050dce3bc837292af189c67d494b8a9a4c2a3aec5d70e3a18020eec1dd0eb924c62da8615003d243e841912f0cda19cc344912d225652a42da801e80130024534437f80120dfa472c00911c924360048966921700244b74907801225d2480c0091301024e004809291f700246ef48f58012380a478c0091e5d1e5e00487968d4f002435342b780120ada059c0090165000600480008ffb00243fe48ef801236da347c0090d1d23a60048da8901f002440748b78012338a44ec009137d21060048da28e9f00246cc46e78012365236fc00913a11b1e00486de8b3300244ca45978012) (ReplayFast.packedGroup 6 0x22ac2af883111a2199c64688f32d2a28ea479c2990a520dc41b794a10e62150480784cd11b2282a466c6bd2af922ae1b8836f0532528441d833f05321504294837106de5284398900f099a1f8c46c945b12fa32fcad98d210c9a276405d81010d92284a372c32911d11b6e37286db003d0a660cf8299029d1c0e22f96908533067c14c8a550e6215241a287031462042c63884a709b214bc5249695149d1c0e0cf87030a5e14b45278a1b105f1ccc6b54703833e0a6452a83450a921cc41b8836f0e0620c425387d511be04040848de71372265ca698a228f070dc41b789728e07067c14c896114a90db619487770e990a660cf8703149e155424f89db062a0a649bb8a308533067c3818a4f0e6a154c417836d0ee61ddc52489db062a1e0c903877129aa0cdc4b482ef05f60bf44dc826b19aa20ec41f87d70f5214e4803892314363f6448d897f126e03bc04f88ab0d2e1d143618231132e058414c48ab8a72067c3a896db0c3e139440c89fc8f07067c3818a4f0f061afc3c188f5033e1c0c3568a4e8f0719340cf8703149e0db43bb89db062a20bc3c188cd11ea119434a8289137222aca6d48cd833e1e0c1b68703149e1ddc4ed882f19120c540cf8cd52b5e20ec30f863b0c72201c49b8a1b015250ca455c83f0f52067c3818a4f06da1ddc4ed8773149220bc29c87510c3e22ac1358c889157117c0cf89550cf51e0e0cf8703149e0db43bb89db0e6a0bd4197893704e20cdc40188f286db067c41785530eda0bf41778ea30e06293c39a836b06da117c29c874d2382148435f86ad11f61e0c95d44338e6a1dbc68882ef0866148430a91c0905f067c37a89b90e06293c2a9849f13b60ccc370853908be1bac378882f13ee497417a832f295224dc02788f11a621d2431c8a1a905f067c37a89b90e06293c2a9849f13b60ccc29c845f0de21cd46b58a1b1a6224dc197870f009e23c431d87508e1f102431a88aa8e07067c38189db0a5e1cec39a83370e1e151c5188d6b14d2286a387c52f06de0dc439788331072067c38188ed13b51c0e297872f033e0dc41b7870314921ecc5188547105e1f8c0cf87b314621dec9ef8a568e07067c397852f0e0634b45184703833e154c39a87030d2e1a744cb88cd2a4e03bc64889b911fa231c8b08d6b0e1e286c4ad8109067a27f40a184e5074202ecb6d844491fb0c8c29787410e1f1cd40cf870e919b067c191852f0e6a1f7c46987410e1f189c6b58a1a8e074e640cf85530a5e0c8c39f88c722c232c404f952701de23343d3845f0e061cd41b68d6b1436370c47e8937089e5074aca89fd12d213941d08341239e4f9c36486f50de21bac080814301761c3c2228447118a5b6c92e890e919b23348b74cdb8742100ca864c89a5ee25a2534c19f13b6293c313835904d633d44b44a57a43226e24b0c37106de1cc44b04a21874a488a049c45f1ff2100c8e980932441284ea4a915294170e843ad87590c9a1b2464449f78ebe1e5a4f8c36b06de14942288a571a6d274626f8a5a9397134c51b44d19476134452d499d8aa626724bec37106de4f1c1a28d5e923f117c48f49558bd627f448fc4e5239d243637a94d5086e132a479c9231435239651d87b313c921f61b8836f0a86403a43cc7810ee627aa438c0cb12011e0e23d91008a8b0dc41b7855d0a8a223417188328a8b0dc41b7857305d2403a24fc5391219106e2aa88e487b7155448642c180d24cca0e4c1950581067e1ed819f029a27642a3841b13d607244e584d7021629a443e87eb19ba0ba41a0878312aa14bc4f2841d8eea047a20dc14d0836067c4f083db033e27642a2836f06e21cc420e89d30a5a20bc3f186a2883b067c278841d1ca2279220ec3db033e27642a2873106e20dbc6ad441b883a053420d836d033e07244e584d5093d1c362f5870c90bb03bc648441d87b6067c0a689d888370f6c0cf81c91396276426a873106e20db41b785450d9e21e21edc4e3029a067c1ed89eb139a27946ba89d311fa05340cf83db13d61cd42a5841b133a274a20dc14d033e072422789ca87b7067c0e4814d139635d44e9844f029a067c6ba89d30e6207244e5836b06e20db41b7852d0a9220bc438883310ba21943ea841b083a370c6f3861f013e247c4be94c911e601fc2f783da933b117c48089f1070525cea93852f264924d609295268f070dc41b68782917f5444300419f917e07240cf8935066e33ec18a835b13ee20e441d854b08be263c69f8973140d263e8b287d72a4e282c8b74973939a283249ac8bf033e07242718cfb13ed24962a58cda8e97371c6ec43d98e9615a20cfc92507b2067c18a81c9117e05a419b870306b620e46e3898f13a225cc4e689351485263e299840306da138480389011b6201bc3fc4925924a22fc38185eb0ade13340cf83151426138c4b989351112532c4c7883b01ee1f5c4ce4a1386d60db44a5912922021754443499d8276027c8f592b708fa3d82492c4cd124a138c509419f8a5e067c49ec3371ba122fe49281c9117e2804510899d14c21cd467189cd14b60cdc6b7852f281235ec49e4ce3917e0724500856f0e1235ba4cec339124a22fc5108ce314b6371c41c970f0ad2267449e86c3232935be51b89d1126922fe49288bf09e214c443d8a2d0a6622fc0e48a0d066e35bc26b8a430e121dfc0b48a650a5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19a4339913a8feb04dc3fa4a37a75a08b2519c61522a506f60ba935f231106ee8e6946527fa06ec0de94e2896b12d406b825c946352a433145898baa162436f4a2d845e16e41144a27908a18da349c4650d264fa400f4a1b822635046454a1384f25832506c3d7079639a244fc5530c6a18ec44f88f1240d282e2f185d707f9281e1d092d2940323c475149fd88be1304039929893e3137c62348ef8a7623ba4f5c6f505b127962d9860093c31c0c8f149df8b7a08aa4edc03d251d182e95b860b091d12a621b84a893b304dcab749d383f608ba4c4c73503ee26221b5c3a12a1e52f41b583fc93a3396c81381cd20b9272e117822d008a35024e3c5431925270691184ca921b154c48649b9913e330a4d8c1150226005a4d3d35f045126866608cd68c6f18f431b801e912b1bdc3778894932f00cca7f4987a92220b463b90f692fb049c86145f38be617e400f49739ed64b7c244423183f608c24b7c465239d25a6143895292c301e40f2495ba7fa06f44e44955845208b42d693aa928f528c5d7493782ea4624116874526bd166e1a5859a921f048c7a548fd870e23ce27783f691cb4634b6548a387465c5a440c409009d21fe18a896e90fb18ec31a801e8d230b1c348959890f3160499341f3910a49e4451415383e6054a3f5c79d0fd520c63eb915c83eb07d441848738c4e18a458648458e6e47ea419c73714cd01460288c7e834f01440d3415380a2054a3d0c0510f411e4602887909063014443947eb80a222023ddc05110fd1e76028879c8f2b01443ca47b988d60e0a3cbc4e10bd61c4a3c1c16925e91dce27a887a8edf44c489985ad117d1d6e27a92e68e7f0e1c27b96da84c7098c39f47498352217c05d937c8db3100c9108c268d8f04043648a2316651ae6b4e888c8d6f22148ba956c846f1f8c3f28817104e08da15bc32f056d166e2aa859a8d535a2490e459b8eda1b643634059865605d414080588a8b0da41554293867209ac14945038fae4594658954f1919136e02b80bd09a31f5c8b284cf80a20c8c29795270282480406e802b0f71129e6589425191910ce1408d1d06dd10b60c493b50f750dde3648a2286e328cc69b436f8fc6236469095b305d31b240808a2285c70d1c1bb429988c655820cfc4e510ed014614c85290a86067c171805110fa157439782e9111a223ca3091610fae040421689e50216379c90e8a3b134227041b6c6f514450dae2d888f480a3067c14c80510e5e0db44e8819f14760b8c39a82990a862a8447281010ac645844468d6b06d50db6269829880a30b8c0cf82990a8614a41b8836f0a0620c43f588d106da014434b916f0866125490c84d113821b8c35c86a9108110ce1b78371053214a42a185030f5a22f40cf836f06e20a642948543106223441b680510d2e45bc51d845f13be223c26682e311ca296c26d8a0723a60daa1b6c2990a8614a44ef888f06de0dc428187df05c6067c077878322aa3c2c26f88e514b5014614c85290a860dbc1b885030fd6067c028831506360c8c4f289a1192248744e04051899a123c1b78371053214a42a1883111a2067c028861f191a0db4513838725e6281c22f84cf14750db614c85290a86277c4a14051853214a42a1836f06e2140c3ef8141013e1334b6d89df111e20c4468819f23f20144646836b9a6e289a028c2990a52150c1b783710a061f7c0a089df111e157c20b805113a60dac19e89b11922528c4c3436b853214a42a1836f06e2140c3ef813f024a129a028c36f06e20a64294854300a10b8e0cf82990a861d6c294837106de299439783230f06140c41889df10fa03bc3ef88d1111e13340a0916f0e82157c04f94e50d2e187ca038a2c833f0a642a1875b0a520dac43e855d05c6223444791610fae04fc077819f1bce48744d389c70a8a1b0c64889ea833f0db429c890b033d0dae1b6845f0a72133435b836b0aa61d24a55876f0e9a1ab43b98ea30b3610ca3b9c79711f613023b7c55305de0bd43b794a9120d1d262a9845f0a721ccc3a491c10d7e0bbc17a8907294e1dba1b5c6b70a720db414c85430eb61dcc53084db141a0dac0779395145a20cca3391c113d60cbc3c2894690670a6430f89f086d71d6c44489a7063614e414c852906d60dc41b7813f0faa1f5c419883b05d2369c674835b090e58b44f547738eb622244d3831b06da0a64b4a8a47296627ac077832f066e5d0413889468d6f10b435b419f833e053a35bc75b10f223cc4f0877714c110b60cf8a5c86db1adc1b6829913961adc26682990a861d6c294837106de5a5447e85030fd61f7c21689eb2dde290a216c6b50a720a642948773108a1f9c177830f027e03bc247848d0b6e143c3b6876f0c2610b247ec2990a520ba452886b50eb60dac5218773108a1f9c6d382f105de16dc90686c68d6f0db414c85430eb614a42ae888f0fae14e447e94a30d6d23f614c852910fa0ba4528436d8eb60a64294819f11e621f41749461029e0db40858a4291e7137c14c436d8a720dac3bb836d1b4e11ec6f848ab899a284a3adc2990a8214a41b8836f2942223c398900f099a236478584df09ba1d6c51b8a01068a282a3adc345053214a41b8836f0e62150480784dd11565284447855f1062234446c875b11e65a543338c8d140d23ce1b8836f0532528446c85410eb614a4398888f1e16) (ReplayFast.packedGroup 6 0x4d54192845f0ac222443e78557028a1e1c1a5855302d23724842876f0ebe27f426284c10882230c0ba94d9022e057468880d9010e286a461c4410202154c3238d6100f2035c096862301de47bc46182ae9ac30c941a58c7f01b221647e68c8a8edf154c89a86690cda1dba677cb0713da2b62340c56111261ea429283412e420b84652867904821a02652c6270c562bba4f0cdc31591225600989ff1671218e1a586f519c61f26688936d0cb64e2a0bfd0850aa6338c3b891351d5608fc6529044828b4d54b4a81451b6e14940bf84510e1f5b74343c4cd0cff15044f0417f88a205fc9aa832901c11176155861f004a0892070c52513aa15042ae888d22c21cc424a97072ab633bcad98cbf0752015c05d867f08021174070900e8cff19348a9445d8a7214942ae888f10c61004204900f009e1a1c3a8845d0c3e1f2498d841e830b057443e822f045a07ec6a08185003d05fe6db845126aa05fc39985251d4a3b041a38013167656c43618c910c3e18ec07d80fd004a2252258c3411ae907466e18af082ff36dc228853926aa0ca40bf8ddd23821d3467d8d930d5a24c484781d1228610eca998de883a319b411f913d0bb6413a0bfd3551b6e051476684510ac2224c3d485390a4a05fc326926909623ff433e972106820b842ad867f02021c3c2f581d116151c3e5f78d892b62358463041d1986617b40098aa91742074449b417f86c614e42a883290a4a52241a082e10ab602ec6fa81010892111c387851f0812102c1d484b30406013c16c82d7108a1d4464282870dbe005c2d6817f010e07b276fc0fd002d3b762f58819048219e233fc64d24d219fc7fe823d1b9a411c6c995328e1f02ec22f85390aa21c3c6fa8447075212cc02782d70ea20a2443e4ecd9b6e0514228845f26aa1494766853906523a940098b3b0d860a049e54ecd9b6e0514228845f0a721ccc89b90851dba3b348994edd9b9215442908edd1b42144276ed0851b92154489a8eab047e4bd48228ed7acda130a766c6730cd244c489a92691ff91b9646a91610aa2524cad986e51a4133be2a0855f111a45842a894932ab656cc372c51719dd05169aa8db7028a11446ee8ecd099a28c429c845f1b2603548e78a0b0dc93b362729136828b11440a24ec195ae150c1b84145874214944a784e50202299c05d81449d5744d484282411e1d3a96b908b4a9d47422c824823d1e2136de4bd93549b331ddc43e937b2e49330626e96be9937366464d4a63808e3302524c4031491024e2728092802316e400848138066204a0d3c52914c5017602e81a6947712c46db4a138cea28ea4cbc31b14250a961528996921b145c4864e9786565082504c34714110b1616296a098e707dc6624c699a2631a214fc34d053d20de0f18c728ba30c5441b41a78ba2069a0b6c2fd02d93a3e2298c209d17114c5ac4e558c9a02ec8e48d3e9ca7114c60e4a31a89a28c42ee893e92831c0c4a0409b8136080a728c101129d390e04e80169c6f137c2b94dd98a523762455c54311b21f8c4478d2128b656cc65f855d0d92193408080bb1155349e1d08551129e139403591d91a4e1302711c0f7256127062a889c09c2b137c9fc4e0b820202ec63b4d3b9a7604d2702cdc315fd31de1d08fe318ed37d605d8447239a181c6fa4e0381ba01426d6c45f09ce36b46fdd0851e1e08f48224df980c628c26facf112116111c11e91cd209137c657f8911180d1bee3eb91650df537a678a904f047a423a6efc32b1061376618a85728cfb18ac33e4dd38742299a33ec2650cf9248626f85411241373e3138b289b8b1034b624db7a4d223ea6d8c4e5253136b62a88d95a39a36542614831a2ca20c244ac327050228249f48d41022a22549b64da9807600e44d494f49b4f0c8c86b4da5a0d640d40e68e649b4702ec08081449937154c90f8c9a8397072c7f54d998376154464294d50bc24e2c2654831a7da20c250cc653143136568e6966c9b271ce4ac74c7f8aa607ac3d98c7e9b1f1544a6a94d711e928c61d08fe31461274e00f887d13a5348e8f78d23045528c61d08551289a31d49118a309b1b07640e69050938719cc8a0451d8a3a270a6c5c033124536260098bba9b0f137426f8b5e9b0b184c2ea866283975c240e54d7f8b6a0ac26bdcf5d1f66048c73e41cba03a072c8434d75a54a130408084cd0ab535be90e8b468997154c3af84ca9abf48745ea4d5b80d6476a696c45f14ca473a67dc73319f5344637a8a3899f714e480344c98e6a132253dc8e114f533d62d695e68a0b141494f4ce9881a0272671c55329a9335e1fe83f70b6248da66ad72117bd1c2e385939a99834a3c24387509927019403493e69913154c94381eb18ff54444f24c7b860207ec16b86ef003d25be2a894d50dea25bc47a4859a39a216263bc55118ea111c22292230996243437b8a3098eb0e844624693822631ea076c22d045e05d40bc83011a821a4c0764c71a3ba279242cc85913c9299e2a88447088a4aec2048a66954326f430986410eee198a4f2c1eb13ca0792534c1eb03ca16cc7fe4a678bba495a532cc7509192986263846524b91f762a988b1239a1f7252dd603045d295e30986de94ab408c84e81cb1fc9293e2da8a36949318dc937490f921e3e7a523c1f7064e4fbc8d74a438afa3f3a332c665147644e4336913e9477)) (q (ReplayFast.packedGroup 6 0x28c426080c90d921ba48ed91d917be1aa45d583252999142e9aa84cf0f66150c1a180ed24ee597466a80bb02020d1c3748c7726da3a3c4d98baa899f4d5407683430682150c2a884cf099a27c426f8cc10e6a0d2c1d0845f093e253c2608c4502021b2437a86eb0de2051c9458bdb0fc61aa48b28ba70dae2c4428580c50192356c000837f1b760e2c362848e8a1715441d0845f09821baca268c7511ea0e2c3628488899f150cb9092772cba02ec267834326aa1544076850b17be127c5ee450ba6aa03b41a1860b020231dc2f886f52e1a142a2f8cc210bd6157444887a7020234bc5d585f11445182e62391c7243e2f6a267c5430aba223cb2e9277017e02f48b286d70fae03b4305867f135e133a33fd16528da1b5c3eb8101068603b49aa867f0dea288c4c184ce8c171b5c0768a1f099d0d0e29480ed26aa1a1c1a189d508a6182a343c9f90ca65c1c46c92810fae24d21a1c3430ca6275470a8681a506394a33fd16528da2aac5d5460bad2a181e9418c1e8bc34a0c660450b97ba288c6978ba889db379c59844b58a161572076c45101d9051626e8c3481db03b42f084b50a4a150c2af888f22ca22348b0814509da48744ff8b4889db13b449445e1896a14942a1855f111a458407685e10c0e1334292860b0dea487c1d08dd31b46131a305c5250a86157c44691610c1632fc70595b28bc312d429285430abe223c8b281450bc212c233ec3a10dc912c629289ff0961178625a85250a86157c447916501da05149aa85e10aa6338c90f83a10cfa040408a8113043a02ec7f184450816005c04480d906ca05747e6933b112919f637a8a23112917862ab87870336178225ac4b501d9182e26f8b7e8c0f150c26f8d6e896b14942a1855f111a45841a08e51028d03b69aa80ed096a1ecc303860b09ba2d8a305c4cd0a4a19fa303c5250a86157c447916526aa051407684b50f66181c4ff8b808c0f14940a284b50c0e12c429285430abe223c8b289fe8c0f14942a1855f111a235469086c922c256cc0809355028a12d451185e18a4a150c2af888f22ca225225ad35501da1ecc25a84cd0a4a150c1a0855f111a45840a381010d0e154494c86e90a17150c26e8d5e896b14941a089c7017603b46d680ed0dd21494b2e81010a1512c6b908b48890b5c845f841cb921e3992076d35501da14940e584cd1b0e1c3c22f85530696484c90f87dd0962352c2208de883974d54242855301da484c326834b039605141b38561111e459419283270cfa2252242d355028a03b40e58525090a0d04b2e89c7020202ec8478de9048247348a194f7138112162b0888f22ca1f5c29288952e420c944f088311691110e038811683971584447888d26aa05141a3921f20220bc41938647273e43b4ab38dce81db051429293550aae1e1c07684cd08861824a2f81cb12b6121408084b0890b154c94c875f0969072e22f85530dea27f42608c8503964b644e8444381da117c6c384cd0aae05143c3855302d214949aa84430ebe131408084850963137c26e807b17a112162ab87870aa613349aa8d8708861d7c4fe845f098a044c25882c526aa155c3c3875f0aa613344fe845f0982131408984b106ca12142f0808703ba078406b8d1314363fac86686470d3e137458345e186ca110406c8a2b02ba3f343058c8b12c607b2242c4370406178404381dd1a260aa41558485200d17862208d6101b204e4b1844b1869631fc9918087002e11b606b94288887117c3c3834b19c61f7463f80d502ff3a8c3038ef7047e3bc2076c17f01da182422f8557028a1e1c292935508da256c2588681088512c62ab878708be11b44ad85e10aae1e1c3af860908be154c25886818396274401d9293011a0eac26544b188be05a4292965d096204041d5843708824a64773868101ae023497680a100765882340c0d902ba1494b2e810102d25c8412e8681151211f4700846e8bc318242b0888d22c229ec34990c488db155c3c3875f0ac2223c8b285e1112a326c292846d05b117861a587c8896f17849c5417f8aae05143c3935501da338c4ad86090a4a05fc25a844380265c84541417f8ede155c0a2878726aa0d2c2a9877108be52240bf84b3096e45448c584431dce23c420586c50f5e005a0c3c6c501fa061a3b7c557028a1e1c9aa80ed19c6256c3048561111a458425a8a7a8d2717bc2f68b5e896b0fb4a27803b29120232096c1392c620282076d35508be158444791650aae05143c385530a4a04b444a876f11621d7c2588557028a1e1c9aa8561111e4594096889502d21dbc458865b2e0a11041d584370ebe19341a5855306ca12d406b8087014211bc3498aa101da19f6292834105c2158444987a92e4219f46528cef1dba2bb2349c2d70d260c0472144b582d2216406c82d7060611bc25a476f88be0d2c2a9852502fe1d7c262846d82025972101c17502ba532452781bc825b4d542ab81450f0e0d2c192845f0ac222443e7855302d21dbc458875f0caa196c46184cb020211b403c808301aa021c0968fe3088a03bc20580171b5e3a5c101446d91620d2c192855318fe32241628071022631c421d80c50ff2005c23682b298e3111406c840b02ba58c2461c325086e0eacb828a231dce31c406b80870142005c237846d27ae50a2458c34b0aa6338c3b89489116212cc98a8c7e8edf) (q (ReplayFast.packedGroup 6 0x182e45a8b7283a3155c35c81d1029d156e0ba81bd142a0aba0e8c0130a4a150c36384d30aba182c3e4855b000607423e4c52510c61b1a305c5250a861b1c269855d111e1f5c6f38dc322ca1f2411a89ff116e0ca447b88c50c1523de29284d30aba22348b088f700111f2629286c70f921b6c76047c98a4a150c36384d30aba223c8b289ff0fae379c6e183270f922cec45b88c594a20b7c09f80ef11871b0ca0847c98a4a1b6a37cc26920b91b1e2a185251a6e0dc4446888f163a45843eb9165243a379c4ff8be7176631541a3800305025a5c5ba87c90682137ca30810118c20b5c2f286f90b021abc6ed8abb0c0609a4a9846b98026155c0a78525113e150429286b91186137c2288d3713aa0dc444691610d8e334490e8ae88d8f22d403d46b98a821b1c35c8d368d8f150429284511a6e2754446888f22c21f5caad95b31bce1b1a45bcbbd1702000c594407b8a4a01ec45b48c38a4a157444688d5068a5c84170945b0176193422889d506e22d0c9318ae8916f369c5f248b5ad2a2dc240dc697103522c6064808501b122a626f8c50913f0d14528486389a61b6c7524859911e1f5c4469161243a56cc49a8be4909b3c2c44691610d451f265bf8c530db70d0452846819062315232cc7d7128e377c628460786720ccc5ef4573a8565c845e041a7862a14a42a18337034e15ca2f0c7f501fd158608092dc81db2f7c070c5292e41004e009935480c71e04501401381da038400985610f6614a42a185e10aba157c2668e8f08be018c28083a10196473c32c88c50db622dcb5745e18a86223444791610fae4874a518bdf17565a5c19282811a3a31222b0c0ed01c20d2400980cb0a5215842f0845311564594340864d23aa1404580858b110a181a340d2812e0e040408484cd2b422f2a2f0c5610a5215041a4855f19a22234447916122ca487442c88850b162f722b0c5290a825a5c374969d111a231c2ae84cd09ba24fc30395f3110a2c02009c0e1002614a4076868109be032c2a197210bc2114c2b08cd50d262f2a2b0c4df0a52157444789031a5e15845d545e189be038429485430aba223c8b2972101da178466a811f0eee3e9c5ee888515cd17862b085e08d03032c623811f0cc23e9c2a185011ca61a023d7c6d123721b5a340cc47238e22d458845618006066c3eb85290d021ddc2b08b148d03000c0cd83250fae155c3c387af19c60db4b7e8945022a027c050933a8bc345944f68bab2e1a2ea4442884d15b5004e07680e1002603842f0868114de114c9418bca8d03178407684df0a8214a443145e181c21a022b0c31f113d004e11a8345002622a426f8a6f0ac226bc44785290fae3344a3082e10f925bf408185e091532f6c29489388027004c26f86b90ac11786052805080270d1429485e12ab6518400986c90202288c5d3489f827e224e07786c31921218e35c855c90b348745734803a9462e123e4cb1112422b9a3d7d16516262c44a368aa515b51dbe0bd81ec8ed7022c06c43138626200c17382188e87018c45b470f82c207b2352c34d249d03860709354834f0c540d394ca8d0f0d442a994730cae241c3b686eb0cba1ccc0fb832f0d0e21f4454965e8d2719842804687865e0d440fb93c30d0e143401295950c3e02c48ac87511986060c35786e68d0f0d440fb889f258e456405881831371156614381848a03032ca26448584de5cf21a1cde71b862b8a070c0e10a1603b43d983430a865a5429283711a6e2ca444780030fae379c5de4343ad2a150c1a4834322c2594490e830103ee4e7c34343438a86223469b41d1911a223c8b087d7243a0742096c64d0ab103862a1850b01da14940708485025a14041a184df2e42157444787d70b8e07421a1c54312f60d0a280c5430a4a140426f97210d0f0dc4577412d8a861494096873306525c3434384df0aba223c44887d70f4e370c30582810d26282409c963101420454a13469385025c3419481fd03fe1a4c68b829f022a044c37b89ab002d1a4e14084df069229e42f691e50e2a1b2434b91f514464d7cada81b50226321a343c371164d04b62a185250d26140426f855d111e1f5c6e18b2915c61cd4671836d1a220c941408071049e04b4645450186e22c92242c54301da149434384850a02137c2ae88910f4e1a94001855a8d4b0d242a987770ed61db432e86c90dd63662280c5250a0201ee084845100f514065f787770a01121607686870a4a507424284df18b91a4e2a194a30fae250a343c0030d0e032c00446878a86240c62e8d2f177903862a183490a4a19fc446888f22c22354b2887d7243a56cc69082f303ee379c6e181010d921a1c5118aef01c22bb2343cae115c6038622884df01c119fe2a18d368c17379c6e18ae48be3042419e8e228ab7223444791610fae48746f38b888a17150c6d3434397de0d0c59342199b8602a410c44cf864218bc3978dc301521f543ed8743105620249de43438d4a487204dc53919f6364c04d42039bce2b6a076c52901da4d541a18543099e2db43d98b6909be5c842ae8b41111e5c348b28b6b0dae51b45678b31064e3444431836d035e05d4a6c8202899f03b49aa8343068a4a0c5ac8e8b09ba331c2b0855b2e421b24447810116821f5c51194a316610d0e294854306864d542a880ed099e1ecc28584cd09ba30841d0845f129e) (ReplayFast.packedGroup 6 0x82450744c98aa614ec399840325aa49ec4ec8dbf075602cc2188ce111ea23c423291e10991260e51485550a764b546df865b13ee23d4027964f106525ee2aa8969819656924adcfd3003d25260599312928f18e44774945979e539c6174943836231ea066c301050a033243fc0c9002d1bfe296887e814f0c5419c8731067e20ec37f8549062a14b419c833f2dee354c6338839014e03748b08051029124e6329826b214d24d60fd94be9253011c00044b7869e47d49b684b70ee124860fb8351065e002406980c70ff24664516884510fa1b9c0db89668a8b060c2a2956491ef13fc0a341f983f250a2462caeb032e2d1233dc5ed0cf5055e5f6815716451c360cb8b7682af34cc6e1415582aa055c415468d93be1a3226ad7110d9e135446d87a70e1919e622785eb0cf1230e329800a916f046c7c648b5932a112244ac5310919224eb3088ec91230c8c70344af895e5a321b4c4e30e0506f60ba9189037a0da44d4485981765422426c5850ee10ac614082b08cf719ec20b8948900713a4a5e47498e6622048ff42a1854256fa38dc32f0c7616bc3a84711a20a44c41e68e7a8d6707dc1a689688cb341dc7578607882a423a2e8d33b044226a22e3ca37060235fa2b9c69d0ba10dce37083728ac70404492453f8592358a276c10b05d319646f3420389f645ca076d35500f701ec27680e080f70ba429480ed040601ec1a1888d22c2134c2b9810b0ac50ba63a480ed85d2038407685258696142a174c07b040614a417480130e220d0c446916109a614fc35986070ae60c5c19b8e3685d314a4009807b04060ba426997210a520d0c44791650fae2f745ed8c8d0db632c430f8b41013e46bc3d78ae685d32f5c61c84df2e4103861748203002601ec2ab871b0a4a14fc26980e101ee15e46978bda81c303845c24525974630e42a18d2e85d3080c03d80130a520ba42698343111e1f5cb90880285d330ec5eb85c71745080e101855705d2053c276d53501d90ba603d80130a520ba43888343111a223c8b087d71bce1492174c529040603b403d80130eee0ba41a1888f0fae1b6c08f84ec85d3150c1748ba28407080c9aa46b3adde3012303d6ef18051496b778b8c840714a4009807b01da181c1018281064a0d0c44787d7111a458429f80ed00f6004c68e810b14a21b6c16f8b6b027e000c29280ef16262ac4ac4826f0e423dfa101c529002601ec07686070686223c8b287d714a21b6c16f84ed1bce05045d4809f0dae1d0469282028c0f14a461d854305d22e8c19282811a3a223c368855d187213343bd86e3150d0ba6697936b187103b603d801305d230f429f84d301da301c35986071bb11ace03d82e9002630f407686b3180e14a47858315111e1f5c09f8de701de2eac19688c28d67301c269853f189222d435940ed802601ec1748c3d109a134c076484d85d201ec009884d187a14a47858a51111e0b7c3eb8de7027e224c5d5484d802601ec1748c3d1892149c1a1888f0fae45948b795271bce1a5c0778c9117550ba642682e90e9301ec0098711834e2ffa35cc5390d865572174c6b9109a01ec2a080130a520ba4b4a8c388d7314a444f85290a8201ec0098c3b0646069c5ff82e918721ae437c8de72a4e2e8c0778125192a2164940811b0abe19bc7bf46f98a821f543eb87df11aa223c469945b2bc6157a35cc3232e0e192432988732be62d92174c34509be525c6978ccb28c22f5c1748ba28cff047c5aa465981ee55a22e3c5430be112c66e18afc86e31f6c404821a868714fc7b6407b834e01ea0e8c6b1113901ee9aa81d1068601ec1b89535096114961a587492b8d12c625881d08a171dec69444b18a4a134c29f855d111a21d48b0810b1bee02ec25885250db6134c29f855d111e1f5c2858dc315a90dc61a1807b03a254d4009854306e2142c58d44b1a5ee198422386c9072e1292228c0cb035252021a1c557029e01ec0e885c70a4a150c69b888f0fae45944ff834280f7114432c935503a250740e8953509620744009953500f5196622880130cb2149433f853f09a6157444787d72e42528c5c1467f8a4a2f0c45b87d522c2238232cc8c508a2149400981d10cb2134c29f855d11221f3c33f44b18a4a134c29f855d111e459436d84b08cff134c36d97210d7203dc59546598b8e01ee2a1807a88a3155c44a84510ab7000c0a74451a6aa225422881d1121e171c29284d30a7e157444887a7111e294436d82df0fae0a041958831027e2df40778c9105521a5c0ba94571501114644a81d1121e171c33f85250026223c8b288f70cb2137cb2e8013111e196426f81d1069e04049b686c9111e459447b88910f4e1f5c19585251062196438884510df21a5c2ad8ab891ef27fc5b94895912a2316a0e81d0912b07440098525118a23dc487889491ef14fc269855d11221f3c36d86b901ee2cb244ac5250a7e134c2ae88910f9e1b6c35c892108a2149429f84d30aba224436d87a7111e45941a788f71129248607b8b36918b231433f490f864e243a462c525111e22443eb87a7116e0c9c462890f8ef64042462c543069e251c26f88c511ef1ddc2aa85990eda16042be86c91b3123162928da71bce2ec245bcde7171d22d644691612ddd218e18082f305591f2620b8e108d8f288c51c872100e249acac446b989a658da10bc26f042d)))) (q (q (ReplayFast.packedGroup 6 0x7bc3ec88210faa45841b0831b065e0a6c176869709fe351429c87510292051c134823d0c76040456089431a5515e604d841f04ee254a27ec13706fe3364232c00501fd107e6f387d9104203dc18d809b065e1cccb34829b02c21a5c114822b0a7202c42f0957087bb14b46f387d511aa45844d783dd0d4634145b743dd96f626646274397987e2d9c6b28c36865b032c3a7825a8633507404d42e5a8ba551446c42dd816a18fc9894297865a52da124c0c329390866178859e817f02fc05e87ea831b0c7c10c412f81ee04bc0c682e884272b0462c8bed0bda52b2104c0cb0aa21192101c2812d76180ca9685d7147106565bd8bed032a2b020abc26f02c617b40ab418d84061f2a0abd0611c763f5204dca5d13be026c57c969502ae2c8c52e8af92b0a0a041248347163e0a049cf88bb2aa62c5c568865328ba4a0446f81010fd2288c65f86c9017631dc3cb8b0482af297457c81570692162c0ab8b230e662c7caa99585162e06344388b0e831b2c7cb0d8a730bda554c58b8adf0a5a379c3ea87db22c223544308cbf2b66516c69080bb020219343648501261e2c141cb84e100fe113c1ee415794ba2be41038b2315a2194c2a4834514ba2be41948733163e554cac2945d25022c5c46d88dd11be04043d387a90fd232fc05d8c77160a17ac27087150d2e14e44e08751161e187c33c412ba6b2082204dc14f025606341a4809b0f0234a204dc14f031a04ac04d873302ae084c14b8be92a0221c462542138426539c3f187d714de370c61f421386920ca45ec8be90c560c7c6e180a92aa61f543ed8be12ca21b9440481ef060207fc1d4821282af04ac4ef809b0e662fb408481572b62187c012892304131bf408d95511f39055e621862b004a370c0ab852d01521f6c62788650a7256c422f8d9319f6191420094ab083e13942278c2e831b053cb4a89df01361ccc104818d0a76086c2a48be9168a554c13281f10ca62f844d582dc8437539c3f488df14de51745bb420993be026c0958b7b17da09940848209080656c430f802519f61bf408d95511f1508260cb8c428257026c0a789df0256081c172821b2ca65a1418c829717d2539c3cc80f70fc61f5c4f08208852f1cccaa98a6f10e22f8210dc2e50692594c18c821b138a0ae43b38c3e84370c64398968517b22fa43158dc301520a5caa987d50fb61f645f0916111aa594437288090f4e516c0f783a1043619b441589450522138438a42e58e662fb45dc82e509fa5a5462c44fd990621c462744a1a43a1aa42bc87e30e0e271a172c20718862ee45f681092d0a31646e1852d0fb2278c17488210e0e265a095c09b029e1ccc09582e5040e15241b8826503e2194c16e9281017624049ac42e58256026c172814e86e32d1459a89c516ed0b960798781031b1c3453788c517b104ae4ef89fd029d026e04d828102560634124d61b0d7106360a7809b0256277c1248c4305ca09bc56082811a2e0c7c194873301962634a7981ef03fe06344778c910556187c077816110e2360406c809f06e204ea172c24918860d1c18f82810b160ca439986c32b621ae464895b50c3e06a407780fb004a557c504880b03fa0d8400b813b0106564c04f8e9514d109261a3831f05020ca4399862b1b8602a401287db14124abc065880903de53cc109c21b031a52d2095c14f013604ac10983470502162c399836f100e09241328d6b13e109261948733063e1b0cad8861f004a557a109c14f013604ac140832906de1f5c403831f1b862d9c36195b104ca07c4109412b829e026c14083470652277c3998b7b04ca07c41a0831f032e310c29d812b100a1b0cad882138556187ca37412b96f645841248cdd0176313c75089e909f9026e0a789df013604ac10983472d2e2ed4b0d8a8504de0a5c5d29553175a1ccc4384297863e18ac6e182190faa07bcb284213ad2e04acb0d8329042614eca1a84850e6621c44fb4213ac360ca429c94352d3a1f542428dc3155904ae5dc969718b204ac621873301ee0c7c0658871189e26bc085961509b20b94174812f09f61f2c3e687d110ea1f5c40f87a90942128c09d829b052e0e5c10682130e0a530c223412b81ee0c7c3158dc301521f6c3ec80cb10121f3c10b8ac1131a06a4b0981ef0202086c095816112c1026e0a7809b040f1e04079409b8136053c4ef89fd105e280a04dc14f13be27f45018a0f063215241a383290a72026c5b382650ca616446a1928120ca09dc6c981012a660b4a04dc3190a920d1439887330c56009404d830d04ee16445bb852d1b8659a43ea87db0e0620ac3d484e5040e20645ae4a0f974a065c59a4a03868a1cc41a389f104ca07c4329945d2502236446e8101021620445d6824b2d06064c13b82d293fb1ccc5bd8bb901ee0d040cb8c4301e6100c29d878118b25854627855113b213f4217c0c5019202cc217801693ef2af4aa98ab493e32dbcaa98b7693db042c94049e1841a04ea4efc4ab2a6a053a386c70d187d271e40f8996895712ac0a749c199ba052458b80bb120111962018ea10a4211943a749b99b5e14ec36180fd0722367a104cbe904122ed24d9c4d709b230aa104c0f704f20822217c391085d26a620189a8935f1524b1949ab8176100c2a889a993b213f62a88ea124f628ec1d589488413207c3eb813f02760a5c14d84fd0426) (q (ReplayFast.packedGroup 6 0x5c0450c83db16390a5e031853b07b6099418f81f10682150c26889f90b22236413b880711120a5cad844d18a52150c62984df0aba5184b90888f02022f9c3eb834705020b4c511813f0bca4b9442e44c98df204fa202c4df080a3172009c30b0025129e39a8d6a893f1f5c8b284a68867027c74a426183e20984a1e43978c520c8446140bd8a520d042a1946105c2157402b80bd111e45941cb430b89560c2c6b54397910a1342171d5a30c010b762a887330a7613244d441db8aa251a2070c39705c6076c0708b3309a610cc59c8527113e5c8459d936b165503861cb81db01c20b8c3d98b3b068a10cc59c852705ba13749418b2e88670b8cb4a839783b62cdc0708397166610cc59c85270da21ebc528888f158e0b7c8b2893b0e8110ce0ed95531676038420d82e2872f076c59b80e1072e2ce436887af111e2b1c05a95951b164f421cbc1db166e137c07082e30a76242c59d83450a520b72171c1db034e2cb20edc1db26aa01ec03185250abe127c26e807b00c60b8c2e184dd00f60c942cf8433072d170e0cf8b628b3f238411c87e28abf0b8c29385430aba157c555888e8abf150c293855d111e0c94418859e85c7150c5c0834505c614a4528888d16e6157c229928316c10b8e8b088e105c62d222cfc5270a865c842ae8ac92406223a0edc1db26a90b76b8393e305c1076e0ed852905ba2dfc44f8b710b3e4a0c6c3459f8a865c842ae8b4705c6223216ec07b05ba361c2e185371216067c5be42dd8a52150c19297210aba54d45a3888f154a2df20edc07b0aae172416e87870336150c26f859f0a525c842ae8b4903b6223a16ec07b0a760b742a184df0d86167c1a38281192203bc294855d111a223c9cf87d72db22b5a2cfc54309be14a4b90855d0b3e25345a5888f063e0d143eb813f0282518417080f101ea01422e4c07b2a6a1744368888f0b92076e8b281da8b931b4444784df0a4e5c841928aa50b91174603d84df2a6a14dc39a83250a525c845a48637016a565441484030aaa28bc2e8463789be01ec2a195350a52157444787d72e422d241408537064a2b5418f96fd027e027c0778c912aca1ac474a91e90b3221045b0875d08f6114c308c5eb226117265a487af1591018e29d80628b87137c2698b708b3f2b5c56988351591162e201926e89ff0fb4774944e886314dc3eb91652a4e32c48b78c8d01de027c34b861f0862145c27f457981fa3fa22acc17d2c4513fe29b873f092113f6266957b2be912ae49181690127024c4a7449f899a134c26e8b7310ee2d6a22ecee701f603ac979441f90ee30a2202c4dd09a630d44668c5487bb1b74aff43a98d7a55ca1cbc8cd167d08e629b86fa846f042411b8143047a08e4a1f43718612096218cc829106618da176c4030a6e47e442991e8849713cc1c3824b24410b9619b91f3107220ec8b0814909b6051a125c405086a566c10541dba7da20a20ccc1990496170c0ed4221853a088215fc2f120050a7614e8a0d0e210a761e283d107a639b214dce7b2a7e0efc7384221ae0639e210dc0470729084e0398118840f321438584468137022404280168123026c68d8090836743547a381291cc506164d9884f1895006e79a801b1e42049c70b412b81624992048c0910136053c00180911112026c0a7812b012206143c087771db606cc10d8b7b158209a410941b3968a2fa45f68a8d0ca609a4475418583660a0c0c241b3926e05d46ed93eb0d5e1b040fd801f01ae5484a094185ab621b0c49b8ddb02ba0a14041887d0366504a095c09b01220a040a78347065e1b0c22e95b08123053c103814f01360244197818502562e1c5da8a6f17721ddc3438bad0da60afc13b849f0a2a2622095c09b029e0614048834903ee04ac110824584f2207407c422197b214b4b2895d08257026c0a78185044202441a481f718862fb42968279083e04aa110c319012106160a780910692026c0fb832f00122484063837f0d6621140c281b7044253ac5dc42218136053c0488921069207dc00480c706fe254c13b832f0d6605741148161044221140c281b729d50886621852d2cd102460a78207012212ac1108b8704362ee2110c09104420dc4122821b17d109164e282e517b1088604884ab16f6310c5f6953d0a5a09e418d8de702121f548b088f7048507d6134867a812312ac0a783470136024459a8bb51772554c3298bad2502516c08088db11be1e9c3f48cbf017631dc5cd84e10bd650ec2a8832f254a0b5c16c83a900ea0a242ac409189560c6c07b8091188630fc5b3839728ba194c46c88db11be4a043eb87cf0fd2040409d8cbf129e027c05d8c1b09c234ea048c09b029e14b41028091029e088407940919bce1f5446a9161068e1cc4a2d8345197e34840488277273d02462e48de70fb220841b080f7063659a414d82ed02a216a434180910c2209140fa4221829e12ac1ee8b7b06822dec2968de70faa458407b834701360cbc27e8579060207ec27f82210176050c08082d70dde1bdc027887d2b5d08865bd8c5904422b0413485ed20c21824933944c8443026c0fd8b7b0a5a379c3ec882101ee0c6c197853904420a740b0858b0ea208b435f86ad009e035c7bb86de8b17187c3a294551dfe08f412090312a6643ba110c1fb065e1a5c148875104423bac7ea8241047a3fcca998fc889ff) (ReplayFast.packedGroup 6 0x10ba14bc37501c1030e2aa841f018610bc17a92d48187107c217898280f74d5403d897b01d902f60fb8327235e5654513407b80f6106c076407b83f2030c070807b0a520a5c3d982e10db6262c05e86ed899a137443b8b9885c31b6c5d8429780f60a5c17084a7175e262c26f80bc852f14a436d84a71761030e37687b30ef6030ca5187d522c203dc18e852706ea01ec9ef851911c2133426e82968ddb030c03d94a30fbe234c646861f063a149c44286ed094e20a4b8046ed81ee1462061c37529461f548b080c30ef61ecc9ef88e117c9030e03d80f7063614a42a185191a5e030c0498c508dcb100c41988a314911b662ed82d88d8f035408746bf85e25bea31fc0b50c7e0cbc8cc46b9a7221222359c34522c22354672814928b6235c42c4657ad52195c48344c58ebe1312354c539091a298c244469f815a21fa12cc35104b113fe0e284fe8d2314dc4a44685869a51e2101c32504050a8618082a08b934f3c2e44679abe210b2063c311287101de06380768c9300dcad542618676098214ec4cd0539107e29b841e899f0cdc26741db8192076a305c543135d092e0708b3483f30a3c12540ad815a07e22f9c45f1a4d17462728d2c8b930c04348457b8d3e3faa1edc555080614dc20f842f07b514fe29f8ead04223a7a29fd00b0d0a424a28cc5430d521572285c9a3017913f6b4e88c689cf18a462444cf868a0d045ab40dd8a8614a42ae8a1901b913268e48a3b2445037644691612b66223c3eb8529063e19e4b7e80a501ba07f225ac50f0a36203a0fed1610e620d140aa81fc85eb0bd441988f5071e18e49a1445d83e2133a171c60b16a10486a8882e2823b0474b7c81210171107e09b846309a1101e60b9501178d10162c2936c875321cc58d436f9b9e2c521a1c5f30e5907f6ad98051197d061e7028c06819f22bc3f140638aae0a3c125855b00c5030e26f84dd1861018e0768557029e0a3c12580c300c60d242854063864a018c06180cf030e07f458e8b2909a63c2c2939721111e2a9457841fd8d7a0d140fe8527113e0e440778c9523a22ba428c8b0283fb2c6c2948a50830f033c2a18063018607f40c385270dae23444338343083e15720c3cc55080a14a41a19721111e061c5f841fd819e030c03181fd06de061e64a87d7030d07f61a28543051e092c1a481fd0a4e1b5c2bd83210c52294446386490572133414bc877179907f629486bd068a0a3c125834914a20a5c5f284dd063e0ae461387d523a2061e0778678819f150c03180c3030e033c59485270d7a14dcabe845f09ce2244b6f9230819f0a3c12580c3064a033c06180630d7a55f41d480ef03fa0e462938323099107f65778b090a5214620c3c0c3051e092c1928391030e0a040fe41878a861af4abe83a901de14a433c87d50fae458444784b4819f0a04067961b030d0e4606184e7075203bc29487030faa5b620fec6e9053e033c0c3c6bd26a1033e3748281064a5aec27391f680c703b4061806326a903368b18568818703b4147824b0186155c2af814e8187155c2e4828f0496053c1a480cd0502030c0c3878703fa1b0c35c84cd09fa0a7c22e8461260a033a0c3c28106920c940c381a9053e546c42f85590a7e0db606387f8830f0a041a48325015e5b44363875f0dda1bccac980b30142005c0c38d8283fb155c147824b029e0334061828106920c943c386c314521ae4a0881a9053e546c077970b1b0207ac3ae876b013e150c294855d111e1f5c09e40c385020d2419280af0d7e338c1b6865d0cae17444d840af83fa030c20380af01390336147824b0aae053c19283490d6625ec06640cf8492033c0598017072203f4043963e819b17243c386fd1452033492d86d90d711b7e06b944e8d7f17243c395b10d86187c01280cd0d7256d4156830d01f607f400b80c7010606ac35f825a819b56c430f802514520c0406680c3018e034c4dc46d9865a1d3c0d6895a8d8f0a0419286c68da31c84ac446b3851e092c4bd86b28cbb197437889c88d67155c2e4828f04961e1c29d86b30412032c09b81db0d8302cc05046b38afa15fc4a3401994aa1acc00c46bf9ff229a2352c2810d4a00cc15546b392f2295203bc083035601da354d401111d1a1e1de91208d0754746c696a321391a06043876e8cf7496c00f4679863e14a409f46378bee17f400f45d1ab6a061c502425986020a1437382588b931cd439987868b875344827459f81f6005a2afc3252b8d10be29b8403085d092e125837701c1134639a855525e10dde29486da85c312542938343111e155c2184297a8c2040462a972119960ddc5f2424b81c24d54009824b052e150c19280ed016a14a417084d1083e27e44ea88d908a620c436c441f899a315426e841e89a3157450c8681111d0b8629483410a4a157c1709461017604042a185290aba223c1a5832510620d9cb9084030aaa2f94224875f14450a5e68d80ec849703849aa801301da0a5c125892f163602f426684dd10ee2c0a125c32509a2157c26685290b3e137429b86bd184e11741258387016622940648a208b3f0c7c0f883410e5e221446388cf11a220ac404836104ee2694a82813e89a314a41a08a1909a228fc05e8c548abf1334afa88771151134629485430aba0b8444780bb0fae5bf404f84030aaa0f6e1768448852f14a4031853b052e))) (q (ReplayFast.packedGroup 6 0x1f5c24a84cd02222fec20f84a309f6379c2788b93182617ac099859908a65b3c54d44538d8a0a040be8559055e0c3c44c4133827a13340888bfb023604cc1de83b71f623ebc7d185d7110d107e009813d181e1b246878bc70da6101e2788c128707004c2668c0f094a1b242788c130d9e1b4c60b8d0f178d05163518ca108a504f60098c0f080e153409e81450706046c20f8c172b664a043f1864d0ca61f5c5aa80cb069a4b548ea84b11809107e009813d181e05141c187210a62044422b926b023203ac20f83a688af004c0888bfb181e05141c180c900e201cc8be8447180a19842278dfb16a90e0e0098111027a303c203854d02d22fec7d68cf9089e301420188330706118c2178449088a19349998069250238ac60b83c911ea0e3c7d24407827a042c605414582222fec26684d7181604f60098407181e04445fd853108be28d4245869701de1c240a2809f01ae03742f48723182613841858c050a5a04f49d887d8828b0c2c0098c05181e1c242038a3508be14c42a5811117f6113c0a292f9148637246c893791b8105160098c0f146a14c431194c109c2051460944078026303c298811117f6101c2708c1308be152c43d8c171a7e1f5422b830b0026303c2988111180a47bc2968dc31bce2bf45c986bd275208b222bc01308be303c2a5853102222fec20384e1182621ec60b8d3f0faa027c021830b180a0e5429685bb0d4204f2203c111080e027c021830b0026303c22f85310a962fec60283950a5a16c42dd916901de04f43ea8d3f182e21ec609844f0c21101e22b8111061647bc9d3840687270034205839288af004c0888c0f02d2117c298854b22d216ec22b80f717261ac418591ef072a00146ae840701b2028497a91ff27ce28f449886f72515115e0888f5906162fec2278c04880f14fc1168afc8223004c607811109d214c4384845f0742473c36489a1182e0b7e68a86930dea10242f98a66827f027404d41118026303c2778013181e302c20385310ee6304c09f80ef05be004c60584d9181e14c45e395cf02221f9422b87a71036123216fc013181e302c20385310ee6304c26c810b1f26004c607813f01ea03bc60584070a621dcc60984d902160b7c03c808b010a04cc54d81190fa617b407588c10e8e123216fc34f056a14c43b9854f075e0b7c1c5849f07fa544430181c521763974994923f2052173c16890d8893f0d3c39a8073023204dc0758521091a10dc3b886f30812056216fc48b07ee118c109413f8026302c2038c0f0a621dcc609813f0a5a301416f834112f62d5216fd615181504fe0098c0f0a621dcc60984d90a8e042c70482df2ad204fa203c013182e127c46f8c0f0a9a0d14aa98cdd18261f8c3eb945b0c9a194c5aa80cb25aa1124602851f0a5a370c203971d15fa16345c9449f8fd21a8a229c67f182d106e2d69316872314d43bf857086ef1cdc39c801e86eb1de452643439eea3dfc0e68e2480c714d403142f586a24e32171c5b319ed0b864f28608853b0bbc7b4429780d20eb2131c7a5041e084474c4221951e47ba10ec5b303c6181210bc7a110dd07fe1458016834f004c5d69501170d067e2ea8684828b364c3a140ed81da35a487040ed8d2e225c6b490e281bb088414e80dd0e220f2488640dd87aa5b32049c553098901ee2a6852080c71dfc353404f8c52189c57a401380c6013c0d38093002657cc2a083230a5203b40a28093046a0e4437c80ef01ea03c465881fd013e2234463855d0dae133426e95df15b1004e0098529009e227c0d380ed028a024c5d8863f15ba037426f9695175d013e0d380ed028a01ec02781ff111e3c2c0cf41ff828a024c03d87d722ca32c436b8c8d013e3494572404f802601ec0a2809301da2ef431f8ae5063e0ca429485571766134c785810b2e421464447821d171203bc3eb80bb2d2e0504514809f0a761ccc20194f326263a5425a863309ee013c97941a7828a07fc29480ed028a069c44f830b171d07fe03d81a7172905160ff80ed028a133426984dd10ee0c2ca51831b0a5201ec37c8c2883ff07fc0a280ed09a6137c26e82170616309a10bd4a30fb62024076830b01da31443d88ab90b163a5430f809f016a085c58d41ffa6aa5a549aa80ed01260ca41a4814506360dd4a5184df0faa0c2c0768a29012601ec629854103fe0ae45f141ff868a1ccc1a6916111aa59443ac87c706020c1c0ff86c9036e360c0fcc04f10d5051629494a30fae1e4a070c4f30685024e049814503f20d1407080ed0616098a0fcc145012603842a18529034e0dd4a518d2f0fae22ac1714145812601ec076829706162dd2049c1f901260514293889f0682150c076830b04c6127c44786ed0ab9098e293889f0646150ca5180f70faa1f7c958851911a6042426684dd04c61acc5e6419f86162eca0a2c09303f2149c36d834101da01ec0a28bb30a16067c26e8ba0828b03b419185270a8601eca5180f70faa1f7c28c916111a6133426e814904c602ec0b489011851024e04983770a5207e417081451bce2ec494189d508a62e7a170c1a70a520d040fc80ed05ba0b845c786532d2a38545d742e1a94605163ea88d528b9024e29481f901da01ec1bb82e1177a315418d80f70a32024c0a242e18682150c0fc80ed05ba14a403d8bb3195a34bc606969518a50b7625582dd026e) (q (ReplayFast.packedGroup 6 0xec73041638512191c124938f1c761f2c7f890e902c60a5422d86a8860b0d340db8c968513155c2c689110a8106de12793228297027400380b30142052c1a68257108a036401c8649007a319475c416d8aae1634b5985f28297027400380b3015e053404880fd01aa09540a5869103ca187c8d3885309fe012c43e855682975a6c6a481eb234e10d2057c34d03ee0dfc0ae8845233208a45168965065902761a680fd02da0c04144828701fe005c2cb80af04ae296466281b7013a0574523409d829a02440c482490c8e0c1406b808d0296027420680e0860b191c3e588208297035c0a540e18d5257740708684829703dc131814a836f05340488a9125be3194115846d036d092636986ef12221bb20dbc1d71042155c2c6862f0a8105b60b6814d012219341a680fd05aa0b5c0d48255049e0404325830d108a1cd401980b7049212fc34b8a91036e035c0eb80f707f5092694086ce836f1a5c632837d0d52571437740fd869a000c192828103360534048824901de0c1451c829f036a03f412783df0d2e4e1c9c783fb03ae035c05092af108a1b1469c40fd860a28e40db80fd14450c1618282d112860c14124814d0122066c19280030ebe093c1ef87170f0d0f7e0d481b505020aac64c86a4860b09240a6809103360a04192834d2a36038c182875f0bca3dc49358d811bae0aac03982570c361e1c38f871d047616fc1ef45e58ebe02443748786860b0a0412480fd0bba1bdcac9926a84930c94001834d04920c142ee85e504b603542eb86d0860b0c941408249055a1a24ab28305069a360c184893b06da582a368c2810dee1794a8d81eb0da109261928fe9060a28e451181b5036e258c504824f01fb0a04ac9832512760a04ac9834d049249ac07e89b087f74e742ab43df87f60f7a4a1c2812b260c941a6824918c206dc49d8ee71dbd24ee140834d060a3fa4156956512c61ac46c149378c8e1f2c86349339d6a3a440938e0c926324bc6ac401da0be0074799492f946a011c8b444e78a62401a1bcc4e706f239bc1d88e76924338b40928e1e92173fb47b381271c61241e85d8f8f024e39622e6c9070b9617348124907a17e174c8174905a15e42e41db8e5a8c7318e44df48f791ee42bc85883d1216523de47b90c3078e434247bc3cb078a43122e3c32b0b8e08b2477c32b025606042e3c5c7045123ae185878081bf037c646489f8646227c0a4473199422cb2053c843014d136e329945d25024f5426d88d882931524398814891c3117c15348db90161822466c54d211123167de8e8502463d82461c5ed21c923067c8897d1cb522ee45583bb1cfd22ae14d868707a20ee473a468787aa0f4c34348a98b0a0b52446d0cf21ca0f54732429b853654fc1eb83c122350ac619582b0909b0ef49e9482d869e21322b5c88d130e20b42b548a381d6046244fc54924bd15e619581810af1226685a90c7082a3ada44bcc8520fa0ff2447c5bb130122364c3888d07920ec473a488d9cda0ef487d487f891e53148fe83fe84630cbc31a823083f307e400f4185830a23b243ec0ef08b521d619c947e90e704bc27c82e890e31af48b4453b8a7609cc13786a0808318a4020486fa1425aac84e486b84d209942c648679bbe20ea430c181146d217ea888cf50c010526313814890bb0244354485989d20e0a427c68502c61b5a2dac5b5055520d62c6862b0c521504669855690672214655845b118e029407881fc906315f4aba482f8a664d02410cf971e8a048c730481d9c4a3e4c0948f2289cf01e41bc83bd079244021b7c36f0c56139a182c30500660aa239ed3b30e791576048878e8a771574138858c87bf0f7c0f5944f0a75206e313845a82ab4bd406c4149864627fc22d8cab118e00ac8b08155028e380c0a448199426199433786772295202e30192372a45201e22b82690a751f66178950a830b263c41d4013802606120cac0130329024600980908467004c11947d380264d62079c01301e51f4600996848f9b004c9a647cb802659da3d8c01323951ebe0098be08f4b004c49947a180262b423cbc01316f1115600984548f27004c62b4781802631023b9c013187d1dbe0098a168ed7004c5a2476780262e1a3a3c01317b11d0e0098bce8e7f004c5e2473980262fa239bc01317d51cb60098bec8e23004c58b470d8026308a385c01318951c160098c4c8e07004c62746f980263002379c01317ed1bc600989928ddf004c56f46ed80262e9236dc01317591b5e0098bb48da7004c5db46cf80262ee2359c01315d51aa60098b208d4f004c58746a180262be2342c013163d19fe00989048c23004c55a45f380262a122ccc01314fd16360098a728ac7004c546455d80262a5a2abc013157d150e0098ac08a83004c556453b80262a8a294c0131579149e0098b668a3f004c5b7451980262dda285c013185913ee0098c1089e7004c62144df8026316a26ec01318b1134e0098b7a898b004c59144b1802630ba252c01313f5128e0098c1a893f004c615448b80262e6a22bc01316b9114e0098b04883f0d142a4898f11b21f8c6908147080f1b242b143838a9232a20a2c6c30d5104f67a78f5b076a3d4a099d6550b2d04460098c0f027a04442718c0a8223004c09e8c0f0222305caa984068223004c09e85470216303c2b781450fca46d41c187cf0fc6) (ReplayFast.packedGroup 6 0xb7408342bf804a12aa08fc339067e0afc4db811f14ba0ce42a7877512d2307a19fc785057d0ce619b82bf05260ce46988c2086730a4c1858106830b061452e42bf85260afc58581f7066e0ce461a863f18420cfc1c28ba112fe027c8c48aa90c1209cc2169060870b0cdc1498339186a18fc6a78c20867f0a4c52e87b71a9e2e8219cc33705260ce47198ba086730cac44942bf94ba107415f941d16110afea0e862d14b90a6e3bf908885270a6c15f8293014e2c02149c3150526569c203429385260c5419c91570ef90a4e18a854905260afc0538b58857f25c452e429b85360cfc19c956d1072235415f800927e245843c28a5d183215342a492291caa516a19fc3392ada20e446a82bf00124fc43c28a5d0536138c60c42bf85361e1419c86b714ba0afc60f429b867255b441c8dc714b90516004829b029a0514053830faaa62fd20a2c40f0a96117c2718d3f10720c3c19f8af317160cbc0a2430f89c6117c2a58d3f0faa562a14dc29b01222444285429baace1f8c46c80090a5a02a4ad981010a920d14b8887590d9224940a6838517e9002624f8bf900122c1c18787851839002629a8c330a92127c5fc831500120a4c5af40098a6a30cc24f8bf90ad2032c61880090536101a2b4c5351866127c5fc899103ee22bc17796511aad127e0a6849e8a6b127c29a87750ad114d624f814d17f214d42b4c569186114d619b830f183a127c29a8b07056e0d442968b5f04d611644448b9c8a6b0c3c60e81970a6915a62b48b07061e244460e4569893e05345fc8337064615a46ef903f17f115a65fc8e33173914d608f8b5e861f127c187814d17f10c3e1878c33094e0c54363430f893e0c3c6188d1b1b8e2c1c41c8568861f1d2c24f42bf86aa04363db877f09e250140868ad917161e146da8b96821b35dc29a877f0f6e1f9c35a84f1139a041c366830f17ea52cc1a2971d021a14b42038bf32c5618cc6ff823b03f20afc2ed8728861f1ad4278877f139a35dc08394b3061e319c27c88750d921caa366c0ef1fdd1b1e9bb8c24820f30a4083896d17f9041e0a684b080570c5c19c835b10722354a2d854922c248a46a9883b22ca1f5ca938c8d22de32c42d08699005604c40838103011e1b3430787ea8d8b141cb99413d827a1b147aa83b11ea11b161dd83c71e991a9629a873309c6117c36195b112464ea2316c337062e1a94316835c8d4b26dc41d87d722ca32c467e8c8d013e36ac580462d936e09cc536826b159a0c5c63184070c5a244c4818b0a8c5b18b441d88ec8c5b0cdc18b916519fa4ddc6e88c18880f1a945df840717a60c5c3a186c50c5a2f32362c6a5177e101c6598bd2880f101c3a189cd0d4a2efc3a1831526ee138c5e644078d4a2efc3a1831517aa152420346a5829a1d0a203d37710ea354c2038bcc8d2319dc8a64687a1b60e52324c43709cd18be83590cf0cee439230dc75f24b61b9a2f7c3251fd117763bd80f289ff14bc1cb84da885b17b42f78c1d014e30ca1efc3231a3d0db618b83210d410bde8d68996858f1b3c53786d685370c54ad3429589be1cdc537879284c70cf441581ef2d49075e1a886e706e106d60ae81bc83170a6c4558687117639ca0b6c1ed2832079207ec14d013902f62c08a44816f0ddc6c140af864e4fa204ec0bd03ee02bc1bf8327013a0d240658257016e0b1a05ec16d017a098c04e86c901fa16342a183230a5e18a4651874081fb03f405e818b013a00c40da906b21ca07640ea8e651dd23fda0dac0fd013a02f40c5803109fe06d40b682630e3e0d9421681d701ae028417b82951a8e4184163866b049e419214ac26f0cea0f7c262418b82da03f40c4c091060905b605e82630122027436480fd0dc60624496816d20d609bc377868523221a742f693b8831302743b0875f0dea1b8c39a80bd04c603f41a483650bba06240fb91a3283e0db41634189812205b430d818b03120a54b4d87ca8c3702440b681d70d8e0bdc42785ed0bcb418433790de8bbb0244a8985ad2c0a177483190e70cde431a2eec46d2bba052e0a586ee88db18a434240bd88da114405e446d869211b41b340bd8352024404e80fd017a17741808d170f0e1ba438b871d0e3e1c840f3864b1a92123a2eec1a90122331406a81eb09fb1c743c3446d85e62632131c09104c6155c0d480fd0da60274364961b09be456c37a87930e0a1364085887284c7024407e86d3013a03dc13184fd017a11b435440bd813a0d2419381f70c62468c06985dd235e28b405e931689fb00cc0da896308da1aa419381f7058d11b60e28205031638ec9d0927f03120a5474682111e65098e07e80910da603dc0e2846d04c602740da832703ee08a41bf82c701ae31bc6a3446d812211b43548327097f07dc48e446d81fa024436980f7038a0814131440da132199c84d43fb8a6a0242182c78701e5027604e80fd029a024418283fb27ba1bba1fdc6d302960f7c97b86ce860b0534048809d01fa4f7418243df89fa3232182c0f712ea098caec87d50fbe234c8c888850d0a5a742c184c484c7155c354826f2c7a5cf20dbc2631d4d027604e80fd029a03ca0b1d2810989052e31486d2813b06dc0578365013901ee299840300f502be1a693f4813b053404881b701fa027400380af0296191c18281a90512058c3e58295a0c643740ea81d91fe2))))) (q (q (q (ReplayFast.packedGroup 6 0xcbc39989d30c0211a497a88f2861f333c45e42eb966e2e4449c8bba856f105ca0540e581a60392153cf3f078e3cea149c0910efe0fec38d830e81cb0a9c04883fb065e03948e08023015a035c2b7829305d60e942c98016854f02441fd832f01ca47044c080230a9a02b439980d301ae0a4c15b82eb074a0dfc00b80e711021482149c0910efe0fec004833f0e360cd2072c0d7052602443bf80e50c76008c056835305d60e9400b80e7054d0d4e069833f80120c3c19a429381ca02442a683fb065e0a4a072c6350046024419780e501ae034c52688e9051a0ce62ea89f4851b0a3400440e58e660fec048854d004618ec3ba874501c90cd62b780dc861f3ff44fa860085d7035c96840e58c3e009424882eb0a2e1a7c07242eb88c61242172c5890e490b762ea8446856f0e8ca9185d5018d0a9e048854d0c3e009439983fb0a421d142b79738852737cc2b840e5901e132203bca350e8a1c22011c2a70e66024468d863b07f60cbc14984ef139a29343a2802301a6039411382b7125601dc071815d00e201cc08f81e51015039624696db096a132203bc32f0122346c14982a70c76153401180d3056e13bc495861f004a1ccc93a80771016047c21b88c101ca55520ffc66b20c90396337867721bd01de19780911a360a4c153894f0046089c06982b7149a1d1427789cd125618d40f680ad07c618dc2238d8518e601dc37e81fe80470adc153832f0122346c149863b149a1d1427789cd0a9a24ac30f8025075e053405683fb0e66342c06c88b10d3e036c2318521091a4bd421d80fb0002039408f82dd044a25cc5298353038a173448382b526520bac91f802312650b7606c83af040a0b740e282e485d738d4720866f1c790b96483890b05ca391c3e08027257d0b9648588c10cde398c92290ee85bb047c1d78603112e1704710890712162304499839b02a200b442a88570f2a21b40518454856f0a9c19780911a360a4c526874509de2734495814d015a0fec042808b01360f9406a83f101ae118c223848d01f6038c07295f704520bec0fb8cb71b420fb40768aaf1532029c56142a7865e024468d829307f6260436184ef08e20a9c04580d712e608b2153c0910a9a0cbc68d829313020adc23884ef0d860fec08f82a701921fe40698749045a17dc4b942b78d5a16ec1d1801f0e920e946dc42a7823e111c7f185d50e910a4e947888f0729097e079834b1a5108e60cd80f2846757743cb421189561bb20c5c9e703163a741078ec683170834108900482b7213c294409d92ee213404e90b8828b2414a478e57077a42b203fc07f0011047e1fe818b00110436211928e820f226475884131d65031e1fc856b0011030e2a4865328ba164413288dd10220baa04ec3d5077a42f2004c0c7013a04345fe811f17ea129c063809d01862fec379810d17fa047c5fa84e3135a002429895dd1716117c5f98107054e2444655845b15e6027c07785c6823f031c04e810d17fa047c0618bfb13fe24444638af322c250746508b4c823f02740638bf3018e027437980c317f62a9c3f1809d018e1bcc0868bfd0a9e32844b48b4c8187031c04e80c317e614b4379810d17fa1dd44448b8b023e133427184ed17e9047e063809d0de604344e68bfc8187031c04e810d01862ff2086c0c7013a1bcc08f8bfb021a107c5fa410d821a554c004411f821a002404e80c7061e043404e80c70de60c2c0a28bf2821b0274063811f17f6031c04e810d0de5047e04e80c7068a1bcc44f874b17e502760a680910a1602742038109067a047c0ad80090f0e57741a5848b04be1f8c66e921d02861c3429e80bb0616128c488862708a6116c65595fb01de027c2e3885f02ea08cc11c425f8122142c0ad80092bba122c3eb916519622214646809f08a6187ca6491af0466182411cc80720c1056e08f809d080e0cf4048850b0ef612c444f94e72a02128c3f182390e19047e04e8407067a0424048850b094a056c25884ff0a92115c7118349023d056e04e8407067a0244285852f0696056c12f870d2e3a047a0adc34b0122142c00495dd023f34a4245409d8122142c29784a5013a115c1a084ff0962047c90f870d2e3a337455b848a823f1294048850b013a115c27f84b106821dec00495dd09160c941408d1d0fc6337438685530dea338c25b925b0ab223d2083c0c717e6189c5fd40c7818e0c5452e810705261dd408f93770e12306208fc10701860a4a063c31514ba041c1498775023e031c3c28acd066e09ac1ae883b0fae246c07b888915b1031e149832f081e297408382b705f6348c3ba94030d2e056c203852d05ba20ec3eb881f2d96027c1148161018e0b94135860720ed0b96149810714ba1dd408f8b2f0f6e05d40048609118629f216ec293020e29740ad844d080d0a4e16e829319fa234c3d688ec85270b742978293023e29745ac833713de09ac8f9940905ca20ec2a3898f18310b7652e811f16c20a4c60f826b066e0c540cb852d0dfe0d74584809f107220ec8b087d7123603bc298845919ba2e7c61385c709c62382149ca5d062a0a4c19a826b06ba20ec553883922c20c2c66e8c268527047c52e893d16c1041e08f8293020e2d8c19b826b05ba30d44ab830b18410b7652e8293023e2d8c19b810705ba30847ec8b0b1a9e25fc5d0809f2b2a1a9216ec293023e) (ReplayFast.packedGroup 6 0xf4e01e868687a33b0c76484991d250e9e29883a6831715ec29f83b303150f3e195822e875f123c22f92f30ff502061d78080879b0ebc22a4381875e0e021cec3af07390e6e1d7839a87330ebc1cc4009879a00221e5c3cf00110f261e58008878f138400443c5879200221e1c3c7001101f603e800887830f4c00443bf89ae00221dec3c300110eee1e0800887730efc00443b7877a00221dac3bb00110ece1dc800887630edc00443a5876a00221d1c3b300110e7e1d88008870b0f5c004437987aa00221b9c3d100110dae2f58008867f0c6c8c2433b8656269a19ac5550dc90cbe1a788a886331d7c27e42a9864a0aa2187c3030b910bde1bb8ce682db14e40b642e38bb60b8a178c3fb2dad0bae3db8090808f011c1ca8473143908de19d823685cb14bc44842cd86ee36ea163c3770d1d07f60fe88c6854b0bbca01405190860144afc4299816a565418c425398122c6462983d916321e1461c421b8b62086a007c00f08c90886390864a834b06944dd82fd06e613ac37087350a22139a10fc3c50011080606a836a834b1ecc0a7411d86461cbc0d2888481cf03dc19e810901ce13e425040e785ee0ba438389e281a34c8c8fa82d505e2296a057c0af09ba577436740af8a9202bc059c7392bba1d9a057c5f1058d025e47c8499092e3e2a04ac5d712a101d67c088f909364202024c1f7064e0d241864015809216fc01980750bce344c1108ce707c202bc00a91cd01b2034404a821f1026088c0ae8c8b050e0a4c16b969f029e15342049274812b025406880330092344c05785bf0bce339c06c8015239a352404b8a09040202e204bc0151a9216fc024809501a202bc0198d130442344c2f38ce701b2473403a80b308be039c00b8097061e45fc0a740e782263b9a059cd130bce339c1f0840901660c3c93a40b380ea036414992b90231025601980491a26088405785bf0bce339c06c83e100ea31a4059842b0596025421e842881a300cc0248d13044202bc2df85e719ce036400a91cd07c2007c0688d4924b63f2c0e182cd054a0a4a068c4610066087c409822312be322c2438292812b039c0758292802b02bc01980491a2608841f080d10b7e179c673807503520a641758095049e094c00a40958b7e01240198d13044202bc14c82eb01a2179c67380d9084e089c1d08d130bce339c06c81a907c201d408e80b91dce025417293c5061f15340a742eb9a26179c673842b01b1005606c82a50092005414942a5809216fc01982a4853300cc2df80491a2602bc2f38ce701b20a6401985bf009231a468982210596094c12783e10bce339c14982a5854a064411185e0853300cc0248c691a2603440d482cb087a0bac187842909720a62187c0330092344c2df80af0bce339c06c42eb806616fc0248c691a26034405781a90596094c12785e719ce01d400ac03301b2476c08b830d002a088c05c41279f2a43440938e5e85cb005c08b809724ea0a4a165c8190cca0c3c2064251897212f421140af8066012468980af05d600cc0248d1304420f842df85e719ce0a4c01980491a2602bc1728d1300ea005c6eb809908be4aca057c0cb006616fc0248d130bce339c11083e1090614c42408507052647340248d130bce16fc16282510386053c34a8c91003e02bc0c8425184a20b2c8e6430f8cca19ac338909e85d711cc97a42e581d64bd2153cfeb1cb6074c82e42a180c20e7a043c0870106005a12dc59704b50a6e00a80fe85272074118ca5f024a049c70c416d8d5a490a04ed6c9013a04940948e28827b179c2ed80c681bb398c7cc81231e8d02767ac8f25024e3872025c0dd07fe002201dcf831f5a19bc7dc4023804602c401d8177046208b404380910a9a0fec197813d009605b43a6809d0ade12241ff84610c6d05b61fd80910e8a11fc2b8413d80460e3404ec023007605dc19780b1012224ac043822d0c7605b201dc0230122153404e803b008a012414d82a70012182419a888c813b008c04880b1045a18ec09e82a101b20274023829309de0ffca628602813b024415380090c12027422081fe854f0e34277887e854304f40488023011200f4149c0090c1223dc2b790cf216e0f1c872413d8122153414d40e5889e0022011c0910a9a008c072833f01b204f4045829307220a842be83a310160fd2150c0910a9a0a4c4e683fb0ae2039419f80d9027a022c0568023065e0a843a8863b054e12220ffc1ff0bca43120ffc2e503fe4172172c6770cda4322150d595065e1ccc3a2822d053a0a842de92df0d5e36ea149c13d09de024209ec0e5067e0364048854d07f60cbc09e8cf5052615c43a682e50e4a0b769ab82dc854f488c1bc806908d2005a09ec13d0012008c47b413d8012346c0488023029a0fec19784cd0ade47043a686350c761a5c1d284e3111223a423f86ad054e23ec3a7865b027a03dc1758b911776210c59b42a78122039419f856f01b2008c2a6814d088e4c642f38769054d0bae2f5830f070a13545c742a784b643942f582eb01ee0a9a1d2c0910ade23321bcc4c90e9e472219fc0910a9a0a6c06a869f01ca565401183fb0e660cfc063846325e90cfe1bc8023067e176406a814587ee05140044385981a2e5460384cf13e50de619f85d901220354011856f149a0d4e1bc8008867f039467a809101aa1a7caca802307f6)) (q (ReplayFast.packedGroup 6 0x1d2063c0c708fa047a130c211086e20dc06b843504224d5c6be822d04c2188c6f2853f09ce1a9a130c261043e42d2130c22d0af610d413081070d4d09866ea821126ae35f427342118422098410f83b321f90846899910f073e448a0d1c6492665014e0e680530f6a220a020c0410346449c1cf913883470f0c1d2911c8083444c87e83b5220d00ae020802b219d01060d1856f0082068e0d1802b0b6216b42d7821119ea266c05880d7091e192c4604211a18e02449a187ca834717ec2ae802b0b5e432c1d8849106521ddc2d9802b1fd616b42d785fd0bf611e415781a302961b4c193822b0c4e13dc183821088f316c42d6847926821f2c06b8cf487630ca42d9802b0b6217f46b88e5b07624a347c881231e7e07941a5855502d2235c259847909521dc2248c02b0b5a431a194c5fb092215bc2d785ad065112462d685af0bf60104194c7870f1a0ca4ad74041805616c42d785fd215e430c24583a3008242e2245d0af2186002472d43b1a15e42e41d88e5a890711b43c9435d8d0a1a7442e435b86b6571a18bc317220639a41dd90f6862f0c5c00483b122310c5e73883a31cf105ce25692c8821f103c18a93770921010651a9356805716c42d69343062e17f407285fb005601043148675162233d404f852f0646043c60194312d95043e2fd802b0bfa03940a68772808317ec2fe80e500560c5c2d885ad0082120c588404181ca1dcc0a680e50ee6300c1389075043e1292015c3170e7617f407285ad0bf60d7408786f900561e3c020410f86ba0c5c2fe80e50b6616c42d685af02e6122c23380e5078e12941388265169e32ac51a80cb013e083408780d8894b42842b79092891705cc18b8483951633d20b9c3170bfa03942d985b10b5e18a433a8fd5078e57740b98a3520ee4c748384467848e2bd21aec3170bfa03942d985ad0b5e05341ae87cd064e08acaee935f0dd90d7622d80ef01ee0abc37643178bfa03941ae831701221e0218bc14d062d0d762d885ad26850c5e2fe80e50b6616c42d68317012204443c084352e5a4d0419b809f0d52148c472956c862f17f407285b30b6216b42d785fb105e120c18b81111806008c99c83c715ea15bc253853e862f20bc2a6848b00464ce44c08775062a091c2b784a705e60cdc1ae8317031650a429f8839010e4d5c1e384670949122e18a9377146a30ea241c5ad0b6220bc2fe80e50b6616bc2fd8675091609c41238cf501ae120a245c1111806008c99c83c715ea15bc29f848b01ae3a02253c56f01ae0c5a1afc10917850a963ba854f06d60d7c41e87a70e261c543648697054a1db2251c3790945129669f8c4689473d7c0918fb4894337241bc8de08147054405180f10f21127e73290b7078a433a104cce10411126e24d8e8087ef13d41fb449b876e448a24bc77f0fcd0bd63ba82f4892318ac1d444838906431a245c3c50782443a241ce61078a42d215bd13322720ee488e410791320adc083404f809e04421f0c3e108fa1a1c1d644819daa451c20b913088f739e43e48e8088d30d3ca8944659dee3bd410f8ef8862f0c5c8389085078a393a1ebc2810ab20f5a22cc19b029d0f768b083dc80b31b3c02c854288af0cac2a24455abb21b6a227d37511790f763cb8ca10e090afe3bd81a50373046c7cf41b5868e0c9caca828127d21aec11d8a390af20f7435e8c95059a0aac07d81b90022272a090c09108a61f4c08481210fa21cb444f830b0e8d0486084809108a61f4c090876b283a1acc4888629057e1d1a090c1090fa6040422a80f70ece3b9c077814f02420244229826904ca158c359844f010606d2090c34b034a1ce42a9801d09ca0dac090906088ab042404884530fa6116c30f86270c521d1c35980b50b2a5654491445382121cda227c003020246aca0985db2a92013422181bd013e02d4655862702121d1a226ca8b0379110e8d5899b000605d40e28205051e024439b87970212110c456891709bd110e3008f671c4a009c3f78080887b5364221442d838a17b413494ac884f04dcb3943df8cea1a421b4c77b069634a42ee41f383e209940f9435b85de4b5a015c6f900561dca1acc42709e50cce75d8ecb07923b22119c5190466092a18bc3170782087c72443179c9a002483742b58046290a150c05b01560e6213fc5d3054109368df8d18833303f40a740ab90d20f32015c24706d200ac3a380ab06660c5c433835a81570ccc055402b86d20cdc01580ab8ae61bb2015c24706d210b412383690056149c21e832b051e14bc19b82b5062e1cbc3b788c91fb60d6441c883b107e1a6c34c861f101a1f5c40083df2dee549c0b0809f01ea03c411781ef1056066413f879b0f7e1eec055860f011e0932015c76f283a00ac279443d84ce10b602c854086d3091c0118780848f1a9c18a88bd107220ec1238b1526ee0da458642478d4e4ddc586898f09c62734589418d964a31140f8862b031908fe123823f048208f47bd423f9dc208fc77242479ee63e1c1238ee28857397c72d83730786397423e8e56884f370c26244238a52150c53785628827087c72e427dab660f6213dc31f28c5098688e83a3220d02fe130827b04fa02fa206d45d0a85101e185871087ff047c23d80c687fb1f4c7bf43f9812a541a1f6cd3d0f4a136c26243d98e06328426943d78b0a19ea1eac5b11ff9) (q (ReplayFast.packedGroup 6 0x3d8a096c0910e6e1acc28589b70e7e04843bd817b0e59007604882ff0e6e1acc314887d003903460a7803101a204b439387230ef6351c6a1800100f207dc07e932305b228240808053046f57bc10c41f7800206cc0908f7e8367019408d91d9075d04b683580d1829e00046a6886b01a204b430f86690a2209bc3d0825f01fa04840b1412d829e03440188091025a456c0d285830fa6046c8d38fbe825b21ac096826f098a1e8407e812102f50346435814f00023534048877b01a24d947f8812d0b5a469c321826f0c2e51c43d040d180023534068861f0cea14440e3902681a321ac048812d04de071c3d0902d069216b4068412d8122155c2cc8543025a1d4a068c831234e21e41b840b39f3e1c9c7c9403382360ff2000c14f0122000401980d101fa04840bd80b309be06943bd84dd023634a47be8e2f036607342ab40b3800200cc06880fd024205ecb07872d01661c9c391836503961b3c00184c50c52116c0778863055a0a4c6ad825683970c8c397827904c657620bdc12d25010346000817b22b608e438e82d90202014c0fb8a39043200cc16a80f708b6187c0e580d11c75072e0f2816104ee072a10cc6cf122e092a029c09100a5072e07b852f067d05ee0008033012205ec0d2877b09ba1f4c08d8d011a523df471781cd036617cc2cc8563046e155a0d9c77b115a12f40e5417b800200cc08480b30e4e05ec0fb816107da06ca0fbc1e50a12057a0bdc109024207dc0bd816103ca142425341f78212377c3f181f72b66134a0fbc1091bbe1f8ca09815f04d245dc077845b03af187c31395b3105213ca0bdc52f024205ec2a4891709fa092a0bdc72d12d61b3a0afc67f02be1662019c2f905de0d241a5834706c63694084803302f606ce269876b0f42555ca73417b87da05840a881e502bf13fc2a141098122114c029c4df122e1e5a019cda500a605840f293d100661662029cda500a61664269876b28261e6412540539b4a03cc68e941300672364206400180020d241a5834706c6014c26a81e502c200cca0980f280a7024414a403387da11e2000c34301220fe401581e500a60424a6b803302ea0c940bd8d111472546c22c875d260a16143b081331b8a1024224915101a6000495b83e7086a45dc0d9866f126d04ce30f8617004a4cea019c05306860fe408494d7005604cc19380331082227449a82c90c3e00949f4403382660c9c1b3805306860fe40f2810929ae00cc01582d305b212cc4f58301008a057a0a9c4cd0dd904ce029834307f2079408494d7005651dc25e813306ce054c16982d9096627ac0afc15f260a1d8414983e722a1054e6c7872082670d9410c921f0e41042604887870471014e04880530f0e02ce1b3832501e5014e090815301ce02cc0a980e70a5e0d0c1fc81e502c200ac19e896b0dae075c193817706ce04cc0fb82590db6046cb0a8f7f1c4a3dd40848f9901ea014a12cc0910aa6132424841f78dae4a74183891f0a721b6a099c32712ce07dc31881330dcd075e0b08091029651dc377928b1a7a3e5c0eb823281cf0244073879282a70d0c1fc81e5006600ac0488175064a05ec1b3815304b21f2c6b5811b1efe3b9c29a861b04b5096604882590236154c2488d6b0c8e418c349853484b302447bf8ee71f2e14d48d3825a82a70d0c1fc81e502ea05840a9832500561a142368d3d004a116c28c80ef04b2075c2918477016d054e192834307f207940ba80330056024417086290f96189431086b302a6151c4ce871082a70cf4191872f243a4ac43f187e501ea03c48b28d1d104e45bc13b82590d32205c15e81530f410b861a183f903ca05d40488cab013e108c32388312b060b8430a92208847116c0778cab013e14bc19285e91042046c2a9849108461a5c73081290e79108e41082ad1162476a1fcc0910aae14a4aee85f3064a080c211812107f2266c2d785ad2b4620d443e43f98a52158c91b83f92b1a184429cc11b193d0d0e04881c51b4a14241b187870b66544c1fc85530a721f4c08d83428a73080c16c87212c01039e39b80e70da514d6048885d04ca1e5a1a8c3510cad148e07e85f70cba13dc3e9801302363eda0ebc091106221e40eb45118122155c31386290a825cb42c6450b8d6609943b5450992b24252283c0912aed13f671185f106821daa253c5630a86129c2f944e18dba596a0e4c6cf29ce1d9a084c01309ee3e4a057c4d30e5a486438180af02120c740de80bb0a860654a6f80d909c207247ba86c91a124a4a27accb90c3e1132275c30b07b111761248091099a577422e868489c336a405880d883b7100c6b384dd1f1a15440ed89d9022d13763e988b689af232c00282da89ab369421140458fea03fc022803f0fb113363c095dd0ee5132622f894f09ca4a2c68a864b0a12174225ec1e503d60114a3b44b58092191a055c0ab073512ce25086d90c0112c61e083b3043e399a250c609005646821c2c4a1096237341c28c7889630f041b98c808943128463e44ad868a227a255c2db0d72123a253c5490be1033619b80cd028d124645f802b0c110c7619e8cae846f0c7411b426384c61f5211bc279046d11e63b5851914de134a1d8c5990ed6092c94284d2847707ec11d932286530ca410f83c9210d0ca6837837320e505261a28148860f18240158ffc812f47bc7eb4075812e) (ReplayFast.packedGroup 6 0x241c71283bb0165011601987d300020c3c7cd804500b23e4c3838f9c80b302443c9848308b5011600085db00260f9c44380330fa600740ef81e1038a38947b385a9004e05c43f9929523da020468c80551f4100ee1fe8033800200740ef8091035206bc0198281029e066c19285ef055603bc34b8723273a1e4c01d8535008a49ac23f81f70e0901160488033029e007400081df0bde03bc140832505561a5c9ce81a90f2e00ec42e81970f02176c01583771ad500ee00e80010066053c0ef8281064a0aac2ed8347035e00ac1bf86b1059900ce0a7801d000206bc2ed80910066004c01d8045064e0dfc808878700b2116c19a862702a50166022801d0066024400081a90466077c01d93d10fc602b41a0832720221e1c0d7837f0bb6004c077833512aa337407b80b102ba1b6c4d893f6808b00ec00e80010352024401982330bb6004c1a0804509ca016407b814b0db61f8464640598122116c9ce814b0c520d72022c091046600042ed80130682024443b845c8077007400081a9012200cc11985db00261b4c3c983412c2e1c14272803b10ba065c475403b8002176c009801d00560244193901112de1e1a019c01d068e00040d485db00560ddc0f0809101e61c9c38e877b00661b4c26f80530f2e0c6c061810104621aa435f82d706020112019c01d0a5e03cc3bd8723000206a42ed802b06ee00cc269824b095a0d14b8e85271ad6147a019c01d000206a40ef81c500664f4446c87e328ba0f6402c80f70616116c31384f280670d041f6815109fe13143678265023a0a44833401d8002176c0a7801d006603f40df938b0076003c07985db27165cac03a403b83361c745114033803a053c00085db193a4eec962849303820d2400280710076404c06880c51a521c9c38e877b098e1f4c019890b1f2e19a4107816281a302442d688490c85031600085db038201c464e801d029e003c07980758e4e0a4a01dc0010bb6070400292c52776053c04883270006498c5239605016a106a00ec001012200743c3803b2776507403a80010bb600ec0e08071092632740a78091003a1e1c1a586030b624d1c17183f92e521f2cb9782a7099619d41fe40758002176c01d81c100e2124c96293bb193a053c048801d0f0e0d2c301857f0b024d1c8fe801305c64f1418082f305560fe4b94819d01ce052c31480e08077024400e87870002176c00982e3029e03f4101907d037e32149c58233007621ac03a8ce3033e042c7bf4075800a00343b288b124f602e201dc0010bb6053c07e938b012200743c3834b268e0b8c193822b060200ec18c82d68077053c000809101fa00741038786803b00042ed93470f3e41aa009c60900561802000c14f003a000406a8631064e01d401d80d700260314116822905f60d9c3bd87270e46361419d81b30762048411f40c5803a000406a8631064e01d401d8079031e031418082fb1a521dec3918109055a03bc09093b6818b000441b801d01aa18c419380d7045e03441b3834b0189034600e800101ae0c9c117883701aa18c401d877b018b361422340758076000406b801d029e0c9c80883470e3a4c8c8fa818f045100ee00e800101ae33d406a88db0027004c01d801d115a053a01dc0130002078c015801d00f200ec0a7832701ae12fc0848121037a08da01dc23b029e0c9c63540138002022c01580910c021754009878704b2034422c823301aa1472009c02b0002022c30085d50b0e128411c84f7002600ec0bd812d065d00ee3e9811b007500760008091003a03140ad802b0116180425085870baa1764418807504b208e43e9811b09ee004c7db86691f7109660488787029e03541ad851d08f101d6048807504721e1c85090a70cce423a11cca011392157203ac11b09ee01d20adc0c5000200746a680910c12141c1f583f1010a0fcc12c811b23b2096c7ea815b04be08e212dc0c50002007412c811b092a182404291d907e60fac2838d4d012214ec435825b04bf1e1c1a585532a2616bc1d7425b84b619d42e1851084b7414c8959017038e174c0308d9725420e7212cc001003a18241f88507018a353412c972701221f2c0908f791ede071c14442598002007430483f307e20fac28380c51a9a02447ea82390f0e09643e581211f0909660ad834b0c121414a8985af266908e683b90232142423c161908282b7157483540c5800200746a680c502f618241f583f3029e024407e8c61046621ac7ea815b03ee067c26386f5060907de08584d91f05067e3088711090a1b6a0bdc02b011612ca062c001003a02440fb87870aba0d3c062802b01163ff425089c902f5031600e81f70aba02443c380010c12080c1f5808907e20fccaf480c51b02123a062c5530dea26c426080c524450346000802b01161804250819e803b007406881f78472053a068c14f003a0004068802b1a9a03541ad859b01e607dc34b973083ef0424079939d01de242203ac2ff00ea1eba0bdc2d5025b0a1c9a2401d8e3a03442fa800100560074991814f068e0b542708287003e021c06a80d719d1007609080010e4e1c7439181b3003a0244096885d0a6a09c43d8817b09bd04b60008d4d0e3a1c9c39181b3003a04b409081f704ae096422d80ef01ee0abc377425980021c74393872303660074090866902c61dec0a742578c52083465541f7a69e)))) (q (q (ReplayFast.packedGroup 6 0x25740a140818006035c0268183000254540ff80030656267c47a4011806601141a580270002066c0408ce30e420b2c140801900060cac048861f0266009432080110b6902063b2875f096d00ce022834b0006009c000803301ae02040cd936d18c21d7c64282cb07fe031c11382b08103048401dcf911efe19dc01d407184d23dca02ccfbd0cee3e42019c0032b2a01141a58019012201340c1818100b2004498b828102423dfc0198f9880b3000c026818306960cac11781fb080a00040908f7f1f2a19cc7cb404d8032000c1958091045a1f642da8a36808b00ac001832b0002011200cc02b00060cac0008019008b05d48d5808729b23b9a00cc14f0032149400c8003016a009c02481b506160114084404986820d1426940458c16009c0018ddf11b21f8c66e87031a0a147a00cc09100921e1c022802729be000c0008109024211e40af82690d0600640ed8f7f09ba03540c08c752525012600185550092196c14c4049800207fa022c003016a5654013832b000202440cd8281068e1e1c9f48555096e1d7c2c2863d059501060009060807700047ca4033800219b47ca402b815a000a013c55b000500763bd81a509b9000e00080030c3e02443e582cb0c9a00740cc897b0242058c314802a8007009c04880030f0e00740a7855f01e5000e001803b006600740658091029e0d2442489b50c8500ce00081ff003a009c32680d7006500ee001801d004e0004165864d0066024406b82ec80670244685809f029e32ac07e84530055000e013801d00020244323800301fa0b2c32681210066342c04f8cab005500ce013801d00060d2404880330002191c165864d01fa04840b1832501ae514c1be803b051209bc831403b80020b2c32f80250d02022c0418daf1b66093c04b81e7008205f41d69353065900ce00080910c8e0b2c3268027003a000c07e80910492048407b845b00574a0426f40038122191c52e800102221be43c584fb06da14ac85080032299009e00e8001012219844bd8647059500760488027003a1e5c01d862919562444269809f07b6149a00ec02b004e00040488265003a00cca9887928067009c44288c7101a007469e816502ce05443148265063e00041a0811d286e116c327865101de02fca988161029e00ac42785ef0e7100760a7802b004e0244019879300b203bc07b801d0dad00ce013826500660114024843303e50126015800100910116019802704ca00ac00080910aae0114024c36b078e424418584f6808b0244013826503e20c7c000808b03d607b40b0858b0c3e21e44b2821519b60f744024033804e099400080910f96191c144909906d6022c01981970f0100ce01380010e1e34f2015c14f004e024401587970c5200cc269803b864218a4419403381221e5c1a5877b1a524294125402b86d2009c18f802b110a14bc46388d1072e45841b084eb06b100ae048810909be014c1a3810b01861ba438240278f420d043d280910d520004191852f09b6131401387cb0c8e1a9c655845b0e8203dc46388cf0dde45843d48cdd0e220694165868514ba1a84192834b0f42000432686550cb607d42c6836707ae556494e817d24b623d2013c403004e1f8c66e8406804f024428186a8803b0d0408e8d3d04ee058415440038cda002a000c027029e000c2ee80030066000400e853701221b4c01386cf0392069c37d87e2803b024400186d3004e053c3768249095a22b4367400180660484013814f012203dc00095d908b61f543ef88d30c4e458400e95b30f9622b4279400180660484013814f0002064c048873704f203e415f84de803b03dc0198121000200740ef81932bb2116c44287d50c3e208cb9686b3067a5162013c001003a077c019803b0056046c3e98003029e3d9c0f08e25004e3dfc2ed801306aa07140738257008a1fc43f98815252a09d40408235009a4772022c5a5214a05aa01dc14f00060622015c0010bb6004c0a78033003a00ac1bb81e101220d2c272845f0fba06ac01d82c5022e476409b959d00921f2c32390d280770074015814f069600cc00085db0026000c272845f0fba0d442a98377012236c49f380930dd623c493992b7061255f424784892e724e4c28684b50c39000e0a78033000200740ef81e10bb60c9421e803b000647740268443037a13d404f8a4a8077000400e81df00660c9421e81211efe007401580010bb6077c192807105560a1400f935f00760114077803302420244058845b0c3e18a43e5866926de23d40b140b1800200740ef832500e20aac14182852e625b549af803b008a03bc019843d0056024442e853501621e1c37393c50566165a058c31f0066024439b8001003a077c0f096630e4e137c48582b9041a1f5409d40718076011407780330242000400e81df064a10f434b939d00e2157c29a8f8c80e300ec02280ef0d2e4e7401982a30242000400e81df064a10f401585db06c63dfc67685350d6202da022c001003a077c0198325087a07842ed8909055e0a4c27293788077000400e81df00660c9421e81e10fa600ec12e8f7f000200740f080910cde19d441091a701b900ee000801d03be00cc192843d012203bc01d80450d2e4e7439b85350e0a48642af87e50e461f3c9b88058808b000400e81df00660c9421e80ef0fa60a3c0f082ab2e6201142ff872711ae) (q (ReplayFast.packedGroup 6 0x1fc03e8093006605a41078155870a012c966847102a9083e03f874500d2290c1d641f18a4235740cf840b0b3d01fe03e803300fe15f42db804b00d203cc1d641e3882a26120b7c333226242147878389208902c60888afb1222300a03fc07d006601fc025928f02f2001403883ac8147375c04e407f80d2035403883ad00fe008c322858f14ad01fe3209317146501f604885d90b5a4de400980b10c82106c30a807d01e622d203ec5ad251e05e400288ca802300cc0e489db00210086019804d03c6080c08f91ef05b6086c0f88021008614fc116846708f601f403f820f1d923fac7ac913302de028c3f6420f89360edc20b8ec483c7013401980d703c6083c0e491ef007a4a3c29f822d08ce12041da8ec5082e448a107c0d5060e111a0f1c033210a078c3fd8307226a19a410881f180e2004a0f1d085039244c401e928f0ce60ada0e4c1f10391072e0f181ca840f03540994203862e12c418b82031cd60e7c7394203862e0edc1e290f883ff298426141f38cee19d48a341f183e60dcc0f841f383e60ecc10f90fa83e707cc88241f7a15e43141e490c283e70e8c88d41f183920ee41e490f683db021c09c919683d7117c0cf4143804e050c2f182f6802b07ac00a81ec83af122c0eb83c50825075e72b83c1216102060eb81f1076602020f8d0af074642e20f1c1e30766087c83641e3a0f20e8c83741df865242420edc26f01522a4a0ebd0bb21860e7c85841cba0f642141cf90708393072488190f9076a44320e4c1c922320e9489841c9873e0f0c89041c19fd60e7c8004001854a00020dfc2f5000106f61f080008377129400041a3834600020dac497000106ce1fb8000835f383c00041ab87a600020d3c3a70001067e8de800080ef01dc000419d84a600020cdc8710001066644a8000832b4cbc00041898d8a00020bec92f000105ee343800082f324c40004177a48e00020b8c4e7000101ee03d800082d74224000416790b200020b2cd770001058e48c800082c30dd4000415f872200020adc41f0001018e031800082a7200c000414f883a00020a6c8b30001052e4c78000829321ec0004143924a000209dc94b000104ce8be8000825b33cc00041218e12000208eca4d000104565128000822728f400041099bfe000207ed2e7000103e666f800081e728d400040ed939a0002073d169000103866de800081bf33ac00040dd9b6a0002068cd510001031e2a58000818b13bc00040c389d2000205fc54d000102de29880008167153c00040b18efe0002057c7790001025e2b88000812715b400040918ace0002043c5330001020610f90ac80e30ad43fb405990de0f7c4e1913c80a71594000404d829a0002024c5cb01550116000854d00d206843dc4041800214c44b9403b87420fd2019c56f000100ae2718000804f5cdc000401d89e2000200cc75b00010046000856f023d000e47e8001829e006407e8349000200440018091003a1b4c26f82450e6d00760a7801901fa0d240008011000657cc36781cb0e59006600c800101220074269879702920c2c293401d8122007401387810002137ca2e88d90fae0044ac586d2803b0074013c30b0031007600080110006081400e86f109b61b3a00ec00101ee576422d87d50c4e23540224019829e007400080fd009200643ea916111aa0f6466e945d0a3d006600e80fd0022024400c810b08aa1c1200cc00100220864aec80528003000c00c8001121e053a000c019002202440a780fd046600041a0802b00661b6c65087e322ca27fc2188026806700ac29795dd2e3a1c2a015c01101221b4c3c996170e090006001814f064e0044048800106164e9401583010d1900ae00c86f5069e0b5c00180ad0032338c37a80fd069e045408989b102ba08b40bb91a905a9000600c86f5123e00ac07780030022003c1bf80190dea154c0488735000200ec3c9836b008203b4237803321ba19d486240338032053c077803b0122004407e82330f260dac02082690aae0c2c001801919c600440008091262e05e44868ca703d900ae00c8ce30c9a1bd400880910616247c01980f70da61b5c376802b06d6039406f403380321bd448f830b0122004401986d3007700ac22d403380020244013852d1bce1f7c46989ff0f260dac7a1401980020064019855d0c5d00ce008801900060244193834b003a154c09080e70e5e0c8c0158025191a116c46380f722c21b5c3b3831d283a0c2c119842d048617cc13b93e9006626f43204033a0c63e5c11e9287205900ae313830b004f00440488152803b046c3e9803a803300040d287d30236053c00e877b00b100460a7802b0022009c0018001012200640cd8281068e4db463087870e3e1c5c6ed94ef190a047a00cc011004e04840848019006609f200cc019004e1f8c3f4916511be27fc2938045a8ba13ca019c011004e04240018121006611340af802b037656cc269819500e100ce0eb800280570044013800300020404019805302be377c3f1827d0056511436f80448057006401580030656024414089b108ae56ec4304045800601340c08101004e014c6ef88250fc6057c000811b288a513cad980d5252637e405740338056000c195800102ea46aca6c8086802300cc080804500060064013800101220044a228081289e16642ab85410682377c31387e31956) (ReplayFast.packedGroup 6 0x1044135818c80bb00440038009007a0e542be8297017e02dc04b91ef01ae276c116804d00ba00841e383bf033901760048007007a035400883950afa0a5c91181a701de47bc06b89db045a062c223864d035e01741d4845b1635017600491ef000e035c4ed822d006e0efc02389ed06dd011e84981f3226500e60268111009e116a01bc011000e00243fd9357040d009e1df83c716e10046003800900220c2c3fd401b804656c46a440118012001c008830b0355004600880c70012001c01e845f192602340b4801b23de079a00dc0c71926068401e838f03da050c4d891d88023117c0048007007a019c046801b0352009c8ec81ad0342004426140278012001c033801b034206ac04380d702d2082200dc007001200f4033808d0342031c22f8d951dae06c4008c2f702d216dc0d182ca800f002400380d90086006c00880bf02d224040bd83ab072a0e4c00b80e305b6230409383790855006e08f813305b50046004800701b2010c00883950afa5b94149800701b20044004804305b60e1405f8169259a49d421b82ca8023235c004800701b202dc05f809702d2038405a838f0022177c109801b197a1c8c780871d03ca352414988c124b6011c00f860d004e0f046364027804a35546f58ded199a34d467c85a1047a017200dc009000e036421280bf02d24b341c29275013a006c0f9837307822482008c13708c610a2003c007087202fc069806f0142110405b809702d214840b88463132a10bc00882ca800f009c0698009023e16c4064803701420e54003817d016e044c6c985d702b1001e08f85b1072a086c003872101460f041d98e1b024a389a013c0750012020408f85b1007231f40698037072a05e400380b70226009c6c9954d0dee056203ac0090102047c2d880df072a086c39080b701fa01d401040df8102034c01bc009023e16c409d8fff006e0f52040c0391c9e39e4220866f1d0500e601c806f01020de406f80f3132a04646f180b708c60552079c0d300de0284004843901e616c43fe817081e710e4069806f0142378c0b840df8102034c01c806f0142002406f80b708be1e0a06fc06f132a0eb4251857d017e011a040c0d3007201bc05084410012372c84291350cd2020421f809c810344cc6e580d300de02840048081024209440084081816e01bc4518154807342ec1db90c2806f1754309800d003e02cc05780ed01be4e8a006cd0b1b090026006800903ae035c06a84651e1e3bb433a8f1b00223c62006c0370916003410680370012080c06a8f0d07463c1201bc00d0012087c1e080370406384c2ec80f3132900de1d9821f001a002406a820d1e050036004804b001a07dc10f837301aa3c22006c04b0012239c025800901aa3c5c1e18f06801300e40048219001200dc01c81df001a024c8f4801103e5003606b800c801300e482f80f9001a0024040801326ae01340d28165043a00dc01c80d71dda0044311853f045a2c4c58a8af50cde19d429784ae81f30204009800d00124d5c0b28037007202ec07c80dd083615d41304009801a020410e80390012072c09e8ffb21f2071c2e9932d11fd04f60e5800d0102087401b803900120e7c0e081c703c6222a040c0bb067100de05d80810672020401c908522060034004821d1fd604f401b9118827b0204106800c8103002401c9085001a064c05d9131039e035c0b74037914e226a006c0bb006e012c10185d901e6012c10185d9002603641d681af001e02dc00688a5016a5cbc02bd1a701c100de0258037040500e601c81d6806f176401b40398072015c0fb40398072015e10680808073015c01c8373043e00240e48d9d1b3601a404681c501ae3afc0478cc90346445202bc373043e42cc1d9821f006e17642ea81cb0cde43fa01bc48f033e4de40c44009806e015c004813d043e0dcc1d9903d041a40da09ec00920720f241d19047041a4102004c13d2072002471e413d843e0f0471c405780ae04f41b9821f03aa42cc2ed81e12bd618120eac039045242ca09ec057045e07da02bc04b027a080a01bc0370422411446b85e70456179c46b80f303ba235c6e48dcb00ae3eb425c807b01ae3fac842913103aa440c2d583331142261431180110431015e7f590852262075488185ab006a054402b80d7114e0ccc915808f0fe6040c3ce421184220f0c868803704220f14118820d8bb203cc9ab41e38b5608340f14231809638fc09ec13d01e6235a108c037042240ea115c0f3009508462f388d720e203cc33b910c806f072410181cb046208cc81d92050bb607841148ffb0c0a2454026803719ea10d41088623031608ac57a82730b4508ce118820303920e7c11790428463080c0e49045045f176c0f082290c0a00e4af5422b9d923af41cf8ec48453019c22541df83be0f0c8384227817e02dc04b4219a29244441e19136801b02dc2ec801301e6232c9ab8995017e003400280d9012e02e40089379091212ac8e4899b0d563c02079c12126f203ca10ac7210525083e7d4839f1f6507c616e8012837b01e46bd8379118901fe09083ad2666232c070807e82ab01bc3fc92f480ff01c4165407d953e06f2008c07d002216b404893110c8a008c320407d80fa276c034820f00fe187c0128091012600cc0b4845f03d635740f886d52c9501f603f807d012600cc0b48154841f))) (q (ReplayFast.packedGroup 6 0x19dc32c805480cf3c7433b8efa80cb00f41f483f3223e420c33b9128807b001401e8065002500f60028065007a01ec3fd403d800a019401e90ce80cb019406a807e80bb035478a404982423602022c11d000900f6860839f216d001600280d5000a01a4003801d007a0014090807d01aa07c201ec121000a05a40228007003a03540f8803c808b001c0228066802700f40034005800e00142f48027002639f41e18e6f009247bc090807511ae07a2024ce7d078639bc64785e90092009a009c5e9002501260b4801d02e61ee2009c3cb06f201748854005800e00a40028e850026176c2ec85d71c8a39dc07c849d057601d40e280ec802700147428013000d00160038005093e11f46bd400580de127c1db8007005211f4002804900f70074029400585b60014090812311963d5a037c3c5000e028c02ec47d037900a67d9808300523ea467f8d0300f601bc7d583b300ba3eea037c06f00f600a47d48cff1a06176462f8e2f07823eec00e888680df01ec0438cff1a063ef41bc83b506e638bc7d58fbb00de19ac7e0407b818a037202ac05b015500a601480e106f6087c06f8fbb00931764009c01d002500a60418087081e03841bd8cff1a0603ec717802901ca0f9c7d580491f82175405f9343080601ec2d69311003e0b1c3458fc51f86173c2d38dfd25460e02024c0550106103c02440fb810603841f980dc81c3047407040e59f76047410f4083844e04740418e2f06f20f141db8fbd1f523eac09084d68107047407280671f52020c07040e59f56037c1da87fb1f79020e7c680bf0cea19bc7df8fc1083617541fd80f301ca004a00ac01d000e022c2ff801480b312b45ca40158096005408f4053860e04ea01ec16900fa11ac03a80530066009c01e80830342043402c40ed84fe4aaa03ec07d000d03264588d40814b032405240d18066433a064c66f13a1029673181d903a6073486f8ff305c640ba046c10b06bd01b619183150221018e09b86c0807f000401583370002001c1c18007066e01441478c47007e275c6568023013e13e4233844f01760364045815715650146000801d02ca06940288337128238cc6244051980e056c602400180020074031805117fe301c07b854702160d1495881af1809018e05980af02d5014665d801d187a392c0d78c3a8003018c02883c7011a0cdc000806d2c9a152441e87cf01ee113c4eb8135017658ea000c06300a20f1c0468337197615cc61d802308ce09c4000408d97fe13b4b0b8547021614bcaa98341025e30146038b4f0d9206fa028c06300a22ffcaa995dd180e3014040c0c501d901460318311066e4ddcb878a11107215cc65689d722c230ec27c814700460314081846701da09c4052805100db585c61e4063980632ec61c403fabba312200dc5812b51003e011800f1a9a018a007c5d50032004c00780c300464b8c036803f003652f2036c5d5002648dc2d88152807f02042ea80190026003c06180ed00461ccc0f2803f01b210ec03687f902e100fe06180d3007e0a4c04681a914610236b7c928b2572045a040c02325c656c2007c02325c656c42ea80190026008c062800f031e16cc1718e3b032212f410a40638baa0064009802325c603441f880d7036e0232007c5d50032004c062800f00c60fc404595ec80c7008c149872100c6049406c406387f61ccc21d80d300d6375c0508463006f02fc290400f8032008c97185d50026031407680d10442003c01f81b708ce041c2d883f1246e03640f28255006d00fe01f829b017100de1fd87330baa02fc33195491172186435f95af08ea148418182fd05ad006601b801925c606d2020c45f1d3500de00e8041023a00da020c01d006e17fc0b0801925c61c7400e804d00821934065893f00160c54520836f26ee418c1398aba80831934267800b062a29041b786cb01022ca41898c488017013c08883230a5e323400588d106c2061a00cc5d500c6106c00e80370bfe02dc093801907e2022445280410ea9006600e80370baa018c20d8127027e06cc1c685f90bfe006438e8723033203fc92d80fb003e18640fd813d02ba03240bb40ff833202dc07f81370516007c04894a88033007401b80b7003104fe05b801d006e17fc1f18489271e0062093c01d006e1754031841b0bf217fc28b846308c2007c0fd8127027a034c510815c827b036411683cf08823dac0d9412781ae035409f412581725be48f8410f8a2a144c16782c9061903e68979145076e3a1a073c6c301de039a079c01d02bd0396062809681c711843448198814739bc1bc911680af4d0c776816301a6015a03ec0a300f903867d983c31f7901f6019807c81bf083c7d540b580e2180a051c03301460e7c1e1912880fb053403e913c804f037c01380b5076e3a1206fd13d223e0ef473e40b5876a009a051c14d22020ed488b409d94f229c453a87ab14d502360838466810329dc133826d15a901f61d2911e80d301a403f40758066031400e86090c5d01be03484a92665019e034803d00f90176235807a804f44a41bc8e7680431a8c60a4011862a565a004c3151aa5001e008800701aa002407082c10265002600380bf01ae002401e80d5009a00441bd91ef072a276c05b857d045a025c14b8447244605dc0c581a7080203bc02e80af01da198401084670072009c1e380e5021e) (q (ReplayFast.packedGroup 6 0x9c4003401180122c740538246800f002418a9377004600cc19b96a720be41742a4813100221c1c333945480030c549bb8001000e00aa000c315299620e48b0800926ee01344218131014e569cad986c900022f5c5d1856116c900ae19b8009187a343462a4007866e002401182eb000e30f46988b1c800f0cdc0048007162a27cc57240298166007c019809300520cdc18a8009000a4ddca65883b0fae00ac35b8e331a1a1b2c65882e5161a2e8c30f809f0a36118c678812b019100ae18a94cb107e1ea441d87d700124ddc014834f022a009c059833718a230ec698897f1a9e246c58d809f176203bc1958927283a565414085c727d22ae45b98183105a19340fa4029804e0cdc18a8009000a046c9bb94cb107245840148c3b17ca34c44bf8d4f063a2c6c04f8bb101763b9c056809b01b100a618a94cb107600249bb83370d6e38cc6868b0d1bbe2e8a013c0810009007e096800480331e240904013916223bc00b84631a0d00361a28166801300340048005018a0e1c0b68639298a00a406b874504150036002800d01ae3a52006c005070e031402b804a8013162c00240078a8e042c06640038006001c0358132800f000c099801f023203ac0018063023e021c06984d10276003498940038012051406c80430006001408981250046047c02680130bfe001c3c48194800f047c004814501b2010c0018113024a008c08d85b1000e4b0498b884129ae5bb48bb867521a5004e0048145000a047c2d8880b0012047c00c84468013000c08f806b0026007c08c80b701d61234004872301f900260048003002645dc069804d00d6007c08c80e901d602dc013811f028a16c4002952d016a335c16a92c1014a0a7433c81b7013900260a2800300d6007c08c80eb026e047c2d880b7004e00142fb8377001210ec01b4009800a047c2fb85ff0006002200fc0030225006e0a484688007000c04982268007000c00d84bb018e01ac08f81450b62001450583770ff2148404c89290b62001450580e31b26007a00dc06b023e05142d8800514160ddc08c926b016e03ac071848d003e4d9c05984090035000e00180051416047c0a285b101b2010c05b802d0236049416882c9059e00ac28785170a36062416393e9012a088c0f2402b85a216c405b802b0e321c7411d8ea9012e0cac087402b804616c405b80051416180c015941324e20422016c0d9000a282c1bb80c7024212ec38e8095005602e409c92fa8057013406c80230f121d8c3af91d50386504c5158a648007000c0024027823655340758e9a8037046405b842680270104b854009809a4b0408f81450b6202fc8a8918b012e07e43c440078012396c85c8009004e00f40158013000a00a4045808501120fc406a801b14a632d47f58235008a00bc016800722123c4c2d5805b011e014a003c02d02a23bf4002805b011e03043e187c5237e1e5442b800701b60e6424a849911c500be01e80050052022c06a801b008a02240048013010a294c7f580d707e242e40138ebb1d1200d402d8ecf000e211c917839b0732173c1e891df1da1006e06b8eb301aa001401e83f1011600a485c801b1e0a3bc401785d300c20e6c42a91bf000e3c4c022d38f088d006e002805b00aa0e6c1cc85cb0ba6011424a90490e3a006c9824055811e001442a8857237e1f14060817f271e017411e906f00aa423202ec0052072412c02ac02f000d00ae0028e79210a035406b8f0f1d92016c04780550056411202ac0051cf20fc488180d71d9200bc06a8f0f011e016c04480850116004c5298cb51fd608d42d58053818209343e1403da18a417485c803d004e001408f80d5010a022c2e280051dfa016c047839b10ae216c3e287ff018235b411a8241204e46a4864403d804e047c06b8eb28057174c01e4027801200cc0148e7c8027001409c8137013631e2004c0790012004c0a24009804e01e40028f911ae235cc026802b016e03141c680030716430c0948f3f0c96121c2398031012249d402492f9218e32e4027806d299627740044049804659fc1784031823a0012015c0271f2201e4002802b003a047c86181291e7e000c00c803102265c2c223402ba0ba01e400280c500060e2c08f8cd7016a432433490c6804f040403c80d11181004e0628004800f169c68c4005800e01240038033004e0014003803300260a32002d28d0009009e003803300520d4c009c00700ea004c8f780070056014c0f48033004e35e40024053800e01260198028802705a4024802b00250126003846b010e00cc0aa807f00e60012015c0070056012416d80330e420012024c007003a4adc02940458ba6173c826403d873608f496d40298052001c06a8045009206240ca83e5033d00a6014805d00ca016c01e83f3005244f42e283ef2216377404480850116035c0388ed28053035c0148065007a0fbc06183f3010a035408c806701b6016c03491171db200bc20a808f00aa01bc1e6402981aa0194014805f007a0fbc1f98089010a022c06b80a100f644f48858f151da61714038c07d081e10648a0807110b60e6a038d13d211e1ffc3d18d6d270a413c7f585b900e21d5a03ec08f005e16748478381109621443de87a30e0237bc9c28205228251447f5407b80be019c03491171db200bc20a808f054201541e6810500df15dc10b40698b8a) (ReplayFast.packedGroup 5 0xbf00020024026800301e604441918007000a00e4027800b1be203c407a8c8d1956194c0fe4007809a069408a80af011a06e2002c0ad0002013405f800301e6044400e8009000a00c404980070c4e206c65580ef01ee027c0098058800f00240268c07139e01445c6815b09fe0cac5ff8b4f019e1a8a001c0bf009a0034011800f017e007c0068001009a008c088941d0006001c04f9595000a22c439a8009002a577405680bf012600cc0088c8d08b6231c077916100322e3c47785c7002e060c2318ee70a42066408d840903a10066aca80230012013426c87312432337465088ef0b8e36cc1988b3d030605d4112801b008d00460198093009a008c0888007013e0024aee861f0c4e08b45c68b4f17fe060465080170fc6118c1724007864614bc004804d028232ac3ea862722c22d3c6508bfe8007001406183a1000e089c53380d5000607fc503400d801a009c00680150002002402680050222191c01c804f01de00946468cab118e027c8b08019122203140088af709b23284023862315960fc46854011818a004200cc025001201340028467018a00645ff801183d60e2c00840198012013426c9219194206ec5e08b4f08a2076a006c0bf009a0034007c789003d003600a800100120134006800f14de554c5e18bff15ee18ac0cb8dc316a21f543ed834d22c2235440496510f8e07bc0d4827b04de2a52007c001001201346038c0d15fe061c296810b09b218ac0cb87d50fb60ba45ab916110122e540659219242256c45e482e70662212413d864504de02f414f8a9c801b0024026800d15fe061c3ed8865180e00141d080c3017e0024026852d0c56065c0548b5701961404222800f0802108401d400d801a001200ac001001201340028c03002a02c457d95d5032e1f545a99161029e008460a867d03390056004804d0002300c002802302220c8c9008627103612b44638025195603bc07b8c1522c2027c5c8941d0b8e2d4c0c18ca100223022003c0050d260e84061921f0dea25bc53392bb0b020802000c0050002030c00380b70242117c48f83a105bd004605b891f1b2623c2003c0070002013400c8001066e002400280c3009a004401f838307f61ccc00280c3018e00245d5845f2b621b0c0cc861f00ee52ac012804924e900460118315299620ec3eb8337014e34c46a7891b01ce2b92003c00102ca06940088273002a001a008c001062a0d5c41d814b000206940b28011000a030c00489411891004618a835710761f5c19b81a502ca029c6a7891b177a03bc0cd40078012061456280a7156100060148001006200a418a804d0f12008c9bb819d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39355 : (runProg 6 (evenMask 217) (s39355,get4 s39355 0) p39355).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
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
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h56 h64 h72 h76 h79 h80 h88 h92 h103 h104 h106 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s39355 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3512,Z7532,(R u1 Z8 1)⟩,⟨(R u93 Z1088 93),Z4579,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R Z2675 u120 120),Z6674,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z164 u8 8),Z3735,(R Z7658 u88 88),(R Z164 u8 8)⟩,⟨(R u93 Z1281 93),Z5338,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2179 106),Z6006,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R (R u56 Z2866 56) u64 64),Z6864,(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨Z512,Z4290,(R Z7740 u64 64),Z512⟩,⟨(R u93 Z1493 93),Z5464,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2307 45),(R Z6291 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3050,(R (R (R Z7127 u28 28) u64 64) u92 92),Z3050,Z3050⟩⟩,⟨⟨Z926,Z4432,Z926,Z926⟩,⟨Z1735,Z5586,Z1735,Z1735⟩,⟨(R u113 Z2508 113),(R (R Z6518 u28 28) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3303,(R Z7334 u88 88),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z35,Z3566,(R Z7576 u88 88),Z35⟩,⟨Z1128,Z4611,Z1128,Z1128⟩,⟨Z1949,Z5760,Z1949,Z1949⟩,⟨(R u56 Z2736 56),Z6766,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u14 Z255 14),Z3773,(R (R Z7681 u64 64) u88 88),(R u14 Z255 14)⟩,⟨Z1342,Z5376,Z1342,Z1342⟩,⟨Z2211,(R Z6054 u88 88),Z2211,Z2211⟩,⟨(R Z2969 u42 42),Z6953,(R Z2969 u42 42),(R Z2969 u42 42)⟩⟩,⟨⟨(R Z564 u79 79),Z4328,Z7776,(R Z564 u79 79)⟩,⟨(R u29 Z1509 29),Z5501,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6386,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3086,(R Z7176 u88 88),Z3086,Z3086⟩⟩,⟨⟨Z957,Z4463,Z957,Z957⟩,⟨(R u103 Z1796 103),Z5616,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6554,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,Z7353,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7597 u104 104),(R u65 Z67 65)⟩,⟨Z1158,Z4690,Z1158,Z1158⟩,⟨(R u103 Z2022 103),Z5809,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R Z2781 u120 120),Z6814,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3864,(R (R (R Z7704 u28 28) u64 64) u92 92),(R (R Z323 u8 8) u39 39)⟩,⟨(R Z1384 u28 28),Z5411,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨Z2990,(R Z7000 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4363,(R (R Z7811 u64 64) u104 104),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5523,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u45 Z2385 45),Z6436,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3182 u64 64),(R (R Z7241 u28 28) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z986,Z4507,Z986,Z986⟩,⟨Z1827,Z5654,Z1827,Z1827⟩,⟨Z2575,Z6590,Z2575,Z2575⟩,⟨Z3382,(R Z7394 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3656,(R (R (R Z7637 u28 28) u88 88) u92 92),(R u1 Z104 1)⟩,⟨Z1202,Z4727,Z1202,Z1202⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5958,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨(R u103 Z2833 103),(R (R Z6834 u28 28) u92 92),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,(R (R Z7720 u28 28) u92 92),(R u1 Z421 1)⟩,⟨(R u29 Z1470 29),Z5440,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u12 Z2262 12),Z6210,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3031,Z7055,Z3031,Z3031⟩⟩,⟨⟨Z883,Z4387,Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5549,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6480 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3243,(R Z7282 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z1025,Z4543,Z1025,Z1025⟩,⟨Z1846,Z5693,Z1846,Z1846⟩,⟨(R u113 Z2614 113),Z6630,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3460,(R Z7509 u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3531,Z7546,(R u65 Z22 65)⟩,⟨Z1101,Z4584,Z1101,Z1101⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5740,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2679 u120 120),(R Z6712 u64 64),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨(R u72 Z180 72),Z3741,(R (R Z7662 u88 88) u104 104),(R u72 Z180 72)⟩,⟨(R u93 Z1293 93),Z5353,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2183 106),Z6014,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u113 Z2921 113),(R Z6893 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4296,(R Z7745 u104 104),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1497 93),Z5471,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z6356 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3060,Z7131,Z3060,Z3060⟩⟩,⟨⟨Z930,Z4436,Z930,Z930⟩,⟨Z1751,Z5597,Z1751,Z1751⟩,⟨(R u113 Z2512 113),(R (R (R Z6530 u28 28) u64 64) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3312 u120 120),(R Z7340 u88 88),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R (R Z7581 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z4616,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1968,Z5778,Z1968,Z1968⟩,⟨(R u56 Z2749 56),(R Z6771 u104 104),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u14 Z267 14),Z3813,(R Z7685 u88 88),(R u14 Z267 14)⟩,⟨(R Z1354 u92 92),Z5381,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2217,Z6062,Z2217,Z2217⟩,⟨(R u106 Z2975 106),(R Z6973 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u12 Z580 12),Z4334,(R Z7786 u64 64),(R u12 Z580 12)⟩,⟨(R u93 Z1530 93),Z5508,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6406 u28 28) u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3099,(R Z7203 u88 88),Z3099,Z3099⟩⟩,⟨⟨Z967,Z4468,Z967,Z967⟩,⟨(R u103 Z1808 103),Z5623,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),(R Z6568 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3335,(R Z7361 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,(R Z7608 u104 104),(R u65 Z71 65)⟩,⟨Z1169,Z4699,Z1169,Z1169⟩,⟨(R (R u103 Z2027 103) u104 104),Z5816,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2785,(R Z6819 u88 88),Z2785,Z2785⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3874,(R (R (R Z7708 u28 28) u92 92) u104 104),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1402,Z5419,Z1402,Z1402⟩,⟨Z2240,Z6134,Z2240,Z2240⟩,⟨Z2999,(R Z7009 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4368,(R Z7822 u64 64),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u93 Z1581 93),Z5530,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z6454 u88 88),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3205,(R (R Z7246 u28 28) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z992,Z4512,Z992,Z992⟩,⟨Z1831,Z5662,Z1831,Z1831⟩,⟨(R u49 Z2586 49),(R Z6602 u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3390,(R (R Z7490 u28 28) u92 92),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3689,(R (R (R Z7641 u28 28) u88 88) u92 92),(R u65 Z118 65)⟩,⟨(R u56 Z1208 56),Z5313,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u109 Z2128 109),(R Z5982 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u56 Z2844 56),(R Z6840 u104 104),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u65 Z446 65),Z4258,(R (R Z7724 u28 28) u92 92),(R u65 Z446 65)⟩,⟨(R u29 Z1476 29),Z5448,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2273,(R Z6231 u64 64),Z2273,Z2273⟩,⟨Z3035,(R Z7083 u88 88),Z3035,Z3035⟩⟩,⟨⟨Z897,Z4403,Z897,Z897⟩,⟨Z1659,Z5556,Z1659,Z1659⟩,⟨Z2473,(R (R Z6494 u28 28) u92 92),Z2473,Z2473⟩,⟨Z3258,Z7310,Z3258,Z3258⟩⟩,⟨⟨(R Z1038 u88 88),Z4550,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1853,Z5699,Z1853,Z1853⟩,⟨Z2628,Z6640,Z2628,Z2628⟩,⟨Z3465,(R (R Z7513 u28 28) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3540,Z7553,(R u65 Z26 65)⟩,⟨Z1111,Z4597,Z1111,Z1111⟩,⟨Z1934,Z5746,Z1934,Z1934⟩,⟨(R u49 Z2694 49),Z6724,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3760,(R Z7667 u88 88),(R u1 Z206 1)⟩,⟨Z1316,Z5362,Z1316,Z1316⟩,⟨(R u106 Z2187 106),(R Z6028 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u113 Z2934 113),(R (R Z6921 u28 28) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4312,(R Z7753 u64 64),(R u15 Z531 15)⟩,⟨(R u29 Z1501 29),Z5478,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6364,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7148 u104 104),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨Z934,Z4448,Z934,Z934⟩,⟨(R u106 Z1756 106),Z5605,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2516 113),(R Z6538 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3317,(R (R (R Z7345 u28 28) u92 92) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3594,(R (R Z7585 u28 28) u92 92),(R u1 Z43 1)⟩,⟨Z1146,Z4675,Z1146,Z1146⟩,⟨(R Z1974 u104 104),Z5786,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2759,(R (R Z6795 u28 28) u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z285 72),Z3830,(R (R Z7690 u28 28) u92 92),(R u72 Z285 72)⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨(R u106 Z2982 106),(R (R Z6982 u28 28) u92 92),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4346,(R Z7797 u104 104),(R (R u12 Z589 12) u28 28)⟩,⟨Z1553,Z5512,Z1553,Z1553⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6414,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7216 u28 28) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z971,Z4479,Z971,Z971⟩,⟨Z1819,Z5641,Z1819,Z1819⟩,⟨(R u113 Z2551 113),Z6574,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3351,(R Z7375 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7622 u64 64),(R u1 Z90 1)⟩,⟨Z1191,Z4704,Z1191,Z1191⟩,⟨(R u56 Z2044 56),Z5860,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 Z2794 56),(R Z6823 u88 88),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3878,(R (R Z7712 u28 28) u92 92),(R u72 Z380 72)⟩,⟨Z1406,Z5426,Z1406,Z1406⟩,⟨Z2248,Z6154,Z2248,Z2248⟩,⟨Z3006,(R Z7014 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4376,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6462 u88 88) u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3209,Z7251,Z3209,Z3209⟩⟩,⟨⟨Z999,Z4518,Z999,Z999⟩,⟨Z1835,Z5669,Z1835,Z1835⟩,⟨(R u49 Z2590 49),(R Z6608 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3436,Z7498,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3703,(R Z7645 u88 88),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),Z5321,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u106 Z2170 106),Z5990,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u56 Z2852 56),(R Z6848 u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4270,(R (R (R Z7729 u28 28) u64 64) u92 92),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u93 Z1485 93),Z5453,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u106 Z2280 106),(R (R Z6252 u28 28) u92 92),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3042,(R Z7099 u104 104),Z3042,Z3042⟩⟩,⟨⟨Z907,Z4415,Z907,Z907⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5574,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u104 104),(R (R (R Z6502 u28 28) u92 92) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3263,Z7316,Z3263,Z3263⟩⟩,⟨⟨(R u29 Z1044 29),Z4555,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1860,Z5707,Z1860,Z1860⟩,⟨Z2652,(R Z6651 u64 64),Z2652,Z2652⟩,⟨Z3491,(R (R Z7517 u28 28) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3559,Z7564,(R u65 Z30 65)⟩,⟨Z1119,Z4602,Z1119,Z1119⟩,⟨Z1943,Z5755,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z6753 u28 28) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R Z7673 u88 88),(R u65 Z233 65)⟩,⟨(R Z1329 u28 28),Z5370,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2198,Z6046,Z2198,Z2198⟩,⟨Z2947,(R (R Z6948 u28 28) u92 92),Z2947,Z2947⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4320,(R Z7769 u104 104),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1505 29),Z5496,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6378,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3080,Z7153,Z3080,Z3080⟩⟩,⟨⟨Z943,Z4452,Z943,Z943⟩,⟨(R Z1787 u39 39),Z5611,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2521 113),Z6544,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3321,(R (R Z7349 u28 28) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,(R Z7589 u104 104),(R u65 Z63 65)⟩,⟨Z1151,Z4686,Z1151,Z1151⟩,⟨(R u103 Z2016 103),Z5804,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2777,Z6808,Z2777,Z2777⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R (R (R Z7697 u28 28) u92 92) u104 104),(R Z298 u78 78)⟩,⟨Z1376,Z5406,Z1376,Z1376⟩,⟨Z2230,Z6086,Z2230,Z2230⟩,⟨(R u106 Z2986 106),(R (R (R Z6991 u28 28) u64 64) u92 92),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4352,(R Z7803 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1557 29),Z5519,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6428,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7235 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z982,Z4495,Z982,Z982⟩,⟨Z1823,Z5646,Z1823,Z1823⟩,⟨(R u113 Z2555 113),Z6582,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3372,Z7379,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3649,(R (R (R Z7633 u28 28) u88 88) u92 92),(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),Z4722,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u45 Z2095 45),Z5867,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u103 Z2829 103),(R (R Z6830 u28 28) u92 92),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3882,(R (R Z7716 u28 28) u92 92),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R Z1410 u92 92),Z5433,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u12 Z2252 12),(R (R Z6190 u28 28) u92 92),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3026,(R Z7026 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4382,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5542,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R Z6470 u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3234 u64 64),(R Z7265 u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1008,Z4531,Z1008,Z1008⟩,⟨Z1839,Z5675,Z1839,Z1839⟩,⟨(R u113 Z2604 113),(R Z6616 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3454,(R Z7503 u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R (R Z7652 u88 88) u104 104),Z141⟩,⟨(R u29 Z1255 29),Z5326,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2175 106),(R Z5998 u104 104),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z6856 u104 104),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u14 Z476 14),Z4277,Z7734,(R u14 Z476 14)⟩,⟨(R u93 Z1489 93),Z5459,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2297 45),Z6266,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3046,(R Z7111 u88 88),Z3046,Z3046⟩⟩,⟨⟨Z922,Z4422,Z922,Z922⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5579,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2499 49),(R (R Z6510 u28 28) u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3296,Z7327,Z3296,Z3296⟩⟩,⟨⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1867 u104 104),Z5714,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2668,Z6660,Z2668,Z2668⟩,⟨Z3500,Z7522,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3521,Z7533,(R u1 Z18 1)⟩,⟨Z1091,Z4580,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5722,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2676 u120 120),Z6676,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨(R u72 Z173 72),Z3737,(R (R Z7659 u64 64) u88 88),(R u72 Z173 72)⟩,⟨(R u93 Z1286 93),Z5340,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2180 106),Z6008,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u49 Z2895 49),Z6865,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4292,(R Z7741 u104 104),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1494 93),Z5467,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6292 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3052,Z7128,Z3052,Z3052⟩⟩,⟨⟨Z927,Z4433,Z927,Z927⟩,⟨(R Z1736 u42 42),Z5587,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2509 113),(R (R Z6520 u28 28) u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3306,(R Z7336 u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R (R Z7577 u64 64) u88 88),(R u1 Z36 1)⟩,⟨Z1138,Z4612,Z1138,Z1138⟩,⟨Z1956,Z5774,Z1956,Z1956⟩,⟨Z2742,(R Z6767 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u14 Z256 14),Z3774,(R Z7682 u88 88),(R u14 Z256 14)⟩,⟨Z1343,Z5377,Z1343,Z1343⟩,⟨Z2212,(R Z6056 u88 88),Z2212,Z2212⟩,⟨(R Z2970 u42 42),(R Z6958 u64 64),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u12 Z567 12),Z4330,Z7777,(R u12 Z567 12)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5502,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2329,Z6394,Z2329,Z2329⟩,⟨Z3089,(R (R Z7177 u28 28) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z959,Z4465,Z959,Z959⟩,⟨(R u103 Z1797 103),Z5619,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z6562,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7354 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,Z7598,(R u65 Z68 65)⟩,⟨Z1160,Z4691,Z1160,Z1160⟩,⟨(R (R u103 Z2024 103) u104 104),Z5810,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R Z2782 u120 120),Z6815,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u72 Z329 72),Z3866,(R (R (R Z7705 u28 28) u92 92) u104 104),(R u72 Z329 72)⟩,⟨(R Z1385 u28 28),Z5416,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2237,(R Z6122 u88 88),Z2237,Z2237⟩,⟨(R u106 Z2991 106),(R Z7001 u104 104),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4364,(R (R Z7814 u64 64) u104 104),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1568 29),Z5526,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R (R Z6450 u28 28) u88 88) u92 92),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3183,(R (R Z7242 u28 28) u92 92),Z3183,Z3183⟩⟩,⟨⟨Z988,Z4508,Z988,Z988⟩,⟨Z1828,Z5657,Z1828,Z1828⟩,⟨(R u49 Z2576 49),Z6594,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3384,(R Z7396 u64 64),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R (R (R Z7638 u28 28) u88 88) u92 92),(R u65 Z115 65)⟩,⟨Z1203,Z4730,Z1203,Z1203⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5974,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R Z2835 u120 120),(R (R Z6835 u28 28) u92 92),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3934,(R (R Z7721 u28 28) u92 92),(R u65 Z434 65)⟩,⟨(R u29 Z1472 29),Z5441,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u106 Z2269 106),Z6218,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3032,(R Z7056 u88 88),Z3032,Z3032⟩⟩,⟨⟨Z894,Z4388,Z894,Z894⟩,⟨(R u80 Z1642 80),Z5550,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6488 u88 88),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3244,Z7307,Z3244,Z3244⟩⟩,⟨⟨Z1031,Z4546,Z1031,Z1031⟩,⟨Z1847,Z5695,Z1847,Z1847⟩,⟨(R u113 Z2615 113),Z6632,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3462,(R Z7510 u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3533,Z7547,(R u65 Z23 65)⟩,⟨Z1106,Z4586,Z1106,Z1106⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5741,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2680 u120 120),(R Z6719 u88 88),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3756,(R (R Z7663 u88 88) u104 104),(R u72 Z186 72)⟩,⟨(R u93 Z1299 93),Z5357,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2184 106),Z6016,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u113 Z2927 113),(R Z6905 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4302,(R (R Z7747 u64 64) u104 104),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1498 93),Z5472,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R (R Z6358 u28 28) u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3066,(R Z7136 u64 64),Z3066,Z3066⟩⟩,⟨⟨Z931,Z4445,Z931,Z931⟩,⟨(R u106 Z1752 106),Z5598,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2513 113),(R (R (R Z6532 u28 28) u64 64) u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3314 u120 120),(R Z7341 u88 88),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R (R Z7582 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),Z4618,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1969,Z5780,Z1969,Z1969⟩,⟨(R u56 Z2750 56),Z6772,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3823,(R (R Z7687 u64 64) u88 88),(R Z270 u8 8)⟩,⟨(R Z1355 u92 92),Z5384,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2219,Z6066,Z2219,Z2219⟩,⟨Z2976,(R (R Z6974 u88 88) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4335,(R Z7790 u64 64),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1531 93),Z5509,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),(R (R Z6407 u28 28) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3101 u92 92),(R (R Z7204 u28 28) u92 92),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z968,Z4470,Z968,Z968⟩,⟨(R u103 Z1809 103),Z5624,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R Z6570 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3337,(R Z7369 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z87,Z3635,(R Z7609 u104 104),Z87⟩,⟨Z1170,Z4700,Z1170,Z1170⟩,⟨(R (R u103 Z2028 103) u104 104),Z5854,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2786 u120 120),(R Z6820 u88 88),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3875,(R (R (R Z7709 u28 28) u92 92) u104 104),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1403,Z5420,Z1403,Z1403⟩,⟨Z2241,(R Z6138 u104 104),Z2241,Z2241⟩,⟨Z3000,(R Z7010 u104 104),Z3000,Z3000⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4370,Z7833,(R u15 (R Z750 u13 13) 15)⟩,⟨(R u93 Z1583 93),Z5531,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2409 109),(R Z6456 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R (R (R Z7247 u28 28) u64 64) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z993,Z4515,Z993,Z993⟩,⟨Z1832,Z5663,Z1832,Z1832⟩,⟨(R u49 Z2587 49),(R Z6604 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3432,Z7491,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3690,(R (R (R (R Z7642 u28 28) u64 64) u88 88) u92 92),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),Z5316,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u106 Z2164 106),(R Z5984 u88 88),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u56 Z2846 56),Z6841,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z447 65),Z4260,(R (R Z7725 u28 28) u92 92),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),Z5449,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2274,Z6242,Z2274,Z2274⟩,⟨Z3037,(R (R Z7084 u28 28) u92 92),Z3037,Z3037⟩⟩,⟨⟨Z904,Z4404,Z904,Z904⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5557,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u80 Z2474 80),(R (R Z6496 u28 28) u92 92),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3259,Z7311,Z3259,Z3259⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),Z4551,(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1854,Z5700,Z1854,Z1854⟩,⟨(R u56 Z2645 56),Z6642,(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3467,(R (R (R Z7514 u28 28) u92 92) u104 104),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3546,Z7555,(R u65 Z27 65)⟩,⟨Z1114,Z4599,Z1114,Z1114⟩,⟨Z1936,Z5750,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6738,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R Z7668 u88 88),(R u65 Z221 65)⟩,⟨Z1317,Z5364,Z1317,Z1317⟩,⟨(R u106 Z2188 106),Z6030,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u113 Z2939 113),(R Z6924 u104 104),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,Z4314,Z7754,Z554⟩,⟨(R u29 Z1502 29),Z5479,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6366,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7149 u104 104),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨Z936,Z4449,Z936,Z936⟩,⟨(R u106 Z1758 106),Z5606,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2517 113),(R Z6539 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3318,(R (R Z7346 u28 28) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3595,(R (R Z7586 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R Z1147 u88 88),Z4676,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1975,Z5787,Z1975,Z1975⟩,⟨Z2768,Z6803,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z286 72),Z3842,(R (R Z7691 u28 28) u92 92),(R u72 Z286 72)⟩,⟨(R Z1359 u92 92),Z5389,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2223,Z6080,Z2223,Z2223⟩,⟨Z2983,(R (R (R Z6984 u28 28) u92 92) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4349,(R Z7798 u104 104),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),(R Z6418 u104 104),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7227 u28 28) u88 88) u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z972,Z4492,Z972,Z972⟩,⟨Z1820,Z5642,Z1820,Z1820⟩,⟨(R u113 Z2552 113),Z6576,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3352,(R (R Z7376 u64 64) u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7626 u64 64),(R u1 Z91 1)⟩,⟨Z1192,Z4706,Z1192,Z1192⟩,⟨(R u56 Z2047 56),Z5861,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 Z2796 56),(R Z6826 u88 88),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3879,(R (R Z7713 u28 28) u92 92),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1407 u92 92),Z5428,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u12 Z2249 12),Z6156,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3009,(R (R Z7015 u64 64) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4378,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1604 u79 79),Z5539,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u109 Z2420 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3211,(R Z7257 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z1001,Z4519,Z1001,Z1001⟩,⟨Z1836,Z5670,Z1836,Z1836⟩,⟨(R u49 Z2591 49),(R Z6610 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3439,(R Z7500 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3706,(R Z7646 u88 88),(R u65 Z129 65)⟩,⟨(R u56 Z1219 56),Z5322,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u106 Z2171 106),Z5992,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u56 Z2853 56),Z6849,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u14 Z465 14),Z4271,(R (R Z7730 u28 28) u92 92),(R u14 Z465 14)⟩,⟨(R u93 Z1486 93),Z5454,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u106 Z2282 106),Z6254,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3043,(R Z7106 u64 64),Z3043,Z3043⟩⟩,⟨⟨Z908,Z4416,Z908,Z908⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5575,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2490 49),(R (R (R Z6504 u28 28) u92 92) u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3291,(R Z7320 u88 88),Z3291,Z3291⟩⟩,⟨⟨(R u29 Z1056 29),Z4556,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1864,Z5708,Z1864,Z1864⟩,⟨Z2662,Z6654,Z2662,Z2662⟩,⟨Z3495,(R (R Z7518 u28 28) u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3560,(R (R (R Z7567 u28 28) u88 88) u92 92),(R u65 Z31 65)⟩,⟨Z1120,Z4603,Z1120,Z1120⟩,⟨Z1945,Z5756,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6755,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R Z7674 u88 88),(R u65 Z239 65)⟩,⟨(R Z1330 u28 28),Z5371,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2199,Z6048,Z2199,Z2199⟩,⟨Z2957,Z6949,Z2957,Z2957⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4322,(R Z7770 u104 104),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5497,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u109 Z2324 109),Z6380,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3081,(R Z7157 u64 64),Z3081,Z3081⟩⟩,⟨⟨Z946,Z4458,Z946,Z946⟩,⟨(R Z1788 u39 39),Z5612,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2522,Z6546,Z2522,Z2522⟩,⟨Z3323,(R (R Z7350 u28 28) u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7590,(R u65 Z64 65)⟩,⟨Z1152,Z4687,Z1152,Z1152⟩,⟨(R u103 Z2019 103),Z5805,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2778,Z6809,Z2778,Z2778⟩⟩,⟨⟨Z300,Z3858,(R (R Z7698 u28 28) u92 92),Z300⟩,⟨Z1380,Z5407,Z1380,Z1380⟩,⟨Z2231,Z6088,Z2231,Z2231⟩,⟨Z2987,(R Z6993 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4358,(R Z7804 u104 104),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1564 29),Z5520,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z6430,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R (R Z7238 u28 28) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z983,Z4496,Z983,Z983⟩,⟨Z1824,Z5651,Z1824,Z1824⟩,⟨(R u113 Z2556 113),Z6584,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3373,(R Z7382 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3651,(R (R (R Z7634 u28 28) u88 88) u92 92),(R u1 Z101 1)⟩,⟨(R Z1197 u88 88),Z4723,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2096 45),Z5868,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u103 Z2830 103),(R (R (R Z6831 u28 28) u92 92) u104 104),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z406,Z3883,(R (R (R Z7717 u28 28) u64 64) u92 92),Z406⟩,⟨(R Z1411 u92 92),Z5434,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2259,(R (R Z6192 u28 28) u92 92),Z2259,Z2259⟩,⟨Z3028,(R Z7030 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4383,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5545,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2457 u16 16),(R Z6472 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3235 u64 64),(R Z7266 u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z1011 u28 28),Z4535,(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1841,Z5677,Z1841,Z1841⟩,⟨(R u113 Z2605 113),(R Z6618 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3455,(R Z7505 u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3722,(R Z7653 u88 88),(R u12 Z149 12)⟩,⟨(R u29 Z1266 29),Z5328,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u106 Z2176 106),(R Z6000 u104 104),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6857 u104 104),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4278,Z7735,(R u106 Z495 106)⟩,⟨(R u93 Z1490 93),Z5461,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2298 45),Z6278,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3047,(R (R Z7117 u64 64) u88 88),Z3047,Z3047⟩⟩,⟨⟨Z923,Z4426,Z923,Z923⟩,⟨Z1712,Z5580,Z1712,Z1712⟩,⟨(R u49 Z2505 49),(R (R Z6512 u28 28) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3297,Z7328,Z3297,Z3297⟩⟩,⟨⟨(R u93 Z1077 93),Z4569,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1868,Z5715,Z1868,Z1868⟩,⟨Z2669,Z6668,Z2669,Z2669⟩,⟨Z3501,Z7524,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3527,Z7534,(R u65 Z19 65)⟩,⟨Z1095,Z4582,Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5723,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2677 u120 120),Z6680,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u72 Z174 72),Z3738,(R (R Z7660 u88 88) u104 104),(R u72 Z174 72)⟩,⟨(R u93 Z1287 93),Z5347,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2181 106),Z6010,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u49 Z2901 49),(R Z6873 u64 64),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u12 Z516 12),Z4293,(R Z7742 u104 104),(R u12 Z516 12)⟩,⟨(R u93 Z1495 93),Z5468,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6350,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3054,(R Z7129 u104 104),Z3054,Z3054⟩⟩,⟨⟨Z928,Z4434,Z928,Z928⟩,⟨(R Z1737 u42 42),Z5589,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2510 113),(R (R Z6524 u28 28) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3309,(R Z7338 u88 88),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3574,(R (R Z7579 u28 28) u92 92),(R u1 Z37 1)⟩,⟨Z1139,Z4614,Z1139,Z1139⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨(R u56 Z2745 56),(R (R Z6768 u28 28) u92 92),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u14 Z264 14),Z3794,(R Z7683 u88 88),(R u14 Z264 14)⟩,⟨Z1350,Z5379,Z1350,Z1350⟩,⟨Z2214,(R (R Z6058 u28 28) u92 92),Z2214,Z2214⟩,⟨(R Z2972 u42 42),(R Z6959 u88 88),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨(R u12 Z569 12),Z4331,(R Z7781 u64 64),(R u12 Z569 12)⟩,⟨(R u93 Z1527 93),Z5506,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2331 45),(R Z6402 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3092,(R Z7180 u104 104),Z3092,Z3092⟩⟩,⟨⟨Z960,Z4466,Z960,Z960⟩,⟨(R u103 Z1798 103),Z5620,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),(R Z6566 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3331,Z7355,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R Z7605 u104 104),(R u65 Z69 65)⟩,⟨Z1164,Z4692,Z1164,Z1164⟩,⟨(R (R u103 Z2025 103) u104 104),Z5814,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R Z2783 u120 120),(R Z6817 u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3868,(R (R (R Z7706 u28 28) u92 92) u104 104),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1400,Z5417,Z1400,Z1400⟩,⟨Z2238,(R (R Z6126 u28 28) u92 92),Z2238,Z2238⟩,⟨(R u106 Z2992 106),Z7002,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4366,(R (R Z7817 u64 64) u104 104),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5527,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6451 u28 28) u88 88) u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3195,(R (R Z7243 u28 28) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z989,Z4510,Z989,Z989⟩,⟨Z1829,Z5658,Z1829,Z1829⟩,⟨(R u49 Z2578 49),(R Z6598 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3385,(R Z7397 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R (R (R Z7639 u28 28) u88 88) u92 92),(R u65 Z116 65)⟩,⟨(R u56 Z1205 56),Z4731,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u109 Z2121 109),Z5978,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2841 56),(R (R (R Z6838 u28 28) u64 64) u92 92),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),Z4254,(R (R (R Z7722 u28 28) u64 64) u92 92),(R u65 Z440 65)⟩,⟨(R u29 Z1473 29),Z5442,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u106 Z2270 106),Z6224,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3033,Z7064,Z3033,Z3033⟩⟩,⟨⟨Z895,Z4400,Z895,Z895⟩,⟨(R u80 Z1648 80),Z5553,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u80 Z2468 80),(R (R Z6490 u64 64) u88 88),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3245,(R Z7308 u88 88),Z3245,Z3245⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z4547,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R u113 Z2616 113),Z6636,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3463,(R (R Z7511 u64 64) u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3536,Z7550,(R u65 Z24 65)⟩,⟨Z1107,Z4587,Z1107,Z1107⟩,⟨(R u109 Z1917 109),Z5742,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2681,(R (R Z6720 u28 28) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R Z191 u76 76),Z3758,(R (R Z7664 u88 88) u104 104),(R Z191 u76 76)⟩,⟨Z1304,Z5358,Z1304,Z1304⟩,⟨(R u106 Z2185 106),Z6018,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u113 Z2928 113),(R (R Z6906 u28 28) u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4306,Z7748,(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),Z5475,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R (R Z6360 u28 28) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3073 u64 64),(R Z7137 u104 104),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z932,Z4446,Z932,Z932⟩,⟨(R u106 Z1753 106),Z5599,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2514 113),Z6534,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3315 u120 120),(R (R Z7342 u64 64) u88 88),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R (R Z7583 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z4619,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1971 u104 104),Z5781,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2751,Z6773,Z2751,Z2751⟩⟩,⟨⟨(R u72 Z276 72),Z3827,(R (R Z7688 u28 28) u92 92),(R u72 Z276 72)⟩,⟨(R Z1356 u92 92),Z5385,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2220,(R Z6070 u104 104),Z2220,Z2220⟩,⟨(R u106 Z2978 106),(R Z6975 u88 88),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4336,(R Z7793 u64 64),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1533 93),Z5510,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z6408 u28 28) u92 92),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3102 u92 92),Z7206,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z969,Z4474,Z969,Z969⟩,⟨Z1815,Z5638,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R Z6571 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3339,(R Z7370 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R Z7610 u104 104),Z88⟩,⟨Z1172,Z4702,Z1172,Z1172⟩,⟨(R u103 Z2029 103),Z5855,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2787,(R (R Z6821 u88 88) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),Z3876,(R (R (R Z7710 u28 28) u92 92) u104 104),(R u103 Z342 103)⟩,⟨Z1404,Z5421,Z1404,Z1404⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3004,(R Z7011 u104 104),Z3004,Z3004⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4373,(R Z7836 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1590 93),Z5532,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6458 u88 88),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,Z7248,Z3207,Z3207⟩⟩,⟨⟨Z995,Z4516,Z995,Z995⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z6606 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3433,Z7492,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3691,(R Z7643 u88 88),(R u65 Z126 65)⟩,⟨Z1212,Z5317,Z1212,Z1212⟩,⟨(R u106 Z2165 106),(R (R Z5986 u28 28) u92 92),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u56 Z2847 56),Z6842,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z455,Z4262,(R (R (R Z7726 u28 28) u64 64) u92 92),Z455⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5451,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2276,(R (R Z6250 u28 28) u92 92),Z2276,Z2276⟩,⟨Z3038,Z7086,Z3038,Z3038⟩⟩,⟨⟨Z905,Z4410,Z905,Z905⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5558,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2477 80),(R (R Z6498 u28 28) u92 92),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3260,Z7314,Z3260,Z3260⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z4552,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1858,Z5701,Z1858,Z1858⟩,⟨(R u56 Z2646 56),Z6646,(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3488,(R (R Z7515 u28 28) u92 92),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3547,(R Z7556 u64 64),(R u65 Z28 65)⟩,⟨Z1117,Z4600,Z1117,Z1117⟩,⟨Z1937,Z5751,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6751,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R Z7671 u88 88),(R u65 Z226 65)⟩,⟨Z1327,Z5367,Z1327,Z1327⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨Z2942,Z6946,Z2942,Z2942⟩⟩,⟨⟨Z558,Z4316,Z7755,Z558⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5480,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2321 109),Z6368,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R (R Z7151 u64 64) u104 104),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨Z941,Z4450,Z941,Z941⟩,⟨Z1761,Z5607,Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R Z6540 u104 104),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3319,(R (R Z7347 u28 28) u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3596,(R (R (R Z7587 u28 28) u64 64) u92 92),(R u1 Z45 1)⟩,⟨Z1148,Z4682,Z1148,Z1148⟩,⟨(R Z1976 u104 104),Z5788,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2769,(R Z6806 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u72 Z289 72),Z3847,(R (R Z7692 u28 28) u92 92),(R u72 Z289 72)⟩,⟨Z1360,Z5403,Z1360,Z1360⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R u106 Z2984 106),(R (R Z6985 u28 28) u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4350,(R Z7799 u104 104),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u29 Z1555 29),Z5516,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6422,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7231 u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z979,Z4493,Z979,Z979⟩,⟨Z1821,Z5644,Z1821,Z1821⟩,⟨(R u113 Z2553 113),Z6578,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3357,Z7377,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R Z7629 u64 64),(R u1 Z92 1)⟩,⟨Z1193,Z4707,Z1193,Z1193⟩,⟨(R (R Z2052 u8 8) u39 39),Z5862,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2827 103),(R (R Z6828 u64 64) u88 88),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3880,(R (R Z7714 u28 28) u92 92),(R u80 (R u72 Z384 72) 80)⟩,⟨(R Z1408 u92 92),Z5429,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2250,Z6178,Z2250,Z2250⟩,⟨Z3012,Z7016,Z3012,Z3012⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4379,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5540,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6466 u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3232 u64 64),Z7259,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1002,Z4520,Z1002,Z1002⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z6612 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3451,(R (R (R Z7501 u28 28) u88 88) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7647 u88 88),(R u65 Z130 65)⟩,⟨(R Z1222 u8 8),Z5324,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u106 Z2172 106),Z5994,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u56 Z2856 56),Z6850,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4274,(R (R (R Z7731 u28 28) u64 64) u92 92),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u93 Z1487 93),Z5455,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2285,Z6258,Z2285,Z2285⟩,⟨Z3044,(R Z7108 u88 88),Z3044,Z3044⟩⟩,⟨⟨Z920,Z4418,Z920,Z920⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5576,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z6506 u28 28) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3293,(R (R Z7321 u28 28) u92 92),Z3293,Z3293⟩⟩,⟨⟨Z1065,Z4566,Z1065,Z1065⟩,⟨(R Z1865 u104 104),Z5711,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2663,Z6656,Z2663,Z2663⟩,⟨Z3496,(R (R Z7520 u28 28) u92 92),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R (R Z7570 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1121,Z4604,Z1121,Z1121⟩,⟨Z1946,Z5758,Z1946,Z1946⟩,⟨Z2731,(R Z6756 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z244,Z3769,(R (R Z7677 u64 64) u88 88),Z244⟩,⟨(R Z1333 u28 28),Z5372,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2209,Z6050,Z2209,Z2209⟩,⟨Z2959,Z6950,Z2959,Z2959⟩⟩,⟨⟨(R Z562 u76 76),Z4326,(R Z7771 u104 104),(R Z562 u76 76)⟩,⟨(R u29 Z1507 29),Z5498,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6382,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3083,(R Z7162 u64 64),Z3083,Z3083⟩⟩,⟨⟨Z953,Z4459,Z953,Z953⟩,⟨Z1789,Z5614,Z1789,Z1789⟩,⟨(R u49 Z2525 49),Z6548,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3325,(R (R Z7351 u28 28) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7591,(R u65 Z65 65)⟩,⟨Z1154,Z4688,Z1154,Z1154⟩,⟨(R u103 Z2020 103),Z5806,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2779,(R Z6810 u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u15 Z314 15),Z3860,(R (R Z7699 u28 28) u92 92),(R u15 Z314 15)⟩,⟨(R Z1381 u28 28),Z5409,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2233,Z6090,Z2233,Z2233⟩,⟨(R u106 Z2988 106),Z6994,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4359,(R (R Z7807 u64 64) u104 104),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5521,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2382,Z6432,Z2382,Z2382⟩,⟨(R Z3179 u64 64),(R (R Z7239 u28 28) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z984,Z4502,Z984,Z984⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R u113 Z2557 113),Z6586,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3375,(R Z7387 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3653,(R (R (R (R Z7635 u28 28) u88 88) u92 92) u104 104),(R u1 Z102 1)⟩,⟨(R Z1198 u88 88),Z4724,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2107 u42 42),Z5872,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2831,(R (R Z6832 u28 28) u92 92),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z408 1),Z3884,(R (R Z7718 u28 28) u92 92),(R u1 Z408 1)⟩,⟨Z1412,Z5437,Z1412,Z1412⟩,⟨(R u12 Z2260 12),Z6194,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3029,(R (R Z7042 u28 28) u92 92),Z3029,Z3029⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5546,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6474 u88 88),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3237,(R (R Z7271 u64 64) u104 104),Z3237,Z3237⟩⟩,⟨⟨Z1018,Z4536,Z1018,Z1018⟩,⟨Z1843,Z5678,Z1843,Z1843⟩,⟨(R u113 Z2612 113),(R (R Z6626 u64 64) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3456,(R Z7506 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3724,(R Z7654 u88 88),(R u12 Z150 12)⟩,⟨(R u29 Z1267 29),Z5330,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u106 Z2177 106),Z6002,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z6862 u64 64) u104 104),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4279,Z7736,(R u106 Z505 106)⟩,⟨(R u93 Z1491 93),Z5462,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2300 45),Z6288,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3048,(R (R (R Z7120 u28 28) u92 92) u104 104),Z3048,Z3048⟩⟩,⟨⟨Z924,Z4427,Z924,Z924⟩,⟨(R Z1733 u42 42),Z5584,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2506 113),(R (R Z6514 u28 28) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3300,(R Z7331 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R u93 Z1082 93),Z4571,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1869 u104 104),Z5716,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2670,(R Z6670 u64 64),Z2670,Z2670⟩,⟨Z3505,Z7525,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3528,(R Z7538 u64 64),(R u65 Z21 65)⟩,⟨Z1096,Z4583,Z1096,Z1096⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2678,Z6696,Z2678,Z2678⟩⟩,⟨⟨(R u72 Z179 72),Z3739,(R (R Z7661 u88 88) u104 104),(R u72 Z179 72)⟩,⟨(R u93 Z1292 93),Z5350,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2182 106),Z6012,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u49 Z2907 49),(R Z6883 u64 64),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4294,(R Z7743 u104 104),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1496 93),Z5470,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),(R Z6354 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3055,Z7130,Z3055,Z3055⟩⟩,⟨⟨Z929,Z4435,Z929,Z929⟩,⟨(R u106 Z1749 106),Z5593,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2511 113),(R (R Z6528 u28 28) u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3311 u120 120),(R Z7339 u88 88),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3575,(R (R (R Z7580 u28 28) u92 92) u104 104),(R u1 Z38 1)⟩,⟨Z1140,Z4615,Z1140,Z1140⟩,⟨Z1967,Z5777,Z1967,Z1967⟩,⟨(R u56 Z2748 56),Z6770,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u14 Z265 14),Z3799,(R (R Z7684 u64 64) u88 88),(R u14 Z265 14)⟩,⟨Z1353,Z5380,Z1353,Z1353⟩,⟨Z2215,(R (R Z6060 u28 28) u92 92),Z2215,Z2215⟩,⟨Z2973,(R (R (R Z6971 u28 28) u88 88) u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u12 Z574 12),Z4332,Z7782,(R u12 Z574 12)⟩,⟨(R u93 Z1528 93),Z5507,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2332 45),(R Z6404 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3095,Z7181,Z3095,Z3095⟩⟩,⟨⟨Z962,Z4467,Z962,Z962⟩,⟨Z1799,Z5622,Z1799,Z1799⟩,⟨(R u49 Z2530 49),(R Z6567 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3333,Z7356,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7606 u104 104),(R u65 Z70 65)⟩,⟨Z1167,Z4698,Z1167,Z1167⟩,⟨(R (R u103 Z2026 103) u104 104),Z5815,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R Z2784 u120 120),(R (R (R Z6818 u28 28) u88 88) u92 92),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u72 Z332 72),Z3873,(R (R (R Z7707 u28 28) u92 92) u104 104),(R u72 Z332 72)⟩,⟨Z1401,Z5418,Z1401,Z1401⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨Z2994,Z7004,Z2994,Z2994⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4367,Z7818,(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u93 Z1580 93),Z5529,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R (R Z6452 u28 28) u88 88) u92 92),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3199,(R (R Z7244 u28 28) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z990,Z4511,Z990,Z990⟩,⟨Z1830,Z5661,Z1830,Z1830⟩,⟨(R u49 Z2579 49),(R Z6600 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3388,(R Z7489 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3677,(R (R (R Z7640 u28 28) u88 88) u92 92),(R u65 Z117 65)⟩,⟨Z1206,Z4732,Z1206,Z1206⟩,⟨(R u109 Z2122 109),Z5980,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2843 56),Z6839,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z441 65),Z4256,(R (R Z7723 u28 28) u92 92),(R u65 Z441 65)⟩,⟨(R u29 Z1474 29),Z5445,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u106 Z2271 106),Z6226,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3034,Z7082,Z3034,Z3034⟩⟩,⟨⟨Z896,Z4402,Z896,Z896⟩,⟨(R (R Z1654 u88 88) u92 92),Z5554,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u80 Z2471 80),(R (R Z6492 u64 64) u88 88),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3246,(R (R Z7309 u28 28) u92 92),Z3246,Z3246⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4548,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1852,Z5697,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6638,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3464,(R (R Z7512 u28 28) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3538,Z7552,(R u65 Z25 65)⟩,⟨Z1108,Z4588,Z1108,Z1108⟩,⟨Z1924,Z5745,Z1924,Z1924⟩,⟨(R u49 Z2682 49),(R Z6723 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3759,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u1 Z195 1)⟩,⟨Z1307,Z5360,Z1307,Z1307⟩,⟨(R u106 Z2186 106),(R Z6026 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u113 Z2933 113),Z6918,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z528,Z4310,Z7749,Z528⟩,⟨Z1500,Z5476,Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6362,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7145 u104 104),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z933,Z4447,Z933,Z933⟩,⟨(R u106 Z1755 106),Z5602,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2515 113),Z6536,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3316 u120 120),(R (R Z7344 u28 28) u92 92),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3593,(R (R Z7584 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),Z4620,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1972 u104 104),Z5782,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2754,(R Z6778 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z277 72),Z3829,(R (R (R Z7689 u28 28) u92 92) u104 104),(R u72 Z277 72)⟩,⟨(R Z1357 u92 92),Z5387,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2221,Z6074,Z2221,Z2221⟩,⟨Z2979,(R (R Z6981 u64 64) u88 88),Z2979,Z2979⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4345,(R Z7796 u64 64),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1535 93),Z5511,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6410,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7209,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z970,Z4477,Z970,Z970⟩,⟨Z1818,Z5640,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6572 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3341,(R Z7371 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R (R Z7611 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1187,Z4703,Z1187,Z1187⟩,⟨(R u56 Z2042 56),Z5856,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2791 56),(R Z6822 u88 88),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u103 Z345 103),Z3877,(R (R (R (R Z7711 u28 28) u64 64) u92 92) u104 104),(R u103 Z345 103)⟩,⟨Z1405,Z5422,Z1405,Z1405⟩,⟨Z2247,Z6146,Z2247,Z2247⟩,⟨Z3005,(R Z7013 u104 104),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80),Z4374,Z7849,(R u80 (R (R (R Z826 u76 76) u78 78) u79 79) 80)⟩,⟨(R u93 Z1592 93),Z5533,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2411 109),(R Z6460 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,(R Z7249 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z996,Z4517,Z996,Z996⟩,⟨Z1834,Z5667,Z1834,Z1834⟩,⟨(R u49 Z2589 49),(R Z6607 u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3434,Z7495,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3696,(R (R Z7644 u88 88) u104 104),(R u65 Z127 65)⟩,⟨(R u56 Z1214 56),Z5318,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u106 Z2166 106),(R (R Z5988 u28 28) u92 92),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u56 Z2850 56),(R Z6847 u64 64),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z459,Z4266,(R (R Z7727 u28 28) u92 92),Z459⟩,⟨(R u93 Z1484 93),Z5452,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u106 Z2279 106),(R (R Z6251 u28 28) u92 92),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3041,Z7089,Z3041,Z3041⟩⟩,⟨⟨Z906,Z4414,Z906,Z906⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5572,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2480 80),(R (R Z6500 u28 28) u92 92),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3261,Z7315,Z3261,Z3261⟩⟩,⟨⟨Z1042,Z4553,Z1042,Z1042⟩,⟨Z1859,Z5706,Z1859,Z1859⟩,⟨(R u56 Z2647 56),Z6648,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3489,(R (R Z7516 u28 28) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3555,(R Z7560 u64 64),(R u65 Z29 65)⟩,⟨Z1118,Z4601,Z1118,Z1118⟩,⟨Z1940,Z5752,Z1940,Z1940⟩,⟨(R u113 Z2714 113),(R Z6752 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R (R Z7672 u64 64) u88 88),(R u65 Z227 65)⟩,⟨(R Z1328 u28 28),Z5368,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2197,Z6038,Z2197,Z2197⟩,⟨Z2946,(R Z6947 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4318,(R Z7758 u64 64),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1504 29),Z5494,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6374,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3079,Z7152,Z3079,Z3079⟩⟩,⟨⟨Z942,Z4451,Z942,Z942⟩,⟨Z1765,Z5608,Z1765,Z1765⟩,⟨(R u113 Z2519 113),Z6542,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3320,(R (R Z7348 u28 28) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7588,(R u65 Z62 65)⟩,⟨Z1149,Z4683,Z1149,Z1149⟩,⟨(R u103 Z2015 103),Z5802,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2770,(R (R Z6807 u28 28) u92 92),Z2770,Z2770⟩⟩,⟨⟨Z292,Z3848,(R (R (R Z7696 u28 28) u64 64) u92 92),Z292⟩,⟨Z1375,Z5405,Z1375,Z1375⟩,⟨Z2225,Z6084,Z2225,Z2225⟩,⟨Z2985,(R (R Z6987 u28 28) u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4351,(R (R Z7802 u64 64) u104 104),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5518,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6426,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7233 u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z980,Z4494,Z980,Z980⟩,⟨Z1822,Z5645,Z1822,Z1822⟩,⟨(R u113 Z2554 113),Z6580,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3359,Z7378,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3645,Z7630,(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),Z4708,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨Z2828,(R (R Z6829 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3881,(R (R Z7715 u28 28) u92 92),(R u80 (R u72 Z390 72) 80)⟩,⟨(R Z1409 u92 92),Z5430,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u12 Z2251 12),Z6182,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3018,Z7017,Z3018,Z3018⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4380,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5541,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2435,(R Z6468 u88 88),Z2435,Z2435⟩,⟨(R Z3233 u64 64),(R Z7264 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z1005,Z4530,Z1005,Z1005⟩,⟨Z1838,Z5674,Z1838,Z1838⟩,⟨(R u113 Z2603 113),(R Z6614 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3452,(R Z7502 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z139,Z3718,(R (R Z7651 u64 64) u88 88),Z139⟩,⟨Z1254,Z5325,Z1254,Z1254⟩,⟨(R u106 Z2174 106),Z5996,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u56 Z2859 56),(R Z6855 u64 64),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4276,(R Z7733 u104 104),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u93 Z1488 93),Z5458,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2293 u76 76),(R Z6262 u104 104),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3045,(R (R Z7110 u88 88) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z921,Z4420,Z921,Z921⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5578,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2498 49),(R (R Z6508 u28 28) u92 92),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3294,Z7323,Z3294,Z3294⟩⟩,⟨⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1866 u104 104),Z5712,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2664,Z6658,Z2664,Z2664⟩,⟨Z3498,(R (R (R Z7521 u28 28) u64 64) u92 92),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3564,(R Z7575 u88 88),(R u65 Z34 65)⟩,⟨Z1127,Z4609,Z1127,Z1127⟩,⟨Z1948,Z5759,Z1948,Z1948⟩,⟨Z2734,Z6758,Z2734,Z2734⟩⟩,⟨⟨Z247,Z3771,(R Z7678 u88 88),Z247⟩,⟨Z1341,Z5373,Z1341,Z1341⟩,⟨Z2210,Z6052,Z2210,Z2210⟩,⟨(R Z2967 u42 42),Z6952,(R Z2967 u42 42),(R Z2967 u42 42)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4327,(R (R Z7775 u64 64) u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5500,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2326 109),Z6384,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3084,(R Z7169 u64 64),Z3084,Z3084⟩⟩,⟨⟨Z954,Z4462,Z954,Z954⟩,⟨(R Z1791 u39 39),Z5615,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6550,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3326,(R (R (R Z7352 u28 28) u64 64) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3617,(R Z7596 u64 64),(R u65 Z66 65)⟩,⟨Z1155,Z4689,Z1155,Z1155⟩,⟨(R u103 Z2021 103),Z5808,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2780,Z6811,Z2780,Z2780⟩⟩,⟨⟨(R u15 Z317 15),Z3861,(R (R Z7701 u28 28) u92 92),(R u15 Z317 15)⟩,⟨(R Z1383 u28 28),Z5410,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨(R u106 Z2989 106),Z6995,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4362,(R Z7808 u104 104),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1566 29),Z5522,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),Z6434,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3181 u64 64),(R (R (R Z7240 u28 28) u92 92) u104 104),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z985,Z4506,Z985,Z985⟩,⟨Z1826,Z5653,Z1826,Z1826⟩,⟨(R u113 Z2558 113),Z6588,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3378,(R Z7391 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3654,(R (R (R Z7636 u28 28) u88 88) u92 92),(R u1 Z103 1)⟩,⟨(R Z1199 u88 88),Z4726,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5954,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨(R u103 Z2832 103),(R (R Z6833 u28 28) u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R (R Z7719 u28 28) u92 92),(R u1 Z415 1)⟩,⟨(R u29 Z1468 29),Z5438,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2261 12),(R Z6202 u104 104),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3030,Z7054,Z3030,Z3030⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4386,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5548,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6476 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3242,Z7272,Z3242,Z3242⟩⟩,⟨⟨Z1019,Z4542,Z1019,Z1019⟩,⟨Z1844,Z5679,Z1844,Z1844⟩,⟨(R u113 Z2613 113),(R (R Z6628 u64 64) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3458,(R Z7508 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3733,(R Z7655 u88 88),(R u12 Z161 12)⟩,⟨Z1278,Z5335,Z1278,Z1278⟩,⟨(R u106 Z2178 106),Z6004,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6863,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4280,Z7737,(R (R Z506 u76 76) u78 78)⟩,⟨(R u93 Z1492 93),Z5463,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2304 45),(R Z6290 u64 64),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3049,(R (R Z7125 u28 28) u92 92),Z3049,Z3049⟩⟩,⟨⟨Z925,Z4430,Z925,Z925⟩,⟨(R Z1734 u42 42),Z5585,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2507 113),(R (R Z6516 u28 28) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3302,(R (R (R Z7332 u28 28) u88 88) u92 92),Z3302,Z3302⟩⟩,⟨⟨(R u93 Z1083 93),Z4572,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1870 u104 104),Z5719,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2674,(R Z6672 u64 64),Z2674,Z2674⟩,⟨Z3506,Z7529,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39355 ok39355)
