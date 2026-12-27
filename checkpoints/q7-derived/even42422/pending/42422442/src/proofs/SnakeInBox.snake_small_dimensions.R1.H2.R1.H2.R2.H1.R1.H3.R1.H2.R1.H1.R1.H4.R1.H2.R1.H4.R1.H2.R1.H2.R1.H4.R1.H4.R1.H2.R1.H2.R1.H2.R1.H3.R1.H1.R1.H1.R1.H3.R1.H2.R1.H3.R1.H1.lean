import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s31763 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227973) (lf 1044943973791891526) (lf 155653)) (node (lf 55528894341157) (lf 1144000075715411996) (lf 55528894341157) (lf 55528894341157)) (node (lf 9371810785588483047582) (lf 891797947497889800) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9003074085041038983332) (lf 9002893888271801679880) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83572078723204) (lf 3441023) (lf 83572078723204) (lf 83572078723204)) (node (lf 103915728511117) (lf 95669054717996) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663115) (lf 137998642446356) (lf 1663115) (lf 1663115)) (node (lf 16175194287) (lf 9002839848374808018958) (lf 16175194287) (lf 16175194287))) (node (node (lf 29139004465157) (lf 123151745384483) (lf 29139004465157) (lf 29139004465157)) (node (lf 101716973740197) (lf 117659421818926) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 138004548419692) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 16510222454) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1677910025) (lf 963853888912982040) (lf 1677910025) (lf 1677910025)) (node (lf 12953526453) (lf 1144019866924712000) (lf 12953526453) (lf 12953526453)) (node (lf 123160135106716) (lf 8707529810309797806088) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522833) (lf 1044931881714122790) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 6912663591) (lf 94568603549726) (lf 6912663591) (lf 6912663591)) (node (lf 106115490054320) (lf 1130484879725854732) (lf 106115490054320) (lf 106115490054320)) (node (lf 16040911047) (lf 1062924287440945160) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020136461) (lf 85766739353628) (lf 3020136461) (lf 3020136461)) (node (lf 11142328850567594852366) (lf 864785691287486508) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13624729743) (lf 11007123492) (lf 13624729743) (lf 13624729743)) (node (lf 70926084186217) (lf 828759098391986196) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117110136316053) (lf 16107044931) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 1144013269854912564) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1130517868833275972) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577798329) (lf 13154385988) (lf 16577798329) (lf 16577798329))) (node (node (lf 101165338624136) (lf 6420178592157042720796) (lf 101165338624136) (lf 101165338624136)) (node (lf 1548443) (lf 1080980466318344264) (lf 1548443) (lf 1548443)) (node (lf 1826975) (lf 127552476479496) (lf 1826975) (lf 1826975)) (node (lf 3522845) (lf 1044936280431722552) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 100066161770526) (lf 3825508361) (lf 3825508361)) (node (lf 125908377182341) (lf 1107970729880502284) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040943787) (lf 114358605185036) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154370575) (lf 819749701120606252) (lf 3154370575) (lf 3154370575)) (node (lf 8781505959783715618958) (lf 116559775957036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7583965261) (lf 15570526312) (lf 7583965261) (lf 7583965261)) (node (lf 1085498367919587504) (lf 135249997512726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 47830836387863) (lf 7822194189957278826520) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015777091751) (lf 8265006136212335362102) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 138001997889606) (lf 761931) (lf 761931)) (node (lf 115457138711704186634616894) (lf 135256305746036) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506572181645) (lf 9371720694350722990108) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 17046683724) (lf 4362575901) (lf 4362575901)) (node (lf 1925349) (lf 6789149491433807593480) (lf 1925349) (lf 1925349)) (node (lf 3375405) (lf 108863463358534) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3195253) (lf 10134560903) (lf 10134560903)) (node (lf 15772016811) (lf 10603823134) (lf 15772016811) (lf 15772016811)) (node (lf 5436416071) (lf 1130485979774369812) (lf 5436416071) (lf 5436416071)) (node (lf 1957999) (lf 9002839847275296391180) (lf 1957999) (lf 1957999))) (node (node (lf 149538950201352) (lf 963877534855512118) (lf 149538950201352) (lf 149538950201352)) (node (lf 12282405043) (lf 9371765740242601426990) (lf 12282405043) (lf 12282405043)) (node (lf 7852433477) (lf 828753601303609382) (lf 7852433477) (lf 7852433477)) (node (lf 1675403390463279188) (lf 11006902308) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 118208171532435) (lf 8264961083723387158552) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772813337) (lf 8855401025763917086774) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728715) (lf 5460866824533992112136) (lf 1728715) (lf 1728715)) (node (lf 3219847) (lf 8560118002699601379364) (lf 3219847) (lf 3219847))) (node (node (lf 999903581552459926) (lf 9371765730346996776988) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 698139315229851656) (lf 4228309039) (lf 4228309039)) (node (lf 7315693637) (lf 1098975075229401096) (lf 7315693637) (lf 7315693637)) (node (lf 3326265) (lf 9002947957855609290808) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1044949471350030416) (lf 1106053)) (node (lf 125906229502117) (lf 116558702215196) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806492703664705601592) (lf 1130531058946473992) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274567) (lf 8560181037701221892104) (lf 7047274567) (lf 7047274567))) (node (node (lf 10201669766) (lf 3211649) (lf 10201669766) (lf 10201669766)) (node (lf 8707709976289488486564) (lf 810742495758942252) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 882790749182656534) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 6789077440436839301140) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840616371656237060) (lf 963886874261880867) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916265447573) (lf 139649654702126) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 16845766784) (lf 7986667543) (lf 7986667543)) (node (lf 17114783975) (lf 114361557975096) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410069) (lf 7896161310237346398232) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 117660629778496) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 6789077433839769534472) (lf 6510338079) (lf 6510338079)) (node (lf 3195157) (lf 7305739406784581795878) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 127005875364007) (lf 783713201681711134) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 96767426265100) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 792711609138135052) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 10940022812) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015240155303) (lf 105564659515436) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 1441819) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13577380161132323242064) (lf 7305739396888977145876) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 117110136283269) (lf 6346382606463792283672) (lf 117110136283269) (lf 117110136283269)) (node (lf 65424767508503) (lf 12080218164) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510272585) (lf 1130534361507938372) (lf 6510272585) (lf 6510272585)) (node (lf 16510779576) (lf 135253218738246) (lf 16510779576) (lf 16510779576))) (node (node (lf 221203) (lf 7822131141761518780444) (lf 221203) (lf 221203)) (node (lf 1564827) (lf 1144037459110920264) (lf 1564827) (lf 1564827)) (node (lf 12987084341976450695248) (lf 135249057988616) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3473695) (lf 101166881964088) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 1333096278577676296) (lf 7896071241543333707806) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 1026937276495052932) (lf 16845488142) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722466349) (lf 135249326424076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 11544059948) (lf 96217938911367) (lf 96217938911367)) (node (lf 132504104607919) (lf 9371954890327439704108) (lf 132504104607919) (lf 132504104607919)) (node (lf 7584096337) (lf 16846274670) (lf 7584096337) (lf 7584096337)) (node (lf 1085497268139327664) (lf 882787998927192086) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 47832447049751) (lf 783709902878392344) (lf 47832447049751) (lf 47832447049751)) (node (lf 100617327796375) (lf 963870381587365942) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 1130537660848177232) (lf 1007711) (lf 1007711)) (node (lf 1148555360443678910) (lf 8560036937906308562980) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 990895282651873428) (lf 95667980976156) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559221) (lf 131955623329876) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 8560036922513145774088) (lf 1925351) (lf 1925351)) (node (lf 3506477) (lf 1071984266475061352) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208351879) (lf 3211639) (lf 11208351879) (lf 11208351879)) (node (lf 11068316684945203691532) (lf 116558836432926) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436416069) (lf 1130504671472320532) (lf 5436416069) (lf 5436416069)) (node (lf 69826438324271) (lf 90169483231246) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 16308953267) (lf 9371810776238875213870) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726246480931749908) (lf 1130512369261789222) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1675403389523623988) (lf 108862791794726) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 118209782210711) (lf 864774696439644184) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362543157) (lf 123157516910646) (lf 4362543157) (lf 4362543157)) (node (lf 1663131) (lf 792710509358055432) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 7305793448880598712356) (lf 3293443) (lf 3293443))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 8523341871) (lf 10402988040) (lf 8523341871) (lf 8523341871)) (node (lf 6778560549) (lf 7305739390291907379208) (lf 6778560549) (lf 6778560549)) (node (lf 3473723) (lf 1098979472739041336) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1597573) (lf 3457353) (lf 1597573) (lf 1597573)) (node (lf 1026919682631049378) (lf 9371954881531346681884) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1441222253865304120) (lf 1098963530357309448) (lf 1441222253865304120) (lf 1441222253865304120)) (node (lf 7986798663) (lf 9076689871766028861448) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 83567716098072) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488437388) (lf 9371756731943835041836) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100344827939109294114897932) (lf 1130534358420930582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372026984762366017710) (lf 101165002326036) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915996881045) (lf 8265006135112823734324) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1044936279022436408) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 135252279214136) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462613) (lf 117657945423896) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 9372026958916594040896) (lf 516147) (lf 516147)) (node (lf 15101321431) (lf 675614719486377992) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 828753599491670054) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 810734799177547806) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1728707) (lf 882790748511567884) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 6789077436038792790028) (lf 7584161865) (lf 7584161865))) (node (node (lf 94567463469188) (lf 819744752982736926) (lf 94567463469188) (lf 94567463469188)) (node (lf 131403519221903) (lf 11543314476) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065127054) (lf 12349300792) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507192074449) (lf 828743703887020052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7822230218758660702340) (lf 6346391613663047041048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93694038668630720082395158) (lf 117659824472116) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 138001863671876) (lf 6510256153) (lf 6510256153)) (node (lf 1040507) (lf 13959692368) (lf 1040507) (lf 1040507))) (node (node (lf 1269899) (lf 6641602571436743295004) (lf 1269899) (lf 1269899)) (node (lf 2056371) (lf 1080980466318344268) (lf 2056371) (lf 2056371)) (node (lf 123709958095056) (lf 6789140484234552836104) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195173) (lf 1062957276011003972) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1543626759) (lf 3195245) (lf 1543626759) (lf 1543626759)) (node (lf 1333122668064702472) (lf 86866519457822) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 98531217821732469624815622) (lf 1130504671069667342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 828759097855115276) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 783713206178758790) (lf 11677491246) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1080969475564880044) (lf 8264952088618760306734) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 7718215763) (lf 2056320) (lf 7718215763) (lf 7718215763)) (node (lf 16443662547) (lf 91270471270436) (lf 16443662547) (lf 16443662547))) (node (node (lf 118207768879251) (lf 9371729699350954491928) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 954863182198439990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1130537662458789992) (lf 1810643) (lf 1810643)) (node (lf 70927023743073) (lf 882802294994272292) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 34636696838159) (lf 7822230220953321111580) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685058205) (lf 131955757547606) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 747672313524437000) (lf 1925283) (lf 1925283)) (node (lf 3440943) (lf 7305793459875714990136) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13356032135) (lf 3342711) (lf 13356032135) (lf 13356032135)) (node (lf 11068532865973856010252) (lf 9371909846634584522782) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259970569) (lf 1130517865612050452) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735787) (lf 114358739402766) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161207443) (lf 12885450816) (lf 14161207443) (lf 14161207443)) (node (lf 31339638579237) (lf 1144009971320029230) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 1130533259983028262) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443547829) (lf 11141120038) (lf 16443547829) (lf 16443547829))) (node (node (lf 7896026205551489900690) (lf 9371810764144247308312) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 11511056563710617616408) (lf 105558217130048) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6510321741) (lf 630578723212591112) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 891802894763343908) (lf 3514795) (lf 3514795))) (node (node (lf 1368227) (lf 1008892084880998428) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 747682759421771784) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 8781478916191355863048) (lf 15638241477) (lf 15638241477)) (node (lf 3408193) (lf 891820486949388356) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 7084324430306089467934) (lf 1368103) (lf 1368103)) (node (lf 869299194305118384) (lf 85221279006728) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 936823497874341896) (lf 16577798375) (lf 16577798375))) (node (node (lf 1946263563) (lf 734173611149213724) (lf 1946263563) (lf 1946263563)) (node (lf 61026049777679) (lf 7822239236948668891180) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730823) (lf 1130538756467507222) (lf 16040730823) (lf 16040730823)) (node (lf 62129856946257) (lf 135249863294996) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 99516339658901) (lf 15033172003) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857885867424759956) (lf 963869282075738164) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 999917328870719638) (lf 1130537659237564472) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310192311) (lf 127556503011396) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 84122707067016) (lf 131951596797976) (lf 84122707067016) (lf 84122707067016)) (node (lf 94905178124558540946620442) (lf 622664) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827031) (lf 101164197019656) (lf 1827031) (lf 1827031)) (node (lf 3391773) (lf 1044926381605847078) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 7046750245) (lf 9371756724247253647390) (lf 7046750245) (lf 7046750245)) (node (lf 46734412128261) (lf 1044920335097200652) (lf 46734412128261) (lf 46734412128261)) (node (lf 131957033582820) (lf 11812306956) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2080497675) (lf 1008913529518686238) (lf 2080497675) (lf 2080497675)) (node (lf 7010555477762724118670) (lf 11543347244) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843418185) (lf 16845930564) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057856689) (lf 107762206408726) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 17044108140563) (lf 7822131139562495524888) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407757334) (lf 139650057355316) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549285556453179416) (lf 1130533262130511942) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 2056435) (lf 135255768875116) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606868) (lf 7822194192156302082076) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 14362001484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183)) (node (lf 3227943) (lf 1062958375522631750) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 11745468587) (lf 10603790366) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 1130531059349127182) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080994218402152620) (lf 1044931879969292300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5435924489) (lf 12080144436) (lf 5435924489) (lf 5435924489)) (node (lf 3691421747) (lf 819750794793762862) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 882795697320525860) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 108862657576996) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615582834823) (lf 9371756720948718764056) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653868811560468630) (lf 8265096208204882935862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827027) (lf 1130537662727225452) (lf 1827027) (lf 1827027)) (node (lf 1729453183866896480) (lf 1071953479344177188) (lf 1729453183866896480) (lf 1729453183866896480))) (node (node (lf 86441664369572064459407374) (lf 819740899189112860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 139654083887216) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 936845488643768328) (lf 7315726437) (lf 7315726437)) (node (lf 3359031) (lf 882806690624864312) (lf 3359031) (lf 3359031)))) (node (node (node (lf 204809) (lf 3416479) (lf 204809) (lf 204809)) (node (lf 95119232770189) (lf 131951999451166) (lf 95119232770189) (lf 95119232770189)) (node (lf 99135754491495030974873608) (lf 1130534358286712852) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16175194343) (lf 936845489046421518) (lf 16175194343) (lf 16175194343))) (node (node (lf 29139004465171) (lf 1335368) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864341) (lf 8265096203806836424750) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364884) (lf 138001998282822) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260759) (lf 13960085584) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1253401) (lf 1080947480969412632) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 1144019866924679232) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241755165) (lf 5534689829625983565832) (lf 6241755165) (lf 6241755165)) (node (lf 3408145) (lf 828759099599945766) (lf 3408145) (lf 3408145))) (node (node (lf 3557138469) (lf 954848888547278876) (lf 3557138469) (lf 3557138469)) (node (lf 17114325175) (lf 828747552714588168) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 7674728314962298044424) (lf 15906676901) (lf 15906676901)) (node (lf 3522881) (lf 8707908145663846449220) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 1098987169320435782) (lf 155655)) (node (lf 55528894275589) (lf 7896161312436369653788) (lf 55528894275589) (lf 55528894275589)) (node (lf 1581121) (lf 1130512367248523272) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 9076680864566774104072) (lf 1892455) (lf 1892455))) (node (node (lf 83572078723204) (lf 3473791) (lf 83572078723204) (lf 83572078723204)) (node (lf 130304007577741) (lf 9371729710346070769708) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928820162629) (lf 10403102742) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 7305793436785970806798) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 131954482479180) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740181) (lf 123156980039726) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667603) (lf 138004682637422) (lf 7986667603) (lf 7986667603)) (node (lf 17114783987) (lf 1441920) (lf 17114783987) (lf 17114783987))) (node (node (lf 3825410071) (lf 1080947480969445400) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 8855392024062220468288) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 666607520231620616) (lf 1826911) (lf 1826911)) (node (lf 3358995) (lf 1062946280223637542) (lf 3358995) (lf 3358995)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540203047) (lf 9371720695450234617886) (lf 56628540203047) (lf 56628540203047)) (node (lf 565315) (lf 10403020812) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1098953084459974664) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167620109) (lf 89620667269148) (lf 5167620109) (lf 5167620109)) (node (lf 11142328850567594819598) (lf 864785691555921964) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040681615) (lf 16845668388) (lf 16040681615) (lf 16040681615)) (node (lf 62129722695761) (lf 936845489449074708) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516339626117) (lf 17046986878) (lf 99516339626117) (lf 99516339626117)) (node (lf 31339772796967) (lf 954862082686812212) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510272597) (lf 1044942876092203076) (lf 6510272597) (lf 6510272597)) (node (lf 16443580601) (lf 114362497499206) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269787) (lf 6641539521041959993372) (lf 1269787) (lf 1269787)) (node (lf 2056381) (lf 14227767368) (lf 2056381) (lf 2056381)) (node (lf 17114587295) (lf 129751499767816) (lf 17114587295) (lf 17114587295)) (node (lf 3359007) (lf 1062950678941237304) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 11074117765) (lf 11074117765)) (node (lf 7046897701) (lf 9371765731446508404766) (lf 7046897701) (lf 7046897701)) (node (lf 125358554259650) (lf 698139315632504846) (lf 125358554259650) (lf 125358554259650)) (node (lf 9224444023324234301610) (lf 127552744914956) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 94562832187427) (lf 96217938911371) (lf 96217938911371)) (node (lf 8781505959233624260750) (lf 9371900847131911159852) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 16846225512) (lf 62128917192777) (lf 62128917192777)) (node (lf 8892402629997261095088) (lf 10067378198) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 30238247673863) (lf 8264916047727113371672) (lf 30238247673863) (lf 30238247673863)) (node (lf 101717107859607) (lf 105565330604086) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007709) (lf 1130531063778312272) (lf 1007709) (lf 1007709)) (node (lf 115457138711704186097745982) (lf 16509829238) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 121508719730837) (lf 783712102170083356) (lf 121508719730837) (lf 121508719730837)) (node (lf 4094074925) (lf 117661971955796) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 7231871349203642138632) (lf 1990885) (lf 1990885)) (node (lf 3391789) (lf 1044949474571255888) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 11208302727) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 1144001175227039774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7047028807) (lf 10403086356) (lf 7047028807) (lf 7047028807)) (node (lf 69826572574827) (lf 8707745985290935238668) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 149538950184968) (lf 1008913531129298998) (lf 149538950184968) (lf 149538950184968)) (node (lf 12148170899) (lf 8265006131814288850990) (lf 12148170899) (lf 12148170899)) (node (lf 5704818709) (lf 828753599156125734) (lf 5704818709) (lf 5704818709)) (node (lf 1675403390463279156) (lf 11812519974) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362543159) (lf 117659958689846) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 5534653800828964536328) (lf 2056403) (lf 2056403)) (node (lf 3227907) (lf 8707691955289546227748) (lf 3227907) (lf 3227907))) (node (node (lf 999903581552459918) (lf 864776895462899740) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 1130484879457419272) (lf 4228309023) (lf 4228309023)) (node (lf 7315693605) (lf 1107982274484158472) (lf 7315693605) (lf 7315693605)) (node (lf 3359035) (lf 936849886153408568) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1098992666878574672) (lf 1138821)) (node (lf 125905692565637) (lf 9371900838335818137628) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705601592) (lf 1130533257969762312) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 8707754990291166740488) (lf 7047274535) (lf 7047274535))) (node (node (lf 10201669764) (lf 702645109250031640) (lf 10201669764) (lf 10201669764)) (node (lf 8707655931444491223180) (lf 810742496027377708) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 1130511268676403222) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 7674521155976508391444) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321931657363) (lf 14227767363) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973625493) (lf 8264961099116549947444) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1130511270958104632) (lf 65426781003799) (lf 65426781003799)) (node (lf 17114783959) (lf 127555697705016) (lf 17114783959) (lf 17114783959))) (node (node (lf 3825410057) (lf 8855392002071987912728) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 123158187999296) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 7231799291609604079624) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 8560118003799113007142) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 819750800901554310) (lf 8264925058224903012382) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1614019) (lf 138000521592844) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 5534689831825006821388) (lf 1908841) (lf 1908841))) (node (node (lf 95118293049477) (lf 10469531676) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371810775139363586092) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 1441947) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13577380161132188991568) (lf 7674674278363839266836) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 6641530511650192507012) (lf 6420169582758764707864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 30239992635415) (lf 1144013269854945332) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272537) (lf 1130537660042870852) (lf 6510272537) (lf 6510272537)) (node (lf 135256306679992) (lf 127557308317776) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1286299) (lf 86871887822876) (lf 1286299) (lf 1286299)) (node (lf 2056383) (lf 16107044936) (lf 2056383) (lf 2056383)) (node (lf 123709958095056) (lf 9127854088) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 891820490170613828) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 13221798021) (lf 13221798021)) (node (lf 1333122668064718884) (lf 8855301933377975222302) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 1630279) (lf 738675560569667598) (lf 1630279) (lf 1630279)) (node (lf 13429734148749317144652) (lf 9396289548) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671480967) (lf 11543273516) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607917) (lf 131952938975276) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079633) (lf 16510050422) (lf 16175079633) (lf 16175079633)) (node (lf 7986913395) (lf 891795198181949462) (lf 7986913395) (lf 7986913395))) (node (node (lf 84023517546404981246148614) (lf 783709903146827800) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135801968418967) (lf 1008906378532159542) (lf 135801968418967) (lf 135801968418967)) (node (lf 1007699) (lf 1130538760359821392) (lf 1007699) (lf 1007699)) (node (lf 1148555360443547838) (lf 8707610890496253411364) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 990895282651873420) (lf 9371729701549977747484) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559213) (lf 139652204838996) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 8707610875103090622472) (lf 1990887) (lf 1990887)) (node (lf 3522861) (lf 1108013063494090856) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856059428) (lf 9371900839435329765406) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874309) (lf 882790749048438804) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291503) (lf 91268994875406) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12013707411) (lf 105557948653632) (lf 12013707411) (lf 12013707411)) (node (lf 16308920467) (lf 95662612480046) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319301) (lf 1130517866820010022) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443662549) (lf 114360350015526) (lf 16443662549) (lf 16443662549))) (node (node (lf 118209782145159) (lf 7822284261949826400280) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 9371954895824997842998) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 6789032397843495747592) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3318163) (lf 9002893903664964468772) (lf 3318163) (lf 3318163))) (node (node (lf 352291) (lf 9371810766343270563868) (lf 352291) (lf 352291)) (node (lf 8523341855) (lf 16845438984) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304034852) (lf 7674674271766769500168) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 7674737355146901635140) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 1138823) (lf 1138823)) (node (lf 1026915284114751620) (lf 131951865233436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 106115691389105) (lf 1130537656016338952) (lf 106115691389105) (lf 106115691389105)) (node (lf 7986798631) (lf 891787501600555016) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476787339) (lf 89620398833688) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 7084369473998944649260) (lf 1433647) (lf 1433647)) (node (lf 14027415751) (lf 1098963531296833558) (lf 14027415751) (lf 14027415751)) (node (lf 1974385) (lf 107762072190996) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322458773) (lf 105565196386356) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 1130531062167699512) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577650871) (lf 12349079608) (lf 16577650871) (lf 16577650871))) (node (node (lf 101715094462601) (lf 9371909843336049639448) (lf 101715094462601) (lf 101715094462601)) (node (lf 516139) (lf 139650862661696) (lf 516139) (lf 516139)) (node (lf 1843423) (lf 90169080578056) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 882796795020214310) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 7896017198347805163550) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 1130511268005314572) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 8707538819708075819020) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 94568470126730) (lf 86866250981406) (lf 94568470126730) (lf 94568470126730)) (node (lf 96218744414351) (lf 1144008871808401452) (lf 96218744414351) (lf 96218744414351)) (node (lf 1071978770662473870) (lf 12349038648) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507192074417) (lf 1044916486001197076) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957683957892) (lf 6420178589958019465240) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730989123407855654) (lf 8855446060660679245876) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704851481) (lf 1130517868967493702) (lf 5704851481) (lf 5704851481)) (node (lf 1007731) (lf 129757942218856) (lf 1007731) (lf 1007731))) (node (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 1400987) (lf 14227767372) (lf 1400987) (lf 1400987)) (node (lf 15101313232) (lf 7231862342004387381256) (lf 15101313232) (lf 15101313232)) (node (lf 3260709) (lf 107763951730756) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 954849988058873886) (lf 1400875) (lf 1400875)) (node (lf 15503909063) (lf 882790748645785614) (lf 15503909063) (lf 15503909063)) (node (lf 132507057873069) (lf 882802293383659532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1006739465) (lf 13087653934) (lf 1006739465) (lf 1006739465)) (node (lf 131954281685166) (lf 98967723868206) (lf 131954281685166) (lf 131954281685166)) (node (lf 102158438002440724053245970) (lf 747687708499165220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 11812503588) (lf 16443662515) (lf 16443662515))) (node (node (lf 87421443301511) (lf 7084360455804573614104) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653869361651925142) (lf 1008906378532192310) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1108013062084804712) (lf 1810635) (lf 1810635)) (node (lf 70927023743041) (lf 891809494249029668) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10551816850382935736334) (lf 8264952078723155656732) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 139652339056726) (lf 12684992669) (lf 12684992669)) (node (lf 1990819) (lf 828759097586679816) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 7674728341350577111096) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292645) (lf 8855446048566051340318) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1044920335634071572) (lf 7047094345) (lf 7047094345)) (node (lf 16175194347) (lf 129751902421006) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 13087801408) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 954858784151928878) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 1130537658029604902) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443416757) (lf 12349472824) (lf 16443416757) (lf 16443416757))) (node (node (lf 7896026202252887867526) (lf 83567984574488) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 954868679756546112) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321693) (lf 78074452492296) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 1080949679992668188) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 1130494775062216712) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 9002839845076273135624) (lf 15638241445) (lf 15638241445)) (node (lf 3440961) (lf 8560226106682844512324) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 1204363) (lf 1204363)) (node (lf 3691372583) (lf 774706002158518302) (lf 3691372583) (lf 3691372583)) (node (lf 106115624304824) (lf 137997837139976) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638257863) (lf 8707908112678497615880) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020005387) (lf 774708756574732316) (lf 3020005387) (lf 3020005387)) (node (lf 11142112669538808283150) (lf 8264961094718503436332) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14027382927) (lf 85222218530838) (lf 14027382927) (lf 14027382927)) (node (lf 70926084202601) (lf 9933160468) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117108525703317) (lf 15033720928) (lf 117108525703317) (lf 117108525703317)) (node (lf 9002839869819446395028) (lf 1008905279020531764) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553951382) (lf 138001058365496) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372058511608756486326) (lf 129755526299716) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 101165338640532) (lf 9372026936926361485336) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564861) (lf 139646433067080) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 107761266884616) (lf 17114587351) (lf 17114587351)) (node (lf 3440925) (lf 882806693846089784) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 3825524745) (lf 819741998432305182) (lf 3825524745) (lf 3825524745)) (node (lf 97926681079912863791333380) (lf 1130531059214909452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925227) (lf 101164465455116) (lf 1925227) (lf 1925227))) (node (node (lf 3154239499) (lf 10940039198) (lf 3154239499) (lf 3154239499)) (node (lf 8781505959783715651750) (lf 1144008871808434220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448841) (lf 13288824902) (lf 5436448841) (lf 5436448841)) (node (lf 132507057660081) (lf 108861718052886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 30238247673875) (lf 8264852997332330070040) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730988573316399126) (lf 864791189114060854) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054145536024) (lf 1130534361642156102) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 2056427) (lf 15838740588) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606860) (lf 8264916049926136627228) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 15033172044) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 8781388844198808289288) (lf 942187) (lf 942187)) (node (lf 3375401) (lf 1071965574777389126) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 11611234443) (lf 1144001175227007006) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 1130533258372415502) (lf 4899528773) (lf 4899528773)) (node (lf 131957302050988) (lf 1098975075497836556) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 149534520999944) (lf 13087703092) (lf 149534520999944) (lf 149534520999944)) (node (lf 3557187603) (lf 7896026214343152943150) (lf 3557187603) (lf 3557187603)) (node (lf 16309215443) (lf 1044925283906158628) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 114360215797796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879239) (lf 819738700165857304) (lf 118207768879239) (lf 118207768879239)) (node (lf 1515577) (lf 8855392018564662329398) (lf 1515577) (lf 1515577)) (node (lf 1827019) (lf 1130537662861443182) (lf 1827019) (lf 1827019)) (node (lf 3162371) (lf 96768030146596) (lf 3162371) (lf 3162371))) (node (node (lf 105014031999119) (lf 7822239228152575868956) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 698134917183275016) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1044931879700856840) (lf 7852597349) (lf 7852597349)) (node (lf 3408183) (lf 7674737348549831868472) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4899151881) (lf 3359103) (lf 4899151881) (lf 4899151881)) (node (lf 103915728511141) (lf 139648580960286) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663051) (lf 1098963531162615828) (lf 1663051) (lf 1663051)) (node (lf 132507192058031) (lf 1044931880103510030) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 29139004497941) (lf 589891) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987297813) (lf 8855392014166615818286) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098995421161226388) (lf 138002669371472) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975260727) (lf 15570698344) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 13745439023113) (lf 10201137176) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526455) (lf 954868679756578880) (lf 12953526455) (lf 12953526455)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (node (lf 3440913) (lf 882802295128490022) (lf 3440913) (lf 3440913))) (node (node (lf 3020201989) (lf 1008892084881031196) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 1130504670667014152) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 8560172030501967134728) (lf 16443547845) (lf 16443547845)) (node (lf 3547567) (lf 1044942874280263748) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286739) (lf 3293509) (lf 1107994368575193158) (lf 286739)) (node (lf 88255274414894044026257412) (lf 8265096193911231774748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567481) (lf 1130517864806744072) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449944167) (lf 882780302345797640) (lf 7449944167) (lf 7449944167))) (node (node (lf 9195012228) (lf 3506559) (lf 9195012228) (lf 9195012228)) (node (lf 130303739076749) (lf 6715425585324827770924) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 9076680867865308987406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371656237074) (lf 622659) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 99517816152213) (lf 9371954891426951331886) (lf 99517816152213) (lf 99517816152213)) (node (lf 7986667591) (lf 138005085290612) (lf 7986667591) (lf 7986667591)) (node (lf 16577880279) (lf 107764488110136) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 10201169944) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 116561118134336) (lf 12953526425) (lf 12953526425)) (node (lf 6510338135) (lf 82472499068936) (lf 6510338135) (lf 6510338135)) (node (lf 3391763) (lf 96768164364326) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1089541) (lf 3277145) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 7084333437505344225310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 16845471756) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 1107960283714732040) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167751181) (lf 954848888547205148) (lf 5167751181) (lf 5167751181)) (node (lf 97318524510375) (lf 7822284272944942678060) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966907023) (lf 11141341222) (lf 14966907023) (lf 14966907023)) (node (lf 70926084186193) (lf 1098975076034707476) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772698647) (lf 1008905279020564532) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839167561) (lf 1130531062973005892) (lf 5839167561) (lf 5839167561)) (node (lf 16510779624) (lf 127556637229126) (lf 16510779624) (lf 16510779624))) (node (node (lf 237595) (lf 711654507863588892) (lf 237595) (lf 237595)) (node (lf 1564851) (lf 14362001480) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 130851011411976) (lf 1843297) (lf 1843297)) (node (lf 3408159) (lf 1071957878195994680) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 13221601413) (lf 13221601413)) (node (lf 7046733833) (lf 864777994974527518) (lf 7046733833) (lf 7046733833)) (node (lf 116561454579844) (lf 1130485979371716622) (lf 116561454579844) (lf 116561454579844)) (node (lf 1941613) (lf 129751768203276) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 94568939356204) (lf 10671480971) (lf 10671480971)) (node (lf 106114751783085) (lf 117659287601196) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223433) (lf 15838961772) (lf 6510223433) (lf 6510223433)) (node (lf 1085498367919390896) (lf 7231952421693516349462) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 47832447000599) (lf 94568200896536) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 9371810780636921724982) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 1130533262801600592) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 792724804888477732) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 846763051944411276) (lf 7822203199355556839452) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074909) (lf 9371909876321398472788) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 7305658325498614562824) (lf 1876163) (lf 1876163)) (node (lf 3440941) (lf 114361021497424) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13355786375) (lf 3309941) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 7896161313535881281566) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 1130494775867523092) (lf 4899528713) (lf 4899528713)) (node (lf 69826572574823) (lf 1044912087954685964) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 12215148598) (lf 1543675923) (lf 1543675923)) (node (lf 16308936883) (lf 8855301942174068244526) (lf 16308936883) (lf 16308936883)) (node (lf 7852433429) (lf 1130504672680280102) (lf 7852433429) (lf 7852433429)) (node (lf 1675403390463148084) (lf 101166210285606) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 100615985488007) (lf 9371765728147973521432) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558553) (lf 9371909859828724056118) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728667) (lf 76974940848136) (lf 1728667) (lf 1728667)) (node (lf 3260675) (lf 9002839860469435924516) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140077751713934) (lf 7822284264148849655836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 698140414741495816) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 96766151098376) (lf 7852564549) (lf 7852564549)) (node (lf 3391803) (lf 9003074058645175894072) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 1099005861018108008) (lf 1204357)) (node (lf 125906229436549) (lf 117658213859356) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441222253865320508) (lf 1071941932593037320) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 7986864231) (lf 8781541966586139164680) (lf 7986864231) (lf 7986864231))) (node (node (lf 1006739467) (lf 783709901133471768) (lf 1006739467) (lf 1006739467)) (node (lf 8707709976289488486540) (lf 8264952087519248678956) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 1044920335768289302) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 675621316556144660) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516071190675) (lf 14228676692) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 100067638165556) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038389123694614) (lf 1130512370469748792) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 129754720993336) (lf 17114783927) (lf 17114783927))) (node (node (lf 10330428896601853558792) (lf 116558433779736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499755) (lf 9371954901322555981888) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 7305586267904576503816) (lf 6376054815) (lf 6376054815)) (node (lf 3162391) (lf 8707691956389057855526) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3473755) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652258) (lf 95668115193886) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 828747552983023628) (lf 1630403) (lf 1630403)) (node (lf 7047274569) (lf 81373255860236) (lf 7047274569) (lf 7047274569))) (node (node (lf 774704907278172292) (lf 774708756708950046) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 131403519221927) (lf 94563100852268) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074081079438) (lf 1441915) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507192107241) (lf 8560117993903508357140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7822122132367603810436) (lf 85772107743256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 65424633258007) (lf 7896161325630509187124) (lf 65424633258007) (lf 65424633258007)) (node (lf 5839069209) (lf 1107993270875504708) (lf 5839069209) (lf 5839069209)) (node (lf 16510681272) (lf 129756331606096) (lf 16510681272) (lf 16510681272))) (node (node (lf 1302683) (lf 9371657643955939688476) (lf 1302683) (lf 1302683)) (node (lf 1466539) (lf 17046683720) (lf 1466539) (lf 1466539)) (node (lf 123709958095056) (lf 6125057697579801018376) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522847) (lf 936856486444400708) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 1333122666856742920) (lf 105563719991326) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 12027736550504451858498) (lf 1130494775464869902) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 13429734148749317144620) (lf 6789140486433576091660) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 1008913530592428078) (lf 11745222791) (lf 11745222791)) (node (lf 105564995961004) (lf 9372026947921477763116) (lf 105564995961004) (lf 105564995961004)) (node (lf 16107962577) (lf 16846340214) (lf 16107962577) (lf 16107962577)) (node (lf 7986896979) (lf 936831194455736342) (lf 7986896979) (lf 7986896979))) (node (node (lf 87421443301523) (lf 8264925054926368129048) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968320663) (lf 12214403126) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608356753915930) (lf 138002668978256) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1148555359906676926) (lf 747687706687225892) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 8117414155484147122316) (lf 810733699665920028) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 8855446079352376918102) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 8781397851398063046664) (lf 1892547) (lf 1892547)) (node (lf 3359023) (lf 134152230797428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3277175) (lf 11208417415) (lf 11208417415)) (node (lf 11068532857727317475340) (lf 8265105202209998159902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7047028805) (lf 1130511268542185492) (lf 7047028805) (lf 7047028805)) (node (lf 13503521126143666995246) (lf 11812323342) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 14161191059) (lf 12885426211) (lf 14161191059) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 1080959575597318190) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 1044926383417786406) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662517) (lf 127554489745446) (lf 16443662517) (lf 16443662517))) (node (node (lf 6715326495144419672198) (lf 8265006119719660945432) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 131953610063926) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 7674476113383164837896) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 882795695508586532) (lf 3326211) (lf 3326211))) (node (node (lf 417827) (lf 85767007830044) (lf 417827) (lf 417827)) (node (lf 12953575607) (lf 738675560167014408) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 8560117987306438590472) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 1204359) (lf 1204359)) (node (lf 1026919682161262724) (lf 9372026939125384740892) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115557171377) (lf 1107970729612066824) (lf 106115557171377) (lf 106115557171377)) (node (lf 6912794663) (lf 8560226073697495678984) (lf 6912794663) (lf 6912794663))) (node (node (lf 7453250302387237781643) (lf 10201096216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 819749695013699628) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027415695) (lf 1130537656955863062) (lf 14027415695) (lf 14027415695)) (node (lf 62129856946281) (lf 127553281785876) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283283) (lf 14362894422) (lf 117110136283283) (lf 117110136283283)) (node (lf 6936804533563976614036) (lf 9371810779537410097204) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804116066455) (lf 1130533261190987832) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421687) (lf 108864805060676) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 101715094446217) (lf 8855446045267516456984) (lf 101715094446217) (lf 101715094446217)) (node (lf 1007679) (lf 116553870311496) (lf 1007679) (lf 1007679)) (node (lf 17114603743) (lf 91268592222216) (lf 17114603743) (lf 17114603743)) (node (lf 3424537) (lf 891803994274971686) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 3825524773) (lf 8264952079822667284510) (lf 3825524773) (lf 3825524773)) (node (lf 46734412161093) (lf 1130512367516958732) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145191) (lf 90169349013516) (lf 16175145191) (lf 16175145191))) (node (node (lf 94568470126724) (lf 107212987531294) (lf 94568470126724) (lf 94568470126724)) (node (lf 131403384971407) (lf 954857684640301100) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 16845832248) (lf 1712209) (lf 1712209)) (node (lf 132507191877809) (lf 11812388886) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7822230220957885309060) (lf 7084261376612771282968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93696104730989123407855638) (lf 123157382692916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 1044943975603830854) (lf 6510157849) (lf 6510157849)) (node (lf 1007723) (lf 135255500439656) (lf 1007723) (lf 1007723))) (node (node (lf 10478020865789331144716) (lf 774704902646890524) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056363) (lf 1144030862041055308) (lf 2056363) (lf 2056363)) (node (lf 15101296848) (lf 7305649318299359805448) (lf 15101296848) (lf 15101296848)) (node (lf 3309861) (lf 936857585956028486) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 963857187447832606) (lf 3154485291) (lf 3154485291)) (node (lf 14430036103) (lf 1130511268139532302) (lf 14430036103) (lf 14430036103)) (node (lf 132507057823917) (lf 891809492638416908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5435940877) (lf 98960878886964) (lf 5435940877) (lf 5435940877)) (node (lf 131954281685164) (lf 9371756733043346669614) (lf 131954281685164) (lf 131954281685164)) (node (lf 14430150867) (lf 96768029392923) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 101166076067876) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985504407) (lf 8264952076524132401176) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076626847213796245654) (lf 12214435894) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1130538761970434152) (lf 2056413) (lf 2056413)) (node (lf 70927023611969) (lf 1044931881579905060) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10551960982613777399830) (lf 98966515908636) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 864795044384964764) (lf 131956428636256) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 8929278100447367282850) (lf 882802293115224072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506479) (lf 8707746009480191049784) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 123155906297886) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416009) (lf 1130531059751780372) (lf 5436416009) (lf 5436416009)) (node (lf 132507192090799) (lf 135249460641806) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1220629) (lf 13086851144) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 11677564974) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269653364932) (lf 138001058758712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 13154779204) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900678) (lf 954846689523990552) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107974297) (lf 1080969471201968192) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820749) (lf 792711608869699592) (lf 6241820749) (lf 6241820749)) (node (lf 3490055) (lf 1044925282094219300) (lf 3490055) (lf 3490055))) (node (node (lf 1466531) (lf 10469572636) (lf 1466531) (lf 1466531)) (node (lf 12819292335) (lf 96767426232328) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 828737106817253384) (lf 16443613413) (lf 16443613413)) (node (lf 3473729) (lf 8707800059272789360708) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335435) (lf 3195219) (lf 1335435) (lf 1335435)) (node (lf 3154436103) (lf 774706002426953758) (lf 3154436103) (lf 3154436103)) (node (lf 106115624304816) (lf 1130481581190922252) (lf 106115624304816) (lf 106115624304816)) (node (lf 15638257831) (lf 1044909888931430408) (lf 15638257831) (lf 15638257831))) (node (node (lf 42333143932939) (lf 783715955829489692) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142328850567594852390) (lf 100067101294636) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040730767) (lf 82471963025430) (lf 16040730767) (lf 16040730767)) (node (lf 62129856913489) (lf 7231862348601457147924) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (node (lf 9002857884217955877012) (lf 1080962874132201524) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 891820488761327684) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 134153572876356) (lf 16577896681) (lf 16577896681))) (node (node (lf 828746454143238280) (lf 139648178307096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548467) (lf 963886874261880904) (lf 1548467) (lf 1548467)) (node (lf 14967038111) (lf 108860778528776) (lf 14967038111) (lf 14967038111)) (node (lf 3473693) (lf 891813893100847160) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 7046897703) (lf 819741998700740638) (lf 7046897703) (lf 7046897703)) (node (lf 97926681115941660810297348) (lf 1130533258238197772) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449976939) (lf 107761535320076) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080497671) (lf 10603749406) (lf 2080497671) (lf 2080497671)) (node (lf 8781442908838841073806) (lf 8265096202707324796972) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 16845946950) (lf 62128917192781) (lf 62128917192781)) (node (lf 132506789224625) (lf 127553416003606) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 17044108140551) (lf 86871619387416) (lf 17044108140551) (lf 17044108140551)) (node (lf 101717107957927) (lf 7822284278442500816950) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054011318296) (lf 1130537660177088582) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 2089087) (lf 135255903092846) (lf 2089087) (lf 2089087))) (node (node (lf 85837127663780156267462668) (lf 8855211860285916020764) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 1144037459110920268) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 738665114269679624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424553) (lf 1098987172541661254) (lf 3424553) (lf 3424553)))) (node (node (node (lf 79187223900077411688054791) (lf 3457393) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 15772000427) (lf 954849988058906654) (lf 15772000427) (lf 15772000427)) (node (lf 57729259987013) (lf 1098963530759962638) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307833233580) (lf 7231952416195958210572) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1225023080049508360) (lf 100060390514742) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 7717953587) (lf 8264961095818015064110) (lf 7717953587) (lf 7717953587)) (node (lf 14430134419) (lf 96768163627035) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 127554355527716) (lf 2007157) (lf 2007157))) (node (node (lf 118209782161559) (lf 7822239225953552613400) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558581) (lf 116560447045686) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056415) (lf 138004682244206) (lf 2056415) (lf 2056415)) (node (lf 3187075) (lf 7231952429390097743908) (lf 3187075) (lf 3187075))) (node (node (lf 855771350710796430) (lf 8264961085922410414108) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 1130480481410842632) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 1062946278210371592) (lf 7047258181) (lf 7047258181)) (node (lf 3424567) (lf 9002902921859335503928) (lf 3424567) (lf 3424567)))) (node (node (node (lf 598025) (lf 3383707) (lf 598025) (lf 598025)) (node (lf 97318390243469) (lf 7822203208151649861676) (lf 97318390243469) (lf 97318390243469)) (node (lf 12175328511995280900106) (lf 1130537656821645332) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17114734831) (lf 1062946278613024782) (lf 17114734831) (lf 17114734831))) (node (node (lf 46731190542357) (lf 1597512) (lf 46731190542357) (lf 46731190542357)) (node (lf 93089501971846011145191444) (lf 116559910174766) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002017000365523092) (lf 127555160989800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975031351) (lf 15839133804) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 31337759301653) (lf 1143997876692123672) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 1080969471202000960) (lf 12416639129) (lf 12416639129)) (node (lf 15101304989) (lf 792714907404632072) (lf 15101304989) (lf 15101304989)) (node (lf 3457297) (lf 891809494383247398) (lf 3457297) (lf 3457297))) (node (node (lf 3557072901) (lf 1080949679992700956) (lf 3557072901) (lf 3557072901)) (node (lf 17114325167) (lf 882790748243132424) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 8707745983091911983112) (lf 16443547813) (lf 16443547813)) (node (lf 3178821) (lf 1107993269063565380) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 8707908152260916215888) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 8855392004271011168284) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047702584) (lf 1044920334828765192) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 7674737322161552801800) (lf 7986815079) (lf 7986815079))) (node (node (lf 83572078723204) (lf 3539327) (lf 83572078723204) (lf 83572078723204)) (node (lf 6936768500368374268044) (lf 7084360466799689891884) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 138000521674774) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 82473304375316) (lf 16040943791) (lf 16040943791))) (node (node (lf 83418980840614172431630340) (lf 139651063988300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 131953073193006) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 138005219508342) (lf 5839052823) (lf 5839052823)) (node (lf 16577880247) (lf 108863999754296) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893641) (lf 1143997876692156440) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 9371900858127027437632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 8523620447) (lf 792716006916276232) (lf 8523620447) (lf 8523620447)) (node (lf 3178773) (lf 7231952430489609371686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3293529) (lf 1409359877) (lf 1409359877)) (node (lf 100617059360903) (lf 783713201413275678) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1130494775330652172) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 78074720927756) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217805837) (lf 963856087935901724) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524510351) (lf 8855301941074556616748) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040648847) (lf 16845684774) (lf 16040648847) (lf 16040648847)) (node (lf 70926084153425) (lf 7231952420594004721684) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424767508519) (lf 1080962874132234292) (lf 65424767508519) (lf 65424767508519)) (node (lf 5839167513) (lf 1130533261996294212) (lf 5839167513) (lf 5839167513)) (node (lf 135256306679992) (lf 129755660517446) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 253979) (lf 711654508132024348) (lf 253979) (lf 253979)) (node (lf 1564843) (lf 15033172040) (lf 1564843) (lf 1564843)) (node (lf 8657838161) (lf 134149546344456) (lf 8657838161) (lf 8657838161)) (node (lf 3440927) (lf 1107986675215024184) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 11074183301) (lf 11074183301)) (node (lf 7046897673) (lf 7822284265248361283614) (lf 7046897673) (lf 7046897673)) (node (lf 125357547602052) (lf 10403037198) (lf 125357547602052) (lf 125357547602052)) (node (lf 62129722662989) (lf 130851279847436) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 11745222795) (lf 963864884028997667) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 123156845821996) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583965257) (lf 16846258284) (lf 7583965257) (lf 7583965257)) (node (lf 1085498367650955440) (lf 9002839852772854530070) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 30238650327059) (lf 9371720692151699734552) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669463) (lf 954863182198407222) (lf 135802102669463) (lf 135802102669463)) (node (lf 778315) (lf 1130534362313244752) (lf 778315) (lf 778315)) (node (lf 1148555360443678942) (lf 6789149506826970382372) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 990878240020267148) (lf 8264925057125391384604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 123159530176596) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 7674593206973476683784) (lf 1876131) (lf 1876131)) (node (lf 3457325) (lf 1062977067220303976) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134610055) (lf 3342709) (lf 10134610055) (lf 10134610055)) (node (lf 59926403915789) (lf 8855392005370522796062) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 138000521658388) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826572574767) (lf 82472901722126) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82814444134824463330082835) (lf 12214362166) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388627) (lf 105564793733166) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1130511269750145062) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724904574675183108148) (lf 107763280150566) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 118208171532423) (lf 864774696171208728) (lf 118208171532423) (lf 118208171532423)) (node (lf 3825655833) (lf 8855446061760190873654) (lf 3825655833) (lf 3825655833)) (node (lf 2056395) (lf 6051162634893771505672) (lf 2056395) (lf 2056395)) (node (lf 3285391) (lf 828752499980042276) (lf 3285391) (lf 3285391))) (node (node (lf 303139) (lf 8265006121918684200988) (lf 303139) (lf 303139)) (node (lf 4228243487) (lf 1130485978969063432) (lf 4228243487) (lf 4228243487)) (node (lf 7852564517) (lf 7231952413996934955016) (lf 7852564517) (lf 7852564517)) (node (lf 3440955) (lf 1062950675720011832) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3293511) (lf 1108013060272865384) (lf 1335429)) (node (lf 810742502000967812) (lf 123155772080156) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1441222253865320504) (lf 1130534357481406472) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7449927751) (lf 9002902895471056437256) (lf 7449927751) (lf 7449927751))) (node (node (lf 9597722763) (lf 89620398800920) (lf 9597722763) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 98967589650476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 1130533258909286422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 11812372500) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108257235091) (lf 1008923977362178134) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 9371765743541136310324) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 1130517868027969592) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 130854232637496) (lf 16577781975) (lf 16577781975))) (node (node (lf 84122774184073) (lf 8265105198911463276568) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 131954281152576) (lf 1007677) (lf 1007677)) (node (lf 8523603999) (lf 7674521149379438624776) (lf 8523603999) (lf 8523603999)) (node (lf 3277079) (lf 9002839861568947552294) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 9371729702649489375262) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663171) (lf 1130504670935449612) (lf 1663171) (lf 1663171)) (node (lf 7584161893) (lf 8707529812508821061644) (lf 7584161893) (lf 7584161893))) (node (node (lf 85771370446980) (lf 783715955963707422) (lf 85771370446980) (lf 85771370446980)) (node (lf 105015240155279) (lf 954857684640268332) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159822) (lf 2056368) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507192107185) (lf 9002839851673342902292) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957885309074) (lf 9371648634557661675544) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 65424633159703) (lf 116560312827956) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 1130538759554515012) (lf 6510256201) (lf 6510256201)) (node (lf 16376463544) (lf 135253889826896) (lf 16376463544) (lf 16376463544))) (node (node (lf 1269907) (lf 6420241642551826022428) (lf 1269907) (lf 1269907)) (node (lf 1466523) (lf 1008922871206674508) (lf 1466523) (lf 1466523)) (node (lf 15101313244) (lf 792723703497785352) (lf 15101313244) (lf 15101313244)) (node (lf 3178789) (lf 1044942877501489220) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764803079) (lf 3309929) (lf 4764803079) (lf 4764803079)) (node (lf 1333122668064718856) (lf 9371810767442782191646) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 12027736542807803314182) (lf 828747553117241358) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110016382146554406048989228) (lf 6789149493632830849036) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 11678277678) (lf 11745353871) (lf 11745353871)) (node (lf 131953275027628) (lf 139649520484396) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 1269888) (lf 1728595) (lf 1728595)) (node (lf 16577896691) (lf 1044917585512824854) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615582834835) (lf 95667712540696) (lf 100615582834835) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 1144014369366540342) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 828759099465728036) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1302559) (lf 810733699934355484) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 123159664394326) (lf 12685058221) (lf 12685058221)) (node (lf 1892515) (lf 9002758780282980319240) (lf 1892515) (lf 1892515)) (node (lf 3408175) (lf 135251742425206) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3309943) (lf 13355901063) (lf 13355901063)) (node (lf 11068532865973856059404) (lf 117658348077086) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 4899512329) (lf 1130512368053829652) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538450182190) (lf 101164599672846) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 12013723795) (lf 12886237248) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 11677532206) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 1130531060959739942) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 135251071254566) (lf 16443547861) (lf 16443547861))) (node (node (lf 7895918115861830975622) (lf 105563317338136) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543129) (lf 139650191573046) (lf 4362543129) (lf 4362543129)) (node (lf 6510321749) (lf 8707493781512778776584) (lf 6510321749) (lf 6510321749)) (node (lf 3482023) (lf 9002902910864219226148) (lf 3482023) (lf 3482023))) (node (node (lf 1351843) (lf 954848888547246108) (lf 1351843) (lf 1351843)) (node (lf 12953575599) (lf 1130493675550572552) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 8707691939896383438856) (lf 16443580645) (lf 16443580645)) (node (lf 3375425) (lf 8781541999571487998020) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 139648446742556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 869299194305118384) (lf 1130538755527983112) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 13087473688) (lf 1155085) (lf 1155085)) (node (lf 61026049810447) (lf 819749695282135084) (lf 61026049810447) (lf 61026049810447)) (node (lf 14966988999) (lf 1107970730551590934) (lf 14966988999) (lf 14966988999)) (node (lf 70926084202605) (lf 134150351650836) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 86321931657349) (lf 1144031961552699427) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424759972) (lf 98961147363380) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951430) (lf 1130534360702631992) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310323383) (lf 114362363281476) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 828746454143238280) (lf 123155503644696) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 417835) (lf 131948912148552) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 11812274184) (lf 15101321375) (lf 15101321375)) (node (lf 3375389) (lf 8707908129171172032550) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 2617548809) (lf 98966650126366) (lf 2617548809) (lf 2617548809)) (node (lf 55531042086981) (lf 1130517865075179532) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175145189) (lf 91268860657676) (lf 16175145189) (lf 16175145189))) (node (node (lf 1171471) (lf 963857187447529502) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1008900880974053420) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395977) (lf 13154607172) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507057856721) (lf 101165136543766) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 711652308840333336) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 131953475846196) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054145634328) (lf 1130531063107223622) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 2089211) (lf 15570305128) (lf 2089211) (lf 2089211))) (node (node (lf 10478164980977407000588) (lf 774704902915325980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056347) (lf 1008923970718318668) (lf 2056347) (lf 2056347)) (node (lf 942181) (lf 8560027915313891016712) (lf 942181) (lf 942181)) (node (lf 3211559) (lf 1044943977013116998) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617434119) (lf 3244399) (lf 2617434119) (lf 2617434119)) (node (lf 7181033515) (lf 1080950779504295966) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 1044920335231418382) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957302051044) (lf 936845488912203788) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5435940873) (lf 1008913530995081268) (lf 5435940873) (lf 5435940873)) (node (lf 1466419) (lf 7084369475098456277038) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 828752501791981604) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 107763145932836) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171548823) (lf 98966247473176) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651826838) (lf 1144014369366573110) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 127553751744616) (lf 1810587) (lf 1810587)) (node (lf 70926084087873) (lf 1062946280089419812) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10551960982613777399822) (lf 9371756723147742019612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 891809492369981448) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 9002893914660080746552) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4899020805) (lf 3219847) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577771) (lf 9371954882630858309662) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028745) (lf 1130533258775068692) (lf 7047028745) (lf 7047028745)) (node (lf 140203907735783) (lf 828759097989333006) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074131) (lf 116553870278723) (lf 46730922074131) (lf 46730922074131)) (node (lf 64325255864357) (lf 1144009971320061998) (lf 64325255864357) (lf 64325255864357)) (node (lf 990909030104334484) (lf 138001864065092) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023543) (lf 13288996934) (lf 2023543) (lf 2023543))) (node (node (lf 7896026205551422750854) (lf 1008889885857742872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 12885491776) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 7231763262812585050120) (lf 6241820701) (lf 6241820701)) (node (lf 3375377) (lf 1098968477622763556) (lf 3375377) (lf 3375377))) (node (node (lf 1351717) (lf 1144000075715379228) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 138000521560072) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 7305793433487435923464) (lf 15906676933) (lf 15906676933)) (node (lf 3506497) (lf 936856483223175236) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 6912598055) (lf 8264916051025648255006) (lf 6912598055) (lf 6912598055)) (node (lf 106115624272048) (lf 698139315498287116) (lf 106115624272048) (lf 106115624272048)) (node (lf 16577847527) (lf 9003074032256896827400) (lf 16577847527) (lf 16577847527))) (node (node (lf 3020005381) (lf 819744752848519196) (lf 3020005381) (lf 3020005381)) (node (lf 11142328842320922066958) (lf 9371765739143089799212) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16040681671) (lf 137998776664086) (lf 16040681671) (lf 16040681671)) (node (lf 70926084202577) (lf 7305649324896429572116) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857885867424645268) (lf 12080185396) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553853078) (lf 1130512371275055172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 135253084520516) (lf 16577896633) (lf 16577896633))) (node (node (lf 101165338640520) (lf 6346391615862070296604) (lf 101165338640520) (lf 101165338640520)) (node (lf 1548459) (lf 1008922871206674504) (lf 1548459) (lf 1548459)) (node (lf 2089183) (lf 114358336749576) (lf 2089183) (lf 2089183)) (node (lf 3490077) (lf 936849889374634040) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 7046750217) (lf 8264961087021922041886) (lf 7046750217) (lf 7046750217)) (node (lf 97926681115943859833552900) (lf 1098963530625744908) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040960235) (lf 108861046964236) (lf 16040960235) (lf 16040960235))) (node (node (lf 3154239495) (lf 783720904101576748) (lf 3154239495) (lf 3154239495)) (node (lf 8781505959783715651726) (lf 8855392013067104190508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510223437) (lf 16846028880) (lf 6510223437) (lf 6510223437)) (node (lf 1085498367919587536) (lf 129752439291926) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 30238650343447) (lf 774702703892070424) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 7896071254737473241142) (lf 101717107957911) (lf 101717107957911)) (node (lf 778333) (lf 1130538759688732742) (lf 778333) (lf 778333)) (node (lf 70927023792239) (lf 15972958318) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 16107044940) (lf 4362575917) (lf 4362575917)) (node (lf 1892581) (lf 792724803009429512) (lf 1892581) (lf 1892581)) (node (lf 3457321) (lf 1107994371796418630) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 9597689991) (lf 9597689991)) (node (lf 11745452171) (lf 1008893184392658974) (lf 11745452171) (lf 11745452171)) (node (lf 40136939708425) (lf 698140415546802196) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957302001836) (lf 8707691942095406694412) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 149538950201356) (lf 963870386754863158) (lf 149538950201356) (lf 149538950201356)) (node (lf 7717969971) (lf 100067235512366) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 138000521805862) (lf 1744981) (lf 1744981)) (node (lf 64328208916533) (lf 135250937036836) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 100615985488019) (lf 7896026202248525037592) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655861) (lf 8265105215404137693238) (lf 3825655861) (lf 3825655861)) (node (lf 1826971) (lf 138005084897396) (lf 1826971) (lf 1826971)) (node (lf 3195139) (lf 7305739405685070168100) (lf 3195139) (lf 3195139))) (node (node (lf 999886538786652302) (lf 100066027552796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 698136016694919176) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1071953477465128968) (lf 7047258149) (lf 7047258149)) (node (lf 3473719) (lf 891813889879621688) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899151881) (lf 3408255) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 8264925065921484406828) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925323) (lf 1107970730417373204) (lf 1925323) (lf 1925323)) (node (lf 140203907735727) (lf 7231952417295469838350) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801155093) (lf 139646433034307) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025198314593337380) (lf 9371900848231422787630) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 138004279984232) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13798732086116386390102) (lf 16376004724) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1677910037) (lf 954846689524023320) (lf 1677910037) (lf 1677910037)) (node (lf 106115288703129) (lf 12885524544) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832803997) (lf 7674512142180183867400) (lf 14832803997) (lf 14832803997)) (node (lf 3490065) (lf 936845490657034278) (lf 3490065) (lf 3490065))) (node (node (lf 29140078338053) (lf 10469605404) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114325151) (lf 1130511267736879112) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 8781532959386884407304) (lf 15369543845) (lf 15369543845)) (node (lf 3195205) (lf 936857582734803014) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p31763 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c373485790d6215a8a6c5950b611f8e43e87e30731452e1f9841ca29303940bf886f89c600d408347ff884606243ff482783e241aa411c71306a913fe0c7808689f713ec2a884fe8fff138c01a85391046209c43b88330ffe21bc21e85b70e01451e01d8086a28b1c4c28e513f8afe071a89bc7ff10ee016c89b478d806a138c072843d02961ff443a878c8cdb10ac89f4309852619b2181c30906060ee28a1c7ff09c621dc411853ca05718f481551418556426a89fc045088d44f6287856a8c1f183c227513b8e06175289cc04f2251201643b88430b791dae3b58804a26f202c8705135868a08c2849c191212544ce3bf87a4a26309841dc512f8056147a896c61d213944ae0f88230a2531094308850508a10a061ff85a303c109d614082750771449e40791270c651d763ae87fca24f20cc4275125a19e212a28fc4230bca138421e451d8a3a156428f512389aa146a890c6cf0bf6175288fc4e3087940f6215903c86af1894032845686ab0d541d28356a23b00e4878511b801a00240b65119801205ba3c7c8590f1d0c7e385870d02e10c6e18f839d0635445e0d387310b0e0fac3a0903103a944562bd85910b5941ae038906aa227055c2ce851aa223046c2bf84f8a21f132c864510d8b7a1bfc421887710d1442e2cf867d0e8d41d61fe9074a2132c4c883c3bd077e2a3a882c0390102004c05841758316061c748417182ea00540b844ef8e1a13ba6d3cd7b1b4e0bec6c9510383de010c1075101a2023a440c18e86a20306240bf8eb68cbf03a4095465b8cbe170432d47c790be1f1a3e5c7fb0f9543fe12a82a0842f17fc10b44ed89da15aa87ec08f015943ee062802284670fdc1fd8232a1f303a40b750f78aba12aa87ac08f01a143ce2cc856aa1e3023c05840f1835a03c42b550ef8c4e08ca248c3ef092116d62a785b4a1db164c2d685b58aa612a22d9c5b50a9e16ca875c335110322043eec8730fb9078e1fd81e2839706ac0e550e98b2e16b2873c08f015d135e26b86da90c321dc43050e583e6096c011480987de105a3aec75d1012113a871c0170ba9438630a844f884a113a86fc7b310c7216443150dd85c20ee286dc1f10c46175286cc62300c608ba40fc873103d435e2ea87390daa15aa86ac1e7005e177c10250d3800e1ebc43a875a8f6b079c3da8204a1a30f6c204443b884610ea226c4250899433e43a8808a19b3b4c77d82391dc5432e0308082a18f1ce4863446b88461774235843aa193164c2d650c78da215aa862c25901260342861c0e9025943060ab859d03c902d62d183ff0e9902ce059800b016942fe25f80dea07f0fdc81f50bd8e6e166c38c874aa177069c1f1813f03a942e61f987370e061d2a85bc5a9216b103441d883d0fed07860d681e08a831654859449184b20b1415f448d891a150424850b38e6e0fcc3a650b1971610865ea875317ad04d623f873b0b3e1a0c3a683a70c8504be097800d0269107e0f7803d0bfa0c3410a408b88420e6c20f40898116002404450af80c202223b0c04908891d7e00387610ebd42b639b87030e96156436d50ab8b521d0c854d02f1069417e162905e8f2b21cc3ca50a787fa1d3a852c5f10885428e2f98638a14307c4117509d83e2427284fc1f10c5208ba84ec343046113be1fc874889d713ac277856aa13707c430e822ea1330ba41dc50978de61caa84ac42d0c36115a412c2e106a11d9e3b388250a71424e07481728e9f1cdc3a7422b83e208aa224c42b089121962fb84428f1321dc3c4485590ea21523b5c76b10c9424624984970a2215aa847c5ff0096111a846c6bd05a5422e41187b190ee1ec2844c5010a7125d62718974812b06c404a42a585520a941dc507b90b220923d6c75115951dce3d685a90ee620fa3d1d07b0f45421e33082bea10b1cdc11986230c4e1d3a841c62704614206074816ca04b15f4812507f819e0afa83ec3d3039141ee43e8834a0f304940898022a0ef043c08f8022839315fc0e441e38b4206b406781e2a0eb1cdc2cf868f0e9941ce0f88629046541c61e5841aa0cf06ac833506f90061e2e42c878a90a721ac429506d90ee1ffa835c629046141a63bf88368f8721e43e15067879a072a3dac80510661ed2832c53920c71ffc43b8822a05716f481587fc8e931cdc3a450618ffe21dc426485b90b61aa243dc259057521760fc8ed490b721ec43e885a8edf1dbc42e505f8796105a82ec35920b70eb4161505983e607d41dc505784b20a3282ac39f0575410e1ec9042a0a71dbc3be80de8f331fc43bfc8790f311dc63b8877ea0a30efc55840f181e20782217c42f086215aa827c2e1209541361e089f4a09709641e783b8a0930f44823c119082141161e782d30519410e16c8334a08304840d0503f835a05540f0503d8bf61122443c88708121fe63b987f890831d7442085bc8fa7217c3e947cd90fa1f3281dc0e9004540e60d681e2a06f135427c50358fde40ce43e87a2a06322143d5c83d0f5540be43e887aa05b0f2420b502b90ea2102814c40d204f21ec43e87eea04b0f4c0e5502387b640861e081a5081a02843fb81bb203f1dc43cf501d834a02840dd901b81be40663cc88790ef107260d5811b039110460d581c8881f10441c4840ea02f06942b983c1037140560d3858907ba0752809c36507b2103a808c47f0951) (ReplayFast.packedGroup 6 0x4cc0d581c10ad520ee2f8883aa077019c81d40eb81d60bb2906c2a10fa61e0a905c5950e9529562738a54856f01a415b52098d6218e2013c02708de4732903c043042548162fe8210a40717c431c51eb808e47aa900c59d20711b4e36982eca38b17fc02591c4a3ff4284827912aa3fb011c2fe8313042947ee0228444a3e717fc8f946418c82098a8fcc2ab059d47de074830b026147d61868214a3e7012c22451f1a0c210ea8f7c5f10cd947b602591c689e7012427947eb90321faa252c4a1094947ae2f991e9861608528f3c5e90875479630d8638a3c70b841a951e1a3c208c42df821504260c0413982a507720d0411551e184f60c1c10751df84e60ee2846c2af082642328eec3d10389476e2fe8214a3b30b841fa8352a3af153c28d51d582a203ca8e9c03d00c6471a8e8c5f3042543ce26a90f2a39f15642d651cd89c610f28e5c6f309f547260308084a38f18742f991c5a256428410a904f0425470e2ff8214a3831af431c51bf8bfe084a8dec27d042546ee0bf91b988a2141c3b3c7671019457e072808d005a10948af8450a36f00f410751b58b32145a8d9c065010921262d081e0856f0adc42451b187ee0d4a228c05908a146be365851f0e02207440151ad86f2105a8d5c7c70f0546a61708314a34f189c85051a584c217528d1c3c9062d46860798022a33f2134319519d8b92195a8cdd0610c6546661f8841ca32f156427b484587e22112235c48308d54656271817f0a71464e1fc83b8a3230a0c35782ce8a7744a4282853aa31f17643518632a31b0cfc0b9430f861e13d28a1d1430ff5462e2d19038822b04540794875806221d252ac5e5087928ee51d8a55027e2d2251dc145028228ea8c4c03f230f17c42235185879a10428c1c3f103b914ee406907b0a7546061fb81dca2ff0b8c079517d80ca45ee01c8084a2f3018c042512185ce03ca42fc85f1e9d1d76304875ca1b30ab486c511f8b2e077a279c4f3207942160329042a0bb019484a5043807e021280ec5a303c921f61fa905c90f316840ef48779cd2035471a4875890a11aa367c72f0d9e1cb2373c8610dcd21ce2ac85610955192e258864a90e3165c81c486d8afa071a435c55909f1217e7aa823d1e892166864859320c5214615688498c464282423c5a107fe40e2422c5a1207120f631484568f1b05fc3c6483b885621c2419c3c7203920c60f89084905f00e4040482d8c2e2142415c42b224106e60d281b883a7069c0e941d7834e075a102c1e7040906ee0d281ba837b06940de41b5834a06d20dbc1a5036d10fe211843e90530d7482141d9834e07620eac1a703a908960f482248e8b1cc43a247418e621d023a1c7310e851fee236911e8f431fec3d047818ff61e023f3c83d0fcd017641e805c8fdb20f441d476d8fda1db23f0c7ed0fc11da64198768901f20cc407481990be2062408c85f10211efe42f87be8efb217c3be47d790e61f5a3dec8730f791f9643c87e48eeb21e43ba476590f21d9240bc879102d1fa643e87e881cf21f407347d990fa1f6240ec85910d911f6435847c89a721dc269475b90ea1d6a2f5c8490bd516f642385bc902721142de454d906215323f5c82d0a991fa6414854c8fcf20bc2a647e590561532269c81d09a511f6409847c87331fac1cc47858fce0e623c1c7e907311dd63f2839881cf1e0c07347658f0a039a02ec77500b9001e3b280068ec71d8c003475b8eb6001a3b4c769000d1db63b68006a27f06ac89f460f80aa183a874c57d21d10d5e2168356a273119489c423383e208ca10bc1ef042d43660f890d889af1ce426b510b8e6e442a870c05b21c143060d690c08ec310ac3b0505f87de417a432c42b10c9429621590a4a13b01b484e50a38c3a428a812c1ab204903ce0d780f28db71ce436d426383e6098a3a3c7370e8d1d2e39b874a8e9b1cdc3a6422d83e208b20e2c1ab0389071e0d581c6839b06ac0e6421583de0852108c1ef0421084e0f78212888b10ac22246438e76190a22bc42d08ad0bb60fa82ec841f07bc10741df835a077a0f2c1ad03c907760d681dc888f10ac22344438856110a1a6c06d0699454e2cf9152a1571894855512d80da44b28a0c069228142f61fc90bc816b1cdc05a507380e241ca847c42b211d45de26a8516a2eb0534011517380c2064c04350af832642ba8b8c6cf0e3508be03181f1055608ba148c4810ad50a2e145839f0521418e2a984ae8d871a04361453d8a3e418c29e516f8d2a18ca8b6c7130a35447e01a911ea2d704ac00d80aca2d3153c2a984aaa2cf17dc336504f87ea413a8b2c03f010d1e7e3cf8399107a1faa8b1c063226945862a88516867b0cf41dc50a78b36429a841c063010d0d360f8834d2105457e3af880aa2bb1584290515b8b32146a8acc1f1068a189c116423183e208c4117833d054944d60f89134a23f108c2ee911e89e31e642034451884a1142276c4f109d910f6211843ca1df01b40f8834d21dd455e304844ea0d707c48355155818e008a228c50708a141ae1a1906a812302442b551358c4e44d28a9c68f214d45460ca9146a27b144c89e44a5894a15aa855c42d00de145422b48718092111a421c58721551e463898826800b183431e870110d221c443b87ed10861e442de8005029521463598638896321dc42844ad895a156c258514f8bca)) (q (ReplayFast.packedGroup 6 0x30b65fc9313180d15a602b8cd7253e09fc02185690d7647e45f48c4f185a034c61c4c2d848e034c616456999ae0024428856899af335c6038bf1047a2fe2627cc57048e313a669ccd317da2fc411a8bf8996306ac0d88cb08ad3157c2b49309095d336e66d9325180d4c763b5914e9897315c1228c4a9a3b015c5f44ce184fe196266bd31d2659334e66b82410476334a66bcce1046e335a688cd11048a335a676c2471a39336e99f8ced046e336a99fc23f048a334a996cd11047e3382992cbf104722fb298ec247047633b2989c243048e2fb268ecc070482336a660c15d0335238635c88e0997706c40d682ab01a132c614180ac98c717e4142821291c31874989405798c6015c652861d1956016635c931280af015c658823500b1237e0d781b111be23840114c6380ae32c4660824300b332849a18caa80af157c2b2808902f206540c9934500ae07c489a932d0a364c9441e8d1d190632ec6318cb71996016498e53258c3a0df489540578112064c2af856500ae4cfc992905ca68f1c7c28d4057a67e4d140448721032606540bc90431906329465d8c63196e332c02b845b26394d1602f806300ca4d1499fccab267e4d0c65053458abe15a469a84b2a68700f494f53418d7217b48f249898abe159409b85190aae13dc4c48cbaa67f329411c8cc0a67b172432c498998c6262465b529f84fe4a7a4c4c50709c605fc4c451f58bfa47d245fc5f3238120b641684b2913b227405088be889f117c227533b816e12aa984c2ab00d221449845339861613e2991c58f03ad4c262b4855f26711abe2b4855f0d5e4c8c65586bb26120aac99cd09f09514186319906110e94c269918cab0d7206c40d69337198232945f4805f01a20b1c984823919414cde660823f19494cd681a840aa6474c8c35d8caaa13f01c484f53338fe2101a998c7c70fe94c8e99186af8d5e32aa5a7c21b169d4c8e2b4855f095d34d600b80190c2e4c8a691c70b0a2d347668e846d1a69347668e84631a4534d622d8d348bef17dc997c03f088d4cb60d781b1085600fc011532b8ba21972994c3b3075206c40d680d1094e0aea984c03d26114c9e3898352a64b1c8428d53238bda0ebc2b2863f0baa1c8c39086daa6431ab432b531f8bda467431c531d89c61d9a98dc37706314c661a1817720d6145a187c1af0356155c2b2812d061e04aa98bc5f7088d4c5635b93138bda18e2988c73f17354c3e2e4865ca61b187431c530b936a028c5564cd999b2012c01f8bec99b32ff401e8cd8a61306bc0d8821303de1714011512987ba102a3b3c5050ece44a28e2c62900e24712983c30d04214c1605381baa60717dc2fa84f4a603167438981690a354bfe3ee87f2a5fb15cc91e51cb8252472a97dc16102ce008a97cc5870e6206942b987e4a5ef097c15f52f580f2038a979c3f70b3a05a40f052f18ae64b82977c3f702aa0772976c59d02ae077a975c59d02ae0782974c57325c241a42d452e78f0220fa972c07d01c509c62b0855b0a3509b6138838d04d94b8e817903307d64a940eb8661016e12ca8aec59922ba12ca88bc6f7026e445a970c3c7014206ea96fc5870b12293a96ecf9b08de374a96dc70d07f24b662cf874aa5af046418d52d5877e4a1a7b9cdb91ee608fc7a542c18e16166c3a542bd85820e9c15e52d38b32054428d52d1823644fa950c3d125414b3e385910aa59b1c2c8a952cb80d6115a964c67f25894a9e38c92a6a58f046c27b52c587fa1d32961c57d20914b0620490270e814afe1f992aaa57b0c543789206a577189c11652b9812e071295bc4dd01e54ad61f782cea56700ec04252b187de4abe1c2928aa55b15f494252ab87920dfc20d52a980d208aa953c15d06a54a961f5858f0e854a8e2408094a54304640e2529f8bf2084a075c6d701d5421e05b9086a53b1f8c3e0826aa5371f5415052998702106a94bc59f21654a563988bac8fab1eac3ea529384360a6a948c3cd24854a3e1e49216a51b15ec913528b879a106a944c3ef05921072943c25504dd4a162ca85aea5071da42de46538caa194c2ea528187be1d02868c36921a149fe26585b2a35b0fb48d6527d8596022a93dc369081149e63338742a4ef0b8418c44498bee1122440c8810e8149d609084f8a4e715f48128411008202a40858022a4e31f743d3526f8bf6111a936c623045949ae33f83fd057601a415f45ad899616b2934c4d901e5499e11b8f80a4cb0fcc1e59263870a106a930c5f90429497e08c8318a45f0f2c162922ea4bb135428c525b88a6175292cc21b0665495e1659255870a022a929c12106314946333885aa49f15f4926c5930b5d492e2be910ea49315f44fa524780de420242dc85b0e8549162cb903e8f070b6410d87830fa60a72921c3ed06f6106a920c3e907d6289a91fc09703ee0a1a91ec0fb037148ee1d68288a473135427a5237874e0a2291ac547091d48ce0938410a4631f9c442522f87de1072916c3ef057d46162be9184a4571bf43a0522985b21f8a913c5910b5d488e911848aa44b15ec2d7522390321e72816c3ed06e640b2910c047041d487e09b86f706a548762f98210a0cf15f4833521b8422083c2df8009214148662be81caa42f0fb41bc841aa17f029406081d7217e48563be87a8a4270624271803520ca10f2908c5f3241f00f410941c18082) (ReplayFast.packedGroup 6 0x1c5c38a532585764c6415f51a5a0b246941dc531b80864742983c3db260d4c66034912aa627072c208804121e14c2610d8e6aa60f0f6456e530581b238e2969c2e507714b1e06081d6940b28143b68baea27744ec18e52a7a66a42ea94ed035080d477e1e7830123bd49e600d8172a4eb365c771927380c608aa92fc2d11e05494616a8f02a47b0c041dc523b8b460ffc3a74127824e0732919c68b0ba91c5638a85d4988715fc621522b8e1a442a901c70d22a547e62c681d6a3cf0f740eb51cd8fe21dfc3b651bf85a63c0a8dec0c1027e074a8d8c3f7077146be09b819aa337010c8de4c8987a232228c6c1490b1a07528c0c12109f545be1638ef2a29f0dbc20751438baa438c1148350a2770eb4147512f85160a3c12c82d2a1c71c1c38885d4a17f03d416b8318a1530a843e687ee8ce719cc33c85d4a1130b848d8506f87a2104280ec599095d19ee05292f48ceb19d433d85d49aa70f9c85f4d3587d24942421c7311085041e0198106875f11dc1d7405988de0162696c46d228530fe3798c3e9a3b17ec2214d1187d249e2603c57f180d0a0e3028282889f013c2274ced87f24a9a670c4dd25a5336626a92c699af0f4492f4cd3878a48f265dc5f1238100d601a91cc835303bc8c640e78352039a269c42909a51d960d4876488fb109c23e4cb1878e315a61cc58f187130c61f28c3091c3167c4704c97806e479a649c61b24053236237912e94ab00d452a4c898afe48ca63fc5f3042931ee1f8887098e70f340e44c0d8b423032635c04b237d20f6038883c842f012c10b4c5f87d640cc8178c5e98c70fc49754c5f8b1e30e40ea86f7026e146a62ec571097a16a262bc5792609314e2bc84f12609313e2cb85ae9897423c8b38286988710440e5808f20f1310609281cc987f0b84093931a98730fac3a04c318b1648aa616c59507f21d2a60fc3bf080d30562bb92e09823163c819902f03aa0ca43a0476d8af21db2606c3fb019e0792603c1270de613e2600c3d324e52ff609f901497f30fdc170815506ea2fc6386835297db19fc05a4be582d246025f0c363081d2f7e0eb921501c12f6e25785530b552d961e881c896c316340a081d495b7162439887510b52210c41a86612066124405b81d694cb42a43a049758b460ffc3a5495f8a9e1564379927492bb05541fb834e922f19f405a4909879e48ec18b48e18d121c243a348df81821e5c3ce877f20661f343be87f103a6037c203869f064a0a8a463c4c101bd22de3858728914f037c3bb87792066205c91a81d6900f1654276c70b0e8d112602484ed08911ffe34185d48f0f0fcc5bb476d814606ea31dc3fd0cfe1d22309c709227517961ff85a3016a1d2c33b913a8abf0ffc80e4339872e0f6419c840687230f6412a840707320ce6191829a866f0ce41c88336846708cc0f0410789ca0bec08343af8bba466c89742838bb245ba0e8c06101d2063c0b9416f80d64ca2046c01921c501660c3897480af186c98a4025804a32aa026c04318c50096662804d004a238402b8ca1046e329202bc5ed04fe1ae499e8058804b238402b83a90aae0ebc2b28bf102de2f940128be102fe02345fc8cd3069e067411a8325253e0a0c66c84f709c62572046cbe517c205fc5f8855f07520ebc2b287210a360d6460a832f0a1206644af402580ae05bc5f28bf10d720ecc2af83a9075e15941878cd30e42146c1ac8c150c260cbc2848b61004a237c69a8c0d0e9e2d943338adb019a0b0a012c0570e423054012804917fa02343b6416f80ae2fc40e8816f19a60c3e023929e82df015c0d781ad0e4247ac0c88c1517da184c2f283210c762ff4187808d006e00240b785010edb1c8c8d78c108c7706bc0d5804906ee04aa2f2c55f0aca06b4840817100de145a0e8c0570742155c1d7856517c207441418cd317da1c8c18e8c1109f215a6272851f85f62cba141c04b253d074602b8be117fa02340e8872319a64a7c004871d17f22fc40d783a9075e06b41a88c1502ee0c9c30985010ffd0746046805717c200d42118bf103d21ae42f68c110bca147c3fe880310c607443908c150c261b2c8a7884105f618ec6708bec83a3015c1d083af19a60c640d1c27f2439023602b845b26823002026ccc500ae06bc0d68569050607dc2fc929f04fe011c9838009004a0844177804d266e33646038be11822177423691cd09c6200c3c5907b10c645248a78be50d9630541a3816d02ee05e4844404d998a0a0c2fc827f04220bbc2b49307253e012c02384fb004a002402181f700ae157c1d48565189e30b489a88510e9e146c3c381a3009a315c6218c5d18a611dc046912e834732346448c5f192e2424649404d809a14246a98d2d18fe1774013808da0de4522026c1a3035606b402681eb03da231c45388b7122e0f1c0e887312539013602680d31881013602684fb035a2f6c6398c7b18d6307c23b8607225e13848d78423011a201c53281470ed92f6e0698c39187e30c4484c477225e1b2c98e47878abe159428d802519b22f845ed8be517be3054211914909c6039404680510a121e1c484875a85070a0c68e4c2d80d232ea141c05719b630b4141800900d2312c0698cb118710a0e02b8cdb185a06ac65d8c4b01a630e414180b2989f06bc2af8565035a01b41a69318985b0914650456980ae15a46168ced1a21))) (q (q (ReplayFast.packedGroup 6 0x1bcc8f98bc71f3610d45d34675874a0b9433a8fa505764c9439f86271f4d411e5b4836307be2c0c9d1904714ea4b1c06087a920661f4c3f7829b26630e34203504787a2411c772854f255208ac0a981dea3172da41ef8be10fde40cc8178c31179e462c53a858f18724b1c99192a503aa1bdc58180b70cc204dc28e82c7104e0af28c5c157033533b63be8ceca08b166441e463f8c6e1cba2bac63f141e0f042ba879d0efa283c56380a119db2e9c4538bba982340cc3e692c7272629d255ec6f302420c6a46fcc15178d18fe142873d0c7e237c55e90b1199d2af6163939491bf18fc1c18a0f07820a141ef873d16d2237c858840d0fde40bc6188bcf272e29d46088f1291bf18fc1638383267a2da231fc3cf0706283c1e0891f12360a141ef8b0311be0b849c4938f14ea4b1c31f87a491bf2da450783c1050a0f7c9dc8a0f078220c63f8863f8efe15d63b68bba852b01f45d3428597ae41d41c1828505c22f5c58183f919da1c341ed8bcf06a60d440aa821914ea03048fc87a90fa60a8c33084ee850b0a549838bd716d22c0c1428ac7077e18fc5ea857507221fc43e192870c922eea31fcac7077e2f5c9de87ef0aeb0d8c60f4391814a2eea142cb03123e246c5b4811907a24c1c1c1937f17760e4453a80c1157a2f5441886450cae172431f82850de62f1c2ba8097039a153c3a683a5062a09fc9d1822d26910a1608c83d125ae237c1429358906304645dd8b031236247c1c88a7501822af45ea84c116d24c1c1c1918b0de62f1c418809701be15d43bb877d26621a5c81987cd0fea0a840e982a3071a4e02418c3d1039a41142a78830a317247c48d8cd726e60eb4171904505a64e8c054836300463de40348e76957b2da4983836326f1237e5b48cd725ae0e9413f874f25764f02418d37f123e246c5b483ad074e097418a861304e61d3c93693c08723168c1ff92a103c240e4055832b829a43ea14ad30707062f5c5b48a0f16060f049da8ac7014209549db829517aa0b441958121157a2f1c3ce88df0aee1f1c53a826f07fe462c35280b710650cae9838a0f16064ed45638255078206945b48383106229d465680c127660cac1c887a890632da42d183ff10624f069d19348852b2f5c1b18294a77b2c0c563825506564eee48b8a74a76f2b1c12a80a107820e0c20690230fe215dc3bf87c3178e2af413486f3273d4ed65818a0f0782247c48d8b69260e4ef404b93b717aa4eec086811d276a1dfc3f8840d11be4e1453a53bb87064dfc9dd8a7501824ecc3d4877d01b601d40d053bb923e246c05a89750d06184a9dbca0f2776245c9db53bb87824eea9c2c3ff27094ef65b49307141e0f049de93b5277f1dfc3f893b8a77b2c0c50783c1123e246c1c1937f277a4efc53a93bb27654efe05a89750c26097431f9044a77b283c1e0891f123617949db93bba0661fbc9dcc363080d4ede53a8b0323f24b3c5e745e5816a19c42f253b581ea04840dc8577178d4ece06091af03a54ec6130932c914f12ec972464d896219322bac4c10aea229a998c7770efa40cc3e687f503a6103c2068325071a0a6a96ad33125a94de658193a326f21fbc203838d07160a6c3e887dd1e1e0cca195d03301820cac2a481d6a75f4d543b64abd81ea04840dc81b50aee028455e53ad87fe168c418501b8146406a9d5c2d31de549ae163825924d54ea61d3828ea6f34d9c787c6f7221532ce39b8bd6937719f49bc429593761fbc48b8cb30cfa442c78786f70fb2283c5818a7507820a54060832a9377101c60f83c113754e9e1e0876ca747086c58147178e2e038a935c68124d60ff49d19152a74b017c0338198a74744d443d4109904e1472082c43509190006084800102094e8681881d4a43f30e490f81d4a73f07dc18d539d8fe210329cdd07521614e66163825907fa19fc31d93250c4e21ea843d2a5210e4c8a9cbc15718194e566579394999f333c668904ea66f1a3c99b53959956413a9c9c3f712ba055410c829b016e07729c8c56d20914e3e0d683f702aa0d4c9c6d0e327171cec12e83b8a7130f3c10486f1062d0cae0d390330f9a0cac3f152c78b1e4b1a8bac15322e94e1e02f8084a70b43ec8c553838fa60a8a9c0c325080d4dfe10486f10635414e82987a8a6fb0b34362537b829a49a287dc0cb21f54d9e3ec87cd04360d8c9b353798b3e1d328e4c1a12392066a9bbc4d522210a561cb829506654dd61f381d6a2ab03348aa41af835e0b8c82540c985360e5c19d40c38192030a9b9c207023a0c6a9b8ce7725523de28fcc0c107ce47e29b7ce6f25523b929b6c21b1dc94dae3e3879c87231eac3e987ef07214da605b855ea6cf49641cb829aa6cb081c8735363a1ea00248785361879e1954104828ea6bf01b4850535d8b4640fa9adc1110246008a19bc137066d4d662a781cca6af40d40e953558f3210329a9c15518194d4681a840ca69f40d40eb534d80f2368a9a5c3db07ba28aa418c83100d2462a9a4c3631ef1263e1d6839f0766469249dc98f029224ea9a2c3ad073e0c5a061c0c3004503c60f080f102e52d7e4b08b5f028228fa9a0c2e50db54c7698e8a54a67f0c5c18c804704254cf61b18ef2a15b0b9437690aca66f0ff491d8259019e30341a682c2a14f1c2c853532d88fe190a994c6f10e4d0cae14d832b03a51c5e04b81cc8e2b) (ReplayFast.packedGroup 6 0x36473c53cd8a9e154c25953cb97ee33d41238cfea78b35d46b480d51bb14f0e67a8cdf04762fda935c599095137469358dd0a77701e410d8d94a7670ca473a53ab80be021400580d096d72dac56e539ba236432a9c6c661252d1ffe2cf88e10ffe1d329c1c58d07d630c40a493a096d72d9c51f8b6b05bf0f9c16f5379a6f2090411d8ed0a6f3365411a8d92a5734ae411e823b1b414ae677682471b2945be18283b8a2cb1f643cb503182aa40c44ae50d59f2237441208f4c865716840f0832b2071434e1218ed0a0630d4c31390a100d2077275ac06900da399a676c2e10e1a0d42659c6610e991d6e0308172805f00bc5c58381005e2e2c1e7875b07da106a3adc02f1716022c3ad8a7516d20f8c0178b8b079e0b141658b0326b22f544188bd712330fcc20d483181824b1c33393830f51050e12c82b910f602dc330814326451f4616f8bd48f6349b495d87488f5f00340b9475b805e1d6c5c5476580c644aa3adc3f1079e106a335c013015d0b7e33392c7028740c4952402f880600bc335814305be0ddc9d942df88060a14169899700f20ddc9ac82de8287100c017939b08060a144cb836f081e1fbc817866b10620ddc5b4814318622f3c6038bc70a662e9a0a1c4030cd60ddc5b483d9050a265c1b7802f17aa103c3f987950fea1df43f7903300f2247c48d8831079e32cc5eb83fd274606bc0a18bbb09824ae4071466b88060a14017866b2736100c142899706de3c4a0a1c0f50246063406181428cd7265c1b78403275518b638689748bbf13847ec44d180f237d216fcde524e63e1212bc58b1a21050e09b855e805f247c48d8285132e00bc41881ab06de050c4cb8079058e2da48b7813b14ea365c09f8eb5223645ca09dc2c704b204ea0a1c377208d04ee1fd8cec805f2c0c1ed8285132e20c41e7807906de4f0c3d8802f05c230fc1bb8bc702761ddc3dd82570432050c53a8d990b1e03045ef8bbb01b639bc242805f22ca3c120a1c3f7069e05a40a1425786ee093c31585270e5a1c4c5e7413b879e30fc5e3837705c24e241ed891f123606ac81992c714ea0fdc09d8219271a0d4209dc3db20664b1c53a83f70f9a0b841b78079123e246c09d8407071a0a6c05b8be50287149c5e7413b8b421fd43f987bf0f2a09240fb831501ea048c088818d21f604dc0f2402f96060f6c4cb836f0f620994177935916d20b7c203838d071600ba07bc7a901821f4c14d402f932e01e431687bb0492093c3bb891d1232099417780f70fa21f74198813b02862e9c26880bb005e095c071402fa1aa00bc86944d181c2095e25d8bba81ef265c03c862d0f76092412785df0eee247448c83cf04ca0bbc12b829b053a02fc05d873f0cd649645dd87db174e12ec071809721aa00bc09387af178e21043ad84d1027603dc3b2462d8f9a1f6414e873f06650b7e5b49359132e0dbc03c8b0307b6247448c87ef0fea1f343ec877d0f7e095c12782490bbe2e9c31682df053a0e5c19986fb10821ebc86a847301c50b7e31685df123a246439f925917760b7c25d884126f2038a19bd3bb072e0a6c14e80b70e7e0cdc0f253bb86620ccc09b873f03ca02dc15147b1923e1a4c13282ef17ae1d6444487b127760b841fc83770e1a13bc9c493c4a7772c0c9dd899700f24d649e587770f76036c12790d504914eee06093baa7870a144cb836f00f22c0c1ed8831079e103c3f79033205e4f345eb92c714ea4f0c1708c3f07ee0ddc5e38527179e4f3e389816906a54f0e9ac8b6918622f3c04493c2a79b4f2c1bb8f12a79740cc48b91bca79304fc19a53c789760382093c57f024d4f1685690db86a219c486d53c3a76e37429e0c58f2175095e12b866905394ef6004822a980f1354603487390e614629dbd2bb20e608ac036851ca4d736f411c8e1ca08f0b849c4904f0e72411a5a5d2c714e920c6935835b16960f7c50783c11062101a9c0c29b072e0cc2935c285132e0dbc03c80891b312d2e5a5938124d642c41bb9075276742c4169934b91c208b49b9526ba70249ac9a58bd6a6f31ebc86a534ba456245c9a5938106b62c0c5b48a7501824de29c0cbd720ea4ecc96d8285132e4e049d5538fa71e05ca9d9c28524564ecc9dad38106c625829d9c0891b3225de03c807d12ed2d2e5eb9075169549ae9358bd6a747265c53a8b61259a2f3a5a5cb4b237d46f64cb8b0314ea46f45b4539386de265a9c7c2e301d20c529c0c36516d14dce7719359a7462da25a5c28517ae245c4dd910b07f24aec7788b4b0e423cdc11f9349811236aa5a5d10b063e3b0c4dd83f925763bc478983251696022403e8daaa67b1f1c3d4529b826e07528c5c667253541fe50f92c714fd33b6340907e98231bdc61c4675a1f640e22bac4f103690a1614283df1236247c2ba81ab07a2046433a8ac7077e0e441c18ced05c2335c18a86f10dda07dc6088b0307ea450c39d85c92349304612a8c110f8209a2676cb69050a19d4563839107be0d8c60f8ced0fe919d61c1857502324dfc1e881ab123e246c14283df0cea0b849c78cd714ea1bb48238b03258e03043d4877d1776071404b80df09762e9a823c2e1209e0fd439d91428ceb15d4142873d0cea42c45dd867517aa13045b4838306c63e9e2668fe28ceb2da41c1811926fe0f445dd891f1236462c1b1904704b20b1c33a8cd7062a)) (q (ReplayFast.packedGroup 6 0x83418d47278c6a1c9a96ac25f25454b4e0f981f1057546f68aa91bca57b11fc8795275a4e20cc292dc5f90cb1487e37e8744a40f504c3a1513185c21bc43769142865b1cec8984165a05e059433092a482cb1cc41f181a7206640bc991832d016e1f8c12982be82bf05940af80228ceb033c606867500da0ae28dec2bd25ee089c011432d87ca163c61c832d03a91a3639c92d28ceb1a3415f40f781ee0ddc33a51b192ee41fe6d08d950472364a4a6ce371c8608fc6b2464180f22532049c0930c8119d683f802f0cea0b344bb935924e9462e03c8960a0ff0e0407b4e29a78a38a406980d71cad3fe696a8cd69fab04dc9b44675870603da217c5a1085e19d266bc3bf08192ede25784ad08fe496a56ec3f7279d2a6e51f920706291f4658193b317ae1f4453a4a7f8b1e0fac819902f243d28fe18a85fd063128ae37b852081ef03dc0178a2b050a4e4c1668ef2945703dc5c5458185c246c207bc58107a2246407b858107a24fd40178ac7160629d45eb8bd504aa4ecc060918b258d03de2c083d1123203da187c7ab073103de2c08bb719ae265c07b858107a24fd4017841b14560e941f6933f147e16fc10d8367045a3b9207bc58107a2106c53f858107a24fd49d9830f04aa2edc66b83ed01ed29fe2c08bb719ae265c582858f0b020f4403c841b074a0fb418c8add01ea04fc85d836712871e9c3ca818c861f50540178581176e335c4a18a7f07a24fd450f83e701822b2483f87a90f4e1f4c3ee8fd507ce4e7c54d82e107da0c5c18c830f08313f56017858107a24fd45db8cd7128600bc53f8a1f07ce2b2483f87a70fba1ea43e9858f018216041e8941100f24e7c5ef8a9b096a0b8418b933f18d617cc35f8ab70cc2121c24282a31faa08f47fc4cd799ae0e949554bb7a82a16041e893f514ea16041e893f51606502c01792bd132e46f404b8127014a030412a93b3283a0b841f694230f521f4c14d821906a21c4c5d78527176d507612a941ca8474b1c5de541da76603da9cfc13f04360d9c9c051bda76629d45eb92c701824e7a07bca75237a4d6407b5411a766287c56480c120fe4e7e03c8eb4a57b0f4408c92a125560e9495e4eb5a42a036a5a5c3df081928160598e4491bf4dac13745818b02283a19bc3e90f9a1f6419b45818b0200bc0d28b4b08060a141e08b0307b62b1c9b7899704aa4e7c3e68a0505a232b477987e306ca0b5c5b4941d07363ad446f9410940b16040178ac726de2d2c5818255273e1f348198403050a0f6c1e08a0517ae237c14d8219122e29d48de81d307f2508a502c02f158e09549cf9033034a1cc496387e314ea0b5c2d0941d073640e405b8a0519622eeaa12c365080d508e09b93dca843019c0b6539f878e1e5c3e081b5273e09a2a0ec3c7062e0c640fb80f52839507e12a8268a83b503c0da539f81ea4e7a86dc3671cdb01e40c64b4b97160f242c0802f08360e9418b933f0be61cba2c0ca0f169600bca0e858121b60b445818ef311be39b456380a11c7243f402080391d1e365c0c28996a1b7160448b8b4b283a1604581802f11be502c050941f123e265c5c5836516d21bc437682e109de1c341fc90daa83f38ec73790f5001243f246fc0b70182211c53a4581969600bc5638b0311be16041688eb5a1623c0a46fcbd701420f1c50286f311bd28161f482550f2e1e743e6877d0f8e0a6c06d823704d116065eb80b71696507458180c114ea168481c839b074a21e4379858103de003c86183148b031bcc05b802f158e2c0c0608a750b4240e41eb83ab10f206b405083c7140a16043bf87f1081a2e2a2c0c6f3016616042178eb51c8e0a6439f8e3721de3922a0ec2851715325e2418c96a8370fa433382a0a8330fc481c5417898e038a75ac6f10dda19ca5a5cb4b07e2501a5a5c3c912322c0c75a93b328162d2c50780a1132e29d403c80c101b532ce2d0903e8b070f9c81987cd03ae0a842c18cb2940b0f1c60a8a04a82b0fcc4dd5413a03e2212a08cced04320a6aa07d36b04d1502e0178ac6a80b090c7c04eb587924fd475a83ed280d4ece1f383e914ed3ad61e48eb508354dbe56380a1141d4c2635d90109b9337046d682431b913ad6a0583c9074a0c5408e8eb5016e4aa45818b6904364dbc9c393789d6b50145818b69261208ac95d8e6f27663ad25a5c77720662d2c5eb540d84aa1e7aa02d4051605502e01785fd04260c4c01e81a0a813158c2aa84f6a80f0f2420d51f1891247c2a02c0c114e9500e12a87c704d14ae695c8d991dca08fc78554018efa038a393c6270e4d1e663cc840aa7ef13347985267a032038a873d0f50012439a7aac3a703e642b43ff466b807219aa7a2c8270965054e0a988789bb73d147aa92671bb53d169fb823f048a3d129ffc577078203f40dc53fd84723b929fdc05f00c60ae2346c68d22560ae29fcc0d31ba548de91b8418a7ef36bc11c8dbea7eb0fc420d53f38c461a429f8c21b26dd4fbe009822aa7db028c0db53eb8ab64fa60548094a7cf43ec43c534189b61c143769340a7cb194c99685d4a7c7030498453a187d6163c9d092a4a0df155483753e1a13a4c640ee414387d6050a9efc4a70a394f76170834ea7b7135427b53d9843636fa9ebc17f1b054f560f0806720714f4e1e78123015607129e8c081105e00ec0e24e79a1f60772714cd751c52) (ReplayFast.packedGroup 6 0x1984138947696d715fc1e980ab188120c619b808912ee36aa3e8cf030e2f078c169464187e2498a126c24d07960cdc320922f242e0e149fa8f1306be2daa320c24d245e0cdc3e88bd5049a0f2c19b83f108360dec32087171b551906320918b0cce086c79f926d1de11c5e93993591de119d61f88848866f2f54858824d07960cdc2a18675233229d44188b6907de0d7c957899712ee4f043de87a901ea03fc3be8bc7177615fc2608716866f09341e582c5066e0e149fa9243106125560608bde866f09341628b03132e25dc333836d12aa2da4418935905b20fc48758bcf177616742609039066e02dc3bb80e092ab0fa412683cb06f64fd453a858f01822f7c2608bba8f770fa496347938796490a33ac24d0796283c3c9854316d20d7c4aa8b6906be0f2c4cb897701f61ef453a83f10f76096433a47bb81f62da41f2835f05b20f140d2873116064d64333878321d6094c5e7859d066e1e5c3dd81b5247e09223c9ca0f049a0f2c1628b032486199c4188b6926b20fc416c835f08360e144cb80fb21d62f3c2ce81e1066e04dc3c990da92ab0e14779442186be4db2126c24d0842100c928494387ea50f2210c42104991f160fc8ee087234ad420d424d9e7600bc59a824d17aa42c48b583ef25220e4456347bd87ca163c09f877087234abc017899712ee07e44aa83910d4d1dee4cb89770d4d1dc64a181d48d4f1dec13687c50f921ef43b882510d4e4bd23bdc6a10d4a09443bd92f4a2d70f3416791991062150e1f69450849b00bc59a824d005e283c5638b8b26de2da40fc82d906be150c1c28e519c76440c76a4543878a50a2126c54317aa00bc5c5936f06f6490c045839d1ca245ac1268a74a2d7257415592ee9ca3283c4cb80fb06da45aa2a1c02f166a2f541678731005e283c5638b8b160606941e282550cce0fa42a187831ca20dec5b4548d816e51daa45c59918bd52261de83bf1519521e0f18a74981b05a46065455a8aa2cd2039c45500e5521638284db0a2d520e382870f0ca552062bf90f2a8ff10d47e94153a1f6054c01150d78c4a435aa3ec4bb01c551ee3d387dd279151e612a83c30ee946661e69198a7930b641b093c8a8ef133480e54758016006c09854738e261ca279dc65b1e762eec563864917a94bfe16c83d91e9e4bfc199547186ba4a72a18c35d286151be24e8846a8db17e432b546b803a005c06854698e16448aa33c075033151961b08334a4530f849145463878a03eca0e8cd2a8c3167c2ea87150d121d3aa2fc04102551b6636c84dd05d94ed61f593b485ff0b6417f545d8d021b0290fca75231a2f3a831c54f20c543ae1f2921f0dfa051487551718e5a45c4397545b803600340575087a06640bc843545986c20bf290fc58b243d4ebe1e093aea8af1b2424e86c0a8ab0d745b454538e261cb2a28c37b0831513e09780fd1d21513601c80aea8970b9c1a9544987961072a20d4410fdd1c6638c9152a88b40cc81780f7254a02dca225447807206722a1c0a1034a150aa22c6610585510e05a82b1108d039e07c80e68a870bc42a1537d8c36175294dc4b50c8a4df2943c39d06a5150e05083c7034a4b840da854305e70bd417991aba35609a2178c3c305e1315e943936b18ad45ae71d8e91110701048b5439787b2307a15ac1ad0e6e0ffc2d18847016a0b040f093d502e603bc1dc8093856a024a178c7970f3a1f8c3e3839705e209a234fc2270571135e1a482b88547010c63f42958dd6135a126c02f166a2b1c0fc824d110609b2126c3eb0b1e1f043e287c9206640bc3de877103aa04dc14a80e30d4e1a7c12682190545220e0178b35158e07e434b86a50d42220c14a83eb0b1e038ca218777043240cc94d82a29107220c3be829501c5510e071824d0ef71ef43bd5441a06603daa1fc03d042950f6819902f14fe0eb484342a386aa208c37b8bcf0b161d1214fc2a307260a7aa1dc71302ba208c84f851ca8730574a1bc599224550c6a188828a86b17bc37a5433a4b250c697f8406a85f1bbc397542d878a15dc08181b89e9f0f642054e51966a2b1c9b781f91ca2440c7a7508787d6421aa15c03b025546361f1918ca853265c07d941d0369509e30c871aa8471dfc0dc51c38096470aa0ec79b0fae0bf2938c1490b1a0cd493881d4a8270b2440449618fae1e9a4aac95516160db44b0495586ce0d7c4aa4b41a8262c2c1b48b40a8270d7c1b18b10a823003400a8080a8171bbc2ea4f9186be3e42418cb0317ae0fa4581935917ae29d44188bd4a7fb007400780aea7f34ff478546e98086010418a46e5a78244cc65845b78dd216dc3724e779ca24fe473b52338d0a48ca3d7d3270f5e02c29e7c00902594e8e18c8047062d4c9e009800901614c8e2c783eb03a90a1601c917881ef0fac991402f81ee078c0178377274500be07b93a3240603dc9d183f505c24f3c5c58285132e29d41ee802f158e4c9c3f7940786de307a993cbd70b1e2e2c1ee903316c207549938bcea7474f3c5c58285132e29d41ee802f158e0efc07b8b6906ca101c3f7903327824e8c5eb53cf870203dc1f79406a64f04dc99353c582322a6c95053b5881640d49e0496da76a2d041b3896ca7670d9c75b4f459e8a0b0a9cfc65b1e754e4e1ec8406a6d317cc2f7831a90e716644394a6d828a04fc53652f78cc202dc15e420d8246)))) (q (q (q (ReplayFast.packedGroup 6 0x52560f182cc9eab3d54442549394ca16a2a48cb790a5e2e1aa47c3a507360c5aa3dc07d12f5006e00d800d016151ae2448e40a6cb0f3c1449365051951461ef8842895315742b384a890130f244045449897e136626289ec824f0f44093411589b204522c0c1ad0b01510e1e081baa87b17e432e5431a2ce48faa14cd971df608fc7715421897e25ca938c4c524e1502e3228024a3ab13748ea53f98bde17cc18b50efa1de1112440c56f17090cee1f2888106754fc61ed8b08a7b34f644c6852b17854f66298852313214dce4ce936f8a622f2a89dc04b2275314e1e38c52a6db35b470b84891bf143be1e88123008a071275fd0ef0a2d286e1e38ebe8467189c8778232933f028c4cf4931926214d450d534b888e003c2ea411585c60452995c5c72655475617191d4a61f16fc987530587ba103295ad08f2569462e185918aa5eb15cc2b889fea58f4fe476a52b589ee0c4c27a40d1801600240685279897e2dc2938c4bf173149b62cf923b07fe42ac0f0523d82a2066a8c9c5730ade28227c5c77f19613d8625b8a589e930f041df89be9ae735cc7a48e4101a6367a7a4c0d501ae3592738c0651c4f00f404247a38f4607526b9ce711c4e03646b94f47814a02844d34ded807a4e1a6e4c307247936de39b82e1232536c66db8ded1b6208e41228dc89bdb36dc123823d1b9136c66d8823f1e8d36de6db8ded046a09046e44ded9f1608dc6f64db79ec23d2411d8db6a4b3047408690faa2770f3c0228049227548fe77c93051b2d487e033806927b926ce05189b2a36315c4530519189aa43cc2498518a317423c18684faa16715c45bf5093898a2e627aac7ed0b513afe55885351289365625f8ab899b316241ee8c578b521e8c0eb4bcd87b6335c5104aeb898a12fc5754b6787c249625afc5710ade2eca599c561096529de03e93d894e7004c93c4a6da85a44cc8c64133802a002409941d98b1a05240ec49618dd6502a48cc3df07ba29da466c0a70c92315a3deced5243a3c2a1a5c1ad069607923bdd07703410c7e0fc8f5a85fb0dec045427585b203ec17e8275046e1ef217ec2d9078a03ec9e0896105f909d61f5813f04e9024e049919884eb49d49e0424d849a03ac13a83fd07f2238411683fd05a60fe49b9427785b251e213ac0eb049a41d42cf82d3119a1d2a095c159044e0d52075c12b049a0f341f9929901d503be8819221038903ae12683f302560f3420e824d07e641d490f873702560f342cf874b21660b3c48c80eb070a093437b80ef05821c8418f877b04ea3b0c75e86a11d7d03ae0d5919104ee071407583b89313046c0e6477b8ef62d7a4bbc3e328f524ee2bf8cd89233093409583cd1231007ea35801f0ba90d2e1a583b8921f1ec4a10477b94da24ea13ac99516662d9c5398bcd05b20d8487540ef849a1cdc09585a3123e0ffc0f08847035603bc13a83d102324a841c19059011e45d415ac039034109d6095824d12ea0ffc2d182752332078431681370dee41d44bb8b6881df09341ff862d0e6e04ac2d182752332247c0f093d50356262407780e90ef60f4415a83b9038a3d5413c86f106391dee4b683871de509d63bd824d07fe168c09581ab0e6e243c936884703c20f4c13a9059123e43ec641c0ab022e0712487c24d07fe168c0958737121e4f540f0827513130ffc31682c102e509d61e981ab01de03a413a81c492ef2cd45818b8b07b60ef4a18490f8ef649b4126434b8696462a46bc3d928611dee126812b079a4fd41c0809392ea0f349fa83ff0b4607841a393d5108e02d40d5873723160ee40498275038a0b04849412b825609343bd83f907fa4d2a3bdc77b0256093496c88cd849a2334017870d0e420e1c77d817911ae243c771823f1b2e065401e8e8f042a34b42ff8ef4921f093483a915891af3bec8668ed322c609146cb48cd805e093477992db16811dee095877b049a0fcca24475ba8221d6a45cc03d01011ec600d801501a1007e046801f01a104ae126812b035341d4169412b8ef609341f982c5035249c4466827325b207bc1bd83f305820e140b8835b005e1bdc38188b90ffe0f2c1f987b1005e1cdc10585ff0256235a471c59f093242ca46bc97726b23652095d41101020bb409580650772262464148cd849a0fcc96c824d0ef60b141f9927106f61ec41c28721011246c245cc8b911ae2334471890f07ce48fa0d4c24d07e60b043bd82c507961cdc0d689750b4618b49d692710e420e149ea81e102e606a400683b9010209cc8d85271849a1dec1e589189d4b0bdc17a8ea4a4db510c168525187c60d7c91fc2d924e1462e07786d68ef71dec16a802f158e4dbc59a8e3903f2462a90fd2db04990c8e191920c8daf1b5c176518ba2063b4a8b5c2d921d70f8c938477b849a1dec04590dba0ea0b3a3bdc3850ef6100c0178bd505aa3c0c4cb8ac726de0cdc59a477b9716093483a802f059e3c0c045835b166a2f54563936f03f21dea7d3c1e305a13cfe05b92ee9e7717d437a4887910e30c2418c6f324a50bce1e6839085e3056c02f819e837b069417882f303791a9e060835f27e109361268bd6866f07e403c836d0d4d09360178b35066e093441887d117aa2e2c1ef83bd081a1fbc819902f1e7e2da453a8f3b243d3cfe5dd836909820df47d34f3b8b1e075461c80f7254a310609b86f7016e) (ReplayFast.packedGroup 6 0x8dc014834d1f1e14f47c349959d8a138476348e38bae2c7c4ca836311c62d324cacfe91fb23d9c2ef80370b6e1dac21e48e38dee1c4c38682e1174a238c5d693890b160dbc1ef90512581238e18d82e112f62e945d680f527124b5c55e858b1e9227d45d192810aee508c43f4867a6aa405a3f0c2e12711177e2ef8fe88a1f3d5494044199fca3f5c22d846f09123f746f9917d1cc10be67e88e0085e7379c2708df2823f1c7439086370be203ac5c7811f175617cc1798bc90a4a2f443898b6d06c62efc21a8f0485e72af459b94cd06d22f542948bd11e261c2c096c75517b1047e5d589990a6a14b42998bd517a248e45e440eb8be218dc2f987210e3a03ac5d5807d023e02244cc82f31b8a14d4296853317aa2f440968bc885e70db41b38b3723462db208fc6370e3a03ac5d587210be617c408f82f917a21c4c5b6835f29a22cda08fc6370e3a17b40758bab0c321c842f985f100fa0be45e8871305e6047c413912b00c6371208fcf8f1b823e1c270845b17923e2427d811f23650be6294852517aa53345e442f3975601f45b6821b160e0fbc9578a13299e2b2c05082f3016635aa179d4d1166e284c7a58acb03f20284726412d8a1e15ec27a40eb81d618ac30c871d0e42170c2e085f30c6e17b42f8841900fa04b492a94cd29a60be42b4819f0336439c1798f628ad342ac6e2818f0fc2147c7eb85691d4d147e22d8fdd1d52138428f47e19eba116c7af42f9a9a6533492a807d06e2439c16783ef25163d8c0cd834d2156063c3f0823510ce116c7b78e9f09c20be2433cf6b1d3a139417cc2f9165d1f86774845b1dcd1a9e7ca845b1f250dc60cf90ab069a36cc11a8dc285ef37d46f786971be104b6315871d0e4217cc31b85ed0be2022420c84c700fa0bdc0968df51bd637bc6e28697093237c217bcdbd1b723b6c6d98697093236ea096c0eb0b2618ac30c871d0e4217cc31b85ed0be202242e1841900fa131c3538403046a0bdc3898371069a4c649db8827225652d41f7925d002600540048b33251602bc09682ad1ad24da491b8ddd1d4a099c5474371898e01f43f08dc685ef08d4263807d0e36373c19082f711c60dc43f0c9951b86435434b84991b990dc61a6883d06e237dc6c581830a0e26421b8c45b09c236342db818310ce1f841b848e39bf2371c22d883d1c0d1a9e38686a7011241d447192bb1c1e3b6a6f4cdd508b6375a471c8e320ea36cc95d8dc3046a37166f3845b1bd1370e6e2845b1b851a9e1f9925524c60f2c86d40eb81d618dc390907081d71c842f986370bda18ac38e8419098e03ac35394e129c6133478454e581ea13eaa71c52f0a522f2c5e98abd0e262ce41af8b6ea9c314d44ce500b899a3b6a353c71d0e4217cc2f6862b0c6e10640758751098e18dc9fb44198d4e48dc20c8ab1163e07e47ab864917311ef65d3875117591a9ea698b1f0d4e02244bd807906da3662353d4d3163e1ef455883cb058a4fd49218aef14b21a9c5a647bda9a62c7c13281f9059e0fbc95789f501421ef47a58e348f7b534c58f81f904ca067c1a693790f7936d61338a8a9b6736cc22d8db49fa342ac0cf4f69a0163812707cdc7046a37aa700c46f08ca3f441208f689b9f38046e7845b107a383a4bcc07900fa25e28d1c2e12345537e2b0855309e9533e1629236a9634fd404583cb059d439e04482c50796498c1f994cf0aa615f487351cf8af6473c27a4f8d898a12fc5cb4f6382664aca7a5d4b122f510661e4948f083126564ca8db91bde08d46e54995932a090411d8f4a932b3d8c11b8f8c9317262c4ca852f12f153761208f56a9b73dc47ca82351fbd53669c384b2a927161ca49500b9eda09047ec47b58f6a10fa7f1cedb20160bdc7f150e7a4aa164c16783cb24c60e9c1f983f1051e1a44873917d0965535e3c8883c8a7b138429e53cf802a4f3aa6ad17b034148de1e59236a99f0fb4a6754d38792523c20d54d1a91e4aaa91cc57b247153362bd94cca0e3022c1f9907121b5533e913871aa99b13d42ac85ae9ee33dc422d8f6c892f0e7c1cd84930936125c7a282c30e2620f2a65c57d039953262bd9036a98f334c8998b60a8835104207525385c20dd492954c5878a06e2a5fc0692135528ea5184ac99db0ddc67653ed8af24fb29d8c3c1297d07661f181d8a6f70f349fa52fd821e4dea61fc3d1187d313e2bd8c4ea5c70f1497e52d5818e4b52343c68727610e861d980250c8a0e841464adb87d62b6a3c1c3e10f05457e2c792e2a0df01548af478d88461e326e4c1ab061641bc6e4496b8a4629724b3c96b16e614c44b3496b8a6a14bc4b554c387ca2b5aa5dc3c129752b861ef83db07b22b82a60cb770a6a25ba8a2c15d228952fe1e38aa8a97b52f45d28523174552f6294852f17852af61c18abca9771e640dd51d5821a47527bfcdd9046e3dfa538c5870b12161453854b987ba2d8287cc06d21f14dd60609374a96f15742b384aea96b166428c4b338ab22ccaa59c06f08ad52c6009800901591e8e3d185a8a95f18a42ea54ad95fa148c58054ab970a148c5c454a994de148c53454a7928e14d455954a594b22e945d693831699528e80e8456a9430d3428b512585064494227549f8de2527a89dd13b0889527e1048600a7cb175412e93e4a93b161c85b549b878242daa4cc5bf08ad525e2b0855309f1)) (q (ReplayFast.packedGroup 6 0x22434380d118c60b3215ccfc508d23eca075c0eb1ffe11a47f841d1810e186431c86bd03a2535c17c41d18352074401e82b885f33f0422d8fb28573021c30c86390d7a04347c282351eb507460438619057218e20d4c0870c3218e40e881a905160ae635e82b908de3eca17bc46f1fe10ae604386190c721af46f2428b851638142348e18851711d42378ff6844308d46de41fb88b6119470241d18352074422d8f2081d7112c23080ea83a306a4043861923663fc423480eb23823f020d4c087088d047e13e931a821b1c8478940eb9fee116c7ff40878052047c07585f10bda17cc390810d010e06a424b865121560bdc03f819f12dd06a6043810d005203ac2f885f30e421c740e8896f298214cc0d441d185f20dc2043c10d010e074401480eb0be218dc2f9871d01120b4c16a825903f62e2ca66866b170a2c4c292835f17121c4c5a141fb8a5e14a45c28b89157a1c4c589835f16850746075863705aa03ac5bf8029023e03ac2f885ed0c6e17cc390871d083207ec16984cd04b253343358b851626074421a82fb1d4e493c7b141fb897210147e98b8508b613ec7ed803b2365021e014811f0be217b43908333021a00a407585f10bda17cc390871d010e2aa44848b1306be2d0c3898b890a4a14a40d4cb85299a2e2a043c5f30be200a4075810d035207ec0438b1303f20d7c7a88b4308b61c4c82e8f5283f717c42f9871d1b5e08840fd41a9848211bc7a840878e421c742f9948f268a0c6c0868029023e03ac2f885ed007606a40438abd170a2dfc32484351f6106a602f806500c2018c15c93dd15ce2d0c10d8f7d08b63dea086c029023e17c42f685f30e4204340d4828b06660da41b1836f151e2a744a28abd0e262b042928ac486673ea47cd8fa306661a5c22d8fa509323e72145c1a9005217c42f685f30e420a2c20492dd1f3645f422d8f9c881317b40d4871d0be61c84484810d023e00a42f885d706d20d8c1b78b0d0e261c3459886e10ea63d6c7e68fb30482138422d85c30a52379429e87b286673ea47d186a51f3d06a60868029023e03ac2f886370be6175c390871d05aa06a4204843f0666125e2638fd308de37aa199c36906c6125c8e784d106661d4c370870d0e1614945b144d1965e1f845ae443f8eae14bc21f4497966a1f845b44409835200a408f85f10c6e17cc390871d081213449b484fb165e0da424b44d1807646cc2d9851f0eae093224bc4c71db63f8417d8eaa881318dc01481a90a5e16cc1264405897251fa0d4c71d0e4217cc31b85ed0be203ac08f802905aa13440d482d3092e10142ef840906d20d8c11a8569007645e4353456980521c849b48b0d0e261494598440584b2137c08f80290be218dc2f987210e3a1d4c3ab824d080a19ac927808900ea3d8c2b4819a8cd702242f685f30e421c7418d83cf25ae0474147866b0109101683a86e0835312d41998753035219441b4836306de1014370870d12c62c3418d9345079e4b5c07a828f13be025c2bb81b90f3a01f4a0043338bbe1024120833283531d4c0d490ab0dc20bdc03f819f13391b861b4836316721f845b744d18e3a1c842f985ed0be2047c014810d0bae134421f87530dc2200483a8bcb105201f417b482986d20dbc4ce8abd16710bde24c82f69003427c3b5d3791daa3b9411b8d988dc31d4c328836f0dc24de41a692bb033e1c344ce46e180fa36cc11a8dc3055a1b8422d8dfd0d2e37fa370ce0b0d2e3832328ce011b89134638e87210c6e17c4075811f0052134416a82d3092e0934a66851f0ea641d45e5451f8be217cc7b8851f007645e4a6d86a708b608d47ec451f8be617c47b8936909f62cbc1b4851f1fb1125e12c85ed0be645f424c8497051d170e01b82048a7b41ec43185370b6e140482e900289a31694266443f9ed211bc6de8df51c4600dc1b485b721be0812086c11f005203ac2f885ed0c6e17cc132810d09a20b540fdc029023e17c42f685f30bae1c8438e81fb1f623e8ca6e845b046a37747dc8f830f2241720fdc1fb03f21924133853d25ba09046ea8de1087e1dac2db453d8a7a3e6c7298235007245e47bd453d88b610fc40188630b6e3ef48be8e5a89a30b547ad8f571ea21a5c352845b1eb23b6c24c8f5288133db42708f7686673da42708e22821b1c7431b85f101d6043477a84e11dfd08866ea84e11bc107f61338da2821b099416a402981d62ddc38e87210be617c408f810d00520da40fe8f670ea60cca0fec71d0e42175c2f986370bda17c408f810d044200a41b483330ea607f2199cb4d0e1a2eb20fec1fd0be21c8438e8fe91fb214f40bc808909a108861b485a50eae3fa47ec8fe71ece177c01b81f9087a2004401885310c61b842dd8651097a13347f140298c321c7439085f30be2047c0868369077a175c37b83d905b200a43ab84091fd23f647b387ef0bbe00dc17d87d9087a3ac441483330ffa088411b90cf1bea114401d91b31fbd00a62e1832106d22e9c014871b175a1d4c2ef9239174500a65d383690e164a145d3857b24922e8c08180291d4e13847574029974e15ec5d181d1174a16541908527005204dc0a48a5907fe0782086c5c70b8a238c3a98757175a1c345a68b1f06c61c2c386831b174e2e94a668ba30a4e25ec086811d03a200a40a4938514b107467b284e11eb900a64ca81d105e6) (ReplayFast.packedGroup 6 0xebc34986a10d2a0ab46ae405ba7962fec29e823f105a339402d8d19075e1a4c34a82ad1a2d016e27f85fd23fa466ca048c6900b630ba01ac6090ca2000c27f835b048e08f49e58bff17e6200401a85fd23fa466ca048be317ba016e2718489172900d65ff835b182613844be8be7069a1caa001c65109fe00f401a85fd23fa107c1098cc300b617740018c69047a3194633853d21b209f463b8c7918420a0c01891f080b713fc3288035083e330c3048d0b0dc208f46738cf721b234a4141884b219e1144645834d089a34ba001c4ff0ca200d420f8cc30c1217743fd906d109a18cc0018d1b0d42177c67a400389fe194401e803523b60bbc66187fb0ffa433c401878b031221bc0019156806b194466185630aaa13d401e84ff0c12135c02d8d2b006a114464a917300b613fc30485630aaa13d426b8d2b006a114464a803d1a3208f46798d05069a14f486c8d59210608546ad403589fe202c407906d109e00d463e89091a3208f46798d050a7a43646ac82831ab5016e2b1855509ea112c2ae84b1065e016c09b85070a3210142ed8cf709c22f0a2edc4ff09ae1824228880f109e18cc406907b101641b428385630aaa13d429e89090bb61a84693919518ed101627f860908a2203c42785630896157409b85190e720eac39b83b1069e1c6c30f8405047a345c67a82830bbf14f468a440599ca339c270897c80b712c42b1855509ea016c653823d1969016e01e84ff080a177c642805b121231843ae87fa8bbf00f48b94405a2e6322a197c4b10ac6155427a832f080a13842728c8b18da1ecc0c985de880b12c4197855d0896158c28b855509ea00f432884ff0e561ed48b98c98865f158c304855509ea13fc228880d103a0cbc270860e865f34bc67386cb065e1012258c4d70c12158c2aa84f509fe26542588451101a207430784e109ca34bc63686cb080a0c8419487651a1616fc429460f8a0e157422585630a2e13fc5ce44b18aba112c2b1855509ea135c4ca8517007a13fc258917319321f8464544b18ac6155427a84d7132a1944395421589ae00f427f83a307620a0c34a860f0c7a21342588b4f031e0c6410a820f0b7e099413e822f0c9e30742448c54969f0eac1d88353188a0aac93949958c1213fc313834d132a114464390d9045e32443078c44932b158c225855d069a14648b1860909fe203c4278633132a306c37084e1169d1b863708d269837182434a8c1b09c234a486c8cf6983725f465a4995869a2654643869521b232425a7c50717852656643853d191d25f60c191b892f31ad4156494989ae18248934909807a0c2c0ca94110261238e27f86328d631ac460947b38f66339a156c73b0e6e0ab49f948019002302a2edcd5f1a62176c6404853808e47a2416cd15048e302a414c53d198d1ac611f8cf2889f32343fe90cf089d194632885f3089613fc2b3855d03de147c35888290a7a1af445f80290b9a12cc1d183ab0e6e20b4067873707560e8c416844b0aba158c03c897b0a2e214c5d68bab11c61a5c39f8f3891c71cdca5248538e761ce41d583b106fa450a416c2d324c625e4416866700f225f2416c079129120a62f9851f09fe0ed41d588290052428c15d8aef00ea1cdc41680792786337c4be837d169d20b6683873f1a1120a631a85f309fe1cec39c81ef11fa1752358c5f30a3e3322328c6b10ca2200629e8bf68ca31ac43288c0a8d6317cc22585670aba147c6f684b28ca32ffc2f0865118262ffc2f9873b0e7215542b181ef0d62305c30c85d509ea138448646b18be613fc35847e189c21ed62828b9c8d631cdc60d8bad0a3e1cfc607465197fe13fc8fe8be30e461c745fd8c170a0a484a27fc4ff0ca232f42328bea8a3f185c90444ff8ca200f428f8c7f23861ac427f8d368f6708f4685451f9c4e017c2ae80190ca21cec2b3873903de1ac428f8d370be61ecc2ea451f9c4e19440318ce9047a147a358c4630d61147e32885550ac613fc28f91f3083e4ce2358c6b11986389c02f86510ace15742f9882c8d63389c02f855d0ca2159c3588cc30f67185c25946b19c4e006439d873903de17542f98cfe8ca3194473886b08ca311dc2358651211e3492370c53d19ed1ac6328908f17fd194632884710cd51a9e687823d19d519ae7388bea8ca3330c235c1ef0be6170a015c02b08d5190e39d8739085a52ba226c5050899177e02391f68bb7117452a45c38e761ce4216937c8ad3010c13e90f08a7b1aec29e443b891210ea29ec73b04fe496a28fc4631a19144e387851689ff118c2368d1e89af17742ed8d2a89a3018c71344978bf6532221fc755250110661c0941288130f340e244058a0a184438043718616440a199d07f048a08fc768431b907a124c87942f9875a135a17bc3cb0596107215cc66710850a2e1ee8589216d00a601486190c7108861ff92aa840b0fcc3a541fb8b2e0fc40f041d18bd21ed2019c0330bce08120d4c4fb09aa043427a854f24b90436030803b09fd03ae0fd82f71c250346043871d0c3218e40d480110012003c0688049007e03aca6b90a12256074487186b70d6209843219497214903ae08681a901a200fc390804b01d507460e8846508ea3ffa0e8ce1908c2384a075d0d504760882068c1a9001e004404386190c72074414580eb20ba1c14289867327ca2edc2ea82b90d72))) (q (q (ReplayFast.packedGroup 6 0x3394158805480b3082c2358003006a12d42b38059089a353c11f8cf1213e18a403888510556528a02cc20b08d6000c0f78cff1a0208fc2fc864319bd000e01a84b5000613fc0f780590be611ac68f82131a72120c254873b0e72185c47a85d48427000c2358d1f0be600d427f873b0e721cdc0f7804d051a30d469d84851a8223d42ea8619262234fa02cc003197a01641098215198e10b439d873903de17e422685d50c42340a10ac2151a4e113467b421589fe181401a869d0bba18cc426906d10ea331c026844d1855084e02c8d4f089a33fa02cce7100b1016e42882ab296d015667985550ac613d402a405980b210b401a84ff0e761ce40f78c09181e2ffc2ec86a30c42120c2ea85fd1826016c5ee8213231e2134430864b0b762fdc13e910305de1b8a109cc090c16181c5f98c1700e2214489a93ca80b71a8c2ec887520da2134319860b17e601c44288bf680b300d427f8e7118122ffc3028bf700b62f7402c887480b700d433084b50ad252da02cd06d109a463a01ac003006a085402c821300b634da109c5f308d6300c28f82131a75016610a803500b2000c27f873b0e7215542b181ef055a347c69b84230bc217cc18491eb056231bc27e8d3d14aa139c3fe832f121a1752197c6030c2e186430e8d3b1a7e33a431e86cb03d22102184c003061222fc67c43099a1a187411d8ce8855b11ac6618215842a00d40018cbd0932332210ac0350416085433582471969085610582150c0a016434a863d0bb213fc156884d109641b442a8caf05620c241b88bff182600c452a8bdd065e2f8a184c309213d0dc6158906d00b2176427f823f19ce33cc0188a55184e3194197c27d06e10ac639c8404855b01642ec88e2842b39c4109c03d0cc2159c2ae94d88417000c65e405b9ce2302202cc829195d00d601a8d45089a33ea01ac03504ca34840018d3308d6350c2ee84ff065e016468780031a6611ac02d8d4280b3000c699846b1a8600d41328d2109fe016467580710416351c4288cfa841717741584059800634cc02c8d49006a3484109820b055a0852197cd47056318f434a82830c9a2132156c46b1a8608fc6028065032a020210ac213041611ac6a1842d09fe0ed42b383b10ac607bc6388a5520da21341418d47047e33ec60284a704fa019404a91732341084e2358d430c1607a42ee8423085a13fc39d85670e720edc2ae855503de435c42985d51a9631c431086cb14aa40ac6a34059800634cc2358d430e7207bc2fe91fd0c860ebc353403589fe00d461b80591a8a34842448b9880b7091c11e8cfb180a436467540598e7650f202ac4e1176500d60018d3308d6350c69084ff009a010c8818d4504260bbc2fe8d49006a0c2c63880550d42353201ac0031a6611ac01a8d4280ab177452a931d20da16e48cf40358086084c88183a30762343c51f8247180a33ec02d82148007016401a8003089613fc39d85670e72157439b81ef096201542f986170baa00448e8828d055a1a4425582b70562033c68083ab0e6e120c4838903116a1a940a142ad855a120c47a42ad8d663402146c73b2641015601a82ad0906121402a8d4f009a30ea02ac055096200d415684850c1d01562588035055a120c242828d0d2613fc2268d4f187a466c2b485fd18b6252402a428d8006112c2b3855d051a353c61e84d70c1d0ab6258803500060cbc21d8cff051a353c2f084ff055a33bc22785690a7a30ea21dc32f09fe2e5c258832f195e0ab4001828d0896159c2ae86a319e208fc6058ded09550cbe258800308760cbc026844d1876177c2ed8c1c8c1f000c22585670aba12ac2edc2b71856337c021823f270e2fda197c43b0962000c22585670aba1b2419785db0bbe183c2b48c27047e37b45ee460f876a0eac6268c1d047a09f462891031b9202ca2efc44b0ace157499d45db8896159c2ae8c3b09af010c13e90f1095510ee34984b1006a000c22584ff0ace157426b832f0876353c67785e10a7b44dc018443b806a13fc21d44d7806a1a4c27f844d19fe10ee30485dd20c10a3639d946c806b000c225873b087634942f9828d006a349a146c43b1a4a000c690844b0e76159c2ae8737051a1a4c34c8d2919ee185c34882b109550a3614684b18896000c254428d8c8a10ec69285f30006348439d83b50e720e8c0f786170baa004410984b118660a3424386b3120512c621d8d250be6466c67b444f8896159c87b443b8006348427f86090876315402a880f109e33dc226918f1a4d113639d85f904fe197221dc003089637b45ff823f19ce0adc254405580aa455a197c2b70955085613e910480b704640594059800632fa018c031087500d632b86ad0951000e32884ff0e72000c01a8d251812013c02d85fd23fa502463a86f500b2061c271830d033a1d9c6898d5504760d34677405b8ca200d469284ff0aaa158c27a832f1aa100d6304800309fe00d45ff823f19ce33dc4bc853d1a52349c141884b219e44e42288d2f069a322a01ac0350c121944001873900b60854202c5fd23fa0ebe18694090de9085627f85550ac613d410a853d075d08562b1855509ea13fc10a83af865e341210ac609000608546ac844f181508562b1855509ea000c10a86b109fe0cba10ac5630aaa13d427f8979042a304c197c4e11745085630484ff042a44946ad42158c12) (ReplayFast.packedGroup 6 0x1ae471f8e3d1c8201547224415801e007405841fd9cd2099c73940818d4a31d446485d10b8e07c40f780811daa4b1c1338f0d0d721962040c1f103de02041bc82d5082a07f406c85c50d7a1aec1998f3304ce3b722e2c1f103de17147754415801e005c0424081814a003c00b8081111e0fb420a889300f22fac5f49058911f003c00b808105aa07f403e8079111d07f60f881ef20fe364c35c81fc98f30fb463bc41520b131d60f88ee303de3b4c0078017046e02146cb46a5801e005c0f781f10d4931c616c946498df0d748b54c6d86d2101a634c0a501462702633c06700de45a2632c0e125ce16a2057c013001202ba630d33503a9316e27e908f15790c661708375063131662bc80a32975315691286f498a30f749a89374983b16543858c0f250a16cc2a88c1c989b15c425f828a988b0fec6024c438d1e1242619c3cd0afa48646198410987b168461dd03927aa240a61bc4dd02c2146a61ac5930a3a146c24c85510b5530ce0fd8c0118f530be2c4937491bf028446f92f0985b1d5422c4c2b84b202a406392a2984f211c24e80b498430e0c0cd4c1d8932145a60dc5950409305e81990149827025c8124c0f8b361d1a602c59710e200440f046898d121a0c2ea4c038b3e42e2600c08f008200425fdd0390736072a47ac5c906ee0b842e585bf11e917a63868c2c806b17a4271803481af3cbc73a80d71b512fc606d901903752f9e2c8917690d721ac9124011802240ea5f1c01126952f7600893e4976f004492c477b80221dea5cec01126b52586008896082bf00440af41538022054a5cbc01122e92d3e0089460932b0044a41498f80224f9a4bec011237925e6008913092ab0044919494980222eda339c0110ce51ffe00887fe924f004473c432b80220caa48fc01122a9245600890fa81870044061490d80224692484c011131d179600885e4920f0044823471580221c52481c0111885184e008861291fb004460046538022194a47ac011228523ce00890e291d3004497d48e3802241da46dc01120f1234e00890e48bab00442ea40238022008a276c59b09d923361bb8824916b011c8e34897807e111243ad1a706a608aa437c35d1e9d21865948a8f0c922cda42fc365276914ee30e8764809f013c232853a8dd3000c651469f87ba0f042b993550375183e1b5860e8743132485b41af80220fd412c82e1209e06bc0d883a10dd2008c90f869e90ab114c8ae484b875a0e7c18a48418c3220b60438638905307e4136480d9d6e36640bd8e909003003488c47e186d2103a3dac37523b100de0f385e9006e4a0a3d9c3bd24f511661de87b2887f40cc817901508b210fa3d9c36b08151e8e2ca8746867b0f0419e42b98ea20ae23aec7510eb91b861f686e08ecf0dcc412475d87d20ae23a4c3f105ed1b8e2c3844c8dc30dcc8f146c9870204c2358c3eb16c11a9e6e88237048a3e62235c46b1dc119ae42f866b046a5012352c08526f10e461c8808a8d3b0fcc3a44699879a46b2321c3b50c851a467bf8eda8cd73de411c8fa08cbb1d54a284485a53a52e2241c4850906391232bc3dd19ad19461ed840c8c9f0f2c326c2c52295192e78b946b1e59190e00182888c430f1c466461fa0a6075a20bc3cd082d183ea5c90352251181e2b983c10515177e1f992ae8bb713247c645d787fe0b022e6c5731065171611b8eda8b770f9ca63436786ce07e416c94628b730f9c4aa453d83f236b227fc3f702aa478a27ec6f3230113e61ed840689570f2425544d787fe4baa258c2e107f22fc222fc45f1b4112ae170837306310d3e170837307da0d3a254c3f1253111ae6d582371de1116609b86f70a39113e1fc8cec889b12fc2d4443d8b0e10fa21dc6491c8910b624e85b2885702146d844198dea1cba008c01111f910161f8920086e30dfc40442b18b2e03ae2be85ae8033153c208401180220064042842b085a03ac1b885cd0b8a18e4075846f08ca10ac216837105621af47d5437188ca11dc2378fec81d7101448f842d085603ac20c88f30eaa249c2948370883310642e6842d003210ac2948535122a225c8a28385225623a46e28dc306be086c46d83af11a5074601b81d08863167c102437186e2245220cc5c50b9a10b4218845b083110c6215842d0b9a17146fb84630c7237ea1b8c59b06e11016202845b08ca10ac2318dfb0b8a173431c84cb0561101615884cb085610b42e685c5080a37dc20cc46d0c723822202c42b085a17342e2847708de18e47f643b18b120f8c3d142b1856210b421583b11bee11846fc43b188d2116c70342b188de0ac21d7c3c908310cbe1ee832e86e310b42188d22868b028c91143418792107219ec3df08150cbe1b7840a8613121c78d42b1885a10ac23a84651fd50ab61a0833c851b018c8a84215879a4a22018c5e10061084e1098ebb0a123ca2109c5070a0a3b02105c05b1d26138474b405b89ca138c78e405989ee49bc27c405588b244dc64b4035806e10f2001d08f000500ae1098cc2800700d425a820b00aa427c038805b041611ac67f81ef0416015432185d7104e0164235800300ea00d427f86a3197200ac836884d27960d1468386070c650156001820b08d6015467f8213847e329a02ac055041611ac001803501ae036462c8569187501560018055047e339a02ac03500b2000c241823f048e)) (q (ReplayFast.packedGroup 6 0x222013c0d7004e3b7a01ac0691dde035c76f8035046a3c4201ac04d01ae3b7c0258f1f006a200c43184e30e463d0417d85b681af01a477780011b52035c794861517de0bbc026804b1e3e041c0308ec104261474228880b0f12452474c91eb1e220d541928b48820f00047138da881af2fbc90885f303de417430d863926822f72026c0011b52012c78f845b1e5201347388ede809b00046d4804b1e3e116c79484691e5e45f4724861b262a3ce424482671e0247048d985ef00763d041058e9905f60742013cf1100d208d4777400180963c7c2378f0100d23bbc0838f11000247ac11b8ede800301a4777804b1e3e000479c85e11d32009c3fe90cf046e3b7c08f8e4901a639d406c80d71e5d00060838f1100d23bbc0258f1f046e3b7c78091eb009a1ae40d1827f1d323924177830d09c6061c7a084fb14aa200c3c58001014225041bf82d4820f01a467740d789364384794406981ae36a417a8edf05060bd476f818501ae36a40348e99225a0aa43918ec110063d04072878b020d0bd678080d71b52450467c428384823c420c2c0d71b5201a474c818502f63c448968ec081af01a474c861d199633dc3b28edf050a392468a8e7501ae035479740d780963c7c98a8f390912099c780804b1e3e02248e0837d0bde3c447a082f509ce0742034c0d71b5201a4280883d0c3a084c896828326bd035e034850120ba0434109406980d2035c0258f1f225a3b04154880320f61c8c7a0846f0302138429c42a980963c7c3918c8d1e81035e1468da880d301a415480d700d236a4788861d04823b7c45f8f0085070a0c78842a980d236a478894bf0507332c66682411dbe3c0402391d118fe0aa4182904a80d300ec8bc404b809636a48c482831e69012e02582831e6a17dc76f91eb1e22332c11d8eef116a01a467c8f008bef0a0c79a8075046e3c04777914119750a0e02582831e22107c76f8245047236a41468eee883f17fc4294283848e08f46d48d131ddd01c630480711e51012e20f8f3519960a0c6d4804b1e5217dc76f8cff047e3bba2fbc41f1e6a0a0c1228da880e3182c3028eef1e7a01c4428404b850636a420f8f350096091c788404b883e3cd43048e99050636a423b8f011996091476f804b23ea3d0427291bb047e3b04777806d19d90a0e68b8edf210a3ca420f8f351a363c041218f111a3e203c42782391dde436479e82830bee3ce268fc41f1e6a182401f845122e63b0268dc03f083e3cd423191b31e51345e20f8f351a2e118c68d4d179a2e346e7388f289a2f107c79a86090bfe3c048cd8e49007e3a649c384d1010a39d4777806103d241bc7604d13807e45e2677c23b1ddd107e20f91891b51107e20f8e7523de33ba65dc61d1976035a67cce75023e33be0698e48883f107c004805f00d236a47778d1319de3b7a20fcccb1a2e3b7c67c8eef0096107c6d48cef9e02474463f811f1c92332c11d8f1101b233bc8468f2e9a331bcc3944d179a263bbc68ad1411e01344e20f82371b51107e02f90428617182411c823d1dbe3c4401e9343083e45cc79c8f411d82138422891b9101605fc8368e9900620c2c724827d236d1c1e38382e906a5343e043942e81a31ca4068872e9a1b0b1c82b4d0b801a00240b9414b81ca0ca40be814a9a131d544b74d078e2650e2682c4ef06fa1c34338867712c21ca2681c3c10fde1fc4819877f202a05fc0dc4cf5877a33d24bec3f512f925e61bb89789a030f849b3449f8ab6127a307c3bd0c1d33fe00191c4916b000c45a44a9879212a217cc3a505f133ee2c48d5299f3000c8f6459b86fa166a61bc59d186d1d9e1f6876689630ddc258403385f600ca484c3a7121133de00191d297df17cca1f46438746190a217c00317dd06f61e381bc81e34f54078438b835a10ba064c3e101910ce61c5833899eb0d7497f497da5a625f23d7ca730f5d25e61fa8978929316644a44cf387b63fe2678c86522752f763398bdc91af0ef446b4b4f87f22d3a677c00323bd229e05288a6920f0ddc4834ced80064782675cc8921dd20c61c1883099d30f8c9e44ce786fa514a484c3b5121133961f982c099bf2af463584fc9993115c2564cc787ba51c48c64cc387820f742c48607081a03549a748c183de003c00e80ad1c6a07c471b8017046e02146b248678782219a24fc561093e145a44fc89f01422302462c3df118932fe3bf883718b932f61e2876c918b1d54a4e45c5918a171265cc4c120364e9a65ad0c902ae4bb424d851c995f104c73742b989920ae2651c3bd189932666178c978182414a64ac37d28753246385815721824f7c91d48c58142028c4624c8f816a10b44234c8b8b2a4b225f9c23917e5321e07b92f72549248e3aa8922990b02840da4c81a8160ee263ec00f002e021463e81f103de0cca63ed27f0b9e171c31c4c798b9e171c0f8800f002e07bc042863906670ccc83f8eed046e3b72451c5cf0b8e07c40f78ee11de208e479b91c11e05226e2c99224912746bc991488f8af613549a390368eeb1bf487546a58dfa31c232cc57b0b5509d61b682748b8b226c05288a28b37057441140b18eea4cca040c59b28d1015602a8081001e0074058841583e207bc71a8e37046a38ea02ac0810b9e171c0f8800f002e07bc20a8c251c6a38dc6118c75047208dc63c82d51c8635948d990432382) (q (ReplayFast.packedGroup 6 0x5c02685d30b8e174416485cf003e0f3403188cf018222ea031c1f103de39ac7348063046a32ba026c01707e206b40f8800f009a0f349bd90590aba1ba465381e1046e45cc5f5404d802e31e416482cb001e0074056805503e2233c46488a911ca0086050821b1c6d005e63e891b01da005c02688a31e61005e83a8c79119e17442e785c7002e00842e98917259e4b6c45d801f02ee244447280c10292399a083c3cf1b6d03b626288f8819b04dc51540c7984a31dc20a408d8142392a031cc4718924162026c92311dd00c606b84d50b321a040318031009a1af431b86b9095e12b48318687011a2584a6f883b292d02360f785d3001e07c45f191b30ed61c8c27a404d8b320134031808d224642bc06680c6806b258401a40c7858e1c943799205066501360188063058e1a0438280ed018e013435f40ed8b32018c163808d0e3e1c1406680d70d761a1c07685d5020e1804220811f066504a638f871309aa301c8888386823f021403290af24b9041e023918b041d03b60f78017001e05b2046c68100c600c406682c701ae1cb43828d0f0e5e1bcc90281070d761a1c04680ed12c1041e35f932b129103b6007842a819b035c2cc8069069a4274396406989aa448c3c885188063018c16382c90556033415382af006201a40078085194e2fac11b86e880d3171c00781f503de1354034808501da0ee4223876b0e4613ec27a81c306060f52076cca1194a08dc5f440c7a6561afa034c00f03de05b2018c063055e0a9c06680c705560b1c16480d709aa00c437586f312c2041c39d868701da1ae41ea8333011202144718ce7001a00fc27b82ed0aae0ee2018c063055e0a9c06680c705560b1c16480310e76170434386b90e4a1cbc38986af00d213ec9978c6b066501a647181a28063031c0668035023e126c03182af054e0aac16382c901ae13542cc80310e26448c0b18023008e01a4024812909ea0f542aa855707720cfc174872b0c6e1752034c0b302dd011e635804709f500c603181e3018e033408f849b05560b1c06b859900d2448c38285d5030a17fc27d8047006248820c2d1230556061404382ab11c606a6044833283470c0c1c34185810e13ec220816c80d300d428a806909f602cc635816f8e5242bc19986370d7217549a0816f1db638d406c8d9282df05bc11b8e3701b23baa0b7cd9f1aca368c6d384871b69047e06680c700c60aac0f180d709aa1664a42851724ba1c4c034811f12c2175427d8087088217fc0b6c0850665047e34093090d0d01a6471908080c71a0406b859900d2018c26a82bd023e209c013925c823f0af438983f522460afc84e82f9073e0ecc1da816c81af13542cc807188a6144a031c0cd018e01a403888e30b32047c38980d702de018c47181a1007a00fc0cd85150cd61c740d4416f8e3e1c8427d90432851047e06680c700d201c447181150d0213542cc91230a2e50e4013849b02de047c0c986c70d8a1c8ca1884fa823f316c08f83ef1e063bcc5a085a71df1047e08f9325075a0e7c0b6c261052a24344b086370e55047e1d583b5264901c603484d50b3201c438991230a2e114c08f834302da1cec4b0947282db047c159859900e21c4c89183490686135428b849b08a60fd406680c700d203b404581850d8605b46404185852a18dc0c285d50772502c34341858c6e2f7468c83d482db1b0c39590970bea1bac5ee83d4823f135403887130112166428b845300d20fd434082bb075a09844b086db121218dca1440718b32035c03484d500e2126c04494850a2650a498a86370d0e175208ac57b221d01c6340859901ae045403883ef20aa4a2208ac0cd03c613542cc908f023e448c08a8518823f446c84084fb0de6476a08ac45300d21c1428a810709f6011c48f811518fe498436141078dde1bcc5ee920481db13542cc81ab0afe00d446d90f3094a13dc23f85170a2620aa038c1e30b32035c04480712236448c86687210ed501c62cc807101af13544138513263101c6034891f018e02240388011219a1dac391918709f501c608a83870ed501a60f1868109aa16640108017001e07c4969897d057a0e6c1d483ab00d2021406b816d22461464250913d0afe01c206bc5c7001e005c0428447127601c69fe923e80d307cc0f784d50b3212542b5857f27fa0a1c2e288c080c7238c91e8022809b135483193031291012e5e0876d142d00d62bf88db206d00c608a891e804f209ca50400180963c7c0008f3508da009a00cc01903c1009e0258f1f00023cd42ee8ccb199a009c6d48247047e09147808f111dde3b7c01a804d1e72018c319884d20da00c4724804304fa4c9c6764063999a332c0008f351e02091c788823f1dde091476f804d1e721a847a1404d8bf209fc94f821100160024183830104620a942e48263055a08aa01ac00100e23cd2013c0271dde000479a804d1dbe090c788828d1d3200d4794860900963c7c3fd87fd219e11448578ec0809b009c2688eee806b3c040138eef107a1404314904500c607c40258f1f00023cd42ee8285045e209c84f8e7506424b5401a8e99009a00f476f82431e2241ac76080510f19013603181f12106008c0ae82e7256d00d601d810d004603b428d4027804e3b7c0008f351e02012c78f8e7106163ca2013c00104723cd2000c0011b5200d474c8027032a) (ReplayFast.packedGroup 6 0x1aec3d081bf084615cc0dc80f50c6610a421392f90f4a224a1c4c6af0c660e140df84230852109c19c858725f221fc1c483c50e82236437b8d188c67225431984228d5f108c2c38339037e15cc214842725f220dc2d486af08460ce40df8429084e4be43f883c116951abe26288ea86731abc19c892489571bcc255433988461b0c4858339037e10a421392f90ea21aec49087a50f421ba41c292f111961d2482f88bd185e2342374c6bb0f4206fc0d284270852108c2b987310b0e1f9c44a92e311b20f241c086f3075e23441f4927d11960f1c12a81b9217e0e62361c4230d861d444908339037e1aec3d0942d11b20ebc4688381079210a421392f90f4a4fd43dd88bc8d871abc49246bb837e108c2b981a50852109c39885870a990ce619c88f08d5f0ce43058339084623c42958523112a242c353c385067f0fcc2cf8c03054a343c3a5433988460cfc1ee83d9067222f431688e6867f108c3ab87550d4e108c19f890b0a46244a19fc4230eaa249421187550eae1abc0df83c11242244c44a833f11ce0d8c62d88d905b2442c37b8c6f117a2fb4a1988d08d5f1a9c211852b12251a9e4928629a59e24821bcc4d52915065e1f8837925de055490b808b032e0e74164805f10ea25722dbc15701010d161ed93ae8473137401141bf868a18a448e4091837e0494048832b047201ac2db46a18d02093231dc63b049907962ce81f503c918a631488aa89a3335c26887ee8d1309c480e46298c5219ca33bc455296919ce485852f11f5194e29488fa8c5318a444a86338a6a23ea314d2d111f614a4489893b0bf74ddc2fd866c8c4b07241cd92ea8c2b12bc23f91172969077e0478199274a00e401140918b3a13542bf81ab03be40e45fd81f507560242309d3d304f9182e4898ce511e117de16591988b87055c08c8c20822313740b0811122fd170633b84ec8a1b0fc414241dd87f6030c0ee44d185aa250a19cc75512490cd619c8334884b09542684307879a0fc41834423868a2472049c4a901250d161a284230c16185429288ff255a22821a2c5c31226108c21283450c16149429388ff11224afc2f488d514da2372212c8bd084624941a28c7b0a8217dc24e85c1084a3c8a211c60b0c2a108c0d285770c2614942c58731092a20841a2860b116607ec09b850d0a4e237492288908c2718542c587310c16108c2bb81a5092a1e943098797068a0fac5b0862511224634a1688dd251e2352312c6150a4a182a211c6250c2a17041a28423084e24144559067060a025c45e848b034e184c40a46258ada493230ac5c31225184e21484270e62162c3f4460b9136242a304c0c1118d170e2e183448bf311dc6d545c38b2203ac2e08ce5120a108c21385c318f6318c05b928d0bf2182c051848b10361e043d080dd27da182444a460b91422294299888a8b87108c21484270bf222ac49288bd034a028c398858f0b85182603d88a101fa23da1a2c34511e116b62be85ac8bf322ac2bc89048bef211c253926c8beb164489145e58a1230e22eec3ff050916d63b091fb299516562ca867d2216132c5ed85ab0b6a1894965430d87a64094054841101560c321a2d27f068a24822eac44508860024a4c4345a49e0d122e9c10b02a517463988429084e162c9188c308b9f0f041b584f119a50d164828345115517260a288d6868b13041a245c785c22b722e2c55129690d162118427274e15e41a245c38fd6122a286c429084a1bf428645c1896a16ca2dbc59d24b915ae1708377147e08448f140b187be1cc412a83bf0161010e12c839d05ce0a246868043004514e68498bba8a27028c64b937489eb1054273d069197913461f0929288ff035c2bf81ab08fd12be06b85990afe06ac26a851708ff115466890f308fe120400744ad8ff2404a24ac42708521f92241c7990369018e0359094809b013403144518b2e057c0f044418b0e1624535442b87be0e8220ac5710dc5104e1df88c487ab00bc58d43b58c3200021d9c3d303950ea612c82c287170e9482d43558ea20d3626492e8806b186404391c0801f003c01a4349801e30f219fc00f1a090cae0078c00864b003c344430d801e3112185c00f18090c2600788f4860f003c61d4305801e30ca0d7c00f035d004600780108607003c2e14301801e2f7217cc00f176d0bd6007877a85db003c5ce42bb801e25820afc00f02bd054e00781528573003c5cb42b3801e2d3a157c00f13290ab6007898e8557003c4bc42a9801e2552153c00f0ce50a9600787fe851b003c4934285801e0caa141c00f071509fe007891e84fb003c48a40c3801e030a131c00f0bc909860078906848f003c38a4239801e240a118c00f0c2508be00786528423003c47941f5801e23a20f9c00f11c507c600788fc83df003c2ea4023801e008a0e8c1c5038e0e6c0e1c54f03c1068e10d8dac801f003c63a41858a0a3f020b7c3bd118905b67b9816d1f2e08dc70d416d848a08e46e5411fa17640d480940ed84aa506a063c3bd198d018e2418e3c80ab07e4a07404d8c96120c18440219ae2099c710401f8d4e37447a6823f1ee900761f482b8802f404c09f9356801f31e400b82cb059217442e785c703e2003c2e9801d009a007c02a8063015a0084063889f27c62272063cc23018e104c20a402180aa07c445688af11320084458406398f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef4636475b824e52f23a6cbb9179e1abc2b884bf0e9a28341e088c50f111d365e780170e4e1d342ee8bd28e9b12fc2b888c5077a070c59846af979e2f442648017177215c43a6875b14de200c580837115b62cc45e9880f141a028c65e879d0efa1abc06f480f979e1d6c537801717721d345e885710992200c5808adb0bbe2f4a401c5890ae213243ae851317a61ff62ef8a0c8eb7078c00b8bb9179e15c45e884c916021d745e9935d108e2d8c954821b099a3baa3a6cbcf0ae22f442648b890eae1d345378c4d0b1233641de8c5d01822cc441a883f16021fe4207835b06c62d8c1fa920305c229fc5e9474d8eb61d5c2b884c90eba0d145e9874d14191e8e03081768f2300fc0d040358e5200d439741f18afa1c9c1e981f10822004c2e9460b870a417c1e6860b02324a841708a9a8ab307742ac810b22411e3636588208e9b0ffc142872787a6320a381c38520bd03ce054855102a60ae407946e98592495234ec3cb0c970e14a094371858a0dc22d8c7690b7908b6116856b8b9612462df86f50e4d10ee1e781ad05c205541fb92ef27160be42b540c984360a7c06486610dee1a721c7d37505ef44cc978427b870a52c2139c27304f60ee20bdc54f2625005e4c8817b1712005c32982f7160241d45e9875317a204545e1853317490bde17b8a6f132205ec5c48bb90ca603041c78bd30f761ea43be864b17490e3e06083dd071e0fe45b18365027e0cd619a81d30dee1ea481987a30fa61fbc330878c871f030490586f708760cd61ee8365027e074c3d487a720661f4c3ee87ef06690bde4c8817b17122ee424882f7141a0f049d3877f0fe241d45e983df071d12464c8817b17122ee458083db05ee28341e093a70efe1fc41c7c36f080d0bde0bd8b89002e194c17b8bd30ea6492c5e842f7a1d2165c1ff946f0e9905ee5dc89910ca605ec53782f716020fbc4278bd3092228340518579071e2b1497087910f390e3e82f838f06f62cc413a8b6289232ee44c8865320ce0854917932717a220bc562865b0c924d3217bc0c105ee2f4c3dd87a90efa164c431857d20ce16c404b84b50fd50bde1f992ad105628320bdc1e31772194c1828a0d0af2028c63d80b7132205ec56283c70dd105ee32981fb18f60fc41e587030835005e0bd8b8905ee29bc1ee89911772194c00b907517a6124456280a519ae1fd43c8c77d10a512464c8858f023e2d8c1fa825900f20dbc20787ef0fea421ca2287bf058e08645e8824f0c622e9200bca6f1602030400b8bd306de510200bc0c1002e10ee2f48b62802f0f7400b42f78ca626445dc817b17121d6c1a28a0d0afa0bdc8878bd085ef0d1450682f70f222b1217bc3d3204a114404b8b6320261fd43be8803174905ee5dc880f10a22f4c4c8865310e20fbc3fe8a0d014605ec17b8bd082f72ee43298991101e29bc4288bd310e21ff4506857901461a4c260817b158a06de059865b087505ee3f580b707de09641628491210e19843bb87972742038c0bd81b68ffb2ee410a8bd1245e2b1432487fc90e329bc58086330f761ea43be924b10c72834051885390162e92428ca6f0ca60fcc427d2ad141a20ac426d075160120ae05180c11056231c4dd8bd0905703042c1c7770ef2160c3bf838d0ed9203e4c88653060a203c50642f785ee1ce60598e4a861b1ce484c41bf8afa0c3201bc1bf006d1d8e0df8762800f06fc0034005837e00122dec1bf0b7920160df8804902706fc4094769837e1da23afc1bf0ebd20860df910c902b096c0af464b80f64f1a1c4c3cb07110136026864a901f165c2549225025e3a6c07d80fd1659202e03d947c900701eca0b47ff83023b0a3fed22f273d037607b921501b91fae82980f68fcf47ec3b0886c8fcb030406f87770ef240cc40b923526e90d261e983488f430f84638479989024fa23c8c649014a33ca3c6d33105411e2e1ed82552152307a3c4c91717a51dee16c8b668ecb45945b3475b83c62c023a5cb31079a2b1407787c48e2b0b2c1a04703960226441bd8b630eb64aa49dd46e980f22fc2361c365254d1afe661869e8d7710545dc46538ca62f3a357c0b718850d565068bd117a60d54562468d87e64a6233ed13325c519ce06083e700f22f7a329c9910a6a2e92321c3cd0a8518ce5378b0105be2f42115c75117a101b6954822b00da460a314c3f324c5182e1f783cd070a412408c92a1278a153c2a981a1075a44747a245d18dc243e43b345b7a05e3042228c57d2432104402083f708a2023c4384043845e010a0e1d3d320924a8408c855101520ae40e183a501e6054a152c59f054912564bb90ba854b1d2c38182a488530e0c9bf442787be40a4688442387b642da107d10b0cfa1c0c470822f060218dc35f4047841e4814023414384b20fd482781430d1a190c114822e872b20d462e438f858a0e0440443898596150a19cc7d90f9a0f6410d9380837f0e244928633067206fc1ff84231216148c6488912867306fc2db84230ca6244a0dfc8bd08520e541c784951226109c2118589067206fc2b9860b074218a224ac6530845020609b8080885324140df81a5084615cc2c48339092a20dc2264427924a0e2621186730d5e18cc1c283890d761e840df84230ae606e407a8429084e22f2214c6330d5e06fc211857306720694631819b122605542e888e6884f) (ReplayFast.packedGroup 6 0x114c387851c8cab1954157851b09b608bc37a86350e49226e1b2836b161d0a3e001828e912702ac0fa486f8aa6025236dc4db0db5200e59994b48f6b05743da474b877a21ba23fc4d508fe52d20a8c15b02a118562648b26840302a4100423990061d2c11c8b93112632244ce8615113315c45e0461589aa16242cc84af0c2a1bdc38985a9097e2cac24a8b569127200c3a58239172622641ee8589035616945af899d112620d48199015185e42ec0eb8137016e226c25f8ceb27ee21569a0889d0e1e19e442a489d845e0c0431b949e91372bdc1308b5691330f742c48b5f133a224c41f87f908b214d459048938a6216a4438c4bf176918561ee8589106a20fc81987f9202a42ec22c813722da2c3a11cc803047210fe26a86148473200c3a5887111264f4c5af8239087e22562988bb2887f1b8c41a883f20661fe480a8183081d08e65af89850b32162425f86e319b220d4060894f087e317c61584550471224e448859907d6222c62f87ef106a30b420a8531164522461e9855109ba0ecc20880ab0261222e4c6852f12f521c640188712166214c2c485a906f220d2438c74b12cd214e2629278909b14c45c2474b90062134429874b1672328c5e0485397262136401884d07a607243a5885310c72ecc2978b9890a70f4c0e48b5f07d61c9c2c484bf0dc6336441a883f016e40cc21f87f9202a04dc42883bd08160d6c3ad819f00ca234c3cc802290a32cbc2978b1e909f16240608c5119b20ef425f8b28909b0f4c0e4880f970a14bc5bb4803909e200c4268a7b101e322449e8a6107be15c4371883f0ff2116451b480f927a29844078a3714d233ac52c84351e41203e1ef84590fee1fb4298880e909f200c526884d909a1abc9b9484d909a1abc42793d30c831904428484f909a213c357811110a3255c2988b2e909f1abc320cb5f0c8205845d9464182c214c44c24161877a12fc46241118b3a044430982ad0c820e9c9ea88d2818716741fd903903c20584061484d8d5e25bc5c2882b8a662dda40dc56f0ae22972407c41514b9200e3a58627149a298453d84bf0ae228dc1ef8587077a42da3fec21b1f211f9622a851c8f9719fc853415182a2008a3c7ca7b0ee71d4453c475b82a2042c0cd474ba7a61d2a3a6c8d307711d2e08c91d5254202a4011815b18411aee4ce875113311abe1e9857f07660244208466784fa059c0fa88d30f3119063cc81f48c27044430946278e4e054a305c72725da055c28e8c37222601ac2a88023011e0eca0a9d2eb074a4bb40ab80c502a6174c95b45cd8b121dcc61745758c3e14fc3f24015802a00240984427985e030475a439386d603ec2ba42b9a67a1eea150c0a30d3d0806055802283ff07fc10085b084df192424740078f1e001a0f8c3bf099215c4052864904de31742a3848f10361fe43e581f084df0efc41b883f0f861fe40f8c1f10726335a0f8c0a50c9209ba0eec37723b106de313871a829b0fec12c83d30e4e00640ee80c305724fac81c4019829a042c00c4017802e49fc1154017802e28340f88ac517a202840db8bb8802f2f4411581f1158a005c9618b3105424ab418283cd17a629bc21386af1601109e1f581a70e620f0c12a86670182483416c921716c50a865c481f1158a2f441508bd307be1d4c66b87f10fea205c3be876f174a131c5dc8649014a1aac246847101c50a86956822b83e2005c5e782a10456109ca0a86e917a61cc45628a0d25e21e5c819901f078e0694580825507d230bc1cc8a6f19662d8c16c84a91661109e1508017079a08ac32582a1002e2f3c0f88ac516020d545378cfb17710d561f892ae84572f3c0f8842717a6161c1aa82a1002e07c45628bcf17a2109c5e9822b0b9a2c046398bc30ade161c26485a9106a40bc0f18a6f254a1984305874a8b9b161c2648d350c922ee2213cbcf17a20a840f8801720ea13245628b01084e17343fe4427816e03044238a6e85432f3c0f88ac51712109c1508bd30eaa0f7c66b87f70fda1aea150c2a107fa26ea150c1f1158a2c0412a83db122e29bc0608c2f0f5240cc3e987ef0542307c33084ef06c62d8a213c1f1158a2e241df8bcf002e2f4426487570c822f4c2c383df0826109c1aa8cd70ada15bc58087ef1786078c819811b14de405409b8b8903e22b141ef8cd70fea1df400b874d012e519c071474d83e22b145c481e314de0f7c66b87ef039a0e6c1cf82d5210d19065e78b8917a22b14426875707b6335c3f787f520661df46178a6f108e2ee405b80a5118d07c600b81f124ae005c0f883cb0c821abe1f792628c832f4400b81f124ca2f4c1e58b010cce18cc53780c10f761ea490b87d316c6086c14f4633879619020f8c6af24fe2e24357801717a207c483a8bd307be1d4c319874d141918ce3a983df25864094598809717720ef4260840d0fea1df49728ba483e32f445c486af002e2c040f8875b17a61d4c319475b9602005c3578b8917a207c453780c1255a283465c8bb883e30f6c64781f1141a2f4c3a9874da75e2ee20ddc3c503751abe357874d0596495400b474d8d5e2f3c5c4874d04b20b1c09d8a6f0eb62f4c3aa86bb0eaa162441a883f206640bc84387f9202a4a041fa840f06522d8a3add0750e9b2f3c5c48b010e9a29bc5dc8c2f20661fbc3d2877f07b612fc9d38c99141a025c3ad8b310f13)) (q (ReplayFast.packedGroup 6 0x2e4c6848a4d0a622e1401881a98ce62b9a06ec599058204440948b7f05422c4c06e81a9149a27a465e8797206603dc9918c2f016e04dc5738259058e1a0401882bf0caa0e6c82b828905461b020d4c4db149e1e5c8198c2f15d200c4a4840dd852a03740d48111101d03760948111018629341e98b7f097e0a846848531170a15fc01881cb15ce025c06080dd00f62dda0d4cb6b115d04a6061811116fe12fc150813b02524d042e3831d0472342429881a9170908e6150831d268204441608297170e06a611c93b70c6e08240d4431d87060c7214bc82b12e104a606182a1022204a440784d526022c4c09d82950e62161c4518b7f13d22b9c5a18cbd014606941e282d90f2e1e743f1902f0efa0d6488986f70e8a0a5c06f43599a120bae29a8b76852b04441608b9282530b0408882a10186184c5b5812904721c1414a82eb074a0d62094c6370dde1c94094872e8c27189c5c98b850a6234222fcc47708da37e2088c0c30eaa0b040888a7b178212fc15085f9142e028c64c8b09006223945e545f981860b043aa85f917962dac45784668bf31d54472412386d20f7431f411181860b043aa8bc1054204ec58483db0bf22ce40888a1707824e9c3bf87f1080e0d6c18e41118222301c9a083cf0156048c0e686790d5e114c30993cc8cf319e4357c8ad113917e63aa813b16120f6c5e084bf077a17e450b804b01461e743bf877d0fe2037c20380b706ba2f945b745f9877a1d5409d8b0907b617e437b871316de0d7416c94328bf3182c4ce85f90d5e2f2a2fcc53317590b0696782a0825b17e43ab812c85430a8437180c30bf24b3438582c109da0e941cd83a7052a0c9437787250bda17cc16982888dc70a8406185f905821b8c3c345f98bf22e4a371c52f170917e63a88b8e8543030c3ab87550bf20a8406187550eae2f649a083cf01861d5c83a82c109da2c1c53c85db064a326404b88a88c7f4a7461745f98bf2030c3aa875717b242f483a82c116da0f5c5838b3714f230bc1de94708bf3030c3aa87570543175c5ec40c38cce0a8431f80c326820c7411c83830c6e022479b85f916ed18fe33380c305420c741c18966890712f43ae40718aa2153c038442b8cc2523218ec46b268210ac18e446b8de218fa215c70f06010c76394872d0de218d4180406f89aa145c037912281870c743338031018508e606b83008187199c11c80c308561afc5308345145910ae967889b0b0e4bd421594490b5110ae47489c881870c7415083cf04721674333842b04b20fec16380c320724d9462591ca8857171c9a080d706024edc1048abd011211aa18ec7d111920a84215831d0d7e120c41b877f11c5120e2b986bf14c21b8c53d442b89061f4421588c891df0f7c1ec8a4288571afc9668a690ae61afc1e088ef0b0e10ac53c48ef8a5e296a241c7d111921afc1e082a1237e0c742418651145e0f7c4784483854223248df87f70fda1fc4477831da6820f041e7870b0582303c2e083a5074e0f5c33881ef04121bc49b09389063a025c1ad80f509051f463e8813b0542171c2eb8ae111e323241e090b507824e74477c5730efe4e9c93885a911d7161c5e048e9906a40cc61789aa91b3132425f89fc919308e4428c9f50a5e2822427c661240d1d9626a93008c8315cc4f4450f8b0e143a29cc6f50e49136e5c08b15197a27aa150c2a10cce00c426a92cf0472213c98087648543203c11c84db0cce0a84428852f17322c7c27a89f485434b3c47282a089b7203c333813b047223243208157113e161c8c9853911b249c42d48835205e10f437b91130e5a136c31b830091934b3c46488e58a5e2eb246ec77f0095213e01892cf109e4b7c97a84d50b322374472883518be2932472c8530b5123765278b8115d2232e25f85cc909f4bd401892cf1136232c1e0884f09ea1afc52884c51189213e51b884f15a5232e4ea92cf0062226c97a88cb109e2722465c9a7134a12dc0b7489b942e1afc5318345145d1d9644d91130dee4bd446588530eca161c46e476597022c544f58b4515d232f416c835f0ec9232e97a88cb0b0e4a0444287ed24e216a2465cae111ca23a4465836918b1232e57b88cb16ad23a6595834515a923964e589d713c2232e10d8cf49137135498094c115c24bd444d8587119613142d4883f0ff22394473c3c1118923964968c2d13a9232e97a904d118a12fc4f689730b9e2c5a44dcae11196226c472840b0782285a472c7f10efe14d44c38959197a24ba471d3a714c121464288bb309ea2822150cbb514d60a8450548dd8b52228c53248db898a2e8a29cc587232616943fb87ed0b521b8c29c48d986b6103a46aca530a6224da238c4bf14a1119e4ce845f8a6a2eb222ec46708e2117422f44719e4a11c46ce44679e2a3c642338d9a91a300fc0248198919f0b4c91f48cb96f22bc45cd834513ed23265da8a0b170e0d1457f48c1811235ca45fc3bd084522f61e980230402045c0e648bb8b12315a11cc239259e199e2d285db27ed0d66333828c856f0adc1ac48b5899222ce25f8b7c8b8f0ddc2e348af915e24ea458c55123ad22be937937686b30b841ac4315863a1c7c18a48ad9a3a33c2455c00322dd22a61d3820926c20b4c14348a587be228e1f494c2914314bc57748938152224a44dc89b12ca0d744ac44a584fa137425294b4913f) (ReplayFast.packedGroup 6 0x33945e0801d177d059e0f28007282a2f04248859903ca001c29a853102ce29441838bb28923030c0f28ab913fe030c046c0b3011912066728bc086b346c45af843f25e9079625f81e5047f0d644a741e583ca15c4003823f0b9a3394240899d17b229ec310859d142e0c1c9b7448199ca151211fc0c30ae2161c3ae85cd14f2167456585710b5220e43be80a50901079600381e519ca2c2406181e5082a20e43be8a810cf6253a0f2c00719ca119c2b880070b9a030c1f48415292620dc41c86f70efe1df440584af11be0fc48cc84911e621af404481e5047d237e46f8930901723942b8880b11c5239650d876c91c726d429a89289047234c725480ba5c20294496880b13e912461f8837b02d2171c5f287071046032c24890a091bf029449e880b14b1234e052899e915f161c53d48ab87da0dec2a1839d14fd188e311935e91471aac44ec6491289189e3248a208ac316944c585350c4d033681790330b32457c9918c390ac20332240c0df08ff02dca0c4167887e2e52007c1ab0afe11fc42a84f702ce12040074007a4e2001a446c3bf1571130e2618a5088170dbc20587ef111a223e29a8b9a911b14c429a8b9506f22942440c757177d025646980948a1f1d54287433986c60ce22e9c1170ba521be2b98d0290d71644447434386864eda42ac1ab29010c4618888aa88b30f9422c480f825a42c206ec3bd01b920261ee88ee8d4b030c00b468d87921a32344c2c510110c261fa83088c0f16648c844b187ba318222cc1450d4910e62bd886a867b0f1c46f41af879e06ba0bec4b712f5052e1ed83df07ba28ba072c3db07be2bda058c87f0f4a30e4952932301ee1bdc3308137016e1a22016c1a5101d001e00394c10eaa119c3ab802d259e027629a8baa805b4b3c4cc40078162140425884390c0e04a4003894f145a16241ee85a9107e1fe422c8ad3180e14c457e40078252001c516858907ba16a441a8837107e40cc3bf87f903aa05f44e4400792a224cc1ee85891296223449585710a1e16a466c8835106e20fc819877f0ff2075480b9443067a0394028814b005a0274003460795ce10e625880b1087215c48d892f516be10fc5e044398872181c42a85871145215621c8607096202c453d8589114505f61e0901702fa44a221cc4b1016210e42b98571110229145c0843f13c510e62e6886e886f10e421b85b08c0f12c4058889d0ac60f6c49e858919b216a405b8835107e40cc3fc81d5105604dc4ce89450eba26640b7860712ae24b460388ad10a922760588969126a15c42e644b1913a22bc2c483dd11c604a42d48835107e40cc3fc81d5026e253c5fe845915be12c456948e3915e227447189850e16239497a84af16bd23961ee85890b5220d441f90330ff207545fe8459026e2d542588b2891c7227445788e30b1215c4451c8a30b51238e1ee85890ae216a441a903303aa04dc4718963096222fc4ab48e38b1215c4464c5a9117320fc3fc8be0915f02c4454c8a11279228e41f87f9229d228629a8a58913b42f4448886e913725a485d8b3a912342cc2c485a9106a40cc4b790bb168521be0588a4c905b245c58440b1a5e602c2415c3db19ad203e1e287bd85b2503236dc1f503c102c6a6087bd01864b3c57080b10eaa4b3c5e08acf133a2dbc1df80a506ca101c3fa84ad8efa202c5d640b18f7a4b3c06180b10ae21b6c20a8413107e25142568a9c8db74b3c57086db19ae26743fa877d0cf51b6e967854581862b3a058cae1018602c497a8f49118a1b6a058cbc1157226145aa8af508260d942a28b5f0162301c16c8b288fa32df43a88b808f7b030c3b4c5a505a2133477c474da0720e9c4378bfa8e774d0437881ee8db72aec50090211701003e06b800e80870964021463fa0e618fca5a41e5a552079220ec41d28511b6664a93b68687427c8ac83430a3914869db8599213e45641a18520890715c424141e597ca4fbc0f246c18dae1d3231fd0731d7d13de39d92bc85d302f405c87688087089c0218cab0771010e17482290085107645c90cc83cb2f949de81e48107135417982a101050bce01f803b09ed0a86030806524b9030e061922f01860a8404580c305e60f2c150863f0c6e18d4390872306021b6c1d2841c8c7f030c1c2808907960a842a1863e8ccf3eb42378dd885e70a8436c40d385e6199c2708e8101a63982333ce5d01a639fa150c6c10cce030c16585a508a6133415047998b4a1ef45d544538e1e20b2150c729054217bc2b0863908a6185c9354745a58e1d1411e90d28e8b3b7411a8eec8dc700fc81e46c18186199c3968713276e0b2c2d284cd0bb61b02333c0c3070a199a18ec31d1791199e1658ce50546199a11fcef11e6e08fc6d546d98b4a13342ed8ef88d833cac784823d1dd505d60ba8d7b03123662357c5bf233908e62b282388cf3172c31c4655a3ca147231fd3b72851189e2988ba08c2714bc52c45638ae2261226dc5310a6a2e8a20cc6cf08310d6629a8aee863b1d445e542a38d76169426682a28583228457e42a38bb6022403c8d9e85431ca439685ef0541019e87a80670fc90a862cc872d0a2e114c31c4297a18e50d214ac4d5112105ae113816b104508e62b186d9077102560118201012904a62b88af48223096c3cc40dd878a27a2061c2c1022204a496f80c316fe12fc15080dd063a))) (q (q (ReplayFast.packedGroup 6 0x8360038c0d085601a4003816702c62f041ef80c30882102a0eec031000d05ae446844c82c71c4c1fa81ab07a20ddc18482e1268207740b5832d03de058c1558a3f041a008c18b825f062111365aa8a6110be2f02220c3bf077a2a2a0b3c069000e110422681670eaa4b345004167888201a422680c3136e059c003848103c6269a240c58907ba1b0c32b89d90fde1c4c81990150a6204dca1b89f8889b01a42208007089a1d549668bc0889b01a4220800709b6078c2b980c3143a40841ef83d914c61c6451e444180de030c0598069000e278c551857325c202843cb9033088211340f18a44889b01bc03480070b12226c85e87d117021c4c000873f0d02391a220c9e30ae64b843bf81e3148a162497492cd096a02c45c0443fa59a10ac21bc755178110ae034806f16fd059e1df83c1136d01be0348985000e078c0378069086e059c215443799ca01a45e0442b80d22984034842b087e2252215c3eb00d201bc5df80c30b4a4bd405984c9117602dc26688c08117022c97441678ea22efa045c4b50efe02c2037c069130a001c034806f0f96223a037c007075e0b24034806f2332022c97a80c302cd01be0038215000e0ebc164806913fe29840378b290cfa4c8a1acc5d7101d0d0628a8724827b04f4567432f8c922e3a15fc2c9233101a600381e300d1022e1bd8543073a2b72034c08b00d224f206bc0d70575022e003907500d2267404580690d76022c0348d09018601a400383ef05920bf41d783eb0e62069c4a2896312ae12fc05282d9078607e43f580b70d020afc12991aa85d72514658892c811712fc034808b01861694266865b13322274796417d877e3132045c0690116030c2b8817d0b1216a44b7883f0ff2195c4a2408b80d2001c1f782c9075e0bf44ce80c30b1215c4003894502fa16a441a895712c60f0c0b240699142001c83a80690b4a022c407808b00d20cbc00382eb097e19ec3be87f50a6215ac1ee940685d71d54175432f81862b3c061813d8eaa2aa2045c08b097e01a40618139027a19ec2c48777206642ec101cb6d0ea22dba09ec0c300d204e425f867b0ef21dfc6589291095904e63d68ace8117001c16480c3042a0bf41f783410166022c6348e388117022c0528e38811726fc5478275153901a603492cd000d01a604580690dca01a453d85710b0e16a441c877d0cf6030c51040df87be335a034c08b0bb6022c03485710b1216a441c876f0efa20dc40b85a50272029406f8bd88273030c2b885890b5220d481990bb153e1c4c2b885a910721df4061807901c631a42578531158501a604580070ae216242d488390efa19ec2b885890b5220d481980f7017240bc9528c390c1a1bdc33080b7264604e409e81370b4a1cc485d87ed034e030c28080690cc651dc23d87e90d9a1c04434881d09a614d454a88c303ba204c3af84371512191c36f82030c5e17aa034c835206603dc05b9323026e1624240887d0b3201a42988abe81bf192424780df0d5211ec215408b8ae2001c04583590116030c41c877d097e19ec510408b8ae2162422685890116030c0038835107220fc819877d0ff242ec22084bf065e22444048cd715390cbe1978acf0cae2e4a197c713097e4c8c09b81dd065e19ec55444418b1220d481990bb05920f342a18440821340bc8199323190e04dc0844441a05e40cc2488b6e881b0fd486e43599ec216a429880310881022e04580c30166208a045c5710b12113400380c3011620fc3fc835918d22e4c34f8a1686b3030c1f583591e9210321acc0311099022e2c48835206642ec2b882c9075e0d64045837b13bd1b9625b84bd14ad0cbe883832e8c4314d40188ba28087000c021456b8f9600c45c34545949a1d5453d44db8782136c43791290f2e060c60b44dba02e0f044378189225112b650b875114251246643882701990d6641b8f8b06b1120641a903321762db21acc835106e40cc3bf90bb19a62a444558a84805b2c243a88b06800f08fc0038ce500590c1e3248a12805b00b45e0802d133a001c016848106b229ec2ce830726e50d660168a17005a030c0d98c6906b212b43ce4481805a030c67d94a686b332c45674351834a1e7c970402d805a068e4c285351731059e5aa8ab913fe0d9c594406f826e04fc5aa83ed0e260d42016c167000e00b4061875113322b2c67d8773097e1d4456582cf233219ec5098f8b0ef100b6061802d0b0e001c25f81a307024dec03741a3811216640618007005a0f341ac9419060e4bcc95480ef0902136c4bd896312ae07e403e81a2890325142988ac086b312fc061858700df01bc67d88a880df28843398944805b0fa4398800700de00b41a9c4db111500b606183f109aa4c041ac835312ae24b44a28963005a32f21a9c353075b14d44fa435981ae4d041e483810de60d04235933f0e5e0a9c0f783ad0d724cb21a9c1a50a6a286c4728ab1169a1ef458f435186f64a1c2a1406f80de24f40618cfb128901be00380c300de0d441ac8a590a6629a21a8c3ed0e260dec921839d07920d441a9856b26bd01be00380c30b3201bc45083598a6a0d62037c3ed0e260dec037924286b327d455886e5169901be396806f073a426c1a8427787d21cc413b41e583f209a20b3c1e515ea07940038481000e059c2cc92f506b20c1c5af416783ca26140b381e5000e) (ReplayFast.packedGroup 6 0x90427f450f8eaa2ce227fc529163d0c2e1c186f31062494c397872905ca509a120c20d00960c2c3aa824117b210a61ff8429054909063aa83cf0d4a030c1318241087b0e0c379883124a61ca439782e50c6a1c6a185c20d0096070c35283db0616098c50993af177d098e1318429885204742ee430b87b60c2c50b93af17810c2e1c18c5b06150c8e2948bac8617148c50483c10ca21fbc817843d18621bdc27f8b5c8097012c59b830b0eaa1602185c9170806442432887f70fda2ce420a8b2880970f6c10684030b4a0e0c025891705a23c0c2ba80b5275a2db45658661077e09544238cad19523bcc77180b70645012e106830b0a1e012c2e183d1002e0724120c5231795012e201813d1782029425f825508160f6c50b804b18a6029c3ce877d0482038a2dac523002d143e185840b07b6143c2e183d1002e07245af8585216e12fc2918bb48a1f3d2432888dd0fe10c2e1c1830b002e16d41e881c920922d7c2a7903f0b6e2a7437e8d950a1d16de3aa882b08261fbc25f8523205e30c45a845b58eaa161c1ed8f4925ea194485b87ef097e40bc618843d0dee13fc5aa430b8eaa161c1ed859d02ae170c7a486510fde1fc43fb902f0efe1fb421e84150dee448c8c990b7098a2e54a248c15155908462c28016841b0844106894f12ae13243ab85b50d4a16142b1801d0b52267441f81070ff20c2c20745b589921d5c2d280070ac6194c2c28423077e2512106c211041a0eae34984030eae497a108c167133208443aa8917133908464ab894f07b6245c4ce83ab0b8e4f6464486f3125a08442b9902112890eae4c280070ac612fc1d5850e8b071d544164581922e2ce2242c3dd090915d6316880e8ad7053ca25454385b2086c8c6814924e913c61be819c84970fd453f421f843e0a74302824a82ef00340048176817b13c42fc80bc89e311a423984751bf513be74381811af5136e50f81f914690b9e1be9030821f0b9c087926889a73e1495d8fce891b0df424644b986be2172257c0b7241912963ea90fe89470b6439887830f0a1cfc3ee8b66893f0fdc8184027904e2ccc2cc8027100512461ef8886891b05740cf41098b6e0422078c3c101e112061b48ef287f30fe441291e30c461d3a0ecc7a503b1041625c810483db0aa496241eb83d607b43f144518afa489a226c59d0db50eae4b186fd1321050e1e78142868f34043f783db2771006e4cb927f00350c2e1b1896284db46344b1424585b21dd2078d42d06d213c2066c6fd18dd029e053940f196102f67f9846f1c2900de30e861710f5006e4cb8037017a26744cc898501e2196c4a2889d014a091449e80cd0036253a122c3051409006e1f780f10b26091483391852516006c02092250d9109164cc80f1128a261405284c1125a15e4970879d0efa4b944bd40f1817a26744cc8985245e253c066893d060a31ec254892d016e255c05188c7203232f2066c4c10b1e030428987eb125a025c83340bd93322614956892d014602f4059865b113a391205ec985255a24b40518c1b07e60f2c327894f017a24f463d81fb016e04dc20d88c7068e1ddc4b187cd0fb2032205ec0c10146160c463404fa0ea253a01bc997006e25bc027893d0bd2033449683c112c60f644c293bf274d013e4b78037132e26642f4896307b226140278945113a13040529075129e03042ba404f839e25bc01b8997133217a44b183d9130a130483a894f018232e449683d312f6013c00b858d018e187c4ab8097024e14944c6404f8afa25ec0d590750bd2261439b84ed017a1c2c487939b229a127c8488855131a16d421a8e851aee013c74140cd816a175c2be80f0817b1c2c61a880681731c2c4038137186900de4ce8481089a26644c2896f132e00dc05c893d08a20f4c05e40b989820f7c05c8945113a029466b87f10fea1f0c3be876f04da038c12288a281730b7c4a783f507be06ac12c80b90fde1fd481794450f7e1dbc95280cd0d2a0864130895706d251ec12740cd8d5618c44bd40b98f6609844ab403792c625bc4c28037127a02e405ec65b113a3e9c77e40b98afa06ac1e981bf076610444a780ab01520c2c1d5848f205e095c00b8893094a447a01bc9850982258c1ef858f2706005c0668945113a029432b885b0fd61fbc3f886650cc602f405c9033205e1f0c40b9323187209b424681470df600da066c59312c60334247c7ef17c10336066845518be13741009024889b1134240c99d13321d4c4b7444d930a26744b7892d07be4eba220c93d133a26449c1896281e3168c1ff8737108e128c07842b391022dfa12ed3ff1765081e10389cf01fe27e2103c0fb01fa2c8a083c37705c206b4103810704ba4e2437682b2887f4b8455c442b86d60ef420343498792490a188c1f904363b42108c3cf035a0fdc1bb82e124ee4e8c18b938b27120c441088348856f29e499b8b06840f06b40838377040e4d1212dc67f09de4e62123c1450f41081e39b83cf0b02096c1fc82e1035a4e2c1048207048e057c91d82b70abd102e1df8ace86932054844430987ee0d22106c52b0d4907761f8871482d714ac00b41678a56003e00b800780d226140348007087e001c96680690856083412f80c3111a07740078b5f11d614c41d08bb0801f01a40b3842b041a030c0b58cd1001d077603481dd1129097e1ef83d916ad)) (q (ReplayFast.packedGroup 6 0x11062b78ac0883b04dc07a8c2085530e0c9a0870b214e1a2c34282a90e764da439540b1883a02c442843af8a5e27d2125c4d9082502c62fc80b1075e16242ed92e88163464c97087970efe162497486bf01620ff44dd84c908822e0a058c4c5096a1afc1368383049602c400b424ba06646342918b3d170e0b8412540b181622de22fcc5f903c626ac35d83af03c629e426492e90c6622ba35dd19303c61aec4d5826d25c21b0c3bf85230fe2005c3648a4d1012335a364c7130f691b0e523820d14d51aee0f1863394d2110629184408bf3078c5104441a59a005a1cac8d31e8e2872175c149096109b6136835305d60bbc2fc922f0b02096c327426d85d60bbc2fc8ccf06a60bac13682ef0bf2096c061844084db0bac352858506a618cc27f85630b5220d4819826d12790d4e29586a505d70bbc2fc907505d60e540b382ef0bf20ebc32742eb85de17e483a846706a61aec61f863302ce24f41bb82e105de17e41fa8a7f0f2e0bac4c246bb82ce001c220c63308811aae2b7898c8ca7194c5c246a9968a1f2c59f469f935a4b8451143958c660e54311c1670b02003c2c28563133224f44a2896f130a0efc1ee84bd216d0e560b3899905de17e40b3839520ea1aea1cac633001e22a42c282ef0bf20fbc0b38985072a0e04819918d12c60b8496d86228cff13241d8446b82ce001c235834e8cfb2ddc3aa8bac8ce3285c3aa89e88ca71d545e5464f9a122672196c32d055506160c28fce8c670bbc0f185f88c5f148c4bf462394fe267230fc573125918565e5938316b9184e025893c8bf305cc2e1c52b0b8314a44bd4583a5b62db22c0c58112dd134e295893c898729e43ab8a4c88d7256c9c1898682e7005c034c1730096048403480c319be11ac061841c890714bc558446b99f601a40618cdf07f110fe53d848314f105ce003846b0b1205cc09080c305c64bd421f89fe871f28042c4838f157510fe9ba87a50efe10fa235c04b14c105ce0b98016886f2d94a5e434f82ce26020b9c1730242012c1a78437098611ac21b84d30ad315c446544d3869e030c5e687f70fda105453d446b886e0d3c23584c38a8a030c67d813c88d710dc2b888cb149910de1a78b7f086e2dfc53085890d4a2234628442986ee514a20ecab10a5e2b0220bc08f00450fe63098a6886a32354297853512710d3e9a0870b0b8213b4338873b03de18dc39243158ae626aa0b9c315069e05cc5e8434f8eae2e240b9d341000e0e0c09684ed02e622da18ac315002d0cf62d48c5d09850c960508a20862b030c92f42ed89921732090c12115a50b8e1e4838302324abc20483a515350b5e96d8ade85830e0c2e088b709da19c439d4121847e0e0c02582c1079e030c16b81210de620c418c82e303361e8c82042d78582030ca5642c1847e0e0c1608abd0de64104908872e84670efc1d040e98b062b9a053c875069d012e053804b09522b4a025c0a700962b9a053c23301d2029c02586331625070e2b981c2846703a4119804b014e2c4c1f8838527ea2a3c4ea839d0776095497880a10ae640c43ce806d0b421f1c81c8269016e07dc5f880750ed508ce074835504650a3625f86148467029c0258b1284432cdc3a88b3884130fc420b40e98bba029e10480a7085203a2104c0a701d2088407480a7009608241688bf9275a2fe4771821b1685082648b80a68387132441941738de20c92074c0a70d1a03a2083c21b09a503a605385a307fe0a049ea81c301860f3c083817305c603a44ba82a504120c520e1c3ff0b464f5448b82d112ea0a941198087083904761bb870d07f1029e05382ed014e012c08e8b930386030c00b82d70ae600740eec52916e9070e09682d70b0e15cc00e8aa711664ba208ec04b1726029c02582d7067a0d4408e8017276204f412a92f101421e743e3826903ee2af40ee411d870647540ab9341113e4ec409e846b03de095497880a1054e1e740e187c70c8a09a499681f7074e212c08e828c867b012c05382d7067a0d46061801718b6077219ec04b15520fa42c392f1109e0954974929b06790b5e16b82ed87e24aaa16bc9e90b86005c1e881c903bb148c5c240a78096029ca60838102ce24b403783f1082e0f242d0941903c24f5406282ed081215a48d4938e814f17e40b386bb000e15cc233873107d234244c283c903ba0e044a283c704aa0d4405382d703ee0c5c37993d88bf3012c0b386230c3e001c00b85870a5217e4a1092e88c47059c003898712e2264c25f83f10b0a4ba44a3871502ce261c00389930b0a15cc25f85a910721df405185a1133611fe23f88c68c3f15cc302c01d133117e6295896f03ba25122f5c4c525d117760b3895686170f3c18545838eaa2c222c0c757133115d61df941e89ff132425f89828757464c4fc8a0b075626e221dc03921f90eae25f8412841b15cc3aa83df2041070e12a833c8097083402581c307561a94569858507b6098c4ea8b290e4e15c4142801d07fe2ce21d5c04b041a070c3ab8a8f03e22ca20e1c3ab0d4a070c21d858509fe272456f83d904c513fe97a858507b6098c21d89df09921d5c46442638eae15cc1e083a08423135c1084241942e4bc4567404b841a012c5698241038613fc1318b0689ff272458483c10ae62bac4624241960e160c540882d07be335c3fb87ed082a2bd2025c04b0d4a) (q (ReplayFast.packedGroup 6 0x2832125c385033d05f62668cc882a7054c554817d0ae2054c0478a4d0b1212fc2d488390efa229c5bb41858b0a1624524417d82a62dfa0a7c3c303f2053a0a9c2e7049606140be8ab10ae2009c8838589096e16a441f87f902a50b9e013817d151d092e0be8ab8830b023c510817d830a05f4125418584960b9c04781850fc21fdc3f68437082a4b3c53d441386ba2902125c2e70496218c1dfc11b127617ec89f42e785ce05f45dc82e708260efc2c48c5115e9104e1738413004e480c59480c716a90b9e0478a6f011e46c41df858505ce124451684bf0845124683a8412886f07c453c4413811e005c24886570fde09ec013808f049629c400b84130922195c3f79033202a04dc1df8c4d02362cac21b837d09e246dc0fc83691ecd124653d83df19ae1fdc3f6841514c1104e00b808f077e104c62684418a462eca209c0170882206c20984bf12d511062da8a6a886f2d5c12f8b2a875f07e451b43ab8a52005a1d1d203160d0bfe2948a58829f0d7c17f410f829e043a125c08f004e092c1d18573075628645518a87056b162425f82b48757023c12583a3149a162442992e8874727a4125c08f04961afc1ca87388497023c05983a304960eac4db8571119641d44d743ab8b120efc6288c4d20ea270a125c08f01660e8c01383ab077e313450092f504950eae4d88ca3136d0e8e1ca8e4a861f0b64187918c8677009c58f419d8a522dda0acc37d02b20672175c15b0ced0b9e0478a60850728c42948a3284f740cc81785e52645097e1ae82ea84671fe43f0420d87b628b20e8c02713a9065e04789aa830b023c0138a3682a70da4894412b86fa04ac1fa856b0045023e0a981e30882023a0a9c08f122e176c0f18768811f054c0cb818502a6023c00b859d02ae1894891939703a2131425f88532892083455641d1a5ea1bdc25e9492830b054c0c2819798c6005a0c2c153011e005c3129397030a270455d8aab068a2a0a0c2c08f02a6005c44c93970c4a285c0c28b93068a2c220c2c2331701054e0cb808f25a24c9c0e4839d25fa0e8c1cd811b0afe31cc0a985a103c60a0c81c800b008a00e417a84fb0e461bac377871f059a0a9c0c2849b0d8d065e0cb8d95011a0742119d02320422bdc9a9825e83a351240cbc1530b0a009c119827b0ae607441738a8f078a13d42d48835106e40bc3bf8c3103722a5c07a819683a309ec119858505ce15cc0138a8f078a23140e842e78ae6009c55d8a91056b139c2d4427b937e08ce2c292e902a608cc97a89e90826285a119c3f1070a495416493f500960e74173806d13be1ff44e442118a5227d20efc77f197907460138aa309ea2a1a0e3c4c90ae6239a0a9c1e304f6497a047c08f038e135c9ae8153002e16145af8093122e2b045c28b5d17920f6411941c7811e0d5404781c7001a005a0e3c15303c62f2c57e804b004e32cc0e38aa51532441c21b41c796be16dc5c241538a46005c047800da5da055c0a9800d022e077c0e840ada07e05541be80ad0a9e045ca2381c6815b40fc0aa8558811f0cec108833b0756078c0478a7d26ba4eb454c821b1de1023e19d83ab075e0ffc2d1849101420d3426c838503c240e4725808f015a0cac15a44d9922e2e0a248c3ab14110ebe19d84d703c6012c1de83ab0676005c2c283af137229f42b983db0742245c55f43af8b0a0ebc2b9834d2046245c57d43af80960ef44e283db122e281c8c983a0875716d426b833b875e0cec2b984d918c6078c1d5858709222a9497484c516e512462c3857309210eae1d58b8689b30cec1d784d9002e32cc560858725e24ba43cb84c5205e30c45a344d9978a2b0c2c2887125d112461ef820d2936131455743ab9586408c57f433b875e26e4505833b18c627944f784c52326104a19dc3af1416161c01389d114060eac4f283f103c627142d08cb303c2276c09b82d90dfa086c19d43ab87560ebe1d785230a5e124400b44bd8e262292248cc6316ed0ebe1d781e30096040c24883df10cd1246025942d0efe1fc41e08651161111c661890270e951106a0a827a886f0d74248440b83f215d21e8c1e304f50e2e53c84bd14c10cb641a902f1862258a17bcb9327062d0a013c2ef004e05cc136850119be52f2171c83d09650aa617b91f882132e240a48b42804f09b466f80268163000c8d4402783c6009ca54810905c6078c013826d0162206c08c82a90632104c53d4319898a11c2171c1e3004e2882145c3d9148104260f1802704da02c41718a4c804f02c4136828b004e005c83a8318804f02c4196802704da046432b87ef2066405409b8c20804f09b4280810901620a2c171802707d60f8c354402784da02c4084939105c6009c05b88531175009e340828b07060f44013838b27890cb613680b105162a7413680b108820b8c1968589117236542d4432d954a14bc55041098162042421b826c8633148c30a428b82320f440d582e107ea0cb418c410989b204245af83bf0bb60a2a084c4d9080609b405881190552058c1ee858908820b542058109106a176c2d4440b88160e8456644d984da02c408c84d90bbe0aa4a5544d984da02c49c883830b12136400b82e305aa17e441a9033231a2e4c4a18b428bf3148c2d484c91705136626c826d05c602c226cc5890b4a22d42d48835206640bc5c983eb26461d0ca498c4101ed) (ReplayFast.packedGroup 6 0x74602a83cd05de0e149578c7307da03bc11681d1062229020e8c019034e30bc67d87a5040a2f0202ac1d100aa005c00381d100aa005c0598385192a1b641118a41072a086c1af8e4e844700640d38c2f19f61e941c7820584ee2d520e8ca2105de30bc3d2877f03a22ae202ad2f50786095410289ab072a01549704205855233ec4ff41ff83f20c446c9807912c507961e2894504aa02840f240e785de0e143a493f5073a0eec24f806d01ce0ebc4ef835f086e3b52073c2ef01ce2a0456f80a106be06160fc8e5081cf039c091c4211539039e978825501bb028402a40c78a462bf205dc52915dd006605d81230b4a006414180c706b205aa00cd075024602ec177873701ce031c2d1897507fe18b400c84bd0ae602d406193ad01ba1d5c5a182d9030a52aa00cc1ad07a64f5439380190d8106163848683054a0aec0438d0f06b60b4c0c290cc81bb048c05d84bd01ba031c3168b6d171e0f641ae84070fe21dfc65e82b2818f41d406341cd8afe2622063c0bb0246130c07386a5018e1d5c57392db09061332063c0bb0246130c07386a5171e031c2c140e7a0ea02ec0e6875701ce18b45a182d90246135c05a866107860b4457383e104aa211c65681fe839b41d409180e70c5a02ec5b680b50cc225d437b81cd09ad07fe65484ae839b2e3c583835d11ae3f543c540e7824602ec26b83c301ce4b6c26682d920ea130c26683e309ae1d5c0d382d115ce167c617825505ce1eac1cc86610d361d1c4208cfc81cf02ec09184c325b6133483a81230176135c073801709da19841738b0681cf02ec09180c7171d02ee07380b50cc225d431683f3039a02ec1e586a5245e168c39b852b0dee0bbc4b1894f07c2086c29f87df0fa60a74129829f016e0d2a05dd075039a039c05a86610c5a024c67280170a56258c4a7892d017625120e6c0e702460f42073c1cd03fe132467280e7002e16142ef859f20ea081437b84d304460db4928896285cf30bc06083e70949088e8b589630ce62b7a0ffc1cd19ca039c00b85df02462db42c2859f040a1bdc53c84951331073694880e781ce0f2c8a582c50d4a07343c984b709cd073607383cb22964b6c16286a5039a1a9c1fc41cd8a461a9c5ae848315f9039e83a80e719ca005c96d81cd09b227220e6c4d30a56253c154894481cf41d4672801701ce1a9ca5440e799ca1a9c173852315fa0aa456040bf834e0c3a05dc3e105b20f140d292f1014209543cb879d24521f343e3854b0e661cd487f829d04d202dc05d80bf03d2088c2af81ff026e039a0c2c3c505de07dc8e194e509f9048ea0a89170246073496d910b259e1bdc0c2850f039a22a2287c96f092a2d0a091d07525b64b3c091801688270b1c43d41cda59e0732091c123145a2904209850f0fde1f64787853e839b4b6c0e68017122e144a29fc35f0ef5144e83a85290a26048c3c389ba8247031c091451381ba28b452684f914c247344d544f9877a0da427c41cd802e245c83a85230b4e144c520812316762b5c59e8c99023615fc04b8cfb039a0f4c5494123877a048c56f45138a5226ec88586f70f0e31bc52c450f877a4e4a27fcb370eae2c4a27ed41d29890ff6297867c83db0ff427e8abd215a257c2ff81ec89cf14ac4a744b7896e14ac241893c896f258c4ef84b7148113664d589df09070d7c24144d795521d5c56544cd96da1d5c5a144bd93d21d5c50944b78ae616ea248c963127a255c1af824512a2120e1f385428847143c58944198a5219f21d7c9bf03f227521d0c3bd01a226621a9c4190cf21bd20d7c375035d0d3e1de90d08677316c456432581a2272218ac007069d0ad62608512850716044cb427389fe006a137c00304e501a62808068837b158c00d419782422b420b9c17906a5059e177817282a705e40b340d18eae108a047c7570741022e068808b02a6023c6398197037a009c4df8a21056a2a3a0e8c9bf197a2a3a0dec0d11571065e2b98571136d03460cb80d10b1249c497440d182a6022c63989f5004e054c0458197037a1624639838501a213144ea920503f201f47ad85b9059227220dec1530116009c02381bd18e6169446c833a837b054c0458c7303a1065e141815324aa009c045804702a631cc0478315032e0e1413782c9064a269494a8a5b144e02840fc924104aa06f47b34325804e023c0a9808b18e609bc0cb82c90786120c3e489ab064a0ebca0f8a2c8907054c0458c73011e0c5480f87ed092213142d4426f934628e42418a30832f023c53c8153011631cc0478315032e0d342a380a125e213243ce881904de29820cbc153011631cc0cb44918a7e161c34f4483898a161c974428382a6023c013838519ca12443e28282842b4874397408b81162b04241808b8116054c0138215079a03bc77081f9165d0856045808f14d2162450488db25d1022e0a98027070a148c04583cd002e12dc957821507da3c4c07793b71dc208d477844b78a5e022c0a983cd004e2c7c07785a51756132419dc1f92015022e047852f0a46054c1c280270116005c6728bad14b20cec25b9033205e4c8c61c81370dee1ca439686370dea1b448ad44b78f2e50b44fa408b8a5e148c25b801714b233942c48bad01160d344fa408b8b1227cc045942c896f273458e8a310b120d32248d221236e068221bd1b7243a4ae2173ca090a46))))) (q (q (q (ReplayFast.packedGroup 6 0x64064808b0d4a0ef402780190b0a049c90181390212097c35f89de824f1614027812d03860422064c0c9125904264d5826314f1034606892cf0352005a068c0d100aa0064352814e81a314040278055003203448a9870d0c8229345c78b43021219fa068c04f00aa190409e8b8e809f013c48b815301a2013c0ce8169003225144cc81f113090346027891702a61a942c2804f033a05a44cc84c9003206f42d48233107d02063528585003226ec10783d703a1013e068812702d2079402792cf07562962027c01901160ef42c4808118a2013a0f2c0d102d20ef400c825b0d4a04b42c281c32362298425f90b68387161400c83bd04be314416b40d180aa03440e14081877a0dac30784b10102005a0e1c0190116188a068c0c3002e16140b483bd038629e41c591b101a2023c51692030271070e2c28169077a00641ee825f18a2070c0478c4d0252480c5aa41c387462db2093c1c3259e00640e180c3011605a41de92cd024e16241a84127803204b409390b7099215820e1c1c302d20ef400b858513760f5c0f28019011616140a98b5f216e12fc31741e593760f5c00c820f16be074625a90b68387005c5af858502d20ef400c81c3240604e40478a7904be2db20e1cb5f0b0a0064096808f14f2314458341698386175c0b441c382d2005c0ce80550a5625ba0cec01901e6022a0b4c007002e05a402a90b3035241d40ce41a9937614a43c3419d8032292c57288b50b9905ae52681a912dd05a602a90b320ea04f600c813c829f022c4b7413d949a0bb457340078032001c061808a82730f74145412d87ba0832093c56f00322bf4628881a819300644b786bf127902fe4b789452046253a02ad07500a9024e00c808b004e255a034c6a50115015602a8ce502d5015602a80c3002e1704932805580aa024c00c808b00aa012ca0a8999128a253c49681a504aa0f0c00c81c3069a4bc405b85490b0a1e5c2af8991245205a44b14055a5b6339403480190116009c02a895680d30064045894e80ab0064045893d0032022c0b883e7128a26444b182550786052464e80be803301a402a812d00aa0324034801901d2130a02ac1390192006402a8a3704da0b04091cc5b2951032603480c9025a048c06485da8247053c09e80c900d2048c25e90750eae032400c812102ce32642918097024e2f22091c0c900d20acc00c8122829f04f41368069029e067496681ed2955067603480190242059c2918b85024e025c64c41238146048a0a7c069019212f40a784d70d4a01a40ce414f80320284091cc99024504f60648069003213fa064c0c9027301a400c842304da316c1fe86528193032413682c118b652f2064c0190192005c35287cb09da048433082e7151d03262948019163d01a6064813d00d204e413680c306161a94291831c827b0324034813904da337c09e831c82731a34064c0c900d200641108a3701d302d4347804a819301a400c822101d20f2c32680690032088407481210182339400b8c2f0f521f4c3d387dd01921e4c00c8b0c81d301a400c8221024601a400c822101d24e341734123a0ea0482074c019151d01a60918019079209b41bf941302ce01a4a0a843d01d1048e00c85dd0032048c09c86e9009504e600c8a36824700640919257151d048e0e78019070a099409189d5079a4abc63992550c960fb4116812101de03043b5874500ea1ae421393ab03f9048ea0a801925e21e5c8198c2f02420b24325839f0d0248b405b80f7167103260a480c880ab0064016cbed0095006600c8055025a00640168055054500b602a8019070a048c1e692af24aa4dec90b83ef0f1e080c016814f0272120c352414f84ca0b3a091c12303c6015400c814f0959048e02a8019095a0e14a588122829f015400c83850246417c09c92f10f3a1df40508799098a4b9209ec52f0f31048e02a80190f1e162401693750f4a1dfc97881390d4a14a43cc40f381e6042c2e9812300260802079c727050a0e941e981c501e61042091c5a1022e042c2e9827d0e99039e12a83c305de0b3410d835f03f2128c66a921b19b903764d98aa280ab006406e867d00aa14bc32940dd81ba039c00740e98a0252f202ac05501d2006420c80e700aa03a6018801681cf170c06ec6e900ab037435280550032106206ec055003203a402a8019027a037402a80190c9e14d433e40dd81ba1d5402a80191782029467d854519662dbc1ae83970fe21f0c20540dd81ba015400c80e716fe33ec2a28cb31686048c00694aa8247072408d862525a20e6c00b9327050a1bf400580450072000417a871f09f5039e02a80191725037602a8019027a015400c867104aa0f0c2b980dd25c102eea01879c80ab01540a9894f070a0bbc05d83cd24aa0b2c92180ef150212e456f40bb803201540a9894f01ce28b44e480bb0d4a0e2456f918d06be1e94122877f197a2bda05dc0551392054c4a7838502520bbc0598a8103f24b8405080bb0f36005c3eb8c9515be053c1af86dd042a393205dc0bb00ab054c177805502460f343a480ef03a226144a280a503f24a4471a806d220a07fa0e8c12306aa0152091c0550e9201540a980e7130a24b465e936b03c9015600c815305de015416586a507124954248405582a60bbc02a81d1128a0e149578c7307da08b409141d182a607444c28cfb1279) (ReplayFast.packedGroup 6 0x266202ec003037a0064027858704e616a441a800707ea0dec02e8093037a006413985a9106e1f0c0d18999128a2274052882880bb013c0018007003209641628209210e24f2027c02d133a000e027805d00d2001c00c808b029a00748d8800301030c641ef801929261bf452040038102001c00c808b029a09641e98a370356000a040c069003a001c00c808b029a46c42388a41000e010c1c5816e800704641ba91a900061032034c0070032022c0a680691499017602780070032022c0a68126809f007400c804f0ae202049c18b5500ba013c00c80810116001c1f58571003a06ac047878904c22ca2047c01904f61fba02ec0070032022c02e90b3009d0206027802d1131013e00e85850032023c040804f003a023c00c9383097e2d52027c0190116001c021801d011e00649c18585009e2db4264808181a216a2027c0c7011e006404581ab000e013c04082610519020600383f50032022c12c80c30b4a197466c8661016e02c4161404f811e031c1f5801d0b0a0204027816f097e148c5d840c7803a023c00c93830116001c01680c716da132456d82f6818f023c00e83eb00321614003808b04b2030c2d283f500ba22d42d488bb108620d405b8661288a02c6113822902f9023e00380190116007404780b10086031c8c69033091d010e1e981ab008502c600e80190162031c0a483b1099203a2063c02d16dd02c604780070032022c1e981ab005a031c59c8119209e0dd405840c7805a0f7400e858501022f62021cc2b0d020b1c12c83f5061a104c1148043045e0a22047c007005a2e4c034c0190e06022a02ec2c50d31013e00c808b07a607340548b6b023615fc003825907ea043c09588bd0dee0564a4993fb058e176a025c2c70285007600c8068800f0074003804f0096006402e84f515e9017602e8007139101760a9805c811b161c1ef808080bb001c027819d129d00760168b09000f054c00e804f00ba0324063804b0032023c003801701aa13d407c808d127d03e6165838912b61bf408340d9803225142f5897a81ab0074064892c811f007406480c70c3e181200ec05d0032022c02783f10192031c2c385a10a1a4f5481c800b016e00741c2925705ea01d42ed92f518c9007602e801901161a9406480c724ae464c00e85231791017602e808f0032031c2c380c907d224b42b9949b013313144bd408f92de0176064801901161a9406383e90b0e1cc4027804b02420ef41a787ef0fe21fdc817877f0fda1d0c3a084150cd24bd404785090a0a140c4ff81a510ce06ec97c81eb020203e404c80d501b211f43b1821d00b9048600c80c7009e012c4f484f516fd032602780c9018e067403780170032261420a929106590326027819d018e012c0de858712de261425f808e80df318c03740c7805a117c016899d012f00b400c808b06461a92047c019117d01560168a16809f015402788a880ab013c00c808b05fe1a92027c04f012e015401681231611015604b80190ad20c5400c8055009e025c0479383018e14ac15480c912c60e244a240c7809e0842047cc2f0f4a1dfc016808f0d4a090204bc01901161a9402780550a52023c9c18019011600644fa8b4d0d7e0e245bb408f8a52025a027c0c7009e08fc047812918e6048457a816115cd013e09c804f0a560064294812c812f00b45d6404f818e01540168019009e31cc1c4856908d5013e063801902a6013c2b48984809f00641e983e70b12073404b8c2f0ad2030402787a90fa614a45b88c512882109c1c6823b053504e60038016825b022c4bd40c7800e005c0638019000e005c2b48440824700640a98121129613d449540558246015453c4123825a00b40038a7100aa048c531843f145d048e09191b10039048e00c8153024224cc514857109ea048c4d08c73144904b6016800714e2006402a881b067a20d48178019024e34445164127805a29ea091c02d02960202074c02d17b1015602a808f15ea001c00b8019082a034613d8834811f00b45844081877a023a02ac0190ad2013c16f8bbe809f00642b48bc1005b0204027802d20ea013c090805500320344013826d018603a409180190ad230bc81987ef02590156027812100320154526856916fd03a6915808081a3013c0749075009e04840688a36810341d4040411d80321afc4ea40bf96524e9c4ea4081809e012c0408173024e28da040c04f0096020409380190c26022c35280bf0b0a46c41c585a9107e1fe42cf811d17c22902093c04f024202041ed80190b12049c6288c2f018215a41c687a920661f4c3f7829b0432113c096c01917c22d52093c04f0242034600c8569165102fe0258a368103013c02a808102e62c4a040c04f009601548598a4d0102013c090805500320bb40ee4081809e015400c81670d4a022c4a9404f82a6020448b804f03c60202027c04f0ae601540688127003226644a780bf099204b41d0404f81a2013c496412781a201544b740d18102245c04080d1024e00640459337077a1a942c281cf009e04e409e82b7068a2efa09ec04f0032022c3528585077a4cdc0938139011e0f6c57a8cbf274d04e650988d90649049e02792f481a3013c02a801901161904352858513d22e3c26485a9106e077c5bf4081824e03441de804f00aa006497a808101160322096c5850d49049e068804f00aa)) (q (ReplayFast.packedGroup 6 0x4fb4991841d16250326057917a81872934068808313d22e3c25a8ae716fe000c5c5857901460ad430485470ef21dfc40b93ed091603d42198435170a15ec9ed408380ba020c0018b8b251a2dfc5c284350185020e0018c13171501760018b8b0996000c5c580c9170a034c4f480cd12de01ec2c8857b0106196c02e8da281a72aa40d980a101a202cc32d805d1c89034600184cb171503260018b8b0a6625bc06689e909960322066c57d209200b2064cb8f155215dc97080a10f3a20645bf805d0209031e2bc80a317e1030e79091fb1c9502c60018b8b248a293481980f7016e4c8c09b8593205e163c1f58731034e0de43a187411712198437b850b10fa153423d82e28127019422b408180062c0a033c00317a900b60218017035600b42bf809d26ed011e021801725da011c975402d80d6010c00b802d00ce0062016c003005a01ac12687e70cb62dfc5c2805d01022dda035d24f0086005c006806b011f4b3c007406b8086005c1df802d0086005c001808d123201ac0498003049a023c673409d89ee035a047c0030c6e023c049c093080e1fd43be8bbb114e2e9a04cc00314e902560018bd6811f1c4c1be815d192a0fd439487070de902360018ac680e7000c26d406b80065222016c043002e1144001802324ae0932011c043002e1144001802d0086005c035824d058e0abc3938c2b00461c84a2e40238006010c00b81510eb6067c13f802300ca1a84401406b8086005c0168727185633840a887e5004500b6079802c80cf16442d6402d8086005c03387130e16100401682af0e0a1c3c39383d3039206ac180806b0f621b5c03982f1088a0272039c7b1218a02c2035c043002e019c389872707a604440a8806b22b201cc20881990aa219dc0424073811e0654039406b8e4e010c00b811102a2019c01687050e1e0c04043871307a6066c0cf808f00ca49cc33b80950aa208e40e582790cd5019e021801707a606ac305808d0f62019c03583b3038a43142aa88b102ba064406192cf08020262061c043002e182c046859900ce0ecc2a885171162126c1e981c5031e233a046c043002e1c9c1e9811102a2147413888b10822115404640b1a1ea0a3c36040ad80062e9a04ec0870e3e515c137860081330ee4369872880d7056c035851c8117000c0458b02812f000c0608b02812b200c35a88728127000ca2a408f87a606ac08b810b011a159c360408d822e042c04a408b80062cd45b483bd068d010e02192c3005d010e9278042810310d478d405d971e2aa43248b7e8087000c59a80432562001a021c003000e017400c824d00862da406694868087000c1ef858b015a0df453a8043158e0da43c487ef2066479c05b885d0006085c91091b7240a440c27d80d3178d01be3a983df09a10176001800700322f5ca4380558006480c5b48c6f0dee18ea003d24f000e013e017804b80062cd2017c003005d011e1cd9312800f001c15880031606001c1588003000e011c0258bd701e62b1c1ed840319662da407384708097001c48b800e808f000c1aa8b8a800f00b49258003000e2c0a013c3db253a47e2003d24f0006001c1ed8a7523f240cc3f78788800f000c016800724962c0a003c007004e00b49258003079a29d406081a724ae2b1c90b8b6904ee0762016d24f001d009e013800324962e2a013ca4d15ce2dfc5c780c1003a41f4968865b05a24d8c55486491cf900765c2852516ed00660018b8a800f000c00385df249e2f5a003c003000d003e001824c800f2e2c9568b928007001c0f180470032003c013826d000e0dc400e804f0ae6000c163802d00960204526404b8032003c0139395000d00b6007826d003a0064013800706e24e0c01686bf168500b6163804b076e06ba001c0470032003c013826d000e0dc4001801d0b0a01540168a41149a0f94084402d8032003c013826d000e0dc402a804f008e0074016938316da071c17b4055800e00640078ccf004d013e00189ab008e0064007802704da001c001801d2706333c4ef4047808e0064007826d004e001c1b8802d14f61afc5c9400f801e013c2ee400f801e001c00c808b0d3a0064045800f009e000c0038b13023a04ec51b400f809e001c00c805d0ae6003c02a8587166e13241a68a8f15b601ba007c05d009e003c59b81c7162501be0f18a3680bb013c00189d480ab003c027c04f00aa01742c380070b861a9400b806f01b214c4310406f8ae6006403792e30efe20dc2d484c9013901be00c8945069a266202ec04f00060eb44964055809e00b4233404f8032022c02a8385009d015602a805d012d01a65ad935314cd017600e85290032001c5bb84710d7e2d349a98a5880ab0074294800313e9013e82f8006808f000c02a400f805a2ce2001c153000609b44ab8019008e013c0348003001d011e001896f0132000c034808f002e01bc49e805d000e0b241f78963009e161c1368019011a25141e18165106a16a43558047063d023e001896300ba013c003801927060afc49e408d809e0f9400180190d4a1bf40de949280d301a4046804f07be000c00c894519ae1fdc3f68003009e006420a8984811b000c4b7805d000e0b243214069800e010c02e400f92c611c4007405d80062664001804f00ba13240078587003206f419685a880bb000c0de804f04da01744b785dd011a) (ReplayFast.packedGroup 6 0x1d240468179005e012c008813d0592049a067c749011a00bc0258bed016a25d442382810102198437b80b7026e0f8463887df0fa643fa018c06700aa033c090802f00960d8409f83e30b1e0914115814d00f21dc407f803102210536090813f07c600bc02582d906c24f043d387dd02960cc202ac06702420064017836500960ef402a80952782052681987ef0375015600c804b077a4b3c115802700aa020209dc36d00f205ea098c12f038504a66cb81731d1d049e07d80a11d1e220c71c40c7818e000a092c57b232e489208ed225025d031e0978174814b01e4017804b077a031c09e800f023a1fbc3fa877d01b6005400b852702220494052808c824b04ec04083090242051419c411d805e012c27c8081005e012c21583df17da025206bc019001e00bc025811b020a0dac1de8485002e00c406b411b805e012c007801902360b1c1be848082370064017802d027a0234050808d00960df41b481848233029405080e8822f099406c80a113d9044e089818702fe358a089ce2b0302358206ec0d901ba02844f140cb8af643ca020d1610b5d00560068003002a06b406580ad00ee0102065c0cb0afe003400180d7808202b206ac11301ae0fa406a411387be0f6c06840918856012a00ac11307ee032c008802f001a0e1c00a40418a66044200ac11307f60fdc020800d005e024400a9147019600440a69073000602b403d814b1b810106007800d005e044c1cd80cb022e076ca5a8551026201040e541178196044c006802f012200548a3811707ee00441c3814d073651d443c81f50082072c73b86b32799045e006802f012200548a387610391044e056800f0226012401d859d022e521422e86350c6e07bc15390110d7a06ca08bc07d022600ec024800d022e02f40208091023211a43338d6d0d72385c00184890a66046a08cc113009200ec6cd41178b3a126c81c4113801a00bc048947508990246065859d024a044c13e857f01222fea065c0cb028503ce349800e81b3028c05289be8197032c006859d009e4bcc0018121027a019c1e28cbd01461e743bf877d0fe2067423f8018819700bc025800d000604f42bc80cb25e604841b3808c81974bcc0658019027600341658121010202b404493b714ed032e006800303c64bcc0a4813d014606f2062c4e302a5022e5bd80a313c90036976808b02ae067c0cd80c505f2032c0f9800d1ec5022e631939706b60df41c181570b3a022c89188b1196a003467082ad11a24bac1eb851d25da126c1a180d90032045c08c811d024e086c0cb40d986fa036409480f30436049e77584691dcd045e0788119023a1e2408b807d0fea086c3df8eeb08e6093a08ec14f01e603c408e41198252049c07881188117055c976808b244e16cc2a8849b2969022e97680b70dee0e0c1be939718c6022c00c41d18ea6285a0e6c39b2751072622e80ac838f1ca4420872e838713bc0c3817f1b0906f61e0839283770f649dc413189aa137409841b39bd211bc2328faa835f2ad407e800283532b2c0d489bf0ea60f7c9d78ab883532b1404692c3128a32242938ac08347023493f8aca833b0f64a12418b831602020b3c59b091a059c8bc418b8592003a0bec0e3203206d20bdce911b3205cea08942a82df38bc0c48e5e82d705ac0c581891af105ae6c481871d1105a65678bd90c922f020b2c62714c105864de830713f9033ea0a8094802305840088405060a033c040416182c20c140b2808c82cf00ec01c840882cb12a41e68011080a4c4c2a8829318c6000c2ce83f127aa4bcc182937b0a424f440778079029614f40254011802e010c948867514e605840b283cd0b421ebc00881c482c30c140b04165a522005c02183f1079a342c8c1817b03c100461f89419002207820b0c5f7001d057e1fb815f1091057616c80fb28b104ae0c4814680671394019908b0255056641e8031213d054e23690650ff505462838f24803705e40d9944e8007000c00d414f80060f520a6c00312d9052e00193588293000c9834147800634b20a1c003177504f60018a0e8273000c480412d80061d62095c0030a6d04a600189dc824f000c585412380062d4a090c00316d104760018b9e8237000c5d7411980062d6208bc00315f104460018bc6821f000c52f410b80062a32084c0031649041e0018b10820b000c4cb410380062ada080c00313cd03e60018a1081e7000c4f840e9800627ea073c00313a5036600189c681af000c57140d580062e32069c003177903460018b048187000c56440b180062ea2041c3c7190901de04e903680bb0d9409f83dd01820cd2028c7ff1b5500160018a4d171612d40028b8916ee132c5bf8b8f00a241d45c982f70a5a25bc02189e90af2028c03e80e30eee1e04058801c80a329342c68ae7056a05ac02189e8800b2ddc002896f00f64d22002ca4d0186034402e8083259a2e4c1f5858f13d22dfc0518b8f096a034c9528741000a04dc0ea87a50f521dfc3be8cbd27da2c4c07a8383034201d4071400580061bdc331866507d6163c5bf80a30af22e2c0bc85910a0223b428e91230a36112c5c284cf086a03545898cbd02061e5c3ce879b2066204440c881f2646075c08284e900a2191c34a86cb000a11e42de814700ee0ba206ac6f70f6a0e0c19d8b431e0a0ca475c40d390fe22143bf87ab197a))) (q (q (ReplayFast.packedGroup 6 0x602d819301160d5c0008017036614240cb8eb8817f16bc2bd83830a71022e0dd8f2502c63c6202dc19501e604040c981ad00ca023c4358383036e03341ad80850072022c458871f0e4206f402d83dd037e1d4c05f8a16837f2cdc5df87890fe21dfc65e8a12837b3c840cb8f368117489c079405b971e01fc74a8e4300b6022a080c03f020106ee0b581971e2906de93f80f28367142475e41ad8b2214642a885ae80b315ec02c40978aa6025a0d5cfaf02c63eda0d4c16b1f55033606680f282a3054475e411b82360202079c37d01e600c20cdc213002d006e237801a832f11b400d407d80fa006a0c6c4bb00350616263801a82ff11d400d417b8a5a006a0b9c525003505c6232801a82d7118c00d416588c2006a0b1c45b0035057623b801a82af11cc00d415386de39b2053c373014d037e3a980de800f0a4c003414f9002197a0a6c4690035023e60e808e82974fe499441198a66006a020c591008104560b28a7881db06840ba800281c320340c1816a8163066405840d181a205fc0c38d8e81a33a2c0c08d7e817b02f400d404d809a2efc77e8efb0d463be2056c0650926032c22b407f8c62006a038c07f003501be22e801a80db10d400d405d8d2600c2014c255078e028413481f90095006e02e8029163e038400d811913ea334c2bc8b98805300a400d806f023227d44bd8ba301fa4fb45cc402986921a34056928d015a15ec1e486f307021cbc39486190e360b9436a92b5062d006e070801b163e02b43cb9033005201c40364029805201b400d8b1e80db12a452c402980361e5c81981cf00523394036814d169901b61bd87130e5a1ca42f7806d205a1d9c370861d26be0b2431c406d8e263394056801b0f2e40cc5909323026e17d4036402980de2c641e48381248628ec068401b8f2e40cc0568029003603845d28071a31a1ac403840e180de25ea00dc06f12f602b452c8c7b00362eb421685408037006c0568029002e2eac63d80b70f2e1f643e68459169a490c1e581e3156203b45774071969a17a45d6402981c22d340568591003604644fa83c505de1e6c3eb879500de000c07d836102ba07dc08a8a5907e207ec63d8c4f244e16cc09b812f00e20634748849b00ea4f840208029066504563cd87d7023227d41e2815d06c203ec16c87950f2e1f6409f83e3066208dc0c640e1815a006c177837b0e261cb439485ef251a0d4a036c59106f61c4c28d827111621594070401b823227d408a806d174601bc4bd82ef06f60db400d406d8f2e1f6481980ad00de2d344bd806d189e052c52c814da7822eb2036c06f12f604644fa80fb05de2e8c0978527174a2e64037897b023227d46728bad2782028c0368a588297313c60d8c8b19ca1bdc00b8ce9048e289a08ac1150159049ea2d945e820f0ae4a0f406f815a16cc92a838500de1ca439786bd005101be09380ad020e01bc2f786390b9649342a78c5480df049c1c281190296417c902806f0166390c71d82431c69052e1c280ad0d9e041c09392550232164c91285af18aa0b3c79d85510aa615542df85fd079618a4921926322e20734175945b03825352093c0ad0b66132c05685b324aa0e1401a8385257e1bb41a4814b175a2d345d286fd000206dc093414b8de24aac1a483ef015a0e142c892270aa218fc093804123ca1cb2093c71d0e8a4ae4189803d2391046692780ac80bb01745bb40b98aee173a02ec05d175a04640938693017202b2093c12715dd0466056811902964b3c2ca414b824e02b408c80b915d9049e83a811980ba2eb208bc527002d017602e8bab020f49fc056405d9732041c02e8a58820f1d4c34983df015a100c08389f5275e2e62083c0cd0006022403c8d9701ef0b4c0df82d481c31ca414b872c81a30d245a68171276502fe1e084070fe21dfc05f876d285a2eca058c1c30005025e2ad85ae80f70dbc1b6810680df045c985405580de100c349805480df013c1b583bd07ba10ac24287ef002e40cc967806f01a2025c07b406f87ba10ac3fa877d0fde40cc06087bb016201ec07084bb01a5015606b805480bb0f7402e8003024e27d465c93af01821d4c57790751759017605681cf00de2eb402e907515dd01be0bc84c107ba1d4c16f806b275e2bbc5a689f50b2601bc58f842b0c1e1fbc3fa80170efa19ec558829518bd01be0d5869302c60ddc130806f0231049e20180cd023f00bc016405d8bd22d3402e8a588173323c95689f507b6047c5df8a57274e03043cb903323f202e208fc9f514b22e640608cb88173074c05c801680474b0c01141198bd206a45594101888e125c22240a785c20fb4053408da45600c2037c4030d2601ba036c749016638b2035c58f023d019e03381070782039a033c3bd078a0402018c031020a019c0368121005e012c374806a80db019c0188105029604641c28121005e012c1af808d013201b4772408d8102052c08c838502420f84017804b06be0b640d38483018208ac9b886d90596338c04694790f9e109208cc121005e012c035c01900d60ef409e81bb0fe21dfc9d38142819f036408c81028063033c018812100320264017804b024e0532052c0a50285049e093809512ea1bdc2e441278dfa1722067c03100ce0264090802f0096004409e81a50e92033c0468095024e020413b87db08b2053600a822a824f) (ReplayFast.packedGroup 6 0xbe0c381811d1900b628e80ba804f042453c4025885e2fcc6044011a12a00248c3400f801e00440039255004a0414027802f001e00440038079025100960078039002100664138332802300640078693006200bc02a802d00ce004401280170096026408d8369004d0156190800f020a0154048409580e20614071409181320044090408d96fe1d4c5e0408181021232012c00f1a0e0092040c001228a11549598cc080f7057400d8ffa80eb0dec62786f30956030c2e8872f0e22343c31c405d87020cfa023cecb0a124012009c0130109004696d8047005e012c1bd80111966000c027813a808f011c3b2801700ba017e0bd800280bb4d4c0238765008604f402e80a30285017606a8047005e1d940218067027a055402580190f121fc43fa877f0efa06d407a84f100ea3cfc06d4047801e009400382fc804b0094082811100ba011c9798116804b1a4c018802f0222012c012805f005e00b409e80d501e2006202fd353008f00bc02380990222012c09e80250d260254a16879720661eec01880d70101011e00c802d0132015408240258d260232011cdbf1da6376c11a80251ba50056008801500be008c2be804680bf0054008811e802b0054017800300f6017c085407b80f6132c87440158562005203dc01101ed0056001801100f600541c38ef300ba1c5a00ac0150122004405480a5292902a600880ab2929024600a809101560296054815e8123000c00a910502150056158800f0022000c05283d3076607142a7801901ea078c00a8017122e035404887f30f2a054c09b814503c20fdc09040a580225254008800300f63bcc1c383f70b4240e405b80a480bf017c030810d105e21b202fc597223e078402f839b27a1013e027813c824b05c40b581631b2e3bec8c48ef4824738cc0c18e5e821f06140c68bbe8107020c00d81711e29042e0388d9682131d4c53d41078012115a081ccb70036027a07dcfef02e237fa07cc161137e19244ff40f3941203ec077cb2f01fa2752074c16b1b39039e0738ff702fe3812073c14d0036386204fc09f1b41033e0678f2081a7153c2a8916c819f006c6d540cd8e262332061c3770de651ca027c0fb009d03060d58197035102960528018817f1cbc81b883b247102ee0bd8016815b38740cb8e0480e7126c039409f832e366a04dce1d02d6384a041cd9d02c6366a039c82709320af2021c043002d016e0368e3c8093022c024879080af38440b18e02804b01cc30d8025296601f46c380170a121c846f1402580e6015c24d80251da61154249849900fa020c02d90a51ba9020e6ef8d7517ee2fd42cc80cb01060af46df82990101020e89691352245016e6ee8ddf0c7a178c28081e70e463784270805b226a37946f1873f0c1a1e3202dcddf1aea0af46df829915f9015e02b85f100e6016c84a8009088d016e012807300b6015c04191152149020e0078e29094e1b1202dd1ef00af015c0bf814d1ba9015e6ec801b1f590096769807300ae186c390872300b602b46ec8de31bc205346ea808322ce1b2c2f385ed06061914012809b013e003c71486ad0942377c2cc860d0e7e112437f90a51afa21a426f82fb0dcd02b60bf801b1f5a459c04d809f001e42940ac8690813f4454432409b80c638a2041c5010a1252cc6c340738106026c0b881631baa01cc98b804910ca1adc3918439001d026e041817100e6058c6ea85f11da6079c6ee85e30e421c8c6f18de51bc2141430886cb0a3e377c31e873f1041020e0398dd70e42020c35b931e81073efc00d8fab0be23b4c0f38fb90bc63f043918fbd0d96147c7dd860d0c7a1cfc34b8805111204b2039c0731bb205c47da407382ca05fc6eb405b9bca05fc7e24029807e111c44b85bf0159001e01484a924fe0b2c003805b01b202cc16486930346012c0fc807280530b2c003805b01b202cc03e8d65059600a4908920f0bfa0224000872e805301f401482cb000e016c06c80b31ace020c16493aa810700a4165805b0166020c43b84cb1db5020e01482cb000e016c06c80b3059200bc039ce35243648748db894c805349fc165800700b6062c017807307ce03040148237010626fc0858cbd0f2e505481987bb0185020e12a81f90536039c7c587ce80530b2c017807300b6062c060800701b2036c3bb90330f761de43e1941501f200a4061405ba49600e634992910061001e93f80070006016c16581030272095403c941501a61cc41f480830022043c0d380c10f7600bc3d287a902121f0ca3c877d0f7e1f4c1b681f9078609ac16d82dd01b6087c128824921fe176404f809b043a00e2041c103019e03a41e3804f01f607e405d8082800f016c165927f005e040c084825503f20f0ca0a80d30e62001c06780e9283e06943e09229024632cc083810e800f0424165810305920f3400380ef002e059c09193b70621016e93f818a809b0f241bf8390807319a42d84001870a06dc0798193019a00042cb911f03c2017c6f6938707360e9c1fd803f00720b4c045800d09360a1c22b930f0099000602d80f3032a049400080f30326065405f8a6904161c7c00b819b9162489a080c9a9275e297205fc0cd01160194079850108ae0d5c2c985cb0b7e02fa066c0f303261c842c985af116241740cd40018002016e0798593244a225a000c00100b6064c82e87210335)) (q (ReplayFast.packedGroup 6 0x11c0ae8e231b7a360c0108032808f40347ba8e651d66099c019402f801201ec6688029005e13cc0bd8181002e026c60c810a8013002422580390052141c0288016801300e40048051002e210402340938062000a028c4530a39002602880950012024c84a4095a30e014404a801b012600e401480170a1221047124095807200a404a80170a1221047fe4095805238140c080938156000a014c0931d9e014c7668c9b193e065c0b5815d1d923b2c0148d90812702548c48ec902c63b2c049803b20b902560298ecd1b22326c64f801b02e23b2476590a50022026430340938112364400d815d1d923b3c41d802f000500ae01880ff05a600fa012c02b004902369e7914680bb024401c805d011a04e4047801725b62dfc4ff8b550782309c53081492319017602e80310006298407881191765017602e8031000604e401c8bbf096a2f042c780710b722bd4044809316aa0dec82f81c70cb6028455c868700ee0cdc1558860812727fc0188003278209d43d48b290efa0e0434480a1012901fe1e4838107da0b843898429019a052c986405da52e0174530849d1089017696d8b55011e005c21886f70062000c2c684950a4e2ca402e8bb2807f00fc029c0ff021d00fe000812b01ee04940298fc3023605ac01f84471f6a16fc049405380a603dc07940538256030424c849b024a04ac06080930c0620f41ab801701ee05e401e8193027a014c03f81970259014e7d78fc91cf63f2c7c08fa11f8e0c9c0f48053053208943db87b910ae04ca09ec0ff0d5d04ce2f0863d100a1be4337412d9f5e08f47bd412b8256005c092c125007504ae8c48ef50a0241740b18ef682373eb47e18f9f02563a8a07bc18f007901fe7cd8fa1028e3a82037c0a501ad006601e80ff033e0664037807f083e006400b80f70e42324c10940f7866620f40a84019807a067c1be80ab003204b2037c03d033e0e0c0cc808101061c8c0559095027203dc099404d81fe284a025c4c10146499c9f6403d807a012c05280d7112e022c1ab80010e59012e07f803d20ba005c4208212807b00ec08d844b0b8900c6048804b24aa00f4000803120ba01d402691c0809700f401880010096022c1ab872c8097029401e80d7112d00f601e83850e5a1cbc0d0819f09e642ac037403d807a03fc1c2925500ea00d431c403d8c3600c4a59824a806303fc018838500ea4794018811b0aa203fc22991b4806300c40a180010e5e1b8c01d844b011500c61c2819f034200f43968761006100f60cf815b009602a404c84d5007a0bd2033c0671b4205c4792412981de38b2050c12901b202844ff412981b22ae208fcc09032e2ffa046c08d177d03fe01c809081f714246c6404980921752079c1a1007e4722077c0ef05de03fc07940ed85aa0ea416940779b4605c403b8f26819320ec076407780ee006c6d14077819201dc6a78d270be20c0a03bccc500ee124c78d80e901f6032c852810b81621c9207dd08f021502ae0cf8721025101de03b80ab02fe3fd203bc0ab0192331403b811f0196429407d411f802203ea03bd08f00ee042e41e801102d901de2a980ab0192331403b80fb82fe401a03bd0a5107601da055c0c9198a37f470d8c0b0be2110c223809900124254879849301550326662815d1bfa302c0ab8e170192387c074cd1d014a124c27540b1892642ac0658761016103260ab8e17181618ac662908f0192026418d816c8193423c6dc81571c2e302c3158cc523f611143b084431ade00246c085bf05f600e403f816d177e2cdc8ff91dd01b102b60568e1302ca3862056c17f02e23ffa04fc09923f5020604f815d010101ee03d80ac818b03140b180fa812f200486540818102027a042c03b0111020600d8f1880cf05740744049813202aa01ac04d00920b542df8617014a019c04c844300921abc0268097096604e408f8083000203246f68035225e0f3c1a9404d8092185c2df85cb01220e1404b8139006a013405284b302164c7c064808080c301840bb8084809b01240488385006a185c2df85cb0099031607d801b1c1901361c281a123fa067c04b80a50966042c98f832b009902066f6804d809a073495540498d7a024201ec1b1052100ee01e803b012100f6054806100ca52d42a88066807704f40008179010a00ec01e80491d523a9c0a281971d5901262808049018a3c12024cf0b028a3c1a01ec001010a020401e8049104e1d140a2c61b007201d431c4049807a3b6404080490a7608d47744049800201220a1c0a90132135415082f3010904f6054813d0542410a09ec03f00021d848e4401388a601d432a400b8016004a09dcd9b1dce08dc76b40758bde021c394400f80ea003a09cd24f001d04b60d6800e8253066c00740298052003a02cc059001d02fe05f800e824311440074097812e003a020c041001d047e876800e823b047400740cb8196003a08dd227001d03ae075800e822f1964007411197ce003a086c439001d042e62a800e821348e40074105a992003a07bd4cd001d03c6627800e81b74a3400740d7a44a003a06ad24d001d030e42c800e816f445400740aba192003a054c591001d02962c9800e813315ec00740918b66003a033c5af001d01562d5800e809f15f4007404b801e15542ae85ae8073132c00740318a2a01ba016d095005900be01793d71b21) (q (ReplayFast.packedGroup 6 0x14c0008007004e017400f803307ba15e405193a700da1e5c3ce90331032122c2a3805103a90056003804700050036002801503c60094022806f005e0034025402f800e000c021802f01ca1d4c5958a0101722ed2021c07100a6007c02180a3078205f2012c02507fe00040244025804a012e00b800701e205cc019402580ba0054003800d011e171c001801f274e0f043bf87f1033a00943a98b6e803300bc0258018808f03fc023403381fe00ca013c0ff004d012e07f832e803f03fc00f403f81fe2e42018c0ff0cb5009607f8b6c804703fc503401981fe2a9a007c0ff05a100263248aa8800b001c06a8005001e023c83a801702e60022007c00f01fe013c5df801900460264012804d274e00c43cb8017205e05ec0b9827b186228b401f80028063029407f8bbf0aa24e9c3cb8c5f14f1009607f8bd8804703fc5df804f05260d1402c8a14803303fc5c7400f81fe2e3c07f81e3009e284c07f8bbf068a2c1a004c0ff177e02640278b8315f60d145034005800a003c06a8099178201140044005801e035404c804f000a0064004805f07ba29ea004c08f25b600840678061001100660f1804500c500160078b93008a0014048400f81aa0264012800f00060064018800d02e6005a00cc0d5001e000c0258025009e00644f481370982026402780a3149a00145c293232742390463387a50cc2516c3bf80c327da008c2718f16801f009406a804f13d2012c01280d501322e1407e800e80972dfc012c0d507be00940f1804b07824ebc5a587ef0fe240bc02a8003001a32cc00b8c3104ae2b6202ac77f01320972025c02501aa02640278a090232019c001402581aa155c2aa804f0096000c034802500aa04dc4d5813f0282277c0698016804b000c03483df0e7a02642b685570aaa013c1e093af20422d2c3f8877f03724ffc10381af020200948278b5080d30f7c04c804f00b20f049d78b4b0fe21dfc9ff8af305be040202cc04f00b1012e06a85570aaa013c00c81370096015402cc0591355012e00c813707be1cf41e093af16961fbc819804a80ab26ac02a9323077a3d2481989d50fde413c207836313bd019e006801701aa026402781731411018e9f8805fa75e285a02cc0ff13920b7c5094055a64640cc3f7930480a304dc01c404b94c24c8c5e04049a5b20a9404386f10e5d011642380b5093a0242021c0ef0005010604c80be807f03fc034403d81fe4c7a018c031170900b607f8638802700c45bf400f80f2012a003c001014a035c0528093000e03ac018800f01fe00f409793cf095242040098841005900f6049817500620222014c3570115003e010808b014a1cb40758031001e023485591010125003e0108080800f001c389872d00ea1ca407f807f0c72186c0888352800f001c07f8028800f02940078007012603ac01880b3015e417c053882f024e0382014c793014a003c003809325b603ac01e80f5002e196c050812302d203e408a86b102821e94014877f27da017201ec0a5001e001c04980eb002e196c050816f022a050471581891c61003e052809307da03ac018884501e212a420d80c7023a0f2c21d80a10251001e0188097012605d40528031100203ac0a790c3205a001c0074039807a067a017c0ff177d004601880ff20ea0b4409c80b3007e35a46148737005e05c40ae8e531caa396441d80e9214a0414008402f81660b4401f801b1ad100960358bca804300048528d1d0e5d007e4f481d11425000601280010042019a000c01f0002017c00b4001803e00040218021005e02bc22b85bf0cda0202017c02f003e00041c1837d004202048e184990062126c01c883d008201cc16a80ed039a4c5c3578106808300c41698dda805f008400f8025009202f2012c0010111008e0228416803f024400f837b02420e04018844b010a008424d8003108a008c01280db026100961a085112236491c02c8d1c8047112c04280210101007e011844b010a02a40108003004a007c05e8055022e0174432809f1a3a1d8403b834101a2121c08940258046008424980390006112c042808f008200946688009068200bc0744025811e112c0428003092601c45f480510132032c04e802529ae1c92028c039008f04640194041820601ec038811f0232032c0194023812200840548023211e010406b8d1c8083339c413844b010a1c9466d80250161008e22580850101008639080230082008407f8001004601f41be8017008e17c485284470c7203c40bb83b50a0a03ea023c0210002020c011c047004203fc98f805d0002043c1be81390c36324c31c85f300a2425403180af104e029401880ff00fa008c9b682d505a6124c24c81cd04b23d12028c02101fe186c31c85f306fa209c649804700621c8c02e8001011e0424019806d0275011e01080010e4600240c8810d214a033a010c089000601c46d58089012203fc010403397962f243a98b8480434c7c03b800300e2029406b90a50232020c24c8bc90d2e3692004c009007a0222004c009003f02b4073801f004240240bf8e1c804305740ab8e18803f004405b90a480130024010801f013605740b89000803f00bc03d8cd10162423c41e801e805f30640ae8d56804300bc004807b005200cc28480170152448c8f9886523f601dc68e80330a1201ec3b08020806738940ae900e8043) (ReplayFast.packedGroup 4 0x378001000a000c09c80b30012014c010805d01b2001c00680e300b6002a006c005000204e402e80d9004202cc00d8e3c80171de43be877f0fea4e9c4df802301be282a003c1390166001c83a8011001e395a001c0150006023c05d4009800e002400e80168013001c5c280090232000a004c007011e008409c80dd0166004c018803300da398c004801880030014000801f0e5a01d4005932f0191002e002800d0016000400f872d00ea001c01688e10c36185c062803d00fa01dc02b86970e7e00fa005c01f00021cb403a800b011200b430d80348017007c00580010e5a01d4044802d006e00aa005c0010e5a00f4000872d00ea0e6c016861b0112002c09c802b289a00d482b401f800204e400f8025004e023c0148075046200f409a4027804a000401780390e3a022c013844b00ca00ec8a39101000500e60038001008200cc01c808d041500e607b820a805f001c01283570112022c07b871d09f6082c0194027a156022a012c0010042343c997401f803e01bc010401f8106007c06a80072156000404c80470072000a00fc06f004d0036002800d0272007c470802f00020094396402f803e01bc01388e100020084012808a804f2384047800100420d5c040802580ea00b200fc06f002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31763 : (runProg 6 (evenMask 217) (s31763,get4 s31763 0) p31763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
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
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h24 h44 h62 h72 h80 h84 h100 h102 h103 h124 h126 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31763 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7786 u128 128),(R u1 Z5 1)⟩,⟨Z901,(R Z5164 u102 102),Z901,Z901⟩,⟨Z1604,Z5994,Z1604,Z1604⟩,⟨Z2574,Z6845,Z2574,Z2574⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3883,(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1135,(R (R Z5429 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6232 u128 128),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2823 103),Z7125,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z476,(R Z4601 u102 102),Z476,Z476⟩,⟨Z1335,(R (R Z5575 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2189,(R Z6476 u24 24),Z2189,Z2189⟩,⟨(R Z3023 u60 60),(R (R (R Z7432 u16 16) u24 24) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u44 Z574 44),(R Z5023 u102 102),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u124 Z1452 124),(R Z5724 u102 102),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6759,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3399,(R Z7572 u24 24),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z945 20),(R (R Z5220 u62 62) u126 126),(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R (R Z1658 u80 80) u128 128),Z6036,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2613 113),(R Z6877 u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4151 u100 100),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R Z1172 u24 24),(R Z5454 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u103 Z2016 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2851,(R Z7227 u24 24),Z2851,Z2851⟩⟩,⟨⟨Z501,(R (R Z4715 u62 62) u126 126),Z501,Z501⟩,⟨Z1360,(R Z5616 u100 100),Z1360,Z1360⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨(R u124 Z3087 124),(R (R (R Z7452 u16 16) u80 80) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z5059,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),(R Z5770 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6787 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3458,(R Z7637 u24 24),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),(R (R Z5256 u62 62) u126 126),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1758,Z6094,Z1758,Z1758⟩,⟨(R u113 Z2720 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z308 8),Z4322,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1199,(R (R Z5492 u62 62) u126 126),Z1199,Z1199⟩,⟨(R u8 Z2046 8),(R (R Z6326 u16 16) u80 80),(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R Z2888 u128 128),(R (R Z7305 u16 16) u80 80),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z519,Z4959,Z519,Z519⟩,⟨Z1391,Z5658,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z6600 u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3234,(R (R Z7486 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨Z715,Z5101,Z715,Z715⟩,⟨(R u29 Z1503 29),(R (R (R Z5816 u62 62) u102 102) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2507 113),Z6807,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3527,(R (R Z7659 u24 24) u128 128),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3843,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1823 44),Z6172,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2787,Z6989,Z2787,Z2787⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z4492,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u93 Z1281 93),Z5531,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2150 44),Z6406,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R (R Z7410 u16 16) u80 80) u128 128),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z551,Z4997,Z551,Z551⟩,⟨Z1416,Z5694,Z1416,Z1416⟩,⟨(R u109 Z2322 109),Z6714,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3320,Z7516,Z3320,Z3320⟩⟩,⟨⟨(R Z773 u80 80),Z5137,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z5962,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2528 49),(R Z6826 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3587,Z7709,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7807 u128 128),(R u65 Z19 65)⟩,⟨Z927,(R (R Z5176 u62 62) u126 126),Z927,Z927⟩,⟨(R Z1628 u24 24),Z6008,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2578 49),Z6850,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),Z3888,(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1143,(R Z5433 u100 100),Z1143,Z1143⟩,⟨Z1943,Z6254,Z1943,Z1943⟩,⟨(R u103 Z2830 103),Z7177,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z485,Z4649,Z485,Z485⟩,⟨Z1345,(R (R Z5586 u62 62) u126 126),Z1345,Z1345⟩,⟨(R u44 Z2199 44),(R (R Z6492 u24 24) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u124 Z3030 124),(R (R Z7436 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u44 Z581 44),Z5036,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1468 29),(R (R Z5741 u62 62) u126 126),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),Z6768,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3413,Z7579,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5226 u102 102),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6054 u24 24),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6889 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,(R (R Z4182 u62 62) u126 126),Z281,Z281⟩,⟨Z1179,(R (R Z5462 u62 62) u126 126),Z1179,Z1179⟩,⟨(R u103 Z2024 103),(R (R (R Z6301 u16 16) u24 24) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2864 u24 24),Z7239,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z505,Z4906,Z505,Z505⟩,⟨Z1370,(R (R (R Z5623 u62 62) u102 102) u126 126),Z1370,Z1370⟩,⟨(R u44 Z2247 44),Z6556,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R Z7459 u16 16) u80 80),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5066,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1491 93),(R Z5782 u100 100),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2459 u16 16),(R (R Z6791 u16 16) u80 80),(R Z2459 u16 16),(R Z2459 u16 16)⟩,⟨Z3464,(R (R Z7642 u24 24) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u20 Z1010 20) u24 24),Z5262,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨(R Z1762 u100 100),(R (R Z6112 u16 16) u80 80),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2750,(R (R Z6944 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨Z343,(R (R Z4362 u62 62) u126 126),Z343,Z343⟩,⟨Z1236,Z5502,Z1236,Z1236⟩,⟨(R u8 Z2050 8),(R (R Z6336 u16 16) u80 80),(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2892 u128 128),(R Z7361 u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z531,(R Z4969 u100 100),Z531,Z531⟩,⟨Z1400,(R Z5666 u100 100),Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z6620,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3259 u128 128),Z7495,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5113 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5848 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6812,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3533,(R Z7674 u24 24),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3852,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1116 u24 24),(R (R Z5296 u62 62) u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u44 Z1829 44),Z6192,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2802,(R (R Z7068 u16 16) u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4508 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1293 93),Z5541,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2161,Z6416,Z2161,Z2161⟩,⟨(R (R Z2972 u60 60) u62 62),(R (R Z7414 u16 16) u80 80),(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z557,(R Z5003 u102 102),Z557,Z557⟩,⟨(R u20 Z1424 20),(R (R Z5700 u62 62) u126 126),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2326 109),(R Z6719 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,Z7522,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5146 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1568 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2532 49),Z6830,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3594,(R Z7731 u128 128),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3656,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z931 u84 84),Z5186,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R (R Z1632 u16 16) u24 24),Z6018,(R (R Z1632 u16 16) u24 24),(R (R Z1632 u16 16) u24 24)⟩,⟨(R u49 Z2589 49),Z6854,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4083 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1147,Z5442,Z1147,Z1147⟩,⟨Z1950,Z6280,Z1950,Z1950⟩,⟨Z2835,(R (R Z7191 u16 16) u80 80),Z2835,Z2835⟩⟩,⟨⟨Z491,(R (R Z4686 u62 62) u126 126),Z491,Z491⟩,⟨Z1350,Z5603,Z1350,Z1350⟩,⟨Z2230,Z6510,Z2230,Z2230⟩,⟨(R u124 Z3034 124),(R (R Z7442 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z594,(R (R Z5045 u62 62) u126 126),Z594,Z594⟩,⟨(R u29 Z1473 29),Z5749,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2409 109),(R Z6778 u128 128),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3430,(R Z7587 u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z986 u84 84),(R Z5237 u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6062,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2647 20),Z6921,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z4206,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1184,(R (R (R Z5471 u62 62) u100 100) u126 126),Z1184,Z1184⟩,⟨(R u103 Z2028 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2872,(R Z7247 u128 128),Z2872,Z2872⟩⟩,⟨⟨Z509,Z4922,Z509,Z509⟩,⟨Z1381,(R (R Z5641 u62 62) u126 126),Z1381,Z1381⟩,⟨(R u44 Z2255 44),(R Z6568 u128 128),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7467 u16 16) u80 80) u128 128),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5089,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1495 93),(R Z5798 u102 102),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6795,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3489,(R Z7647 u24 24),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3811,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u20 Z1015 20) u24 24),(R (R Z5268 u100 100) u102 102),(R (R u20 Z1015 20) u24 24),(R (R u20 Z1015 20) u24 24)⟩,⟨Z1789,Z6128,Z1789,Z1789⟩,⟨(R Z2759 u62 62),(R Z6971 u24 24),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4415 u62 62) u126 126),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1251 u72 72),Z5516,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u45 Z2089 45),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2927 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z542,Z4978,Z542,Z542⟩,⟨Z1408,(R Z5673 u102 102),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3272,(R Z7502 u24 24),Z3272,Z3272⟩⟩,⟨⟨Z741,Z5120,Z741,Z741⟩,⟨(R u93 Z1532 93),(R (R Z5858 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6817 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3539,Z7688,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3857,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1121 u24 24),Z5302,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1834,Z6204,Z1834,Z1834⟩,⟨Z2815,(R (R Z7074 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4547 u62 62) u126 126),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1309,(R Z5550 u100 100),Z1309,Z1309⟩,⟨Z2180,Z6432,Z2180,Z2180⟩,⟨(R u124 Z2987 124),(R (R (R Z7422 u16 16) u80 80) u128 128),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z561,Z5011,Z561,Z561⟩,⟨(R Z1436 u60 60),(R (R Z5708 u100 100) u102 102),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u45 Z2331 45),(R Z6730 u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3337,(R Z7538 u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5152 u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1582 93),Z5978,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z6835,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3615,(R Z7740 u128 128),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z936,Z5211,Z936,Z936⟩,⟨(R Z1654 u128 128),(R Z6026 u128 128),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2603 113),(R Z6862 u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z249 8),Z4122,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1167,Z5447,Z1167,Z1167⟩,⟨(R u103 Z2009 103),Z6288,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2843,(R (R Z7200 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z497,(R (R Z4701 u62 62) u126 126),Z497,Z497⟩,⟨Z1356,(R Z5611 u100 100),Z1356,Z1356⟩,⟨(R Z2237 u108 108),Z6524,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3044,(R (R Z7447 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5052 u62 62) u126 126),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 Z1483 29),(R (R (R (R Z5759 u62 62) u100 100) u102 102) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3452,(R Z7622 u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z993 20),Z5246,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1730,Z6078,Z1730,Z1730⟩,⟨(R (R Z2677 u84 84) u100 100),(R (R (R Z6934 u16 16) u24 24) u80 80),(R (R Z2677 u84 84) u100 100),(R (R Z2677 u84 84) u100 100)⟩⟩,⟨⟨(R u8 Z302 8),Z4236,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1195,(R (R (R Z5479 u62 62) u102 102) u126 126),Z1195,Z1195⟩,⟨Z2042,(R (R Z6312 u16 16) u80 80),Z2042,Z2042⟩,⟨Z2879,(R (R Z7297 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨Z513,Z4930,Z513,Z513⟩,⟨Z1385,(R (R Z5652 u62 62) u126 126),Z1385,Z1385⟩,⟨(R (R u44 Z2266 44) u60 60),Z6584,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7481 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z694 u16 16),Z5095,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R (R (R Z5805 u62 62) u102 102) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2496 49),Z6801,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3501,(R Z7655 u24 24),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z5275 u62 62) u100 100) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z6148,Z1819,Z1819⟩,⟨(R Z2782 u126 126),(R Z6976 u24 24),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4463 u62 62) u126 126),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u29 Z1255 29),(R Z5523 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6362,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z546,Z4990,Z546,Z546⟩,⟨Z1412,Z5688,Z1412,Z1412⟩,⟨(R u109 Z2318 109),Z6680,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R Z3285 u60 60) u62 62),(R Z7508 u24 24),(R (R Z3285 u60 60) u62 62),(R (R Z3285 u60 60) u62 62)⟩⟩,⟨⟨Z750,(R Z5129 u102 102),Z750,Z750⟩,⟨(R u29 Z1554 29),(R (R Z5871 u62 62) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),(R Z6821 u24 24),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3572,(R Z7696 u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z158 8) 20),Z3875,(R u20 (R u8 Z158 8) 20),(R u20 (R u8 Z158 8) 20)⟩,⟨Z1127,(R (R Z5308 u62 62) u126 126),Z1127,Z1127⟩,⟨Z1841,Z6220,Z1841,Z1841⟩,⟨(R u103 Z2819 103),(R Z7110 u24 24),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z465,(R (R (R Z4582 u62 62) u100 100) u126 126),Z465,Z465⟩,⟨Z1323,Z5567,Z1323,Z1323⟩,⟨(R Z2185 u108 108),(R Z6460 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3011,(R (R (R Z7426 u16 16) u24 24) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z565,(R Z5017 u100 100),Z565,Z565⟩,⟨Z1445,(R Z5716 u100 100),Z1445,Z1445⟩,⟨(R u45 Z2338 45),Z6748,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3393,(R Z7567 u24 24),Z3393,Z3393⟩⟩,⟨⟨(R u20 Z894 20),(R Z5158 u102 102),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1592 93),Z5986,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),Z6840,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3619,Z7754,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R Z7795 u128 128),(R u1 Z9 1)⟩,⟨Z903,Z5172,Z903,Z903⟩,⟨Z1606,Z5996,Z1606,Z1606⟩,⟨Z2575,Z6846,Z2575,Z2575⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),Z3884,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1137,Z5430,Z1137,Z1137⟩,⟨Z1936,(R (R Z6234 u16 16) u80 80),Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z7128,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z478,(R Z4608 u102 102),Z478,Z478⟩,⟨Z1336,(R (R Z5579 u62 62) u126 126),Z1336,Z1336⟩,⟨(R u44 Z2192 44),(R Z6480 u24 24),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u124 Z3026 124),(R (R (R (R Z7433 u16 16) u24 24) u80 80) u128 128),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u44 Z575 44),(R Z5025 u102 102),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1455 124),Z5734,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2382,(R Z6763 u128 128),Z2382,Z2382⟩,⟨Z3401,(R Z7573 u24 24),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z954,Z5221,Z954,Z954⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z6882 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4154 u102 102),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R Z1173 u24 24),(R Z5455 u102 102),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u103 Z2019 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2852,(R Z7230 u24 24),Z2852,Z2852⟩⟩,⟨⟨Z502,(R (R Z4730 u62 62) u126 126),Z502,Z502⟩,⟨Z1362,(R Z5618 u102 102),Z1362,Z1362⟩,⟨(R u44 Z2243 44),Z6546,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3093 124),(R (R Z7453 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z618,Z5060,Z618,Z618⟩,⟨(R u93 Z1488 93),(R (R (R Z5772 u62 62) u100 100) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2424 109),(R (R Z6788 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3460,(R Z7638 u24 24),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),Z5257,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6102,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2731,(R (R Z6940 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z340,(R Z4329 u100 100),Z340,Z340⟩,⟨Z1200,Z5493,Z1200,Z1200⟩,⟨Z2047,(R (R Z6328 u16 16) u80 80),Z2047,Z2047⟩,⟨Z2889,(R (R (R Z7306 u16 16) u80 80) u128 128),Z2889,Z2889⟩⟩,⟨⟨Z520,Z4961,Z520,Z520⟩,⟨Z1394,(R (R Z5661 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u45 Z2300 45),Z6608,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3235,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3235,Z3235⟩⟩,⟨⟨Z716,(R Z5106 u102 102),Z716,Z716⟩,⟨(R u29 Z1505 29),(R (R Z5841 u62 62) u126 126),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z6808,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3528,(R Z7661 u24 24),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1091,(R Z5284 u102 102),Z1091,Z1091⟩,⟨(R u44 Z1826 44),(R (R Z6174 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2789,Z6996,Z2789,Z2789⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4496,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u93 Z1286 93),Z5537,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u44 Z2151 44),Z6407,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R (R Z7411 u16 16) u24 24) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z554,(R (R Z5000 u62 62) u126 126),Z554,Z554⟩,⟨(R u20 Z1418 20),(R (R Z5696 u62 62) u126 126),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2323 109),Z6715,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3321,Z7517,Z3321,Z3321⟩⟩,⟨⟨(R Z774 u80 80),(R Z5139 u102 102),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z5964,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2529 49),(R Z6827 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3589,(R Z7711 u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z7816 u128 128),(R u65 Z20 65)⟩,⟨Z928,Z5177,Z928,Z928⟩,⟨(R Z1629 u16 16),Z6012,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2579 49),Z6851,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),Z4051,(R (R (R Z193 u72 72) u84 84) u100 100),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1144,(R Z5434 u102 102),Z1144,Z1144⟩,⟨Z1946,Z6256,Z1946,Z1946⟩,⟨Z2831,Z7180,Z2831,Z2831⟩⟩,⟨⟨Z486,(R (R Z4667 u62 62) u126 126),Z486,Z486⟩,⟨Z1347,Z5593,Z1347,Z1347⟩,⟨Z2205,Z6496,Z2205,Z2205⟩,⟨(R u124 Z3031 124),(R (R Z7438 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u44 Z585 44),Z5038,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1469 29),(R (R Z5745 u62 62) u126 126),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),Z6769,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3417,Z7582,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z983 u84 84),Z5230,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6056 u24 24),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z6901,Z2628,Z2628⟩⟩,⟨⟨Z290,(R (R Z4183 u62 62) u126 126),Z290,Z290⟩,⟨Z1180,Z5463,Z1180,Z1180⟩,⟨(R u103 Z2025 103),(R (R (R Z6302 u16 16) u24 24) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2866 u24 24),Z7240,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z506,Z4907,Z506,Z506⟩,⟨Z1374,(R Z5624 u102 102),Z1374,Z1374⟩,⟨(R u44 Z2249 44),Z6560,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R (R Z7462 u16 16) u80 80),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5071 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1492 93),(R (R (R Z5784 u62 62) u100 100) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R (R Z6792 u16 16) u80 80) u128 128),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3465,(R Z7643 u24 24),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u20 Z1011 20) u24 24),Z5264,(R (R u20 Z1011 20) u24 24),(R (R u20 Z1011 20) u24 24)⟩,⟨Z1765,Z6114,Z1765,Z1765⟩,⟨(R Z2755 u62 62),(R (R (R Z6945 u16 16) u80 80) u128 128),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4363 u62 62) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1242,(R (R Z5504 u62 62) u126 126),Z1242,Z1242⟩,⟨(R u103 Z2064 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u49 Z2895 49),(R Z7369 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z536,(R Z4970 u102 102),Z536,Z536⟩,⟨Z1402,(R Z5667 u100 100),Z1402,Z1402⟩,⟨(R u45 Z2307 45),Z6624,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3260 u128 128),Z7496,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z5114,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5852 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6813,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3534,(R Z7676 u24 24),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1117 u24 24),Z5297,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1830,Z6194,Z1830,Z1830⟩,⟨Z2805,(R (R Z7069 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z440 65),(R Z4515 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1299 93),(R (R Z5542 u100 100) u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2170,Z6420,Z2170,Z2170⟩,⟨(R u124 Z2975 124),(R (R Z7415 u16 16) u80 80),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z558,Z5005,Z558,Z558⟩,⟨Z1425,Z5701,Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z6720,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3326,Z7528,Z3326,Z3326⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5147,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1569 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2548,Z6831,Z2548,Z2548⟩,⟨Z3595,Z7733,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z932 u84 84),(R (R Z5188 u62 62) u126 126),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1637,Z6020,Z1637,Z1637⟩,⟨(R u49 Z2590 49),(R Z6855 u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4086 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1148,Z5443,Z1148,Z1148⟩,⟨(R u103 Z2004 103),Z6282,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2840,(R (R Z7192 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z492,(R (R Z4687 u62 62) u126 126),Z492,Z492⟩,⟨Z1353,(R (R Z5606 u62 62) u126 126),Z1353,Z1353⟩,⟨Z2232,Z6512,Z2232,Z2232⟩,⟨(R u124 Z3035 124),(R (R (R Z7443 u16 16) u80 80) u128 128),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z599,Z5046,Z599,Z599⟩,⟨(R u29 Z1474 29),(R (R Z5752 u62 62) u126 126),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3432,(R Z7596 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z988,Z5241,Z988,Z988⟩,⟨Z1712,Z6064,Z1712,Z1712⟩,⟨(R Z2649 u60 60),Z6927,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z4215 u100 100),(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1186,(R Z5472 u100 100),Z1186,Z1186⟩,⟨(R u103 Z2029 103),(R (R Z6307 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2873,(R Z7282 u128 128),Z2873,Z2873⟩⟩,⟨⟨Z510,Z4923,Z510,Z510⟩,⟨Z1382,Z5643,Z1382,Z1382⟩,⟨(R u44 Z2257 44),Z6572,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7474 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z671,Z5091,Z671,Z671⟩,⟨(R u93 Z1496 93),(R (R (R Z5800 u62 62) u102 102) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),Z6796,(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3493,(R (R Z7651 u24 24) u128 128),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z5270 u100 100),Z1042,Z1042⟩,⟨(R u103 Z1808 103),Z6130,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2764,(R Z6972 u24 24),Z2764,Z2764⟩⟩,⟨⟨(R u8 Z354 8),(R (R Z4416 u62 62) u126 126),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5519 u62 62) u126 126),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨Z2107,Z6350,Z2107,Z2107⟩,⟨(R u113 Z2928 113),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z543,Z4980,Z543,Z543⟩,⟨Z1409,(R Z5675 u102 102),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6666,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3273,(R Z7503 u24 24),Z3273,Z3273⟩⟩,⟨⟨(R Z745 u16 16),Z5122,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1534 93),(R (R Z5862 u62 62) u126 126),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2519 113),(R Z6818 u24 24),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,Z7689,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z1122,Z5303,Z1122,Z1122⟩,⟨(R u44 Z1835 44),Z6210,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u103 Z2816 103),(R (R Z7077 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z455,(R (R Z4548 u62 62) u126 126),Z455,Z455⟩,⟨Z1310,(R Z5552 u102 102),Z1310,Z1310⟩,⟨Z2182,Z6440,Z2182,Z2182⟩,⟨(R u124 Z2988 124),(R (R (R Z7423 u16 16) u24 24) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z562,(R (R Z5012 u100 100) u102 102),Z562,Z562⟩,⟨Z1440,(R Z5710 u100 100),Z1440,Z1440⟩,⟨(R u45 Z2333 45),(R (R Z6733 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3339,Z7552,Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1583 93),Z5980,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z6836,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3616,Z7742,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z941 20),(R Z5212 u100 100),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6028 u128 128),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2604 113),Z6869,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z250 8),Z4130,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R Z1169 u24 24),Z5449,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u103 Z2010 103),(R Z6290 u128 128),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2845,(R (R (R Z7201 u16 16) u80 80) u128 128),Z2845,Z2845⟩⟩,⟨⟨Z498,(R (R Z4702 u62 62) u126 126),Z498,Z498⟩,⟨Z1357,(R Z5612 u100 100),Z1357,Z1357⟩,⟨(R Z2238 u108 108),(R Z6532 u128 128),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3051,(R (R Z7448 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5053,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1484 93),(R (R Z5760 u100 100) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2420 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3454,(R Z7633 u24 24),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z997 20),(R Z5248 u100 100),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1735,Z6080,Z1735,Z1735⟩,⟨Z2681,(R (R Z6935 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z303 8),(R (R Z4246 u62 62) u126 126),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1196,(R Z5480 u102 102),Z1196,Z1196⟩,⟨(R u8 Z2043 8),(R (R Z6314 u16 16) u80 80),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2882,(R (R Z7298 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z515,Z4932,Z515,Z515⟩,⟨Z1386,(R Z5654 u102 102),Z1386,Z1386⟩,⟨(R (R u44 Z2267 44) u60 60),Z6588,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7482 u16 16) u80 80) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z695 u16 16),Z5097,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,(R (R (R Z5809 u62 62) u102 102) u126 126),Z1500,Z1500⟩,⟨(R u49 Z2499 49),Z6802,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3508,(R Z7656 u24 24),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1076 93),(R Z5276 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1820 44),Z6152,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6979 u24 24),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),(R (R Z4464 u62 62) u126 126),(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u29 Z1260 29),Z5526,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2121 109),Z6378,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,(R (R Z7403 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z547,(R Z4993 u102 102),Z547,Z547⟩,⟨Z1413,Z5689,Z1413,Z1413⟩,⟨(R u109 Z2319 109),Z6692,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3317,(R (R Z7511 u24 24) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z767,Z5131,Z767,Z767⟩,⟨(R u29 Z1555 29),Z5954,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),(R Z6823 u24 24),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3574,Z7697,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3880,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1132,(R (R Z5312 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1871,Z6222,Z1871,Z1871⟩,⟨Z2820,(R Z7112 u24 24),Z2820,Z2820⟩⟩,⟨⟨Z471,(R (R (R Z4583 u62 62) u100 100) u126 126),Z471,Z471⟩,⟨Z1327,Z5568,Z1327,Z1327⟩,⟨(R Z2186 u108 108),(R Z6464 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3012,(R (R (R Z7428 u16 16) u24 24) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z567,(R (R (R Z5019 u62 62) u100 100) u126 126),Z567,Z567⟩,⟨(R u124 Z1446 124),(R Z5718 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2356 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3394,(R Z7568 u24 24),Z3394,Z3394⟩⟩,⟨⟨(R u20 Z895 20),(R Z5160 u102 102),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨(R u93 Z1593 93),Z5988,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),Z6842,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3620,(R Z7758 u128 128),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R Z7796 u128 128),(R u1 Z15 1)⟩,⟨Z908,Z5173,Z908,Z908⟩,⟨Z1619,Z6000,Z1619,Z1619⟩,⟨(R u49 Z2576 49),(R Z6847 u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z3885,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1140,Z5431,Z1140,Z1140⟩,⟨Z1937,Z6244,Z1937,Z1937⟩,⟨Z2828,Z7135,Z2828,Z2828⟩⟩,⟨⟨Z482,(R (R (R Z4615 u62 62) u102 102) u126 126),Z482,Z482⟩,⟨Z1341,Z5580,Z1341,Z1341⟩,⟨(R u44 Z2197 44),(R Z6484 u24 24),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3028 124),(R (R Z7434 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z579,(R (R (R Z5027 u62 62) u102 102) u126 126),Z579,Z579⟩,⟨(R u124 Z1458 124),(R (R Z5736 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u45 Z2383 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3403,(R (R Z7577 u24 24) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z35,Z3729,Z35,Z35⟩,⟨Z962,Z5224,Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6044 u16 16) u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6883 u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u8 Z263 8),Z4163,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1175,Z5457,Z1175,Z1175⟩,⟨(R u103 Z2021 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2854,(R Z7235 u24 24),Z2854,Z2854⟩⟩,⟨⟨Z503,(R (R Z4731 u62 62) u126 126),Z503,Z503⟩,⟨Z1368,(R Z5620 u102 102),Z1368,Z1368⟩,⟨(R u44 Z2244 44),Z6548,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R Z7455 u16 16) u80 80),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5063 u100 100),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1489 93),(R (R (R Z5777 u62 62) u100 100) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R (R Z6789 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3462,(R Z7639 u24 24),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),(R Z5259 u102 102),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6108,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2734,(R (R Z6941 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R u103 Z341 103),(R Z4334 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1229,(R (R Z5497 u62 62) u126 126),Z1229,Z1229⟩,⟨(R u8 Z2048 8),(R (R Z6330 u16 16) u80 80),(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2890 u128 128),Z7343,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z522,(R (R Z4964 u62 62) u126 126),Z522,Z522⟩,⟨Z1395,Z5662,Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6612,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,(R Z7489 u24 24),Z3237,Z3237⟩⟩,⟨⟨(R Z718 u80 80),Z5108,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1506 29),Z5842,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z6809,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3530,(R (R Z7666 u24 24) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3848,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1095,Z5292,Z1095,Z1095⟩,⟨(R u44 Z1827 44),Z6184,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2792,(R Z7026 u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4506 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1287 93),Z5538,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 Z2152 44),Z6408,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7412 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z555,Z5001,Z555,Z555⟩,⟨Z1419,Z5697,Z1419,Z1419⟩,⟨(R u109 Z2324 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3323,Z7519,Z3323,Z3323⟩⟩,⟨⟨Z776,Z5141,Z776,Z776⟩,⟨(R u29 Z1566 29),Z5966,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),(R (R Z6828 u24 24) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3591,Z7724,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7841 u128 128),(R u65 Z21 65)⟩,⟨Z929,(R (R Z5181 u62 62) u126 126),Z929,Z929⟩,⟨(R (R Z1630 u16 16) u24 24),Z6014,(R (R Z1630 u16 16) u24 24),(R (R Z1630 u16 16) u24 24)⟩,⟨(R u49 Z2586 49),Z6852,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4065,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1145,Z5438,Z1145,Z1145⟩,⟨Z1947,Z6270,Z1947,Z1947⟩,⟨(R u103 Z2832 103),(R Z7187 u128 128),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z488,(R (R Z4668 u62 62) u126 126),Z488,Z488⟩,⟨Z1348,(R (R Z5596 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2215,Z6500,Z2215,Z2215⟩,⟨(R u124 Z3032 124),(R (R Z7439 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z5040 u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1470 29),Z5746,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),Z6770,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3422,Z7583,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3738,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z984 u84 84),(R (R Z5233 u62 62) u126 126),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6058,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u20 Z2638 20),(R (R Z6902 u16 16) u80 80),(R u20 Z2638 20),(R u20 Z2638 20)⟩⟩,⟨⟨(R Z294 u72 72),Z4194,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1181,(R (R Z5464 u100 100) u102 102),Z1181,Z1181⟩,⟨(R u103 Z2026 103),(R (R (R Z6303 u16 16) u24 24) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2867,Z7242,Z2867,Z2867⟩⟩,⟨⟨Z507,(R (R Z4919 u62 62) u126 126),Z507,Z507⟩,⟨Z1376,Z5632,Z1376,Z1376⟩,⟨(R u44 Z2251 44),Z6562,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z7463 u16 16) u80 80),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5072,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1493 93),(R (R (R Z5788 u62 62) u100 100) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6793,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3467,(R Z7644 u24 24),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u20 Z1012 20) u24 24),(R (R Z5266 u62 62) u126 126),(R (R u20 Z1012 20) u24 24),(R (R u20 Z1012 20) u24 24)⟩,⟨(R Z1786 u39 39),Z6120,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2756 u62 62),Z6948,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u103 Z345 103),Z4404,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5505,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R Z6344 u16 16) u80 80),(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u49 Z2907 49),(R Z7376 u128 128),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z539,Z4974,Z539,Z539⟩,⟨Z1406,(R (R (R Z5670 u62 62) u100 100) u126 126),Z1406,Z1406⟩,⟨(R u45 Z2312 45),(R Z6628 u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3261 u128 128),(R Z7500 u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z722,(R Z5117 u100 100),Z722,Z722⟩,⟨(R u93 Z1529 93),Z5853,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),Z6814,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3536,(R (R Z7686 u24 24) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3855,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1118 u24 24),Z5298,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u44 Z1832 44),Z6196,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2810 u39 39),(R (R (R Z7070 u16 16) u24 24) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4545 u62 62) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R Z5547 u100 100),Z1304,Z1304⟩,⟨Z2171,Z6426,Z2171,Z2171⟩,⟨(R u124 Z2976 124),(R (R Z7417 u16 16) u80 80),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z559,Z5007,Z559,Z559⟩,⟨(R u20 Z1427 20),(R (R Z5703 u62 62) u126 126),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2329,Z6723,Z2329,Z2329⟩,⟨Z3327,(R Z7530 u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5148 u100 100) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1580 93),Z5974,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z6833,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z933 u84 84),Z5189,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1643,Z6022,Z1643,Z1643⟩,⟨(R u49 Z2591 49),Z6857,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z244,(R (R Z4115 u62 62) u126 126),Z244,Z244⟩,⟨Z1161,(R Z5444 u100 100),Z1161,Z1161⟩,⟨(R u103 Z2007 103),Z6284,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2841,(R (R Z7196 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z495,(R (R Z4688 u62 62) u126 126),Z495,Z495⟩,⟨Z1354,Z5607,Z1354,Z1354⟩,⟨Z2235,Z6516,Z2235,Z2235⟩,⟨Z3038,(R (R Z7444 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z605,Z5047,Z605,Z605⟩,⟨(R u29 Z1476 29),(R (R Z5754 u100 100) u102 102),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2411 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3434,(R Z7604 u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z991 20),Z5242,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1723,Z6068,Z1723,Z1723⟩,⟨(R u124 Z2659 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4220 u102 102),(R (R Z299 u72 72) u102 102),(R (R Z299 u72 72) u102 102)⟩,⟨Z1190,(R Z5474 u102 102),Z1190,Z1190⟩,⟨Z2030,(R (R Z6308 u16 16) u80 80),Z2030,Z2030⟩,⟨Z2876,(R (R (R Z7295 u16 16) u24 24) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z511,Z4926,Z511,Z511⟩,⟨Z1383,(R (R Z5645 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u44 Z2260 44),Z6578,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7477 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z692 u16 16),(R Z5092 u100 100),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1497 93),(R Z5801 u102 102),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),Z6797,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3495,(R Z7652 u24 24),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z5271 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1809 103),Z6132,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2773,(R Z6973 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u8 Z357 8),(R Z4431 u100 100),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1253 u72 72) u84 84),Z5520,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 Z2110 109),(R Z6353 u24 24),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z544,Z4986,Z544,Z544⟩,⟨Z1410,(R (R (R Z5678 u62 62) u102 102) u126 126),Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6668,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3274,(R Z7506 u24 24),Z3274,Z3274⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5125 u62 62) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1552 u126 126),(R (R Z5864 u62 62) u126 126),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2521 113),(R Z6819 u24 24),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3542,Z7692,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z141,Z141⟩,⟨Z1124,(R (R Z5305 u62 62) u126 126),Z1124,Z1124⟩,⟨(R u44 Z1836 44),Z6212,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2817,(R (R Z7080 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z459,(R (R Z4556 u100 100) u102 102),Z459,Z459⟩,⟨Z1321,(R (R (R Z5557 u62 62) u102 102) u126 126),Z1321,Z1321⟩,⟨(R Z2183 u108 108),(R Z6452 u24 24),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2997 u126 126),(R (R (R Z7424 u16 16) u24 24) u80 80),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z563,(R Z5014 u100 100),Z563,Z563⟩,⟨Z1442,(R Z5713 u100 100),Z1442,Z1442⟩,⟨(R u45 Z2334 45),(R Z6736 u24 24),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3347,(R Z7556 u128 128),Z3347,Z3347⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5155 u62 62) u100 100) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5982 u24 24),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),(R Z6838 u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3617,Z7743,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3699,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z942 20),(R Z5213 u102 102),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6032,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2605 113),(R Z6873 u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z256,Z4134,Z256,Z256⟩,⟨(R Z1170 u24 24),(R (R Z5452 u62 62) u126 126),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u103 Z2013 103),(R Z6291 u128 128),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2846,Z7205,Z2846,Z2846⟩⟩,⟨⟨Z499,(R (R Z4703 u62 62) u126 126),Z499,Z499⟩,⟨Z1358,(R Z5613 u100 100),Z1358,Z1358⟩,⟨(R Z2239 u108 108),Z6534,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3080 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z5056 u62 62) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1485 93),(R Z5768 u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2421 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3455,(R Z7634 u24 24),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z998 20),(R Z5249 u102 102),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1736,Z6084,Z1736,Z1736⟩,⟨(R u49 Z2682 49),(R (R Z6936 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4247 u62 62) u126 126),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1197,Z5489,Z1197,Z1197⟩,⟨Z2044,(R (R Z6316 u16 16) u80 80),Z2044,Z2044⟩,⟨Z2885,(R (R Z7301 u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨Z517,(R (R Z4935 u62 62) u126 126),Z517,Z517⟩,⟨Z1388,Z5656,Z1388,Z1388⟩,⟨(R (R u44 Z2268 44) u60 60),Z6592,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3211,(R (R Z7484 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z696,Z5098,Z696,Z696⟩,⟨(R u29 Z1501 29),(R Z5810 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2505 49),(R Z6805 u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3510,(R Z7657 u24 24),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z113,Z3829,Z113,Z113⟩,⟨(R u93 Z1077 93),(R Z5278 u102 102),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1821,Z6158,Z1821,Z1821⟩,⟨(R (R Z2785 u102 102) u126 126),Z6982,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z4475 u100 100),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u29 Z1261 29),Z5527,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2122 109),(R Z6401 u24 24),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R (R Z7405 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z548,Z4995,Z548,Z548⟩,⟨Z1414,(R (R Z5691 u62 62) u126 126),Z1414,Z1414⟩,⟨(R u109 Z2320 109),(R Z6700 u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3318,Z7512,Z3318,Z3318⟩⟩,⟨⟨(R Z771 u80 80),Z5133,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),Z5956,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),(R Z6824 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3575,Z7702,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 (R u8 Z160 8) 20),Z3881,(R u20 (R u8 Z160 8) 20),(R u20 (R u8 Z160 8) 20)⟩,⟨Z1133,Z5424,Z1133,Z1133⟩,⟨(R Z1894 u39 39),Z6224,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2821 103),(R Z7113 u24 24),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z472,(R (R (R Z4584 u62 62) u100 100) u126 126),Z472,Z472⟩,⟨Z1328,(R (R Z5570 u62 62) u126 126),Z1328,Z1328⟩,⟨Z2187,(R Z6471 u24 24),Z2187,Z2187⟩,⟨Z3018,(R (R (R Z7429 u16 16) u24 24) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z568,(R Z5020 u100 100),Z568,Z568⟩,⟨(R u124 Z1449 124),(R Z5721 u102 102),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2359 109),(R Z6752 u24 24),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3395,(R Z7569 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R u20 Z897 20),(R Z5161 u102 102),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R u93 Z1594 93),Z5990,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),Z6843,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3632,(R Z7768 u128 128),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,Z7803,(R u1 Z18 1)⟩,⟨Z926,Z5174,Z926,Z926⟩,⟨(R (R Z1627 u16 16) u24 24),Z6006,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2577 49),Z6848,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3886,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1142,Z5432,Z1142,Z1142⟩,⟨Z1940,(R Z6248 u24 24),Z1940,Z1940⟩,⟨(R u103 Z2829 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z483,(R Z4620 u102 102),Z483,Z483⟩,⟨Z1344,(R (R Z5582 u62 62) u126 126),Z1344,Z1344⟩,⟨(R u44 Z2198 44),(R Z6488 u24 24),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u124 Z3029 124),(R (R Z7435 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u44 Z580 44),(R Z5028 u102 102),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1460 u84 84),Z5737,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u45 Z2385 45),(R Z6767 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3412,Z7578,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3730,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z979,(R Z5225 u100 100),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6886 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z267,Z4165,Z267,Z267⟩,⟨Z1177,Z5460,Z1177,Z1177⟩,⟨(R u103 Z2022 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2857,Z7238,Z2857,Z2857⟩⟩,⟨⟨Z504,(R (R Z4732 u62 62) u126 126),Z504,Z504⟩,⟨Z1369,(R Z5621 u102 102),Z1369,Z1369⟩,⟨(R u44 Z2246 44),Z6552,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z7456 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z5064 u102 102),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1490 93),(R (R (R Z5781 u62 62) u100 100) u126 126),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2452 44),(R (R Z6790 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3463,(R Z7641 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1009 20),Z5261,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z6110 u16 16) u80 80),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2746,(R (R Z6942 u16 16) u80 80),Z2746,Z2746⟩⟩,⟨⟨(R u103 Z342 103),Z4345,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,(R (R Z5501 u62 62) u126 126),Z1231,Z1231⟩,⟨(R u8 Z2049 8),(R (R Z6332 u16 16) u80 80),(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2891 u128 128),Z7350,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z524,Z4965,Z524,Z524⟩,⟨Z1396,(R Z5665 u100 100),Z1396,Z1396⟩,⟨(R u45 Z2303 45),Z6616,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3258 u128 128),Z7490,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z5110,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5845 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6810,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3531,(R Z7673 u24 24),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3849,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1114,Z5294,Z1114,Z1114⟩,⟨Z1828,(R Z6188 u24 24),Z1828,Z1828⟩,⟨Z2796,(R (R Z7053 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z429,(R (R Z4507 u62 62) u126 126),Z429,Z429⟩,⟨(R u93 Z1292 93),(R (R Z5540 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,Z6412,Z2156,Z2156⟩,⟨(R Z2970 u60 60),(R (R Z7413 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z556,(R Z5002 u100 100),Z556,Z556⟩,⟨(R u20 Z1421 20),Z5698,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u109 Z2325 109),Z6717,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3324,(R Z7521 u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5143,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1567 29),Z5968,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2531 49),Z6829,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3593,(R Z7726 u128 128),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3649,(R Z7842 u128 128),(R u65 Z22 65)⟩,⟨(R Z930 u84 84),(R (R Z5185 u62 62) u126 126),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1631 u16 16) u24 24),Z6016,(R (R Z1631 u16 16) u24 24),(R (R Z1631 u16 16) u24 24)⟩,⟨(R u49 Z2587 49),Z6853,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4082 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1146,(R (R Z5441 u62 62) u126 126),Z1146,Z1146⟩,⟨Z1948,Z6276,Z1948,Z1948⟩,⟨(R u103 Z2833 103),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z489,Z4676,Z489,Z489⟩,⟨Z1349,Z5597,Z1349,Z1349⟩,⟨Z2229,Z6504,Z2229,Z2229⟩,⟨(R u124 Z3033 124),(R (R Z7440 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z593,Z5042,Z593,Z593⟩,⟨(R u29 Z1472 29),(R (R Z5748 u62 62) u126 126),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2398 45),Z6771,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3427,Z7585,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z985 u84 84),Z5234,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6060,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2641 20),Z6912,(R u20 Z2641 20),(R u20 Z2641 20)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4198,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1182,(R Z5466 u100 100),Z1182,Z1182⟩,⟨(R u103 Z2027 103),(R (R (R Z6304 u16 16) u24 24) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2870,Z7245,Z2870,Z2870⟩⟩,⟨⟨Z508,Z4920,Z508,Z508⟩,⟨Z1380,(R (R Z5636 u62 62) u126 126),Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z6564,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z7466 u16 16) u80 80),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5088,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1494 93),(R Z5797 u102 102),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R Z6794 u24 24),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3488,(R Z7646 u24 24),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3799,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z5267,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨(R Z1788 u39 39),Z6126,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2757,Z6960,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4414 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R Z5508 u62 62) u126 126),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2083,(R (R (R Z6346 u16 16) u80 80) u128 128),Z2083,Z2083⟩,⟨(R u113 Z2921 113),(R Z7387 u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z541,(R (R Z4977 u62 62) u126 126),Z541,Z541⟩,⟨Z1407,(R Z5671 u100 100),Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7501 u24 24),Z3263,Z3263⟩⟩,⟨⟨Z724,(R Z5118 u102 102),Z724,Z724⟩,⟨(R u93 Z1531 93),(R (R Z5855 u62 62) u126 126),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2514 113),Z6815,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3538,(R (R Z7687 u24 24) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3856,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1119 u24 24),(R (R Z5301 u62 62) u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u44 Z1833 44),Z6200,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2813 u39 39),(R (R Z7071 u16 16) u80 80),(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4546 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1307,(R (R (R Z5549 u62 62) u100 100) u126 126),Z1307,Z1307⟩,⟨Z2179,Z6428,Z2179,Z2179⟩,⟨(R u124 Z2986 124),(R (R Z7421 u16 16) u80 80),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z560,(R (R Z5010 u62 62) u126 126),Z560,Z560⟩,⟨(R u20 Z1430 20),(R (R Z5707 u62 62) u126 126),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2330 45),Z6726,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3335,Z7536,Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5150 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1581 93),Z5976,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6834,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3614,Z7737,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z934,(R (R Z5192 u62 62) u126 126),Z934,Z934⟩,⟨(R Z1653 u80 80),Z6024,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2602 113),Z6858,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,(R (R Z4116 u62 62) u126 126),Z247,Z247⟩,⟨Z1164,(R Z5445 u102 102),Z1164,Z1164⟩,⟨(R u103 Z2008 103),Z6286,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2842,(R (R Z7199 u16 16) u80 80),Z2842,Z2842⟩⟩,⟨⟨Z496,Z4689,Z496,Z496⟩,⟨Z1355,(R (R Z5608 u100 100) u102 102),Z1355,Z1355⟩,⟨(R Z2236 u108 108),Z6520,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3043,(R (R Z7445 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5049 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5757 u100 100) u102 102),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3451,Z7618,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z992 20),(R (R Z5245 u62 62) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1729,Z6072,Z1729,Z1729⟩,⟨(R u124 Z2665 124),(R (R Z6933 u16 16) u80 80),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z300,Z4229,Z300,Z300⟩,⟨Z1193,(R Z5476 u102 102),Z1193,Z1193⟩,⟨Z2041,(R (R Z6310 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2878,(R (R Z7296 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨Z512,(R Z4927 u100 100),Z512,Z512⟩,⟨Z1384,(R (R Z5648 u62 62) u126 126),Z1384,Z1384⟩,⟨(R (R u44 Z2265 44) u60 60),Z6580,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7478 u16 16) u80 80) u128 128),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z693 u16 16),(R Z5093 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1498 93),(R Z5802 u102 102),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2492 49),Z6800,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3500,(R Z7654 u24 24),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3821,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1057 29),(R Z5273 u100 100),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1815 u100 100),Z6146,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z6974 u24 24),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨(R u8 Z360 8),Z4452,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1254,Z5521,Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z6358,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z545,(R (R Z4989 u62 62) u126 126),Z545,Z545⟩,⟨Z1411,(R Z5679 u102 102),Z1411,Z1411⟩,⟨(R u109 Z2317 109),(R Z6670 u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3284,(R Z7507 u24 24),Z3284,Z3284⟩⟩,⟨⟨(R Z748 u16 16),Z5126,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1553,(R (R Z5868 u62 62) u126 126),Z1553,Z1553⟩,⟨Z2522,(R Z6820 u24 24),Z2522,Z2522⟩,⟨Z3566,Z7694,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3868,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1125,Z5306,Z1125,Z1125⟩,⟨(R u44 Z1838 44),Z6216,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2818,(R Z7107 u24 24),Z2818,Z2818⟩⟩,⟨⟨Z463,(R Z4563 u100 100),Z463,Z463⟩,⟨Z1322,(R Z5558 u102 102),Z1322,Z1322⟩,⟨(R Z2184 u108 108),(R Z6456 u24 24),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2999,(R (R (R Z7425 u16 16) u24 24) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z564,(R Z5016 u100 100),Z564,Z564⟩,⟨(R u124 Z1443 124),(R (R (R Z5715 u62 62) u100 100) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2336 45),Z6738,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3392,(R Z7565 u128 128),Z3392,Z3392⟩⟩,⟨⟨Z883,(R Z5156 u100 100),Z883,Z883⟩,⟨(R u93 Z1591 93),(R Z5984 u24 24),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),Z6839,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3618,(R Z7747 u128 128),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z943 20),Z5217,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6034,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2612 113),Z6875,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u8 Z259 8),Z4142,(R u8 Z259 8),(R u8 Z259 8)⟩,⟨(R Z1171 u24 24),Z5453,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u103 Z2015 103),(R Z6292 u128 128),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2848,Z7206,Z2848,Z2848⟩⟩,⟨⟨Z500,(R (R Z4704 u62 62) u126 126),Z500,Z500⟩,⟨Z1359,(R (R (R Z5615 u62 62) u100 100) u126 126),Z1359,Z1359⟩,⟨(R Z2240 u108 108),Z6536,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3082 124),(R (R Z7451 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5058,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1486 93),(R Z5769 u100 100),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6785 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3456,(R Z7635 u24 24),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z999 20),Z5253,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1737,Z6090,Z1737,Z1737⟩,⟨(R u113 Z2708 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u8 Z306 8),Z4314,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1198,Z5490,Z1198,Z1198⟩,⟨(R u8 Z2045 8),(R (R Z6320 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z2887 u128 128),(R (R Z7302 u16 16) u80 80),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z518,(R Z4957 u102 102),Z518,Z518⟩,⟨Z1389,Z5657,Z1389,Z1389⟩,⟨(R u45 Z2297 45),Z6596,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3216,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3216,Z3216⟩⟩,⟨⟨Z714,(R (R Z5100 u62 62) u126 126),Z714,Z714⟩,⟨(R u29 Z1502 29),(R (R (R Z5812 u62 62) u102 102) u126 126),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2506 113),(R Z6806 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3512,(R Z7658 u24 24),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),(R Z5280 u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1822,Z6170,Z1822,Z1822⟩,⟨(R (R Z2786 u102 102) u126 126),Z6987,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4490,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 Z1267 29),(R (R Z5530 u62 62) u126 126),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,(R Z6404 u24 24),Z2136,Z2136⟩,⟨Z2966,(R (R Z7409 u16 16) u80 80),Z2966,Z2966⟩⟩,⟨⟨Z550,Z4996,Z550,Z550⟩,⟨(R u20 Z1415 20),Z5693,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2321 109),(R Z6708 u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3319,Z7513,Z3319,Z3319⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5136 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),Z5958,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),(R Z6825 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3577,(R Z7704 u128 128),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3882,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1134,Z5426,Z1134,Z1134⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6226,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2822,Z7118,Z2822,Z2822⟩⟩,⟨⟨Z475,(R Z4587 u100 100),Z475,Z475⟩,⟨Z1329,Z5571,Z1329,Z1329⟩,⟨(R Z2188 u108 108),(R Z6472 u24 24),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3020 u60 60),(R (R (R Z7431 u16 16) u24 24) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u44 Z569 44),(R Z5022 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1451,(R (R (R Z5723 u62 62) u102 102) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2362 109),Z6756,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3397,(R Z7570 u24 24),Z3397,Z3397⟩⟩,⟨⟨Z900,(R (R (R Z5163 u62 62) u102 102) u126 126),Z900,Z900⟩,⟨(R u93 Z1595 93),Z5992,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),Z6844,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3633,(R Z7775 u128 128),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31763 ok31763)
