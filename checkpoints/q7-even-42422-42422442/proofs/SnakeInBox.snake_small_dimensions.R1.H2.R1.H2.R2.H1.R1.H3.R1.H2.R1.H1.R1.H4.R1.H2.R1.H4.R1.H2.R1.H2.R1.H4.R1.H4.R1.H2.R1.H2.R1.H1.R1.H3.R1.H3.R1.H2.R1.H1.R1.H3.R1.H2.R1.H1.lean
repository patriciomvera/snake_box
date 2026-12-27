import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s25316 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963853888912908312) (lf 57349) (lf 57349)) (node (lf 10551960982613777399830) (lf 864791194616905758) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12249124496039062568972) (lf 1130512369127571492) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 132507192074449) (lf 17181769832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 9739988966106397196292) (lf 13423108168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304812884133) (lf 918839889314283574) (lf 130304812884133) (lf 130304812884133)) (node (lf 12618104419007622332438) (lf 1130534361507938372) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 1720444884563509310)) (node (node (lf 96216999387275) (lf 918839886764146704) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639129) (lf 1130531058946473992) (lf 12416639129) (lf 12416639129)) (node (lf 23623114846) (lf 7305793433487435923464) (lf 23623114846) (lf 23623114846)) (lf 3260711)) (node (node (lf 954848893111279748) (lf 139648178307096) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 97926681115941660810297348) (lf 1130511268542185492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257863) (lf 1153035863748902932) (lf 15638257863) (lf 15638257863)) (lf 3260771))) (node (node (node (lf 1335443) (lf 131952335355932) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9371864810638310735902) (lf 1351717) (lf 1351717)) (node (lf 8707854109071898132620) (lf 1044926383417786406) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 7305739405685070168100) (lf 16577880243) (lf 16577880243))) (node (node (lf 13490135177) (lf 131955623100451) (lf 13490135177) (lf 13490135177)) (node (lf 61026049777679) (lf 954875284074168396) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761433) (lf 1130537660177088582) (lf 1761433) (lf 1761433)) (lf 17248821441)) (node (node (lf 26939175854089) (lf 6346382606463792283672) (lf 26939175854089) (lf 26939175854089)) (node (lf 1564827) (lf 1130504670935449612) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 3359035)) (node (node (lf 100615582834823) (lf 94568469331996) (lf 100615582834823) (lf 100615582834823)) (node (lf 1035937878814244998) (lf 85222217875478) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1908965) (lf 1153022669743390742) (lf 1908965) (lf 1908965)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 11544059948) (lf 13221568645) (lf 13221568645)) (node (lf 100617059360903) (lf 1144019870012129324) (lf 100617059360903) (lf 100617059360903)) (node (lf 1080987069898653896) (lf 138002668585008) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114783987) (lf 1153035866164822072) (lf 17114783987) (lf 17114783987))) (node (node (lf 42333143932933) (lf 864776900026007568) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308953267) (lf 117661166649416) (lf 16308953267) (lf 16308953267)) (node (lf 1810587) (lf 1108013062084804712) (lf 1810587) (lf 1810587)) (lf 3227913)) (node (node (lf 936828446616682632) (lf 864785696656031768) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 4228243487) (lf 698139315632504846) (lf 4228243487) (lf 4228243487)) (node (lf 7852597349) (lf 6051198666989325418510) (lf 7852597349) (lf 7852597349)) (lf 3457353)) (node (node (lf 31337759301641) (lf 954868684588482588) (lf 31337759301641) (lf 31337759301641)) (node (lf 114912455614661) (lf 11007123492) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693613) (lf 114360350015526) (lf 7315693613) (lf 7315693613)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 131953072824366) (lf 4764917767) (lf 4764917767)) (node (lf 1044936279761125512) (lf 7822239238048180518958) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1531270608053633044) (lf 1130531062167699512) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 17248985273)) (node (node (lf 112710479093893) (lf 864785696119160848) (lf 112710479093893) (lf 112710479093893)) (node (lf 93694038668630720082395158) (lf 17047617662) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14832738461) (lf 7231799291609604079624) (lf 14832738461) (lf 14832738461)) (lf 3440925)) (node (node (lf 1946329107) (lf 918839887301017624) (lf 1946329107) (lf 1946329107)) (node (lf 1153027620231151800) (lf 1044920335231418382) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547845) (lf 1153035863346249742) (lf 16443547845) (lf 16443547845)) (lf 3424599)) (node (node (lf 221203) (lf 1080980469271134236) (lf 221203) (lf 221203)) (node (lf 14027399305) (lf 15570526312) (lf 14027399305) (lf 14027399305)) (node (lf 1648378493627318318) (lf 108864805060676) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 10939924496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 734173611149213724) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999903581552459926) (lf 9371765731446508404766) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 130305886871749) (lf 1098968479434702884) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419314385) (lf 17181818990) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 9740205143287027277830) (lf 13691543628) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062944631225090188) (lf 109963377180726) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16577650887) (lf 1130538759554515012) (lf 16577650887) (lf 16577650887)) (lf 9445881521099734106334)) (node (node (lf 96217938911371) (lf 1144019868133081104) (lf 96217938911371) (lf 96217938911371)) (node (lf 1581241) (lf 140754333794312) (lf 1581241) (lf 1581241)) (node (lf 17248821471) (lf 1153029265873731592) (lf 17248821471) (lf 17248821471)) (lf 3457325)) (node (node (lf 30238650343447) (lf 1144046256949018648) (lf 30238650343447) (lf 30238650343447)) (node (lf 8412670172896167502018) (lf 1130517865612050452) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 107762206408726) (lf 16040911015) (lf 16040911015)) (lf 3228009))) (node (node (node (lf 1409359877) (lf 918821190502998046) (lf 1409359877) (lf 1409359877)) (node (lf 15369281669) (lf 1080980469405351966) (lf 15369281669) (lf 15369281669)) (node (lf 53331750395977) (lf 1130534359494672422) (lf 53331750395977) (lf 53331750395977)) (node (lf 958579) (lf 7305793448880598712356) (lf 958579) (lf 958579))) (node (node (lf 9597722763) (lf 5756068777307456864272) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 14228652116) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843401) (lf 140754334302278) (lf 1843401) (lf 1843401)) (lf 3195139)) (node (node (lf 44531361882121) (lf 7379400274593406222360) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056371) (lf 1130512367516958732) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 108861046964236) (lf 1925351) (lf 1925351)) (lf 3547567)) (node (node (lf 100615985488007) (lf 95667980976156) (lf 100615985488007) (lf 100615985488007)) (node (lf 44535120453701) (lf 1130511268676403222) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908937) (lf 1153035863883120662) (lf 1908937) (lf 1908937)) (lf 3277175))) (node (node (node (lf 11074183301) (lf 131952939393068) (lf 11074183301) (lf 11074183301)) (node (lf 11208532105) (lf 1080976072298299436) (lf 11208532105) (lf 11208532105)) (node (lf 1080987069898621072) (lf 138004547862576) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577781943) (lf 1153030369411907652) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321394720907) (lf 7822122127965194256400) (lf 86321394720907) (lf 86321394720907)) (node (lf 7852204069) (lf 1080980472223924296) (lf 7852204069) (lf 7852204069)) (node (lf 1826971) (lf 1130537662727225452) (lf 1826971) (lf 1826971)) (lf 3244301)) (node (node (lf 114358941221000) (lf 7822194189957278826520) (lf 114358941221000) (lf 114358941221000)) (node (lf 12953575599) (lf 16845488142) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 91268994875406) (lf 7315693637) (lf 7315693637)) (lf 3440973)) (node (node (lf 84122774184073) (lf 7527172387765978988572) (lf 84122774184073) (lf 84122774184073)) (node (lf 14027399367) (lf 1269808) (lf 14027399367) (lf 14027399367)) (node (lf 130307900154029) (lf 12348489776) (lf 130307900154029) (lf 130307900154029)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 918834390481076278) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 131954281660462) (lf 3154485291) (lf 3154485291)) (node (lf 14832804037) (lf 1098979474550980664) (lf 14832804037) (lf 14832804037)) (lf 17248886969)) (node (node (lf 7526974222789667537028) (lf 1080958478232944656) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 135801968418967) (lf 698134917183275016) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 9127198728) (lf 6510338079) (lf 6510338079)) (lf 3408159)) (node (node (lf 1946329093) (lf 131954281480216) (lf 1946329093) (lf 1946329093)) (node (lf 140750441906360) (lf 1098963530759962638) (lf 140750441906360) (lf 140750441906360)) (node (lf 7449944167) (lf 9932505108) (lf 7449944167) (lf 7449944167)) (lf 3440987)) (node (node (lf 1269899) (lf 1144046257217454108) (lf 1269899) (lf 1269899)) (node (lf 15772262603) (lf 16846274670) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735727) (lf 17181474884) (lf 140203907735727) (lf 140203907735727)) (lf 131951059296272)))) (node (node (node (node (lf 1335429) (lf 783715955829489692) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 963875883977457694) (lf 303139) (lf 303139)) (node (lf 114912724033677) (lf 137999849750566) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153054011731804368) (lf 7305658340891777351716) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 13490004103) (lf 14227767363) (lf 13490004103) (lf 13490004103)) (node (lf 26941189349415) (lf 116560447045686) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804116066455) (lf 1130517868967493702) (lf 135804116066455) (lf 135804116066455)) (lf 9408965512754617893054)) (node (node (lf 783705509597364358) (lf 1080976070419251216) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1414164371210584090) (lf 1130484879725854732) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 1153045214564942032) (lf 1153030365385375752) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244337)) (node (node (lf 47830836371475) (lf 7526983236581629083676) (lf 47830836371475) (lf 47830836371475)) (node (lf 8412670172895966150788) (lf 1130534358286712852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266164902) (lf 135249997512726) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506539))) (node (node (node (lf 2483134469) (lf 783720904101576748) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109418018) (lf 1144046257351671838) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1513262256791060552) (lf 1130538757541249062) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 2023543) (lf 140748628820006) (lf 2023543) (lf 2023543))) (node (node (lf 1155085) (lf 864774701002719248) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260750) (lf 17047224446) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 778323) (lf 1098992668690514000) (lf 778323) (lf 778323)) (lf 3350935)) (node (node (lf 10035389090457605750796) (lf 9371648634557661675544) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9224227824150015983770) (lf 1062934733606715404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990891) (lf 17181016076) (lf 1990891) (lf 1990891)) (lf 3293509)) (node (node (lf 7895918115861830975622) (lf 864791194482688028) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 44535120453641) (lf 1044920335768289302) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 900827139535339566) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 139649520484396) (lf 15637733513) (lf 15637733513)) (node (lf 5839151123) (lf 135250333057072) (lf 5839151123) (lf 5839151123)) (node (lf 140204310192311) (lf 1153056757691367492) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 112710479093899) (lf 6715326490739862650896) (lf 112710479093899) (lf 112710479093899)) (node (lf 1387172460663029780) (lf 1080980472492359756) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 2056395) (lf 1130538762775740532) (lf 2056395) (lf 2056395)) (lf 3522833)) (node (node (lf 12013707411) (lf 95667712540696) (lf 12013707411) (lf 12013707411)) (node (lf 12819292319) (lf 85221681004558) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 135249460641806) (lf 6778560549) (lf 6778560549)) (lf 3244369)) (node (node (lf 10268893321) (lf 7822338307344378200092) (lf 10268893321) (lf 10268893321)) (node (lf 13490512009) (lf 13153894427) (lf 13490512009) (lf 13490512009)) (node (lf 1080994218402152620) (lf 16509747248) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 711647910458277904))) (node (node (node (lf 13355835527) (lf 1144014369366499382) (lf 13355835527) (lf 13355835527)) (node (lf 15772016811) (lf 7896125293534955274286) (lf 15772016811) (lf 15772016811)) (node (lf 134704470204565) (lf 891820488761327684) (lf 134704470204565) (lf 134704470204565)) (lf 2089211)) (node (node (lf 7527046286980976582788) (lf 7379481334988652527632) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 9076653869361651925142) (lf 10402988040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17114603743) (lf 114358336749576) (lf 17114603743) (lf 17114603743)) (lf 3178789)) (node (node (lf 86321931657349) (lf 9371846792941266337816) (lf 86321931657349) (lf 86321931657349)) (node (lf 680003) (lf 1130485979774369812) (lf 680003) (lf 680003)) (node (lf 7986864231) (lf 114359142055956) (lf 7986864231) (lf 7986864231)) (lf 3440993)) (node (node (lf 846763051944411276) (lf 94568603549726) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 44535388921925) (lf 16846340214) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080995317913796782) (lf 17181491270) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 702645109250031640)))) (node (node (node (node (lf 1335431) (lf 918841536836894748) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7822320294045380313118) (lf 1351843) (lf 1351843)) (node (lf 130305886822541) (lf 891803996086911014) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 891802890870849572) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268778629) (lf 1966147) (lf 10268778629) (lf 10268778629)) (node (lf 61026184060943) (lf 918844288031883336) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430150809) (lf 1130533262130511942) (lf 14430150809) (lf 14430150809)) (lf 141304358904001)) (node (node (lf 1187857) (lf 139647641436176) (lf 1187857) (lf 1187857)) (node (lf 1548443) (lf 738675560435449868) (lf 1548443) (lf 1548443)) (node (lf 843843) (lf 1153049057083326472) (lf 843843) (lf 843843)) (lf 3506485)) (node (node (lf 100615582834835) (lf 1080950782456741916) (lf 100615582834835) (lf 100615582834835)) (node (lf 98531217821732469624815622) (lf 10403102742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353597059760200) (lf 1153012774138593302) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3211631))) (node (node (node (lf 4630814725) (lf 900814494413422636) (lf 4630814725) (lf 4630814725)) (node (lf 11745419399) (lf 864791195556429868) (lf 11745419399) (lf 11745419399)) (node (lf 132505178579089) (lf 138001863180336) (lf 132505178579089) (lf 132505178579089)) (node (lf 13798732086116386390102) (lf 7674728341350577111096) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 24740152582149) (lf 1080947483116503056) (lf 24740152582149) (lf 24740152582149)) (node (lf 1466419) (lf 1144031965982212182) (lf 1466419) (lf 1466419)) (node (lf 1827037) (lf 1130533264412213352) (lf 1827037) (lf 1827037)) (lf 3547567)) (node (node (lf 114908697059469) (lf 864778000074522648) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564735) (lf 1130537656284774412) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 828739301008605196) (lf 1990819) (lf 1990819)) (lf 3227975)) (node (node (lf 7896026205551422750854) (lf 7896026204447548293148) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 57729259970569) (lf 1130534358420930582) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 11678277678) (lf 1543626759) (lf 1543626759)) (node (lf 15637880969) (lf 1144046258291195948) (lf 15637880969) (lf 15637880969)) (node (lf 8929188018558074372242) (lf 891813891691561016) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023657) (lf 1153049061244076102) (lf 2023657) (lf 2023657))) (node (node (lf 95118293082253) (lf 86871082516496) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424767508503) (lf 139652204838996) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305037) (lf 7305577260705321746440) (lf 15101305037) (lf 15101305037)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 7527091320773662916632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 17114325151) (lf 891797947900542990) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 7231862345302922264590) (lf 15638241445) (lf 15638241445)) (lf 3473749)) (node (node (lf 828746454143238280) (lf 116558702215196) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 114912455598217) (lf 13288824902) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080994217999302828) (lf 114361557975096) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 783715955024183312))) (node (node (node (lf 7305658333200028598407) (lf 1597632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926672416781) (lf 139649654702126) (lf 59926672416781) (lf 59926672416781)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (lf 3113068)) (node (node (lf 25840603766799) (lf 9371729694952907980816) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655833) (lf 85221278351368) (lf 3825655833) (lf 3825655833)) (node (lf 17114587295) (lf 7231952413996934955016) (lf 17114587295) (lf 17114587295)) (lf 3326245)) (node (node (lf 7822122132367603810436) (lf 116558433779736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1728707) (lf 747682760227078164) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 7674674278363839266836) (lf 7986798631) (lf 7986798631)) (lf 3539297)) (node (node (lf 8117414155484147122316) (lf 864786796570329118) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 59928551661581) (lf 90170355744804) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192107241) (lf 135253889826896) (lf 132507192107241) (lf 132507192107241)) (lf 819744752580083736))))) (node (node (node (node (node (lf 90117) (lf 131952335323160) (lf 90117) (lf 90117)) (node (lf 10551960982613777399822) (lf 7527091324072197799966) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12249124497688531337228) (lf 1044925283906158628) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419347177) (lf 134156257230956) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79791760533807327459983364) (lf 13423370312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 12886392886) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134471) (lf 1098986071620747332) (lf 14430134471) (lf 14430134471)) (lf 1720444884026638398)) (node (node (lf 87420906365063) (lf 12886081552) (lf 87420906365063) (lf 87420906365063)) (node (lf 1515703) (lf 1062934733338279944) (lf 1515703) (lf 1515703)) (node (lf 193520556818512) (lf 7674728314962298044424) (lf 193520556818512) (lf 193520556818512)) (lf 3309863)) (node (node (lf 1237015) (lf 7896161310237346398232) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 891797948303196180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638257831) (lf 90170020102166) (lf 15638257831) (lf 15638257831)) (lf 3342691))) (node (node (node (lf 7158066364012550996100) (lf 783715955963707422) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348923200854310916) (lf 116558836432926) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854107422429315212) (lf 1130531060959739942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 8560118002699601379364) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7379382255801213173892) (lf 1144030862041055299) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91276186993368266130636814) (lf 963882483328925772) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1843413) (lf 1107994370387132486) (lf 1843413) (lf 1843413)) (lf 141303419248833)) (node (node (lf 44531361898505) (lf 6420169582758764707864) (lf 44531361898505) (lf 44531361898505)) (node (lf 2056383) (lf 882790748511567884) (lf 2056383) (lf 2056383)) (node (lf 1990885) (lf 9395634188) (lf 1990885) (lf 1990885)) (lf 3391803)) (node (node (lf 100615985488019) (lf 9371720694350722990108) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 137998776008726) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 7674728322658879438870) (lf 16175145161) (lf 16175145161)) (lf 3482023))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 7527172396562072010796) (lf 127005875364007) (lf 127005875364007)) (node (lf 1008921229187940496) (lf 127553751547952) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577880247) (lf 7674737355146901635140) (lf 16577880247) (lf 16577880247))) (node (node (lf 42334217805837) (lf 7379400270195359711248) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 123158724870216) (lf 16308920467) (lf 16308920467)) (node (lf 1827027) (lf 1130538761970434152) (lf 1827027) (lf 1827027)) (lf 3293449)) (node (node (lf 936828446616682632) (lf 7379472332187444281368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341871) (lf 698140415144149006) (lf 8523341871) (lf 8523341871)) (node (lf 7047258181) (lf 6051207674188580175886) (lf 7047258181) (lf 7047258181)) (lf 3244363)) (node (node (lf 31337759285257) (lf 963875883843239964) (lf 31337759285257) (lf 31337759285257)) (node (lf 13490512069) (lf 16845668388) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 130853024677926) (lf 7315497005) (lf 7315497005)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 131954482987054) (lf 4765048839) (lf 4765048839)) (node (lf 127555698213000) (lf 918839888777412654) (lf 127555698213000) (lf 127555698213000)) (node (lf 1531287650685304852) (lf 1130533261190987832) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 2007273)) (node (node (lf 112711552835717) (lf 7379472327789397770256) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1080981572540874836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1826911) (lf 7305586267904576503816) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 1946361877) (lf 12886147096) (lf 1946361877) (lf 1946361877)) (node (lf 1153027620231151800) (lf 1062934733740933134) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443547813) (lf 82473304375316) (lf 16443547813) (lf 16443547813)) (lf 3490135)) (node (node (lf 1286299) (lf 9371900838335818137628) (lf 1286299) (lf 1286299)) (node (lf 8560226109437932765320) (lf 16846225512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203907735787) (lf 114362363281476) (lf 140203907735787) (lf 140203907735787)) (lf 9664225296)))) (node (node (node (node (lf 1106053) (lf 711654507528044572) (lf 1106053) (lf 1106053)) (node (lf 999903581552459918) (lf 918839887703670814) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 112713566560397) (lf 1107975678689460260) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011731837160) (lf 135256305746036) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9740205143287027277828) (lf 13690830915) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1062952877763674252) (lf 112162400469046) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14430036119) (lf 140750642962500) (lf 14430036119) (lf 14430036119)) (lf 9445881521099734106302)) (node (node (lf 96217938911367) (lf 7527172381168909221904) (lf 96217938911367) (lf 96217938911367)) (node (lf 12953526425) (lf 698136016963354636) (lf 12953526425) (lf 12953526425)) (node (lf 15101305041) (lf 7674737322161552801800) (lf 15101305041) (lf 15101305041)) (lf 3359023)) (node (node (lf 47830836387863) (lf 6346391615862070296604) (lf 47830836387863) (lf 47830836387863)) (node (lf 7822338331541218279556) (lf 1044920335634071572) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577781959) (lf 108861718052886) (lf 16577781959) (lf 16577781959)) (lf 3260777))) (node (node (node (lf 2483101701) (lf 10940039198) (lf 2483101701) (lf 2483101701)) (node (lf 1026915284114751620) (lf 9371900839435329765406) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388905489) (lf 1098969578946330662) (lf 44535388905489) (lf 44535388905489)) (node (lf 958565) (lf 8560172045895129923620) (lf 958565) (lf 958565))) (node (node (lf 13624254603) (lf 6346364587667236257808) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 14362869846) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1843353) (lf 1044949473161969744) (lf 1843353) (lf 1843353)) (lf 3219847)) (node (node (lf 44533509398541) (lf 85772107743256) (lf 44533509398541) (lf 44533509398541)) (node (lf 1400987) (lf 936833944040112140) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 114358605185036) (lf 1990887) (lf 1990887)) (lf 3178821)) (node (node (lf 118208171532423) (lf 7822203199355556839452) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 891797948437413910) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976939) (lf 91270471270436) (lf 7449976939) (lf 7449976939)) (lf 3309943))) (node (node (node (lf 13221666949) (lf 131954482970668) (lf 13221666949) (lf 13221666949)) (node (lf 15637733541) (lf 116559775957036) (lf 15637733541) (lf 15637733541)) (node (lf 8855446076609772716176) (lf 130852286480432) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577650871) (lf 8560226106682844512324) (lf 16577650871) (lf 16577650871))) (node (node (lf 95117487743115) (lf 1080949682139791376) (lf 95117487743115) (lf 95117487743115)) (node (lf 7852204053) (lf 117661435084876) (lf 7852204053) (lf 7852204053)) (node (lf 1728715) (lf 1130537662861443182) (lf 1728715) (lf 1728715)) (lf 3162383)) (node (node (lf 1543675923) (lf 9371720692151699734552) (lf 1543675923) (lf 1543675923)) (node (lf 12953575583) (lf 738675560569667598) (lf 12953575583) (lf 12953575583)) (node (lf 7315693605) (lf 9529851918) (lf 7315693605) (lf 7315693605)) (lf 3457357)) (node (node (lf 101715094462613) (lf 109961632350236) (lf 101715094462613) (lf 101715094462613)) (node (lf 128107132035271) (lf 2056240) (lf 128107132035271) (lf 128107132035271)) (node (lf 132507057823917) (lf 13288128560) (lf 132507057823917) (lf 132507057823917)) (lf 3506559))) (node (node (node (lf 13355786375) (lf 954863182198366262) (lf 13355786375) (lf 13355786375)) (node (lf 11745468587) (lf 1144019870146347054) (lf 11745468587) (lf 11745468587)) (node (lf 14832803989) (lf 1130537659237564472) (lf 14832803989) (lf 14832803989)) (lf 2105529)) (node (node (lf 7527046280383705464964) (lf 9371720687753653223440) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135801968320663) (lf 698136016694919176) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 101164197019656) (lf 8523604055) (lf 8523604055)) (lf 3440927)) (node (node (lf 5704491029) (lf 1144019868669952024) (lf 5704491029) (lf 5704491029)) (node (lf 565315) (lf 1107970730014720014) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 101165002326036) (lf 7986815079) (lf 7986815079)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 6420241643651337650206) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13758980235) (lf 16375513115) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 114362497499206) (lf 140203773485231) (lf 140203773485231)) (lf 131952335257616)))) (node (node (node (node (lf 1597573) (lf 878297595318222876) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 131954281529374) (lf 319523) (lf 319523)) (node (lf 130306155323533) (lf 1130504672680280102) (lf 130306155323533) (lf 130306155323533)) (node (lf 1153054011597586640) (lf 8560036937906308562980) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 84122371432581) (lf 14362001475) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026184060971) (lf 16107618358) (lf 61026184060971) (lf 61026184060971)) (node (lf 9076798001593970114710) (lf 1044943975603830854) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249067249)) (node (node (lf 783713206245908618) (lf 116557896908816) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564861) (lf 698140415009931276) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877)) (lf 3309873)) (node (node (lf 47832447049751) (lf 86871887822876) (lf 47832447049751) (lf 47832447049751)) (node (lf 1630279) (lf 1098963531162615828) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 17181098006) (lf 1908841) (lf 1908841)) (lf 3195245))) (node (node (node (lf 4630618117) (lf 878297596391964716) (lf 4630618117) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 7527055302971760164908) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513254010118275088) (lf 140754334040102) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975260759) (lf 1062950674377408560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 24740152582155) (lf 7526956208386795044880) (lf 24740152582155) (lf 24740152582155)) (node (lf 1071961176664227982) (lf 131955623985236) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 778315) (lf 1130537660848177232) (lf 778315) (lf 778315)) (lf 3416479)) (node (node (lf 10035389090457605750792) (lf 6346391613663047041048) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12953559213) (lf 1071941932861472780) (lf 12953559213) (lf 12953559213)) (node (lf 1925315) (lf 6789140486433576091660) (lf 1925315) (lf 1925315)) (lf 3342661)) (node (node (lf 7896026205551489900690) (lf 7527091322972686172188) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 57729259986953) (lf 1130531059885998102) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 108862657576996) (lf 15906726091) (lf 15906726091)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 918829992434565166) (lf 1543577607) (lf 1543577607)) (node (lf 12416491657) (lf 1080980470344876076) (lf 12416491657) (lf 12416491657)) (node (lf 14430150867) (lf 138005219033136) (lf 14430150867) (lf 14430150867)) (node (lf 9372058511608756486326) (lf 8560226107782356140102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86321394720901) (lf 864777999537651728) (lf 86321394720901) (lf 86321394720901)) (node (lf 1499191) (lf 9371909871923351961676) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 76974940848136) (lf 1663131) (lf 1663131)) (lf 3358995)) (node (node (lf 14161191059) (lf 7822203197156533583896) (lf 14161191059) (lf 14161191059)) (node (lf 17114325175) (lf 1130504671069667342) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 17181032462) (lf 15906709733) (lf 15906709733)) (lf 3375445)) (node (node (lf 10268876937) (lf 7896125283639350624284) (lf 10268876937) (lf 10268876937)) (node (lf 128106595147913) (lf 13154607172) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855504637150434525356) (lf 2097200) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 774708755769425936))) (node (node (node (lf 11208417415) (lf 1572899) (lf 11208417415) (lf 11208417415)) (node (lf 1417261) (lf 9371864819434403758126) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 1130512371275055172) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056435)) (node (node (lf 1171471) (lf 7527055287578597376016) (lf 1171471) (lf 1171471)) (node (lf 9076626847213796245654) (lf 16845438984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321375) (lf 127552476479496) (lf 15101321375) (lf 15101321375)) (lf 3195173)) (node (node (lf 117108525703317) (lf 112160387203096) (lf 117108525703317) (lf 117108525703317)) (node (lf 1614019) (lf 9932333076) (lf 1614019) (lf 1614019)) (node (lf 7449927751) (lf 127553281785876) (lf 7449927751) (lf 7449927751)) (lf 3473761)) (node (node (lf 990878240020267148) (lf 7822194193255813709854) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928820162629) (lf 2097307) (lf 59928820162629) (lf 59928820162629)) (node (lf 1144046262788374702) (lf 127557308317776) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 711652308504789016)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 9371846796239801221150) (lf 1368227) (lf 1368227)) (node (lf 8707854109071898132676) (lf 1130512369261789222) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662547) (lf 1044925280483147812) (lf 16443662547) (lf 16443662547))) (node (node (lf 13490004101) (lf 1966275) (lf 13490004101) (lf 13490004101)) (node (lf 25841409253391) (lf 13423345736) (lf 25841409253391) (lf 25841409253391)) (node (lf 1843415) (lf 1071965573368102982) (lf 1843415) (lf 1843415)) (lf 141304358772929)) (node (node (lf 9346855575561) (lf 9371900831738748370960) (lf 9346855575561) (lf 9346855575561)) (node (lf 2056381) (lf 747682759690207244) (lf 2056381) (lf 2056381)) (node (lf 942115) (lf 1153056753664835592) (lf 942115) (lf 942115)) (lf 3359031)) (node (node (lf 87421443301511) (lf 9371657643955939688476) (lf 87421443301511) (lf 87421443301511)) (node (lf 127008023060679) (lf 16845553686) (lf 127008023060679) (lf 127008023060679)) (node (lf 197919140266056) (lf 140747555078166) (lf 197919140266056) (lf 197919140266056)) (lf 3244399))) (node (node (node (lf 9463472261) (lf 900827139401121836) (lf 9463472261) (lf 9463472261)) (node (lf 15503581351) (lf 1080963977670213676) (lf 15503581351) (lf 15503581351)) (node (lf 123709085524113) (lf 108862053597232) (lf 123709085524113) (lf 123709085524113)) (node (lf 13798732086116386258998) (lf 8560172056890246201400) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 24740957921293) (lf 9371630615761105649680) (lf 24740957921293) (lf 24740957921293)) (node (lf 450611) (lf 112163608428616) (lf 450611) (lf 450611)) (node (lf 1810643) (lf 1071984265065775208) (lf 1810643) (lf 1810643)) (lf 3383707)) (node (node (lf 114908697059465) (lf 86871619387416) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228309039) (lf 1107970729880502284) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1098955282677366796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 1253401) (lf 9371765730346996776988) (lf 1253401) (lf 1253401)) (node (lf 57729796874249) (lf 1130537656955863062) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 134151425392676) (lf 7315742797) (lf 7315742797)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 13087653934) (lf 2617368583) (lf 2617368583)) (node (lf 101166211170440) (lf 864791195690647598) (lf 101166211170440) (lf 101166211170440)) (node (lf 1744981) (lf 1130512370469748792) (lf 1744981) (lf 1744981)) (node (lf 2023609) (lf 1153056757825585222) (lf 2023609) (lf 2023609))) (node (node (lf 112710479126669) (lf 1080950781651435536) (lf 112710479126669) (lf 112710479126669)) (node (lf 30239992635415) (lf 16107880534) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989)) (lf 3424537)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 141300197744825) (lf 1130512367651176462) (lf 141300197744825) (lf 141300197744825)) (node (lf 16443613413) (lf 7305649321597894688782) (lf 16443613413) (lf 16443613413)) (lf 3490133)) (node (node (lf 1269787) (lf 117658213859356) (lf 1269787) (lf 1269787)) (node (lf 15638012101) (lf 16845946950) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 127555697705016) (lf 1957999) (lf 1957999)) (lf 819744752043212816))) (node (node (node (lf 1122313) (lf 116561118134307) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 9371900848231422787630) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672326) (lf 1062957274601717828) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 25502318700)) (node (node (lf 81604190059559036492267526) (lf 864791193677381648) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953526455) (lf 882790748243132424) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 7305739390291907379208) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 954848893111279762) (lf 117657945423896) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1613893) (lf 1130494775867523092) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 7674737328758622568468) (lf 6912794663) (lf 6912794663)) (lf 3162467)) (node (node (lf 1302559) (lf 95668115193886) (lf 1302559) (lf 1302559)) (node (lf 12249124497688531386436) (lf 828752501791981604) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 141303419363565) (lf 17181573200) (lf 141303419363565) (lf 141303419363565)) (lf 819738699561877528))))) (node (node (node (node (node (lf 90119) (lf 1144003925751349272) (lf 90119) (lf 90119)) (node (lf 855771350710796430) (lf 100066161770526) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912724082885) (lf 1062939682415673380) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057856721) (lf 135255768875116) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 9740205138888510980100) (lf 954873077803057219) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846771849111306380) (lf 954868686333313078) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14430134423) (lf 1130537660042870852) (lf 14430134423) (lf 14430134423)) (lf 141304358953199)) (node (node (lf 96216999387271) (lf 954868683783176208) (lf 96216999387271) (lf 96216999387271)) (node (lf 12416639129) (lf 1071941932593037320) (lf 12416639129) (lf 12416639129)) (node (lf 23623114832) (lf 8560172030501967134728) (lf 23623114832) (lf 23623114832)) (lf 3326247)) (node (node (lf 17044108140563) (lf 9371900836136794882072) (lf 17044108140563) (lf 17044108140563)) (node (lf 117111747322053) (lf 1130512368053829652) (lf 117111747322053) (lf 117111747322053)) (node (lf 16577847527) (lf 10066722838) (lf 16577847527) (lf 16577847527)) (lf 3178857))) (node (node (node (lf 1089541) (lf 819741998096760862) (lf 1089541) (lf 1089541)) (node (lf 11611185285) (lf 16107421726) (lf 11611185285) (lf 11611185285)) (node (lf 8707854109071898083468) (lf 1062940781927301158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 8707691955289546227748) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 131956429054048) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 131955087114316) (lf 96218744414351) (lf 96218744414351)) (node (lf 1745097) (lf 1130538759688732742) (lf 1745097) (lf 1745097)) (lf 3162371)) (node (node (lf 44533509398543) (lf 6715317487938654404632) (lf 44533509398543) (lf 44533509398543)) (node (lf 1466539) (lf 1130511268005314572) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 101164465455116) (lf 1876163) (lf 1876163)) (lf 3522875)) (node (node (lf 118208171532435) (lf 864786796436111388) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 1130504671606538262) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1974505) (lf 8560172038198548529174) (lf 1974505) (lf 1974505)) (lf 3162487))) (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 1080973873275011116) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1080978823225868432) (lf 138004279394352) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17114783959) (lf 8560181070686570725444) (lf 17114783959) (lf 17114783959))) (node (node (lf 80999653353768227677749252) (lf 7526974222785304559632) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089971177395601554) (lf 16107765832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1827019) (lf 1071986464089030764) (lf 1827019) (lf 1827019)) (lf 3326217)) (node (node (lf 114358941237388) (lf 7527046284777389129752) (lf 114358941237388) (lf 114358941237388)) (node (lf 8523341855) (lf 1130485979371716622) (lf 8523341855) (lf 8523341855)) (node (lf 7047258149) (lf 1153003977508569102) (lf 7047258149) (lf 7047258149)) (lf 3293515)) (node (node (lf 1261038683667218452) (lf 131954281512988) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 128106595147973) (lf 11141341222) (lf 128106595147973) (lf 128106595147973)) (node (lf 13429720636300764741676) (lf 135251071254566) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1144009973803499566) (lf 9597689991) (lf 9597689991)) (node (lf 127555698196616) (lf 12886327342) (lf 127555698196616) (lf 127555698196616)) (node (lf 14295916741) (lf 1071957876786708536) (lf 14295916741) (lf 14295916741)) (lf 2007225)) (node (node (lf 112711552966797) (lf 7527046280379342618640) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 1144046260975550548) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510338135) (lf 7674521149379438624776) (lf 6510338135) (lf 6510338135)) (lf 3522845)) (node (node (lf 46731190542357) (lf 954868684320047128) (lf 46731190542357) (lf 46731190542357)) (node (lf 140750441922748) (lf 1071941932995690510) (lf 140750441922748) (lf 140750441922748)) (node (lf 15369543845) (lf 7674521155976508391444) (lf 15369543845) (lf 15369543845)) (lf 3359067)) (node (node (lf 1302683) (lf 1080981568782778396) (lf 1302683) (lf 1302683)) (node (lf 7181279307) (lf 15838961772) (lf 7181279307) (lf 7181279307)) (node (lf 140203907735783) (lf 127556503011396) (lf 140203907735783) (lf 140203907735783)) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 774704902311346204) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 12886196254) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 121510062301381) (lf 140748495478820) (lf 121510062301381) (lf 121510062301381)) (node (lf 1085498367919587536) (lf 17181868148) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 84122371432583) (lf 13691805772) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 7896125297933001785398) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16577650839) (lf 140754334285892) (lf 16577650839) (lf 16577650839)) (lf 9445881521099733975230)) (node (node (lf 6420178585566483398790) (lf 109960827043856) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515673) (lf 1130481581190922252) (lf 1515673) (lf 1515673)) (node (lf 141302345474257) (lf 8560181037701221892104) (lf 141302345474257) (lf 141302345474257)) (lf 3178801)) (node (node (lf 47832447000599) (lf 6715326497336932417564) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412634141899923931268) (lf 1130533258775068692) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 114359276273686) (lf 16577781927) (lf 16577781927)) (lf 3309929))) (node (node (node (lf 4630585349) (lf 10603749406) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 1080981568916996126) (lf 1368103) (lf 1368103)) (node (lf 53331750395921) (lf 1130537658029604902) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 8560181053094384680996) (lf 958549) (lf 958549))) (node (node (lf 13624270987) (lf 6420151563962208682000) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 15033958496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1646745) (lf 1071971070926241872) (lf 1646745) (lf 1646745)) (lf 3227907)) (node (node (lf 44533509398537) (lf 7895909108658213191704) (lf 44533509398537) (lf 44533509398537)) (node (lf 2056363) (lf 1130517865075179532) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 127552744914956) (lf 1892547) (lf 1892547)) (lf 3195205)) (node (node (lf 118209782210711) (lf 1080959578549895196) (lf 118209782210711) (lf 118209782210711)) (node (lf 40136939708425) (lf 1130512368188047382) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960523) (lf 11006246948) (lf 7449960523) (lf 7449960523)) (lf 3342711))) (node (node (node (lf 13221798021) (lf 1144008874291871788) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 117659287601196) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 134150821412912) (lf 1728595) (lf 1728595)) (node (lf 140204310421719) (lf 9076734940747651481668) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112709673787531) (lf 9371648630159615164432) (lf 112709673787531) (lf 112709673787531)) (node (lf 7852040213) (lf 16107798604) (lf 7852040213) (lf 7852040213)) (node (lf 2056403) (lf 1108016360619688046) (lf 2056403) (lf 2056403)) (lf 3244303)) (node (node (lf 82814444134824463330082835) (lf 864786796167675928) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 17114341567) (lf 747682759824424974) (lf 17114341567) (lf 17114341567)) (node (lf 7852564549) (lf 114358739402766) (lf 7852564549) (lf 7852564549)) (lf 3490125)) (node (node (lf 10268893333) (lf 7822320292945868685340) (lf 10268893333) (lf 10268893333)) (node (lf 114912455614601) (lf 12349300792) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057627309) (lf 13959299120) (lf 132507057627309) (lf 132507057627309)) (lf 100066497421366))) (node (node (node (lf 10134610055) (lf 131953610481718) (lf 10134610055) (lf 10134610055)) (node (lf 11611234443) (lf 109962840309806) (lf 11611234443) (lf 11611234443)) (node (lf 16443416773) (lf 1130538758749208632) (lf 16443416773) (lf 16443416773)) (lf 1908921)) (node (node (lf 7527046286980976582794) (lf 6715398548333900709904) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7010591510958326464662) (lf 698139315229851656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 107761266884616) (lf 6376054815) (lf 6376054815)) (lf 3490079)) (node (node (lf 86321931657363) (lf 109961363914776) (lf 86321931657363) (lf 86321931657363)) (node (lf 581699) (lf 1130538755930636302) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 107762072190996) (lf 7047274567) (lf 7047274567)) (lf 3375457)) (node (node (lf 156132597514260) (lf 6715389548831227346974) (lf 156132597514260) (lf 156132597514260)) (node (lf 1053954476615417994) (lf 16846323828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 140203773452463) (lf 127556637229126) (lf 140203773452463) (lf 140203773452463)) (lf 131954482741264)))) (node (node (node (node (lf 1138823) (lf 819744752848519196) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 1144019869072605214) (lf 352291) (lf 352291)) (node (lf 130306960629957) (lf 882796796832153638) (lf 130306960629957) (lf 130306960629957)) (node (lf 1990771) (lf 1153012775078117412) (lf 1990771) (lf 1990771))) (node (node (lf 9731907717) (lf 15033172035) (lf 9731907717) (lf 9731907717)) (node (lf 26941189316623) (lf 139650191573046) (lf 26941189316623) (lf 26941189316623)) (node (lf 14430150857) (lf 1130531063107223622) (lf 14430150857) (lf 14430150857)) (lf 17249067233)) (node (node (lf 783713206245908614) (lf 117657408552976) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548467) (lf 1130485979237498892) (lf 1548467) (lf 1548467)) (node (lf 876647) (lf 9076734907762302648328) (lf 876647) (lf 876647)) (lf 3375413)) (node (node (lf 84023517546404981246148614) (lf 7822131141761518780444) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 47833655336967) (lf 1130537656821645332) (lf 47833655336967) (lf 47833655336967)) (node (lf 197919140266084) (lf 7305649325995941199894) (lf 197919140266084) (lf 197919140266084)) (lf 3244397))) (node (node (node (lf 2483200005) (lf 819749701120606252) (lf 2483200005) (lf 2483200005)) (node (lf 10847144912192639614982) (lf 95669054717996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 132506252353741) (lf 138001057775664) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826975162455) (lf 140753058463792) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 24740957888523) (lf 83572547584016) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189365777) (lf 1144030866470584404) (lf 26941189365777) (lf 26941189365777)) (node (lf 679963) (lf 1130538760359821392) (lf 679963) (lf 679963)) (lf 3449251)) (node (node (lf 10035389090457605734408) (lf 6420178589958019465240) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12953559197) (lf 1130534357749841932) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 7674584201973245181964) (lf 1925283) (lf 1925283)) (lf 3162439)) (node (node (lf 7896026202252887867526) (lf 100066027552796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 57729796874309) (lf 1130533258909286422) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 114360215797796) (lf 16040943819) (lf 16040943819)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 918841538044854318) (lf 2617319431) (lf 2617319431)) (node (lf 15637880997) (lf 9371900847131911159852) (lf 15637880997) (lf 15637880997)) (node (lf 14295916691) (lf 882806692436803640) (lf 14295916691) (lf 14295916691)) (node (lf 16577896633) (lf 9076734941847163109446) (lf 16577896633) (lf 16577896633))) (node (node (lf 95117487743109) (lf 7379409277394614468624) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339772698647) (lf 117661971955796) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956932425629850) (lf 78074452492296) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3162391)) (node (node (lf 12013723795) (lf 9371729699350954491928) (lf 12013723795) (lf 12013723795)) (node (lf 12819226783) (lf 882790748645785614) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 6125057700878335901710) (lf 16443580645) (lf 16443580645)) (lf 3391829)) (node (node (lf 12416393365) (lf 1080976071224557596) (lf 12416393365) (lf 12416393365)) (node (lf 14027399365) (lf 16845930564) (lf 14027399365) (lf 14027399365)) (node (lf 1080994218401956012) (lf 107764488110136) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 774698305241579536))) (node (node (node (lf 13355901063) (lf 1573027) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 936856485035114564) (lf 1761367) (lf 1761367)) (lf 2056427)) (node (node (lf 17043571204107) (lf 95667175669776) (lf 17043571204107) (lf 17043571204107)) (node (lf 9076653869361651826838) (lf 738675560167014408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114587351) (lf 135249057988616) (lf 17114587351) (lf 17114587351)) (lf 3227941)) (node (node (lf 117108525670533) (lf 7896125281440327368728) (lf 117108525670533) (lf 117108525670533)) (node (lf 1630403) (lf 10403086356) (lf 1630403) (lf 1630403)) (node (lf 7449927719) (lf 135249863294996) (lf 7449927719) (lf 7449927719)) (lf 3490145)) (node (node (lf 990895282651873428) (lf 1080958479172468766) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535388872717) (lf 2097403) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788341934) (lf 129756331606096) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 774708756306296856)))) (node (node (node (node (lf 1204363) (lf 963856087936163868) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 7896125284738862252062) (lf 1400995) (lf 1400995)) (node (lf 8117504253868195217548) (lf 936839992360697894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16443662515) (lf 1098968476816900132) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268844169) (lf 17046683715) (lf 10268844169) (lf 10268844169)) (node (lf 61026049810471) (lf 963880284305670216) (lf 61026049810471) (lf 61026049810471)) (node (lf 15101255833) (lf 1130534361642156102) (lf 15101255833) (lf 15101255833)) (lf 17248952545)) (node (node (lf 26939175854093) (lf 1144046256412147728) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564851) (lf 85221546786828) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424567)) (node (node (lf 100615985504407) (lf 6715389547731715719196) (lf 100615985504407) (lf 100615985504407)) (node (lf 1035945575462789314) (lf 738675561106538518) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 197919140249672) (lf 7305739397988488773654) (lf 197919140249672) (lf 197919140249672)) (lf 3285391))) (node (node (node (lf 10000343173) (lf 918828892922937388) (lf 10000343173) (lf 10000343173)) (node (lf 12282290311) (lf 9371765739143089799212) (lf 12282290311) (lf 12282290311)) (node (lf 132505178546321) (lf 138001997414448) (lf 132505178546321) (lf 132505178546321)) (node (lf 13798700558169410289718) (lf 7674737348549831868472) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 42333143965709) (lf 5829873768000938803216) (lf 42333143965709) (lf 42333143965709)) (node (lf 417811) (lf 1080976074177347656) (lf 417811) (lf 417811)) (node (lf 1810635) (lf 1130534363923857512) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 114908697043081) (lf 9371657641756916432920) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228309023) (lf 1130538755796418572) (lf 4228309023) (lf 4228309023)) (node (lf 1876069) (lf 140746883989516) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 13745439023113) (lf 918839887569453084) (lf 13745439023113) (lf 13745439023113)) (node (lf 12101424440460528091144) (lf 1130538756467507222) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315742765) (lf 135250937036836) (lf 7315742765) (lf 7315742765)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 131953072652323) (lf 4764852231) (lf 4764852231)) (node (lf 127555698213028) (lf 7379517380278345973806) (lf 127555698213028) (lf 127555698213028)) (node (lf 64327135043605) (lf 936849887965347896) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 1153049061915164752) (lf 17248985321) (lf 17248985321))) (node (node (lf 112711552868493) (lf 9371657637358869921808) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424633258007) (lf 139652339056726) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804045) (lf 8559955857719852957704) (lf 14832804045) (lf 14832804045)) (lf 3375389)) (node (node (lf 15944596496403) (lf 7822239225953552613400) (lf 15944596496403) (lf 15944596496403)) (node (lf 141300197728441) (lf 936833944174329870) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 8560027918612425900046) (lf 15906676933) (lf 15906676933)) (lf 3359063)) (node (node (lf 237595) (lf 16107405340) (lf 237595) (lf 237595)) (node (lf 13490495625) (lf 13959913552) (lf 13490495625) (lf 13490495625)) (node (lf 69826438324271) (lf 129754720993336) (lf 69826438324271) (lf 69826438324271)) (lf 107215269789712))) (node (node (node (lf 13745036271623) (lf 918844288233209928) (lf 13745036271623) (lf 13745036271623)) (node (lf 11068532859376786292748) (lf 1080981569990737966) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12617996332616565440534) (lf 1130533261996294212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 2089087)) (node (node (lf 9961448974183116652550) (lf 100065222246416) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 106115288719513) (lf 891797947497889800) (lf 106115288719513) (lf 106115288719513)) (node (lf 193520556818512) (lf 7674674271766769500168) (lf 193520556818512) (lf 193520556818512)) (lf 3211559)) (node (node (lf 954846693886673028) (lf 123155503644696) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 46734412161093) (lf 1130504671472320532) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 8560181044298291658772) (lf 16040927463) (lf 16040927463)) (lf 3195235)) (node (node (lf 10551816850382935736334) (lf 7822203200455068467230) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12248998395249496195084) (lf 882795697320525860) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107217) (lf 130857453863016) (lf 132507192107217) (lf 132507192107217)) (lf 918817891968114712))))) (node (node (node (node (node (lf 548871) (lf 1143997876692082712) (lf 548871) (lf 548871)) (node (lf 999886538786652302) (lf 1080963976730689566) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724082829) (lf 1071946881670430756) (lf 114912724082829) (lf 114912724082829)) (node (lf 141303419347153) (lf 135255903092846) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 9740205143286557491204) (lf 131954818703432) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062952877763674276) (lf 1144019870683217974) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14967038151) (lf 1107993270875504708) (lf 14967038151) (lf 14967038151)) (lf 140203773386943)) (node (node (lf 96217938927759) (lf 131954281414672) (lf 96217938927759) (lf 96217938927759)) (node (lf 12953526425) (lf 1107970729612066824) (lf 12953526425) (lf 12953526425)) (node (lf 15101321425) (lf 9076680864566774104072) (lf 15101321425) (lf 15101321425)) (lf 3375405)) (node (node (lf 47830433718291) (lf 9371909843336049639448) (lf 47830433718291) (lf 47830433718291)) (node (lf 117111747289221) (lf 936833944576983060) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040911047) (lf 101165136543766) (lf 16040911047) (lf 16040911047)) (lf 3211625))) (node (node (node (lf 872488965) (lf 900806791725080606) (lf 872488965) (lf 872488965)) (node (lf 15369347237) (lf 139648580960286) (lf 15369347237) (lf 15369347237)) (node (lf 1712209) (lf 1071947981182058534) (lf 1712209) (lf 1712209)) (node (lf 7852679253) (lf 1153022670682914852) (lf 7852679253) (lf 7852679253))) (node (node (lf 5033287691) (lf 131956429316192) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 1144026468424073292) (lf 131404458746023) (lf 131404458746023)) (node (lf 1745049) (lf 140750777180230) (lf 1745049) (lf 1745049)) (lf 3187075)) (node (node (lf 26939175837705) (lf 864776900562878488) (lf 26939175837705) (lf 26939175837705)) (node (lf 1466523) (lf 891797947766325260) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 118209782145171) (lf 7527055294175667142684) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 882790749182656534) (lf 1646665) (lf 1646665)) (node (lf 16175145161) (lf 8560226081394077073430) (lf 16175145161) (lf 16175145161)) (lf 3252619))) (node (node (node (lf 13221601413) (lf 954857684640227372) (lf 13221601413) (lf 13221601413)) (node (lf 12416508069) (lf 7822338316140471222316) (lf 12416508069) (lf 12416508069)) (node (lf 1080987069898653840) (lf 129752774836272) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 17114783927) (lf 9076689904751377694788) (lf 17114783927) (lf 17114783927))) (node (node (lf 81000834017446539126980612) (lf 85771570872336) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3825508373) (lf 139651399532616) (lf 3825508373) (lf 3825508373)) (node (lf 2056415) (lf 1130534364192292972) (lf 2056415) (lf 2056415)) (lf 3195149)) (node (node (lf 114358941237384) (lf 94568200896536) (lf 114358941237384) (lf 114358941237384)) (node (lf 12953575607) (lf 10403037198) (lf 12953575607) (lf 12953575607)) (node (lf 7852630117) (lf 90169483231246) (lf 7852630117) (lf 7852630117)) (lf 3375437)) (node (node (lf 1261038683667218440) (lf 1144019868938387484) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 110514274869385) (lf 16845684774) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057873069) (lf 17181229094) (lf 132507057873069) (lf 132507057873069)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 900827140072210486) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 954868685796442158) (lf 1400875) (lf 1400875)) (node (lf 14295916693) (lf 1130534360702631992) (lf 14295916693) (lf 14295916693)) (lf 2105577)) (node (node (lf 6346382602072256233604) (lf 94567664025616) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101717107859607) (lf 1144046261109768278) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 8559964864919107715080) (lf 8523620447) (lf 8523620447)) (lf 3359007)) (node (node (lf 5704458261) (lf 963875883574804504) (lf 5704458261) (lf 5704458261)) (node (lf 140750441922744) (lf 1130534357884059662) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892455) (lf 90169885884436) (lf 1892455) (lf 1892455)) (lf 3391835)) (node (node (lf 1269907) (lf 9371909845535072895004) (lf 1269907) (lf 1269907)) (node (lf 12175328511995280900106) (lf 15973179502) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 132507192058031) (lf 135253084520516) (lf 132507192058031) (lf 132507192058031)) (lf 954842291477438480)))) (node (node (node (node (lf 1204357) (lf 878296495806578716) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 954868684722700318) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 91269867372582) (lf 130306155323589) (lf 130306155323589)) (node (lf 1153054011731837136) (lf 17181884534) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 9731907719) (lf 954875276826345539) (lf 9731907719) (lf 9731907719)) (node (lf 1433647) (lf 9371864823832450269238) (lf 1433647) (lf 1433647)) (node (lf 135804116164759) (lf 936857584546742342) (lf 135804116164759) (lf 135804116164759)) (lf 9445881521099197104318)) (node (node (lf 711647915559436422) (lf 1080973871395962896) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 516123) (lf 698139315498287116) (lf 516123) (lf 516123)) (node (lf 17248821457) (lf 9076689871766028861448) (lf 17248821457) (lf 17248821457)) (lf 3211569)) (node (node (lf 30238650327059) (lf 864778000342958108) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670170696942895236) (lf 1071941933398343700) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 127553416003606) (lf 15503777959) (lf 15503777959)) (lf 3342697))) (node (node (node (lf 1409392645) (lf 954849988058832926) (lf 1409392645) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 9371909846634584522782) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 53331750363153) (lf 1107976778201088038) (lf 53331750363153) (lf 53331750363153)) (node (lf 134706416615636) (lf 1153049058962374692) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7453250302387237781643) (lf 6715299469142098378768) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071952929991475342) (lf 1966272) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008923978503880856) (lf 1130534362313244752) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3326211)) (node (node (lf 10035389073414974177288) (lf 1080949682676662296) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 2056347) (lf 1044920335097200652) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (lf 3227973)) (node (node (lf 6715326495144419672198) (lf 9371729701549977747484) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 57729796874311) (lf 936833944711200790) (lf 57729796874311) (lf 57729796874311)) (node (lf 13355938164705535279146) (lf 101166076067876) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3449251))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 15637880999) (lf 16107536428) (lf 15637880999) (lf 15637880999)) (node (lf 5839167571) (lf 138005084799024) (lf 5839167571) (lf 5839167571)) (node (lf 140204310323415) (lf 1153035866970128452) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 95118293049483) (lf 6346391609265000529936) (lf 95118293049483) (lf 95118293049483)) (node (lf 1387139474911428628) (lf 139651667968076) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1728667) (lf 1130538762373087342) (lf 1728667) (lf 1728667)) (lf 3457297)) (node (node (lf 10134659219) (lf 7527055291976643887128) (lf 10134659219) (lf 10134659219)) (node (lf 12819292335) (lf 1130494775464869902) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 130851414065166) (lf 7852564517) (lf 7852564517)) (lf 3178833)) (node (node (lf 101715094462601) (lf 9371846795140289593372) (lf 101715094462601) (lf 101715094462601)) (node (lf 15638012103) (lf 16845832248) (lf 15638012103) (lf 15638012103)) (node (lf 1080994218402152652) (lf 15972810800) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 878287698908119056))) (node (node (node (lf 11208351879) (lf 1144014371850010678) (lf 11208351879) (lf 11208351879)) (node (lf 11745452171) (lf 112161863598126) (lf 11745452171) (lf 11745452171)) (node (lf 14295802005) (lf 140749837656120) (lf 14295802005) (lf 14295802005)) (lf 1153056760913526968)) (node (node (lf 7527046286980775231620) (lf 864786795630805008) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653869361651925158) (lf 698140414741495816) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 108860778528776) (lf 8523603999) (lf 8523603999)) (lf 3522847)) (node (node (lf 117108525670547) (lf 7822320290746845429784) (lf 117108525670547) (lf 117108525670547)) (node (lf 614467) (lf 698140415546802196) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 108861583835156) (lf 7047274535) (lf 7047274535)) (lf 3408225)) (node (node (lf 156132597514252) (lf 864785697058684958) (lf 156132597514252) (lf 156132597514252)) (node (lf 1679437) (lf 16510050422) (lf 1679437) (lf 1679437)) (node (lf 1144046262788374758) (lf 135253218738246) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 734172511369134104)))) (node (node (node (node (lf 1204359) (lf 918820090991370268) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 109961766567966) (lf 417827) (lf 417827)) (node (lf 121509793800333) (lf 1130511269750145062) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986913395) (lf 828752495148138532) (lf 7986913395) (lf 7986913395))) (node (node (lf 110510650499205) (lf 1966243) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060967) (lf 1080981570527608886) (lf 61026184060967) (lf 61026184060967)) (node (lf 1761493) (lf 1062958374113345606) (lf 1761493) (lf 1761493)) (lf 17249067201)) (node (node (lf 783713206178758790) (lf 16107307024) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548459) (lf 10403020812) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 1153035862943596552) (lf 942183) (lf 942183)) (lf 3424565)) (node (node (lf 87421443301523) (lf 7895918118056491204636) (lf 87421443301523) (lf 87421443301523)) (node (lf 12027736542807803314182) (lf 1130538756333289492) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059760200) (lf 8560027923010472411158) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3309933))) (node (node (node (lf 4630683653) (lf 105564660326444) (lf 4630683653) (lf 4630683653)) (node (lf 12282355879) (lf 9371729710346070769708) (lf 12282355879) (lf 12282355879)) (node (lf 123709085556881) (lf 107762541953072) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826975031351) (lf 7305793459875714990136) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 42333143932939) (lf 7822104113566684741648) (lf 42333143932939) (lf 42333143932939)) (node (lf 1369121227842879504) (lf 131955758202966) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558297153620230170) (lf 1062977065811017832) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3514795)) (node (node (lf 79724190736521) (lf 6715326495137909162008) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 1098963530625744908) (lf 12684992669) (lf 12684992669)) (node (lf 1990851) (lf 9002749775282748817420) (lf 1990851) (lf 1990851)) (lf 3211591)) (node (node (lf 7896026205551489900678) (lf 7822239228152575868956) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 44535120437257) (lf 1071941933532561430) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 127554355527716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 11677319203) (lf 4764803079) (lf 4764803079)) (node (lf 15637717129) (lf 9371909854331165917228) (lf 15637717129) (lf 15637717129)) (node (lf 14430134419) (lf 1130511270958104632) (lf 14430134419) (lf 14430134419)) (node (lf 2105591) (lf 1153035867104346182) (lf 2105591) (lf 2105591))) (node (node (lf 112709673787525) (lf 7526983229984559317008) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424767508519) (lf 16107864148) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101305045) (lf 81372987424776) (lf 15101305045) (lf 15101305045)) (lf 3277079)) (node (node (lf 14161207443) (lf 864791194214252568) (lf 14161207443) (lf 14161207443)) (node (lf 17114325167) (lf 1130511268139532302) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 6789140487533087719438) (lf 15638241477) (lf 15638241477)) (lf 3424597)) (node (node (lf 12416393353) (lf 9371864809538799108124) (lf 12416393353) (lf 12416393353)) (node (lf 128107132035269) (lf 13288128539) (lf 128107132035269) (lf 128107132035269)) (node (lf 1067481769849749676) (lf 108863999754296) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 878296495001272336))) (node (node (node (lf 13356032135) (lf 1572931) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 16107552814) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426781003799) (lf 1044942876092203076) (lf 65426781003799) (lf 65426781003799)) (lf 3113076)) (node (node (lf 25839664226311) (lf 7822203192758487072784) (lf 25839664226311) (lf 25839664226311)) (node (lf 1515577) (lf 747682759421771784) (lf 1515577) (lf 1515577)) (node (lf 14967038111) (lf 17180983304) (lf 14967038111) (lf 14967038111)) (lf 3309861)) (node (node (lf 702645114753925252) (lf 9371864807339775852568) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1663171) (lf 738675560972320788) (lf 1663171) (lf 1663171)) (node (lf 7986798663) (lf 17181081620) (lf 7986798663) (lf 7986798663)) (lf 3514795)) (node (node (lf 990895282651873420) (lf 9371720695450234617886) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 59928820162573) (lf 747687708499165220) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 134154378182736) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 783715955561054232)))) (node (node (node (node (lf 1335435) (lf 1008895937198424092) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 1080976071358775326) (lf 1466531) (lf 1466531)) (node (lf 8707800064226900869260) (lf 1130517866820010022) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577880275) (lf 7231952429390097743908) (lf 16577880275) (lf 16577880275))) (node (node (lf 13490069641) (lf 1008922871206674499) (lf 13490069641) (lf 13490069641)) (node (lf 34637770711055) (lf 13691781196) (lf 34637770711055) (lf 34637770711055)) (node (lf 1761481) (lf 1098987171132375110) (lf 1761481) (lf 1761481)) (lf 17248952513)) (node (node (lf 44531361898509) (lf 5829873772398985314328) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564843) (lf 828747552983023628) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 6051171644292049518604) (lf 1892581) (lf 1892581)) (lf 3506487)) (node (node (lf 118208171548823) (lf 7527046286976412385308) (lf 118208171548823) (lf 118208171548823)) (node (lf 963880284776317062) (lf 747682760361295894) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1908967) (lf 7674674279463350894614) (lf 1908967) (lf 1908967)) (lf 3309935))) (node (node (node (lf 11074084997) (lf 918841537910636588) (lf 11074084997) (lf 11074084997)) (node (lf 15503515783) (lf 12886310956) (lf 15503515783) (lf 15503515783)) (node (lf 132506252353681) (lf 114359611818032) (lf 132506252353681) (lf 132506252353681)) (node (lf 13798732086115580952630) (lf 8560226100085774745656) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 42334217707533) (lf 6346382602065745772560) (lf 42334217707533) (lf 42334217707533)) (node (lf 12282388627) (lf 116561655005256) (lf 12282388627) (lf 12282388627)) (node (lf 2056413) (lf 1099005862830047336) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 79724123619464) (lf 6715389545532692463640) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523341879) (lf 140747891376140) (lf 8523341879) (lf 8523341879)) (node (lf 7315726437) (lf 8707691942095406694412) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 31337759301653) (lf 12886179868) (lf 31337759301653) (lf 31337759301653)) (node (lf 12101532526851584983048) (lf 11006148635) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7315693645) (lf 11140464678) (lf 7315693645) (lf 7315693645)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 131953073610798) (lf 2617434119) (lf 2617434119)) (node (lf 127554490237064) (lf 100067235512366) (lf 127554490237064) (lf 127554490237064)) (node (lf 1531287650685304900) (lf 1130517868027969592) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105589) (lf 1153051262549065832) (lf 2105589) (lf 2105589))) (node (node (lf 95118293049477) (lf 6420241635954756255760) (lf 95118293049477) (lf 95118293049477)) (node (lf 65424633159703) (lf 16107962464) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832803997) (lf 82472499068936) (lf 14832803997) (lf 14832803997)) (lf 3391773)) (node (node (lf 1677893651) (lf 7896026202248525037592) (lf 1677893651) (lf 1677893651)) (node (lf 106115624304824) (lf 1130517865209397262) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 9002749776382260445198) (lf 15906676901) (lf 15906676901)) (lf 3408215)) (node (node (lf 253979) (lf 139648446742556) (lf 253979) (lf 253979)) (node (lf 128106595131529) (lf 16846028880) (lf 128106595131529) (lf 128106595131529)) (node (lf 69826438291503) (lf 135252279214136) (lf 69826438291503) (lf 69826438291503)) (lf 918841536031588368))) (node (node (node (lf 40133852274697) (lf 13422362659) (lf 40133852274697) (lf 40133852274697)) (node (lf 130303739125925) (lf 1144046258425413678) (lf 130303739125925) (lf 130303739125925)) (node (lf 12618104422856248672278) (lf 1071964473856475204) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1720444884563640414)) (node (node (lf 87420906365067) (lf 900825488254631952) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953526455) (lf 936833943771676680) (lf 12953526455) (lf 12953526455)) (node (lf 193520556818512) (lf 8560117987306438590472) (lf 193520556818512) (lf 193520556818512)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 16107372568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681079912863791333380) (lf 882790749048438804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577798375) (lf 8560226080294565445652) (lf 16577798375) (lf 16577798375)) (lf 3228003)) (node (node (lf 10551960965571011592206) (lf 1080959578684112926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12249124497688531386380) (lf 891802896575283236) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 141303419363561) (lf 135255500439656) (lf 141303419363561) (lf 141303419363561)) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p25316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28a7d5c3750b020f4c1d04fa986660a121c7c373071d3e9e1cb8fa581fa1b3439c470d89be07ca37dc70d0df51b563d886d49dbf0b5411a47ab86e6011c76f473d8e7a1eac31e4579842615e27d1c5ab0b893d9e0a58194879f16041ba83cf1ecd3e86296852f00453e7e14781109f3b0db416f8f6f1f223e067c0873c9dbf10641c64417882e102c26a457f86ea15fc1e78ede9f3715cc1cb4f998c8214ea7cbc7270f593e563d9877d0a391eae3b587aa9e631ec43d245798af23cc2045c5b10ba50226044800101153e4e1b5802d07013c862d885f08397072c6e5472d8bf215f42f843db86e60f6a31fc5f90be118ee790872c8a2f18fc28b863a87b7012c1ed4f91842615ec11a43db87b60e3a793c21303820b5479380889f1f0a541194f8d851e045a7c5c73d1f0208ca7c4c0431ded3e1e1ac84f903011e3e3c787049f0b11bc0bc4f839d521cda7c0c76b0e053dfe29f85989efb1b14393873f072d3dee2c286530a6217da7bccf090f093dde14b82329e1f0dd41e38f0e9eeb01dc75b4f738c32158429d4f718ac211b4788477b86e61dea7b0c2df1ec11e3e393878f0b2934d601580271a693dbe2bb847907313db67ab80570f1a021c361c76b0d850bd62c5806b07450bce179831d05e93dae01d81371e853d861098f609ed3084c16b82351e36166a366c7a70d993d9e24583a29ecb003c00581ae9ec7002c0d84f618ade017c11a439d86ea0e727afc213029606fc16a8235032a1c0436bc79d0dad3d7603883a09eb712241ce41b7897e12e41a9868c836706dc00b81b29dc3191c77045d9803a034473845d58bb214842ea4709817e08242e1827d0f7a1e8c3844f5983e6053c7384f578ada16627aac56504553d4e1a782ec9ea314e40114f4f829e06c27a6c7270f1d3d2e2cc87358f0a1ec439a839684470844018827b04453d260a7817c9e8f02a40884f45815204327a1c0a901d53cee0b78f3a9e830d247594f3f86120d9a392c3110e521c9279ec2e30f921c763d7871c9e77137c73041f783c607da79cc30906bd3cde05480e89e6b07a40f180e89e6702a408746858d0a17ba136c21d04da008a78cc0571e313cc616b82349e5f15ec1cbc36d072d3cb61b6806307313cae18c832b05093ca610d85890a753c9e11a8f258be61af2242c157090a1162791c0850de71bcc790c7b30d7d1e263c487118f4e1c4278fc5971e3b08cc78dc5f30f091c363d8870c8e9f3c243a74f1986da0e5c0428f178e6a1ec435e4f1584d60aaa789c45f0f761d5e3d787569e230dcc1ee8f0f80820e3a3dbc53b0ce6187c26a46b38f6e1acc786c76f0a010dfe1b5837e9e171bc4784c7b10e693c1e26084d308393c1610882229e07019c0514f01855617c277dc6731df53bfe1b58543076a0dfa77ec6c90de93bee30d84d49df33be4095811d1a993be668e81251a553bde0a7817881e313e41ac868e81db03b400680f09cdf0d4473746518ce213d4328868c86d3077c19e8189040108262e1867883030794104417b82f6003c0c0436786d20c4c1b34ef580960e2a355c0090d561aa2779c5b507d90e9603a83a49de3140c777c6831ddb1f0c3b64eeb8ee21b6e3d786da874b0dd4248858b07493ba61ab86909dcf155c1c44ee58ad2166a771c54504453b261ba8ec89dc30d4c3454edf89120e8a76ec2c106613b6e025817c9b97053c0da46918ce21a426c2c12700a6372c76d8d849b97049c02b8dca9db73b6c02a804f025237041cfc375073d3b6e09381291b9a163c02783c91d853b661b98219009a008a76bced30b313b565b38b6509a93b4e76787869da31594026838c8e631dac3984ecf8f661bca1cfc48b07920e7a766c3cb1d9716047614ec989160f241d146f9829e01240be46b18d621be2763c023015f07a40574ec586ea0e7a761c37507413af62c782ac9d6f0dd475e46ef9d2a2d4235cc6ef0a061ae43bc46e79d6e1b9a760c5db05613afe2d885ee848b19c412285890b1a1a4275ec58f07413aee10d82449d730cdc0fa4eb78f8a1db275ac17502de008a759c26b056107d626f81f49d630dd41d24ea59d4a140a750c1e31d413abe10d858f04893ab619a83648e5f1cbc364c7a70d913a7e0f18e9e8f2b1e9c3ca4eab89b21072754c7b30e59001e00380010a9217141bf87950f4e1cba3aec7c50eb93a9e36f876e9d4b39a43b747638eba1f143da47618eee1d8a35ac6b50ec13a8e3b187770e3d3a862708e9f866a07da74ec7310ed61bda74dc3331cf51b8e27086e28d1719c43454e998b323a5e39687b30f0d3a560f281e9021d3a4e74485b10ba13a4638b87af0f753a3e2c285ee9d1b09ac1564e8b8a5614c42f74e898a3e14842f74e878d6e1efa742c0b10b7239ea741c33306bd3a06183835e9cff03840fb4e7d843a087c1984e7b84d60a2a73cc3eb09a939de036810e8d771aec38d82e28dbf1ee436f420b8216082a73ac37706f21352739c44f08fd39c60be81f29cdf07940ce82088ef715841c745f58de217ce3d886fa822b17cc29485f48227044c00a81148d4f1a9c3bd851c8e171f143854e6d829e008a735c1e5041539a63dc87b69ccf1f143734e658f961bb63bb86ec8f871f143e14e6386be0c5417746e383c6039419b81f68d6f1adc37141f583c605cc0fa4e6183c607d20f6c1dd03d916de2db832b09a9) (q (ReplayFast.packedGroup 6 0x64404681cf0866075c0e981bb04a236cc02e8d831ace36bc6d5814b05aa3bcc39d86d7032a11e432c8dbc886700ec6d9805d1b6a36dc6d6856d024a0e5c39c8f090ea21e142198faf0b2e0fbc68f8db09aaf0cd47304d418696081268fc53d071921fe3d78d968f330d44102473f85aa3e020c8cdb51fd6023401d8f6d1e3502360e78db51eb2074c0eb8feb1fce023468f8d591a8635046ab8d5b0322357433182cb1abd06460308fe8811b34846da81cf1eb2074c7f58e291fce36c46c180a500660fd41b58059158221fc440890d1106024c0468ec7142e06446d986a50d5e1cac39f87989fd73f9c366cdb3075236c2004c6cd00113fa60198f910ada3e0a763c20709863b1a2cec7850b371674289859a9f1713cc103402f829600bc05286aa9eb336d47148f8b1eb11dee238877a9fcf01ac7624fe580d61eca7c5cf1b00823db62ab84a7071d3b1e1028207063a0c7c26281591d8d3c6e6da8f8b00d63db2715c3eb015d30065ff8c0109a91e661bf8513072d073e0338799039e00f4020800f03a206c40da83511cd6130c25c84f3095e198c23947999c56019c0e7800f036a06c41a88db5008200ec3cc8db51cd612e4262841d157636c41fa8d209c5736d40e7804100761e64049890d1c53351c08f8d208f33019c3cc4e239d2e3eba710cf1b1f5d1e667628e2b1c5a0ed471441cf8f32073c12c8dae839f36d43cc8fe5039d387e7d78543006e1e1c7548380839f019c76281cf014604647f3824d1aae388c710805d0ada0e5c39c8f090ea21e1421985971f5e0fbc29e838d1c3d3f9e7628f72839f073c6d74fe580ce3e2e7c58db49f8f016c7e34fe18ade08ca7d7c5430b2d3e762c383a29f371e142ca479980ce36d47628f9b0f313e067798f811ea93e6e6da8db31f360ea46d88f7107b636ee6dd82cb1acd3e6e1288f729f230fd477f47998f32019c7c5cec51ed938ae1d783a91c553dce6a38db31b5636b473ac05d1ce939c67388ef29edf15741c647998f32351c6db8db30f8b01743d7c56d0f891e6603387990f72351c6db8dab1b7a016c3d746238b42196433186230a753db66db83af1b653da634f8366819303240114f59813a2432351c6a306cd3c7e1a88efb89e639aa771c6a106cd39fe26d81f29ceb3bcc2bd82951ce31cfc38282328f8b0e5c78487850b351ee62c783a28f6716041d147b19cea3bea3d7c56f1ed11ea61d98f6c8f4f078c7ac47a383c639c23cec56f1e3d1e462b98f8a848b086c12245b78cea16da3c1c3731fc11e060288fc68eff01547c7477786e63dca3bac0631f391dae1b68f6e8ed3018c7d7476784223b8a0fec1df03f9080e0ef82028e53138473f41ef83ba07ba0f5c1dd03d50e0e1b583828403077c10041ff83be07fa117c213045d0e661b683988467084c1194231842608c2105c35504151b9639486e48da31ca4368475b8eee1dd23a6c7770eb51c9e3bb874c8d5f1c9c35746c58e4e1b12356c76b0d591d2e3d1874a8e831e8c3a046cf8f461b3a38bc7af0e2d1b4e3dc86d286231ee418847238f8a1c8a0a6c7c502991c6e3e2871a8ecb1e743d443e78f4e0f9a3a8c7a70ea11b1e3d986c68d4b1ec435245af8f2216ba28ec7830a391d163c0851c8e871dfc28e44b78ed212da391c765096d1b4e3b384b687cf1d0c1f346ad8e8a0f9a188c72306210536369814c80131ab400446a58d4a0022357c6af00111c360f1870c9ebb01747cd4f5580c63e42797c3751eb9121610c8f548447152c111437986f21212779c0631e5d0dde1bb8ef29deb0dcc77a4e8386923a0a1cfc075073d3b9e1b98ee69d9301d4764415983ce0562311c6730c451a2633886888d1b19c4346468f8ce21a3a1f6c37707d907c60f181f083e7078c0f941f983c607e2115c21904550e2e1b9838a87230dcc1c843a386ea0e8a162c21f058911661bc8458840f0794103420d83ca0832102c1e504090e361b9838c87130dcc1c447998b161e62328c3530ca103c633880f09d5f01dc7574ed186e63b427f1c05d00c635527f0c41107193f7e192831f05dd1e960cb8022851b03fc011428985120c5c14646a9878e3b0a28dc7870f0a1ecc3d886a90f4a002428d863c9fbb029407e4fdb803a039a7ecc06b1faf161c76142f587a20dd424482f49f073e0c1cb47ab8aba1eaa382c7270e093f561f584209e3b084c77282971e391b6630b847905be1b6278fc213052e3c7a7e9c1b51fa300740884ee989ea3ba27cbc0ad02213bc62738ef08db3065431e8f970db13f3e78d85989f9b150c2b68f4a8bb313842ec4f5b8b163d6a3aac7b90ea93bee77d84d502ae11621c0c36b070108d610982349dbf084c2b78ede9f9715b41cb4f8b84263e6c1508f8a9f93046c0424f7784263dda7e3c56f1f1d02ae05584d49f8b150c2b485969f87049c04246858b621a127a6c6c51e9a165a7e0cf4d0d893efe7928080879f01d41e7446788ce13523ccc37500ea12441d1477d8bc214743cc87b30ef93d7e02f8f5e874316041ba806b07411e4e3d987928d971ec4365479b8f4e1e6a7dec2790a920fe47d14fbb803a045a3d0c5e10e0a1c9c3d043db8aae0f6a7dcc4f10a213ede13c83f9018d0f6e23783da8e431f1439083109f6b0d3434c83649f1f084c7c74fb38aa616c42fc85d29f6314c42f84faf85aa3e427d6c1d3007a) (ReplayFast.packedGroup 6 0x70c1238b1ea12f07a40f28089204e04640878b0aa12b0dd459383ab1eba20ec585843d1d2907fe0c581fea127030c0f745b58cea16d426a5091843a086c15541ab834a06ac011508f89ce0774369508d86a213dc0d68180a11713942738ab8a1130d440ce8204a10f13dc0cf8206a10b13dc0cf8180a1070d440d48204a103394c83fcea70a011de67298ea70a051b463688778a0fb080c83dc6e70a01394e05d81ee9c97139c2748a149a27392c68983ad1ca5022e2fe808aa0f30ea41db8cfa8b6716cc1f65077813a052283ac56304550ace32284f50d190abe159831f055d41ce0b9870ca0e33a94104506f846e0bca347c5e90d1d41b611b8fdf055941ae27886950d1f0d5c34747c98f921a02834c0db03e51c2613482b50e11419e22b8158a0cb0d247405063861612d23ddc0f91219172e2e587baa08f0d1427786828cf7411c31686e50f8219ea7dcc61f08b13b0634d8fb88e9b03cc76047198c8e1a32351c3090d451c5634f84d6896b0cd41b1446381b63a82168c2d10e2a1c64390874d096a118a33dc5c30cf541863498ee18bd23b822e5c75708c5171e2e585c70a7536c61a38db0a0bf0c2c771505d8c5a19da065c0d50196008a82dc4c50841416620e90578aba0e3a751cea305c5415606e81489d233a4433b505389b6398222ac45502b141461999048a09b03640f8504b8d3e0c1a0f5c43f03d5411634f8364a06f0c247b446b7869a1a5c1b2450d868e0bfc1af44d7868e0bfc1b1440386aa411217bc58b073907ae2018333206e412c28684d709b60d9c1b2831f15260bdc19982bb13ba2b5c316816b05a21c6438b86b70f7607ac33d80b10b720a2a825c6a108060ccc81d904b206e36ac5708367209a0c2c4bf504d86660d9419c849b144a13bc82686e90dbe2774827c16303d941361b4820103162a5a748ce9105a1412e1a6869b06c9117e3ab845ea0930d241b2503186920ac2201c43708062b3221dc6370d01100e52784370876109c56285c309462b5c1be862d0cf61ef43a5840301623a7c8185047818605ac0f55045820e3bea183c30706cd410e3508f3ea083041c15847618ec21f2a81fc3ed09a940f63de874b07fd40ee06c81f69edf012c7b7503985fe0d9a81bc2ff1dc540d60c1863105e140ce11b82aa9d3f136c74f5031949e2b3406189dca05f136c0fb502d80ea3b12815c34705fa0d8a814c5511c513d3e0e48f4e9fcb0f4c7f2502780a204840404e6d80da39b2812c12d0111408e0a78ed8a04315ec119501f9c52049c791501d82a20b1280dc22b01ca05ea7ddc06f1a8d06e60368fbb0371406601581271e46401a6c2c0871b0a022280bc5450b2d1e0e278868c8e0f01c47eb454d88ba153214fc56507aa1e0a14dc56f0b3109f6015856f00a21afc35e8ecf0be61d9c3c08fe1046a0aec14d829f0e421c1c13e4fb18a563ec280ac3c3071d404e1dd859a9fe315947f8501189163ac23e2c5510f89403e27b8e6aa01b051c076500b8ebe11ea804c04707151ce61e187388f5300a40e187a8a00f151471450058aca01341c850039c320222800c0851c331b0c70c4fff8ada0ecc0158ffd8a8a3fba7fdc0271e313fe601680869fef13540a984589feb15142b48ed71c513f2601380511f913fce24583c30f713fc6026838e9fdf3d340424483890e120c26a4fed8d861e347724feb87821e0a7f4c46f1de93d2e2b48f4a9f4b15441bf8f0507de09cc7a1477b80961dea3c1c0470f053e462a78e289eef15d47bb4f818aea1dfa1e5c58107953d662ba802702363d627b9c573004e04a478c4f6d8aea01540918f5985423c6e0428f2504650f2e1e58f2e810701447ae8f1701053c0e1d785969dbf07447814ec7875239d274cce9906fd39c60328137015236ca716c065026e07440514e29806209d47824e2380be0b5411a4e2189163f9a3c4c2b70f12166a70dc58f0d5138663c6859a830b06143524e13863e0a2a708c5451dad36ee01c85450b2e1e1c7548ecf06fe3c141f782731ed51f1601c838108b605f2212c56f0f89107e20f84bd084936de2bd8063052e39c26d9c57b00c617cc7cf82329a8f0aa42c48eba851b053c1468f4e88d7388c4b6446788d6119a046c08d1a8d36c617e835e9b5b1404369876e8f5f01747ae82991f491676138853a88e33a5c2cd41cf88e20e42046c59d011a09446db408d839e017404683a70f5d073e0e78db287e30fc43914dab86960d92397c549014a00cc13c80c70e5e0dfa6cbc3f31dfd365636f81ec9abb0c5c0fb4d5b80be3b7a6aac34906c5167604685a9011a16741d38d5d1c26386c73a83d11c5916762ce808c8f8b38847e3459d874e0f443e28d550b3a356a3e2c7c50f3238642cec59d1de51e663cc8fc69b073c247794d5f874e166a6accef31e121e147d74d4386b221fe27c8e6a8f8b1f14708459d9e1216723ccc5f30b391d4626c841a8daf1e147ab44338b621dda0e7c3d1011b1b5c0468433039e1e6236bc6d704a2073c04684330dae1d4443f4d1f8a8216624b6c0331f2121fe03487b91b2a017443f47998ea2350a2a6c54d07011d464b68ac1031a062c5448799142d1cee0c683988e7311bc1c746d79fce10cc7b940fd8a861e72004c00901f91b360208557071910ce6da8fe71e3609643668f7107b636ec6d74191898a1442046cd471fce))) (q (ReplayFast.packedGroup 6 0xe9c2c18b268b6f09e415b870f0f263ef463885838b1e3cba2aac02509a6132426084cf213a2c6460381270b060adc38787130f261b0c7de8bfd00962ddc2aa8d8501020e9c02b85b68aab079c0f281bb038606f45fd8b9d05ce06ba1c1c3830aaa2f0230ac4e920f90f3e0e181c116ee2e7402583cf17fa0eb45ff45b79e5e30022c1c5670b1e160c5ff8c0300ae14fc1d98fee8b4f3f0404245558aaa0e0c5f3909d04461bd4388860903d2079408b8b468aab169c060838317ce427426084c909a6133c2db802516322ba42a58f050de217cc2aa8b1b0aff01547bb45558b562c642a580251e0a3b3c3c386f10daa084400880130f422cbc2c1824f163e203c591836b0afe1a9c30a853b0aaa0b2459b457f8ae215cc59d857f164d203e58f8b1900960b1c58747a18ad2165c1d383b907662c8c593804b1fe61ee47578b0f162611d41698053037a3d9a2d3c5a7162d1e5e0f481e5214d169e26084d301820104211831906560a2c1c18be70b5642740f481e50b4e152c11186f50f2a1c447de85c5216218248538b548c130a6408e82b68b4f01040f481e517fa0fe45198299012a04345a5438397ce130426981e903ce3b6421180c106320cac1458049007e07a40f38ed9004a169c13c838315f62dfc0938609182a0a5c2ba8055056e1bec119460983d2079c76c82470496315463b81c30ad218247bf8fc11b0918261908327074e0ecc1dd8c7118ea3abc3dc858f1d921224178438384f2078c1fc85491f7a28cc4cf8797052e1cc41bf838302d62de4576824b07722e2a2d3c5ab007e07a40f38ed916462ba42a485a71636092c59785692131169e14b857500aa1e8411940c186320cac14584d303ce0c8426081e9111a030410c82211db22064011842306ea42cc304827921422ccc5918b271636427c1568297165e218c12b85a715d20eb4428460986ea130426984230656078c1908b31198a31ec64b8609055a309414b88550186204a304c573006609241258b03196e049c1d6805721550306446831906560a2c0f3832103d220fc5b1909d107a2114156821b00460dcc06090b1101e212c84a8b2f0c122cfa407c37307f22f4a060d09d03c6203c5988c05017a030441d4845a13a20cc0f481e5022e079c0f48c470436211284ed0a9213a2cc25b1c83f111a0c64195828b09a6079c19084c103d2108c1b9802304360ab457c8c47106642a45b18b30a15309d413c8c04988f311c14c8295184d311e26984c90982133c5a682971da92be60f481e5022d20fe446831906560a2c26981e7064213040f481e5188e2c746258bf9107e09ec21183730046086c1568c0f10660a8408b8b50911b0c64195828b09a6079c26081e9111a311c58e881917f209ec41f90af084520fe5fc827b03ce07a441e83f707f230fc61b83730046086c293838d07b20f5c12f4819963a311c18c832b0516134c0f381e3098207a410c8ed90046108c61b837507f215240198c3b107e206405d87df217221f41bf809f0e662be436290a8a1730eac1d68c4304ae2be2852cc15052a2d525b1cb1b16162c6414a8277106522365b1831906560a2c85284d303ce13040f490b304ee09e458c82191db2008c21190b92162223285cc27906ea2c9c0f481e704ee2c6476c8b230982134c2118b1b06560c8485c82ab16160a542e18854a173018c2bd8f8d15d200b41d690b783d2079408b8e95051e046478d50b59e4a0212859c31906560a2c420483d83ce07a441e883f004542c685883f707e62c8a858cb2b07f231d2420c1e703d22104422c845004542be1b9884100453e3609d8e9496c70c64195828b03ce07a45988b6300460864602827510812d8e18c832b051642946128b3103d207941b9837518f6325c019857b00c63e3460282750aa23c145b186f09f1b14941154b638be63e3c1198f8d16c5429e09d810ca14b134c0f384c103d2086c011837306ea108c8528b3118f6325c01990a7180a09241258b03196e049c1dc90ad80ae15b4855c5431fdd429e1b98c7b0066078c13a883f101e02f441dc83b196e0dcc63d855100660dd464b825116060eb4853483b8fae0dd464b837318f60eac3b3883b0dee027c3618b032153015c04250a58982134c1b9842306ea428413b854b107e42945918b27007242a4597856d07563b5e76b8766a15313042698373084609dc41f90a516460fcc8548b2aa14b09dc1b9803107f20fdc63a90a518ee42a6300884aa14f015c80f50a584ee0dd41b98c710a9615b43b390a39d9e1e1c2ca50a186ea0dcc0f190a104f220fc40783f907ee02f463a8bfd18e21f5c124824b15f631dc1d9883b087a212a850c1e703c62c8c5938b190a92091c124824b163e2ba4597802d0772015c2b685970f0e1e3475486c30702021c22d81bb038605e4587509586320cac1458b310b262c74599860d212a427e5998b310a7e0c64195828b163a079c19081e916360ab414b883304ee2c6410c8ed900462c8c1ba8b2700c60eac3ce483383ce07a44198831004542562b4853f03ce07a410d802306e60dd45918b270756165c3c28f091eba425484ec27716313d760f481e71db22c8c2b4821b2132008c1ba8b2707563d74124859716162ba43c6802d00ae1b0c042909b82323a5284cc1e903ce3b645918025007e01245748b0f0772165c3c686c3212e) (q (ReplayFast.packedGroup 6 0x2236431837503ce07a410c855f1db2008c591802500922c3c4469097016e06ec472c6c71625223635f86c31d521e342a68fc51f5e2cdc599856b0ade16c459d8b1b0c323ca2431c1e703d22c9c42a856d00ae3b64591802d2155169e0968127165512265788bc90912169c0938b168b4f00142fe8bc909a6132426084cf0b4e21544318c011fea326a431c02700ae212c0428fed180d215658c8b271097015c7ff45a7800a17f40f381e91db2212c5918b33164e00b47e280570b4d212e0f481e71db2215463f8c9b0ada212a42ac1e903ce3b642b48bd31097009c7d7878d0d8620fe042805717b1122600285fd17920f2441f43279d2a0f245e4832b06420c9c158884511e2311c2c78ebb0f723b2424482f105f623fa422c121024e2c2a41fc1e506560c840f48ec30b1e0ab408b8c4714d920f6031879c9077029408e87ae903312247584813881e022a407c1e703c601240bc47938b623ca2397c21904360972387c55d0c011b1e0f381e5091606c2353c5430a8a30dc0268bf88a6f079c0f485371ea118ee2ae83d50c03103c1c645b783ce07a47d045558a52175a210c2250ba500160028bc8844704ac1fa88e4800b00145f240c187923f5a05bc053037a0202003c0a5023a031a002c31906560a2c0608007000a2bc405b804117a613042698041084600f413c83f9044610845c3812b0aa910861fc84c109a6108c1f08fd714862e0c1d58b8b0cc619b4300422388420f847eb8a430446160e5ec83ab17c1108604a88e502562f72111c041007a198c0f1899f0982133c239816b148d02de0128ae9008200fc01e8b23213a2c6405b8b2f0446197459f4223961e2c64062c2cd166d02de2a487670dee3b3c39887871b2e2cac1f08fd7164e0eac7ab4005962e001c060802506320cac1458127000a02dc2108057018a05745b08af9051e0aa4610857b046642dc37e83ad1d9e31dc111804d1805057602b853f076615b47f740c580ae0db40938279004a02942db858318ee01340258c031716084411186f10dea1bdc35286c90d8603140ae80808b07049c1d685828b6f14fc1d9856d1e9a3f22210c0250842049c13c8c930b6e1afc37e870f056e0a3c31d804b17062be45ac8fc7204e30640de81c30b123aec5d5866985ce316231dc4d30982108c63883f907722394524843d148516de29f84d303ce132426084cf03d23aa4767822318023b6463883f907720dfa210c12704f2134c26081e903ca161c76183a70782108c210863b022e3a54154843d0b6e0fe452445b798ee16dc60a463b84f22d541fc88e5087a2922210c1270b0631dc127ce191f9102de002812704f201ec060802506320cac14584d30982108412783f7216232ac0268db50422401c37886f50dee1c4436182b7051e2be40a18b5d00a202dc813424f89a61304210812704f201ec18c832b0516093a2dbc0550ade42da1c1c3a707761c1c649424f82922392002c00701820094127854b0cc60e0c0028057203e0eb41d88c751962012c1668b86800b134c26084210a9638a437b86c30dea1b243788211024e09e403d802506320cac1458669074e001404080b702861c1c31d40b7804a078c47288bf0faa0fdc85880b700961a940ae8b86800b001402880c707ee16da334c54b1c521bdc36186f50d92049c13c901f1f92001406383f721622d7464783c50e0d0e0e127854b1c521bdc3618007018200940f481e51d9a19a480f8fc900ae01545ac8383183119a6331854b1c521bdc3618127004a18ec02b83ad010219a4641804b172619b40e18c688cd319b4164866718dd18ee3338ca68b6f2d743838c8e849f09e4060831906560a2c0f381e9049e16dc76c804904aa198c300c4c109a6108c0f184cf08e618044cf8a470c5a05ac5c9460187f2315464182cb16fd16de03d825b0cd230321ebc37f0c760212127c0070496093c1e7c1e903ca0e0e1548116849f093c003812704f201ec060802516960e0c0528601079e1afc36380c707f22ff41eb85b6879f01440128085079e409a2dbc07b07de04fc222424f8496093c5fd458387f21cba1c1c31906560a2c26984c10842050c6da83f711c9001e195832107060ac414780c106320a2c0f481e5000e160c01285b70d4e2ba4020803f1646427458c8549056e3c14389cecf0e1d1a9e13c82b70e1e1e4c7678fbd04461a9c026804115e91a9e57d803f17f916de26984c116662c1413c8041084631fc1fc8555812a2392003c32b06420e0c15682b1051e03040128007213a15542a58f050dea1c4415b832b0642426c158400786560c841c182ad056203040f481e5000e160e08c810e800f01240f481e71db20a3c01281e5000e160c2db86a704f20adc38787130f261b0c7de808116fe06ec0de81c3174e31543d0c2e71ec91a9e59183ad0d4d16de0f481e71db2021435f86bd0d823aa47848711056e09e45918b0f0a92153459b8f5d0cc62cba2c1c28f166631fc13c824b19760ee43c4400783d2079c76c80050b0616dc04486bf0d823aa43638711000e2ccc7db8c7e800f014c02b8007056e09e45918b270a92163c1bf8ec9216116de029805703d2079c76c81e5037616dc00381b1035e1e841738b83038631623d0c0530916001e2d58b13174e09e41fc80068b6f2e3c0e1824718c9160e02b83a70d4e16dc2c18c9a8d4f) (ReplayFast.packedGroup 6 0x18fc09581e703d201040118881013e1f8231fc1e703d20ea441c80410b6e008c29a88550c7e311c42c483997fa2d5460a8275052a28d22fcc01306320cac3ef828517ba03145e4800509a6130458b86690bf2239420e8839075e0ea463b48398256078c41c809b012a230e48588c30186238a41cc1e703d220e401148e583ce07a4020802310aa20e641c809f1d2920e641c885d84ea2f0242ac3a7075e415c601846d08de32fc1668b8a8bf300142d8831906561f7c14285530bf119a619583210cd1004e18c832b0fbe0a145ee8bc9000a134c2608373083a004c5918b1b075215ec6db8b331f663564597401390ba0c6419587df050a134c2608373083a004c5ee80c5179207a40f2810f10822154430c27517f921561fa83a910a9217618c832b0fbe0a1400284d309820dcc20e8bdd17920c84155885d10b6311c7d98861184230542b683af08d521862bd829516aa0ea42358b6090bb2c6c585829510b51f7e5ee81e903ce3b6426984c1083a0864062803f004621145e48b1703d2079c10c803f00463b645e9812b07ea0ea43ef8855813e21f2422c37517b1206614285d28bf317e42e8480f810a3c947bb47d580aa3efc7bb40c5818a1aae2b98be083ab079c0f1804903aa05da334c2ad15f1169e013802d164515ce3338bf2873f15cc78c40c79dfa031a193c02b004e2c62108c3a7075a3f5c6494185809241d2062c0050656079c18c81e9064e03140c282111db20a144094211874e3f5c10883b907662232108cafd07562bea0c2c005018a16c419383a717920cac0f3831903d2146c2ae8ed9050a06145748af515fe09d40189007075e1bd457e86c90e0e2bac00383ef0bad061618c832b03d2079c193851b1db20a1406283a7179207941dd83b30b4e2cac69a8db5191e084413a90070e0e3e7437886f702862d7424586c30faa233c0528051175e061481340c5864e079c0f480c5073e3b6428dc51b07720eec63a451b95fe0ed457d439f818a0c9c5e481e903ca0e7c5748b0515ea2bfc13a900702561bd43888609056e2bac147814902190e7e0f381e907720eec1d985a718ea2cac69a8cad1b6a323c1b98275200e1bd437b87110d860adc14b8c1d04363fcc0118baf009602dc5c340c5864e0e9c5e48005073e146c1dc83b30cd22c64591855d081e3dbc1c48b0f08da0312334c4210b26218a210c4d3099213042678c010842326a28dc39f17922ba45828af5084315a42a290a3200d0e7e19383a703ce07a476c842115d22c1457d856907562bf42448aeb03d2079c10c83750046012457680a51db22bec019854306d63d6c1cf8ec51d862c1c57784750b1e01640a58af70b2a0b7c28d442183d2079c76c8219074e2f2400283b907662c8c638837500461224210860719151226195832103d2079408b8ebd1e5d10860248b7f024e009c63f832b03c60c841588b55014a014414c8861135a21740b081630d561afc040432797922bc440c8845004e049c2448327160619a2193c48915e21084195832103d207941e483271d86163c1568117027d06565b28b8f176e1e040a581bd184e06541698eba8d0b01440298ec9168519a6093802703d2079c76c81e5193631c47e285430f0e1e3475486c307023614042845b03760154029880f18322eac5c181af038619a2244c42103d2079c40c8ed910aa22345788bc9108a049c01380050912239406086850ace162460c8055216e02145ac86bd0be61e02342c5430b6217c43428ca30ad63d340138fc9010a2d6402a82a9183123960608ca6911b0304638485595e22f2440c8845024e009c0f481e71db2015c04286c30f1a21547ab85411906197c645485595e22f2440c8845024e009c856484597920014422888c90271574409481988422f245788593000a2064013812710aa2e4c1e488639d6e097a42ac56d00ae212c04286c30f1a165c7d7853d0a822ff460483d5081e11b41c4481997922c642a2802b10322154422c1191d2a211240ccbc901822ccc19385690232165c7e088e488432f2457880050b4e218c5e48af11466292426984c103d2079c5198ed9083a00142af821909120dd401188190b62108240ccbc915e2169c40c8a3397922bc42d3899f172628cc5e0499f804e2c0a244cbc915e2001424485a7133e009c5238a4916062e4e2c984d3099213042678c0120323fd402a805100a6326c60c8b591756351c5b1c2e704c92cc6638884b17f9292601385a70b26134c0f384c103d23b6420e83e3149231c4581c56d1e3129260138a49215a323a524c219004e079c0f181e912da0fd4235873310fa27242b686c50046361402481631705291e0028bc915e212244cf85a71466291c5e040b5816a1a92523c489000a2f24578899f148e169c40cca3306ea079c0f482191db2008c024881918fe2dfc77280270f0e1e3475486c31b0a02dc0dd86c7149120661ba802710321e1c3c68ea90d862c0c4b68d85016e06ec3638bae90333f147d785670ad620646664a478b4e38645234b0383ce07a410c8ed9004601245c3896d16fd29260f381e9173a2ebc76c896d174d291e0138d851f9202140dd805500a61b1c5cf83cf168528ce0138275200e406437a86f700a2014c38886c3056e361414781bb0d8e2be45a1499f8b4e218e431888d163200ac70c88e5a12e02140dd805311c9)))) (q (q (ReplayFast.packedGroup 6 0x30ec6218c4b0ad23c6207dc00500f601dc07d825e82870f0438740fd98860ee461b40fb86420014038832b00ee0aac03a804f002601ec5f2826301f6160c3bb80fd189630dc6078b5118862c741dc8f5881fb050c4228b6516c22d3407e8b54908b216c35e86c30be61e343ef87811f0232ea3efcc21184e3f1460a4777878221522c1c5b10b0e17f42f8414397ca0e9c42a85a70286160c1dc8c15174e07543c08b7f0e061b0c05b45838286169c5978bb1184221143ef414396c20ee45aa40fb80f6001403b8263064201c419582ab00ea013c005801302861ddc2c180fb16c20eec5ae40fb874e01ec5f2885d0776146c5d78b2b183a415c01380a5052a11bc07d8b870d7a02da42ecb2f1762308442280270fbf029407d86bd03aa02dc5c5458380e201d403b804f0b062cbc5d88b61184221143ef458380ee01c42c1801917ca16c42af801b0b0e14ec038807500ee013c42e8b4d16862c2c2b78027010a1af436185f30f1a3d842cb8b6b0a8218645b4485d80ee216c35e85f31f8e2f1242dcfc9162d1dde002807100ee01d400c8be5181e2d446218b1d174230fc2b7802707763db47e48c4b0d7e1af436185b10b0e3aa42f9878d12da3d8461b8c510eee347c6264855881e3b42429c04b0a6d21062098f3490673a5409b80048a4b079c0f48524903316142f84811851e17cc11947df804e3f2405280fb0d791f7614a81c105aa409c792822e8fb3011c2088f348faf0eb41cb47d383ce07a410d807700451a962a880391e463c1228cc1c1011111ae02a8084831f0ed423540fb84261b2c2f98233045e03ec28c818f0d491f3e1dd856f1ff91e5e2db8ec28e2713bc10146fb80e22be21c1c3b1070518fe28d90ab18e9181e61f8cad1eee3072302c1490225180662183b31875160e62388f48a6f079c0f18f84818b401c38982b681373f047bf408b87623dca009c00517922c5c08e8127168e01945784005800a03140098bc9162e04742c14005818a022c04f809b17920cac0f3831903d200140118219050a1f7c3e94005802603140458005083a027c1d38bc906560c640f187cf162e14dc142860101861f5a29bc3190642094c1af87dc811700140628013083a0c641958605050a08942db8227043214dc04585c90a760dd412b85cd0446221a302c005018a18142af803f0455181600280c5002610745e98bc9018a004c0458b1707de00cc5e0827520521bd436480070b0518065e08bd30ba700e42a888552051160e7c68b468117004c0028319065603142c1803f050a174c045841d17920c8458b8be70c020ac4156848904a2088c3024601807e2f0413a8797168e047414c87d88ba7001406280130b0600fc5e485530ba617f4300860597c22c5c5e08ff517cd180600285530a3e004c00280c5083a3b0c11145d3818a160c00980950889160e0f381e90b06149629285270045160e00280c500260cac0f3831903d2160c01185330ba6181412b88188ba707a40f38583004614cc00280130c02174c3038bf28c032c5c0f481e70b06008c2db8005018a004c20e8bc906560c641908273050a092430086fb182a18fc156881118fd180619583210c0230841958321055a32ec408c29710b51bee1ba832b064220441568797188e21441d58c1916b2326c7e386fb0c1120462db863f86560c84300c5fd1f1a0aac7904583800a03140098bc906560c640f183210432086c29a82850ba6022c30382ad0f2e311c419881110a6030c59f441d8aba01041ec86008447160c5e94013818a004c111841d04a232aa20ec0c50026086c31f822318ea150c5958bc903ce07a412682491b6a38a47678787083a008c1ba8c8f0bf30eac2b68fae883b36d462e803d058e2e1a111c4d309820314009821b0c7e10745e4832b03ce0c640f181e9162e04ac1288249050a21041ba8023007a025404d80991186088c1da85f916fe22fc0b188aa844731dc6018275044521064208c771806324c1fa803304ea154478283a910ab3a741bf484189a6132426084cf0cd221044b6846b0e6615b43589007180121066388bfd0ada20c670890068cd30ebc1da8c708bf3218459140138bf2004c33447df90ba2c5a009c5f900263a52354c3c70e0d004e2fc8bc9018a1f7c18c832b050a004c3548731013e1c1a398c4d3099213042678b2704ea3002354c095108117e6009831906561f7c1428bdd018a2f240028321055617e44188c470e5a20e40188275108a401c37a86f70d921cc4354896d21491aa6095855d008218fc3e9809f071a0fbc0038b59008216dc354484596c20a54610483997ee0a545a5472d8b621cb2418cbc90bf20c8419582ab00260c643ef8285018a078c41c852f1062204413a80c317fe214c3548f0690732f745e485f902560c8419582ab002603140f381e9108a20e23ecc09511bd18fe0f381e906e6010401145f986420cac155801317ba03145e48b2716362c2c092829506ea079c0f485f90b6e008c761809f0fb117e604a88f480272f740628bc90656079c19081e9002617e4155863f16362c2c092829510b220e647a8095004518fe190832b0bf20aac269801306321f7c1428bdd018a2f2400284c10c7e215420e883907ea222447182751486025c11148e382562fdc7f18b4b0af6029414a8fa69113079c0f4888900452156190832b0556) (q (ReplayFast.packedGroup 6 0x78c26484c1099e07a47548ecf0b4e2f4c77f83ef01de09cc1418767160630022d3c12d17ca134c0f184c90982133c0f4855d08320e44077846d04e60a0c3b38c011812015c2b68541010a3f0478140d597ca002c0238043008a03542d383ef01ae1804754843318e201e45fe8605825a212a06ac0450086002c13980d50c023b3c3b38bc08c0318040f381e50d7e1cdc0428087024206ec5ec856d073211d474a81b1168206f45a1460183d2079402b805500a230645ac82a90219169e0228043008e078c0f280ed0232169c35f80850112015c02a805303762e0c5ff8c1917560b1c3d08c588b4f2cc47548b0317062ffc163854d18b2199464f40fb97ca078c0f48c3b00ae03ec11f80850d7e1b0c7548ecf0f1a0e0c2a780ef0d4e3d5a2a7c3ef0826106461f8eff186d0e0e5f2827305061d9c5fc423f83c607a411f40fb80ae2f940f181e9023203ec012802d01d2106461b40fb82322f940f181e901f603a442080e707de106461f8273050630dc77f8bf90e66093e358876681f704642b681e3008a2fe41278047186e1a9c2b683ef1f060dfa001c01b00f62f94001811901f630ec62580570706078c0f480e91082039c20c83e30b9a2b121c1c6a71e95093e0768273070503ee08c8be509a6132426084cf024204b407d824f1daa32b4420800b1d290e0e3b38f0b072d093e2b68be503c6093c03c8f3501da0094023804504e62ff42a28ed6849f15b402b87351f8903ee5f281e31936323c20988410fb203b4012804518e209cc5ff8fc51da61d9a001c01b03ce078c0f280fb04360e0c0018b03193615a41278fc50a861e1c3c68ea90d860e04042808908b6013c02981bb175606bc1738c5903863e245c1424f97ca079c0f48c7106e6011c011824f009e3ff229bc2831b6901e6209841918e9000e10d8be503ce07a40008025000600b40158537049e1ebc210806f00460dcc598828320ea01e4641424f89a6078c26484c1099e07a4600824f18e114de0f181e918fe093c603442183c607a45aa824f16950e0e00d8be503c607a4387823f804a0e0a0eac1391d2903ee00d8be503c607a407d80550ade075461d8c4b0f222d4411f8f19070700b40158c3717f2093e20c828301dd08fe02a800b004a42da0eac0fb17ce15bc02a8f1c81f7006c5f28c1910962fdc05ac55f0506011411540798a823d2a00dcbe5000a004c005804f01f601e4037801b016a075458d8c19184e009c7b98085183a1b0c3c6863b0fbd0756002807900de006c5f280fb016a0754036804f002615bc11f8027163a2c9c5898601166620f47938541163e195459b423f8ade00140278013010a1af42f98fe1047e0a5c78c8c3a847f15bc0098f1919350756002804f0026310c5978c211976009c40740b5800a002c21080b51026324a05ac3b30a9d006e07d800500162f9405a801b084221142a78c92803701e400d8be50b620014036806f01f6013c00981d5047e2c9c60c8bab004e021435e85f31fc23d841478819194508fe0098005009e03ec03c806f00da2f942d8801b03aa267c58b41d599262cbc6108bb1004e15ec3ba808519821af44088818816b006c5f285b1000a01e4036806f01f608fc05a81d5192630845d88775103233020eac0fb00f208fc002804f0016004c0ea87030d86021404485a7004e00a40dd8537161d075607d8079003608fc05a8be50b620014036806f1032075460c8bab1ec2328a0eac00500f201b4037804f0016004c30240b5800a01b4037804f051e041405a8c931832093c7f040b5800a013c009836d016a2cbc61080270af63c6a05ac005009e004c03d81e3049e3f846078b1b173e40640138bf70fd2232c04282630d7a1b040ea871116f20adc0a580b4849f001402780130e061b0c0428027162d08fe1c18cab0766323a00dcbe50b62001403c806d00de03ec027800b002617f4365801b047e093c147885d0026001402780fb00f201bc036823f10762cbc58d86010ada3f8430c85f3166e1e1468f483b800a013c0098027010a1af42f9800500f201bc0278be11fc22f1200dc00500f201bc00c801b00f62f9429d855f04bd1b2e5f285fd0b0a18146498b2718322eac6478ca3004e0eec85a8f608c0b2f9430080270c0a204c6108bb10eea3302302c3b3200118065978b1316362cec1d98774849f01e45f285fd00f60794302423f99262c9c64780270776400203cc0fb17ca08fc03c8c9316b22c9c127854f8776323c1d383b910aa31c203cc005009e004c03c83b30ada3fec2b683b316163df442d44338a860dfa03cc005009e002c0098be518862cbc5b080271026021435e85f300f22ec40398c21064f15ec3bf407997ca310c5b08b2f000a002c409883b197616c4009804f004e021435e8f09047e157c07d801b00f6060c3b58079198216247948327051e19042fb432797ca002c409804f004e021435e86cb1fb908fe07d8005009e004c5f283270842021435f8ecf047e324c61d87310ece2ffa11fc013064e2f9407d84211606001403d825f047e01cc009804f064e2f9407d8421010a1af478486bf1d9e00646218c03165e2d845d89029203e20ec3b58c770a9e32ec6608433197d1086795800500161804210885d8766204e42283b1195510866498b2707760ee46478c7110261082422c3b3075a18ec63b470f8c02) (ReplayFast.packedGroup 6 0x2d52040c1e303d203a41f780e704e6079c2db8081004608fc2a180250fda3a54108423f8fda3a5411f40819d2a0202012c039004901e65fc8c37007201e2040c21b06420794848808110b21f844158c4701f22d420a1c00315e2050c048c0910009050e5f2803b013e050a127c25f17ca078c0f480e70506093a12fc4d3099213042678c2718fe32b464d8ec71da9093e623832b06420ab447a8211047e065437885f31eee181c0928b4c847f31d40928b54842336d40928b4a83b704f442041d580062bc20cac0390aa23c120a1c1e303d2039c07ec5cd01d103ee08c88410025000e2b9800281030cac1908f0080f32f940f181e901d2039c1f7827305062fe42a8802586fe3a74782401b82d6059c454400380f62f9400d8003074e1eac07e802507660eec1dc851b00f231c4040800b008a218a040c37517ca078c0f487d3108203bc60a813904e60a0c2b78b5517fa1dfc01585f50ecd0096001801b17ca0e9c3d580fd00f6078c0f48c77075a0edc6498cab06ea104c01287d3047d00961db8cab075a324c01683a706560c840058043004a08445c58cbb09122d84158805101f602043ea86bd18421b542c787b91d5e3b2423a82d31ece2ec207dc1bb037a1b1c5d840d58432011401140258232048474a8b6080072f8400d8be503c607a400180fb02860094016802b00f20354077824f0a6d050e07d800300362f940ca814303b607540a1837507261f4c023888d18e9076e00d800301f606540a1837503b61f4c0238043008a30dc2ad811902423a545aa41db8036000c07d819502862f940f381e903b63b641278db5195a30fc60e85450705076e60a830100aa30dc5aa812103b60212127c55d1fd5076e61b8c47079d050e5f280790162076c0f181e90016013c03b807101de3cd412f82830232050c5fe8085182a09f45aa419581f6000c00d8be50656078c19081e906f60654127800b009e01c4155825f0826160c42080ef023209cc14180850d4a2fe441c83ce84bf30fc2d38c1c849f065407d800300362f9412781d583aa307402a825e83ab0cac190858303aa0aaa12fc54f0ade097c85b85a796ba048485a878084bf2f94195832104bd153e5f2832b0642303c61f80550ade097e2c190b70555093e0ca854306f603ec0018375003601ec1278c0f187e01542a7804504bd153e5f2841303ce078c0f48841004603bc08c821904e61a945fc424f8602311c1278051079e10860908084879f1af436185f30f1a3f843ef424f969a093c1c1c0550f390c0603d80f31d2a093c08c81390ad2307402a863e832b03ec0018375003601dc3e98043032a04645e4812106023a545a04301860204642c780770242093c21085690f1a387c3618167010e3a541c1430180ee0f3c0608c3f02422d720cac01b00060dd43e98045008601dc2a180fb17ca169c0ca8b77170e3f142098b8f079e17f45a080510d4a09cc2ea419580060dd43e9801b008601142a185a700ee03ec03d8be503c6153c35f86bd1d523b3c2f986d50caa0e040ca83cf018236d43b382732019065603b83750fa601140b3804300f60cac0f183210c020ac4757826506020b9c0ca8c3f079205ac49441958b1e0e0c03b8fc5195a06541e484750f71180607984208a9f0dd43e980430a86169c2c78077010a01441c183cf08433f14127438380a21a145ae424f89a6132426084cf1daa075465640fb8006006c07d824f0016011c0218045070610842a783cf0ab6150c2cd85a780161e1c3c68ea90d860e04042808900a606ec0b386c716dd156e0f28bfd16fe151463f85690b2e1e3436182c7011202dc62a81bb0f422e9a2a7c00b008e1084022804306ea2f942ad8bfd16fe2d542a28051010a1b0c3c68597059a15ac2b48c83190e153c63f455b801610840228043084e0dd403d8be503c6169c77f83ef028e03b413986010d7e1b0c767878d0ece3f147d78b770ad615342ad4601810a01445a345a783ca1ccc75486c50f0e02140448faf00a2014c0dd856b16862dac1758f648ab7301c6058c090a9f16c430c855b1e5110860f28119025a048c7998b508707093c0058383023204b409186ee8707093c00580fb00060e0c042808900aa014c0dd86c7173d0e0e00d824f008a010c023801101f6000c361878d0706108402a87ce88431b0c3c686bf1d520dd45f28c150fbe2de42d885870a9a3ebc615856b0ab630bc30c853a87072ff45fb85430535093e07d800306ea006c5f281e703d21f4c12783ef08320e0c2d38601010a1afc35e8ea90be6153c77f8bfd182a08643c0802300e21082300c1e703d2013c02a802304322fda2d3c00306ea1f4c03d822104bd0e0e5f281e303d2046409680e707063a742a7424f80060dd43e9801b00f62f940f181e9047f03bc141825e81f7000c1ba801b17ca078c0f48025005a00ac11f87d3025a035420c80ef04e60a0c5fb87990f12108414786fa81ab2ff42af82830455000e00d8be5000603ec06a8025005a00ac014824f08322f4a127c1e303d203bc1418bfd16ee1574237839081ab2f940f181e901aa169c300811901d22104073865504e60a0c399824f1b6918062d380d51606180232ac3ef086601e2300cbe503c607a46478413108204e40778b5904e60a0c0288bff010a1bcc3b345a781aa04b42d386bf107d169e0968be509a6))) (q (q (ReplayFast.packedGroup 6 0xd3c42e40e181c207ca57ac2bf15e91ede2c587b68bc71bac38e85e295f709a41884af9866a36aa363c5cd0d8d178e15d82f90bc52bde1f08fac95eb0c0c20a4225893e112a071c22501c52bbe113828495db36bc420c84103d92bae113825c95d30c34524c5a504c5043600f80190219291e1f484d485c70be41714a438d2e135a35bc3330d6d038e071828494670b0417747a1846e0d3c3d04a17846e0d3c74647a98a7e1ea2161c67305860cc24d6c52f0a6a17ba4cfce670f861d324b6c62d02ce3a42485c5db0cfd23963358dc891c720fc743905c8133089404c826491870d2c7404861831a2182453c2bf05e1229616f8488911b160429d4889862a0bc20d6c3510359220e11f83250829220617d8f6890ff1a4c3cc4863846e0d2c7314861867e18dc79e840890bb399c3e18719064a1d3242dc26b10761f1c374874c908b1b7c73481ed059619da420c2cd0ced20fe0b581ec90771b7c734883a8e9b0d143a64649867a192241dc1ef1d0a19e238bc7170dd517b60918ce88bd717ac2f64839801605e2419c2b1055a01bc7994713802a002c07544dd89de0d1410043cf868a0f3a265c3450e2511ce26e8423099611ca40cc26f01a238aa409c5db01e60aba408ce331c2e09ec69c47d98f861f6419e81df1cce1f0c38982dd01e61c8413382b0835306a40d1802285bb0cfc277848905ba0802407c3590e711fb600581108f231bac36d81c48e3313bc1a28e670f861e421a9c3530e311fa612e826500d23aea393c72707fd1f9634b8798841b0d2c73541ad89ee06b410647e1845a096a3efc5a50c2514ce7a2800b1e6d14b629685330bdd0d8e1a583628fbb131406780ae8fb3176c8234797868a13bc3cb90468faf0eac68547a1868a1e8207ec0fd05091f560c0806d1cd50a866df8d4b0542373a3e9cf4704091f3e01d80a28f8b003408647bb80ca3d1a3dcc0f9031635123d7c4ed068a10240c987968f4b019c0da47a184d60aac74680f30bb61c4c73290468f33191c11145e383120b8a1fbc4ef06d109161fb8678839f13e41ac824481e303c42f181ce8f2f39941004791891240d410047898b4a182a3a6d0470e9a1c4a3c0ce8703dd1c2e25c905a83fb077c733870b03fa1c8237dc4ef0df51dfe0cd87a48e63039439842b985721c823bac34104051cde08587368d9703e41a086ca8ed7044c3498d528e7339ac05486f28dab06ac0c04245848a01bc43f459d8446191c36a432b864a0c5c195859c8e6f042401142db914a229c29d42a38c8a3ba20fec2a305b607f2398c4e103f1167673e859d06611ca677c8d231b9a047c6a5470f8252348a37dc0f904051bce0c08e6b00da0442377c247050d0e4602383908dab13e41ac8223030239ac322806d1fa5007600e81b48d9b111c6fd469189f20d6434845ed8bda14ea264c4df09911b2e27682028d8f0cdc072828a8d8317a43054649832613b410046278c4e3e52321c6430c9214ea358c26b050d1ab6021901a8d5701543ee46a78ade3dfa342c3af1e9519a62b68f028cab0ed4212463f87563f322ecc00d0bb118662728e728c0f015c3eb41ff89da07fa05bc029016d078602d8f8e829b07840a643e786de0f9a300c36f0d591226277848888130cfc20445e780c640822a6c0750d8d00de01b854c8bcb019c7a745c9866e40ea2dbc04b0e71169e03a8ff28ae701843b5455b86963bea2a7c1e30e51082e0f2820a83eb0cd40fa40918ac2024229bc3df0d99146e03b87b8890b013424244d38696421211dc3570bda08ec74644c99cc207dc0548eb4898305d40fc4489868a1a0221dc16503d9105611b8f52881313ac21d43cf89de399c3e1820105b21a021c9c4e70a010e0e11d85e71d190dee06d907286031394280427d8bd21a4c078425f8a02093e7768680847f0d3c819422389f20d64346421189c207da0edc0bd03dd07561ab85e90d15073e1ac84f901e21a342f28f988287102420a84d481f701547f040d59d521f12048c04b039d02361ef83a08103019c0a781c9036901e60f381e901a900be7e7823280070754001806b07a202343cb402581ba173a009c0a303ae0972001c00315e21aac03c8be5011a024400980050f5600940f381e91102220c01140258cd2323c1d58c748027024404686ab00f22f94034806501f6004c60c8c8f16b23f1c14a81250dfe050c3888669056e15743d5827304561cc2009c065168e01e4355809101f601a4033804f011a2f940f181e9005e050c0478013024a1eac07380e9010231d413983ef1b6a150c012402f86da2f941d583af18ea30745d7855d1e221eac1098fc708de2cac37e802f170d050e047890c81f70c84034832b00ca0aac0f28c3b187e2d441d78a6d142e023c3dd4091811a01e42b98be506560c8420e81db01f6001403480650556050c0488bc8828701945a3409180d2088c5e28295011e23c203cc57303ce07a41d3814303aa0f741f0808d00f2310c6498cab01220844610821b004620cc5b08125013e1f92108c0911cea20cc5b0409180d201946108e7516c10236005803b000901e603c809f011902060f181e9010102365f281e303d20244040c28301cd01e604883a717ca0cac0f184c90642133c0f4809f01ce03a413983ef0b9201e4040804f00d20194033824f05562064249808d0a8a00946388c151cea) (ReplayFast.packedGroup 6 0x3045d5814b0456316c60d8bad18e6162c6ad422b87562f520a5c4c7099a124c01f85651fe20e347b8846f04561cc40a58c6d172e0b2c668414b86522eac19182ed0732304c5d28c5b16fa31ac16f847902961b640b189b887332eac1cc8b7b059630b21ccc39917760b2c5b843999ab61c043b2857908f20e622bcc2d71ebe18f43148b9481831074117809f04a609240608bdf179e2fc45cd8bc7076a15ac6ad8bd50be63dc43c28bed0a821652060c06b06ea1074117809f074e092401f832d09a2131c1918329099a086406082ad0af23eb40ac81810046044c057829f17e22d245ea856b0b1717cc2a18f9a8af301ac1ba8329083a027c1d3803f065a134418d84bf099a086404e813b027a07dc057802302b23f9c24b817a883b027c1d388ed04a6027c11783a7007e15e47f88edf08de10722bccbd507562f6a20ec3a7007e0cb418d8565071a3dc411580dd051616e420e83a5075e2e9c5c482cb19650e9662d8399970a0b2c65043978cae32a216ac657191908c629f8541174232cc20e8cc8845f095c5f1409f84a6092412b832306522f4c2f9809f18c2308c622822f176608c464a82f507a2330c1778bb100e908c604f825717a617cc1248c23188a3c2433880630bce3d545b28f77051e0b4c2bc84751ef632f2117c6750ce2017c71182d51eee159c1178bb71979027e5e98f090be6094c124832306522f7404f82ed072e3f1c2b78399174a2d141d28bbd05ae3d541188bad052e0f443838bb8874b19c417a8bad00c6179c5b28f77051e11d47bd8bb8873315bc33a867100be388c7b082331eee319c636828f17910e5e1248bc6813f09242cd87871d52027c2b3856f074a2eaa04fc24904a62f4c5ee85f30ce619c404f8397046a0b4c2bc83990b16124432943999e1217cc7bb823505a608cc14786730ce20e6432985851de632721ccc6750ce211d41cc8a5c8af3094c5e78bd30be615e45f84397813e09245e98f0917c20e5c60d48ed891640b21d2c3290646092412982f505de0dd433a867304322f1429d8c170ac630b401b8b7b0916020204fc09f074a23b252ecbc9193923b612488ec813f092404f88ed97b6018c5e340a198b6018c609409f8492094c04f8bc7179e0b5c5f8409f86520c8c124825305de2f4c5ee85f30cea0cb433880a10556027c4768fc7052e0e6c5b348ed8cea19c45a78299073630a204fc23114ba2d3c1e6809f183e049447640a184922f4c2f980a104622f1a050c24904a62f4c5ee86750ce20a3c0508c31052e333c1cdc5870bed02861248bc70492094c5e98bdd052e0a3c194832305de019c7988a890142027c1ba86750ce619c410c8111003a11d41cd863d0a7617dc30b856319952a26124825306520c8c1778a8897bb17cc6088c351ab62e8c5ee8c5305ae3d5461e8be187a238825eecf0905ea3bcc61e4bd384ae1e142cd8be2979316142fb4bc58cea19cc10c83730aca14ea5dbc28f0bed2ec661182d7065a0c8c2c382ad197a0a5c1e88a5c975f3dfc68f8cc8975715b42b78c1a974f318c20e8c5e96932f1c5e58fc716912e862a18541190917d62bd81e10bea06525cfcedf173b00fc12e4b9384ee3c125c7c78f1f8d2e2e02d8295005d017602e8fca9223170c4884b87866a07c2017c56f005d0d96199836497071d6c2804b7f9d4e0c025bcc4f3069606023c8c18906d20be43c846c984ee293a003c1e1000e1b2437f4b7780ca028a5b7c0271f852dae015808496d3014c0434b658af63cb2529ca530b862b42487cb65121e10a44884b65885e10b455e424f89ce093a41cc01710711b561a586d496c3062419e8b2290c30aec4304b5d8b020e722e5d05d0c5a172a5acc34304bd218e17d88628bb3078c2ec4363866a0d8a5aac3331b552d460318f7c969b00e47d2428d80da0a32311c59f0c451b6603186d88587079c1614b4b89ce3bbc2804075891601d25a3c31305e12d0e5008409142928be27384e909ca28ba58bc0f9162d2d0674382088eeb082447043a381f21dd203ac07507452cfe00a800b01cd080610085028bdb163c29d411f8832047a12dc5ed04b633540968d4c9677147c1d1424f849e140a0bcc15302f12cde10c8b36838f01fc0e34b37843a0a1a599c7650c792cc602b863e965f16e40014b2b8aae0e3a12fc4e704bd1c3e095870e964f0d0459146e78dce233a094c21902511b9e45e909311ad155605e898a81af035c01143918a3e155212dc5ed0242049467841298436096a08fc55d0721046e094811f1a56046c678411f823e048c66942018dce0802094cd4d1a3a04a466a45ed9a9617b46e64b2389d241ec100412b825634ac0938cf0825704ac0968cd28e1f37343878ce8963f14ac22c4b1d85320a546e1421181b6084258dce690411080e28186e704052c66054803b01d52c5e1a08614962712ec0ac4b0f80fe10bc1de4b0b89ca11ea00ec01500392c1e4a0820912c11d363e18e6704d60d3c3a64b0589be172238bc017001605fa167c2bb02c60fdc38b82ce8343068412082f28bc70cf42f14b0389be07da3e2c0650f8a028a57fc303046e3f7c11f4afd81be05c40f842e985d22bf23f6c00d0fd9043e006800b021d2bf60aa82c58c420b12070c4e102e2038236ac4f70da91cc619b873090b70ccc1a4885a8983137c19b80df09811bee1a186fa90bb)) (q (ReplayFast.packedGroup 6 0xa5c07d4077824e015478d4033806608aa01bc1b9006e0e9c7ba82d4806f0b54109809f006e072c0dc8247049608642c782eb0abe089c114807704622f8c14882550b361e343618b9b00a607040a54291986a2e8c02981c10b363f040a542318232134425f8231024e0484764841b165a3d0c5af42319d92310203bc1b90b1e00dc0e58247049601dc6228c3518823b241184077843206e41758229044e01dc2c782130396091c80882d3046209565d280530522166a118c59b0f1a1b0c28c8b9a84272f5404fc29b03720864109403783960a6c0dc82470496086401b856305d6316c64a8c3d025a027c63982310b35027e10c81b9006e158c175829b013e32641258c95039619d412a83ef07ea175c1418b2884ab150c016847106fd027e0dc824b0536086401b856305d6109c04f867509a219cc25f85b904aa106c1f18c7307e621f455e8f290c1909560e581b90536086401b856305d630f4096824b192a091c62d8bc50ace3dfc118c78d0d8614640448bad0376070c5c2846d0df100de0e581b9048e092c10c8231006e0b542c782eb178a14f416b82ed0b2e1e1c3c68ea90d86095462b8c39175204b428c42ed988a31e45d9812d005a0fcc02983d685af01dc2c7901085ab0a6c5ed4255805a365a01bc29b0372086401b82138aca0bac5ed403785aa08c40e581b9048e09542af822918c631f46248cc9175e04b43c3878d1d521b0c10980370a32022422d8b8d05ae2ed212ac2d50462072c14d81b90cea08641758ca118e6347c016818f0f0e2ca47548eff07de095464c42eb8cea19cc1ba85ec85ab0a6c0dc824b0cea19cc10c8c9519720dd42c782ea8463072c14d81b9048e092c33a86730432159c5e2823105aa325465c837505d7157c29d42d58372092c123829b0396159c5e2809f043208c421386750ce615ac2b482eb025a0b542af853b06ea0f8c64e88870bf632a216acc631c0a166c3c686c30a320b545da42eb853619d4268832f098e12fc10c8c3d18a631241ba855f0f6d08c61758c5718f230e4639856b025a32242cd878d0d8614645d4849104610bae2b38513005a0fcc1bf87331d521b143c3859b18c2311464a812d00ee02240e0901117650b5624682308537027c579829b05a706e41258be285370ecc2cd83b30ada015c39a4291805a1e1c3c68ea90d8610cc04283ef0232049c0908b211e862d4a118c6730ce21634175865283732f1c0dc81cb813e2bca0dcc2ed037217cc3c281cb07660ca2109c54307723e4a0e5c1b90be61e1438186c305da15bc11886650426165402a853f0a82072c6278ca119920eec5b783c30f562ce2109c2310cca06e42f9878505da15bc10942558506175a109cba10b2906e602a82ed03720e9c1dd83b90766095461c8213188109567e38f7704aa084c63982f51901084e109848484ab32bc648870716bd084e026832d06360bba0e5c53f0a8233246598777194106e617682310372072c3308c8d005a09520e5c2ed03720a6c0e5821317d9072e02a823105da06e45e5878d0d862dbc3c28f091eee3f1c2b7823505a603ec1478c8116ae2c9405482911ec22ea403682d518e62d946d984750232072c042802917010b5633a867107350a4664086750ce22f24644421385da06e414d87871d522e842b7821306d63e4c31382ed03722f2c14d878d0d8600b4235812d0f0e3aa402a843316de03ec1488f770b760f9439385ae85372e8414d42558a8619cc2b1862f08b60e0474b829a83732f2c02a82ed046209547bb8397037232bc09682d486e7165c7e0846a85ab01547bb8fc716ce15941b9856f046a19d4268832f098e12fc10c8399199e1edc64e8e1916de022459a80b5198e1a9c3c28f0916ca06345dc806d05a90e6602a8f771f8e2d9c5e286311ec216445dc807105aa2cd470c8b6e85ab015405a80a9198e3b64353814f0f1a2e443618029010906e6176859b05da15bc02a82351f8e0e5c5e28585073203ec1478e19074a3d845b782d30ce21e147848b6508ea0454118825505aa06e41fc8b0c85ab0fe458a41b984aa027c263832300da06e40e582d502321ce438742d5810a0b541fcc0b50cd6184a1d2c05516de0b4c5b68cb5167a04b40428089005206ec5cb80b51c0a1a9c3c28f0916ca11d40c68bbd00da372a1cccbc50b0a161c7e38b5b194a32447b0812d175a3864036805516de021459480290152408c5c2439785da01547bb83290f1a1b0c5b7839701f60a3c196831b0ce204542fe829f051612121cbc29f16690ca62cd82ec85eb19d419683230ce2161c38382ab0bed0bbe14f863b05150bb6118825517c508c611882ed17c50b5e0dd8f488463167c10c855905ea0e5c5e786750ce62f1429d82310cce32a2118c32306520e641d6865905de08c42d4886705ae199c61942319862314c19683230b4a16a411882ad199e0a5c42843998cce32321cbc2ed013e2c043338b0885eb19d4339837511190bb604f859304c50b560138029162108c6338852c845f15bc68f422b87f20dfa0a5c3b91ff103067bc85f8814311bc7f8409f8492094c04f822f083a03041d382f502962f147f88f7108de0e9417a814b1ee20ebc11885851756195c2ca87850be608ac61a8c1318ce02847bb422b9866018c3b48ba31eee2ee20a5c39707560b52060c41d045e027c1d382530492) (ReplayFast.packedGroup 6 0x2cdc10e8219050a009406c80e510b2000c1a385350a4e06bc2e740038a6a149c2e785b90006039c10d80fd10ca213c33c87b51cce1f0c34f8dc715f2208c45284dc81fb086c0d7834b021a03f42fd82a106b903f66e382951aa5039e10e821f0ce20d341984025843a0864199828501622cdc2dc825501fa009433c87b51cce0ccc825869f15da1fbc26b8b55103e2054073880881fb03f441041af8b72000c73e821b178e2fd414b85fb035d08ae43a8539043619841498671063617444d682930636086c33080fd0bf608aa2e8c333004a17ec5fa4539802220da297c4cb0532411a012c5350a4e087410c8285004a2cda063c031018e3c121aecd4f052e3522183c05f1eee381c7b08dfc85b72c44008429386922c4213dc459207d083e2328378835f087410f8be717d20cc2094c2bb12d9039e27483688177132c40990468033060c23e401180220d1c00c802110d90066094801900220d2419c802110be077c42482bb04d21c943e0867680430c245844019817600441a48347069a0ce4073812903be13a400c884d10de219413482bb06221ba418383691009007e27483a2803304a40738011003e0c1c1a38349109e0d2c00c8021035e1fdc0c48d92803f02ec09484e901ce00441a3834b0672083c00c8021003e1a0482386170ae217743158307035e09ec3fc87cd0e8a11c4599427b84360aec13d8e3105be366a13dc1df0436086414b82931c2a366439281890f821fd413b8678803f04a407387cb0dda1bec3e38e690dbe00441a3801f106a1f6c104830710d21fe4231904f1029007e3e586ed0f8e077c008833905762bec00f412980220d2c41540e78d3e225a05dcaed0a6a14bc29385391e7e1a7c16d401f87ee0c1c3fa4011861200447b4884880230d7c09485d1066a0d9c008802104321cbc32e8b091042007c04e817706ba200a00fc8210022086400f80e70fd609ec05d8b0086bb058c1ae427b963a09ec13c8e1c963b34dc13b8d3a825304a479f435d9ad209dc6b341299e720d740944b159c4a38cc13a8d3e8ba30c24397853506ce174410c8ddd06ce36e432e82c91c052c4610e821f06662cdc597833081fb0ccc008821d0432007c07e8b3695db410c43a48458dbe39a44228aec961b14d429386e3066e173c59b48419cd21b7c42288411c4d2c262d2872e960334841648d2485c70aec171490d921a10bc48b4af3817e02f44d14911922223a2574cae919ca367c0e18d6495d32ba466d81c11af12ba60df81bd19f915ce16c857281d3005400580e88da310bc282454b86aa041c102439b89f20e6a278c4f10a9504ce36881328ab70cd426d902f0ab6398255ece6b0faa1322327c3090a591936327864d0a751d3e3d2800f1dbd156e5bc8a890ab51ace273869b8d664172140c4f10d360d34346427f84fe0a041984431875e10c43a78fca87af00b41db805507ad2a2605480430cfd297673589b9862607da2ebc5b10bad10860288420839306f40e4489b80e23b12446cfc71e4a409a091cdf91aa2048c67a473d89b210dc28845738ae611e439e488782723d0a43ec3b1204919fe33f8e6c845319fc11446d58cfe1b520d4c67f03511dfe33f877e8bd719fc2f547378cfe1cda195c67f065503c633f80f0899319fc26447938cfe1e4a2e3c67f0b8d190e33f8642835719fc0d548798cfe3ad2065c67f01950a3633f828c8c4719fc311426d8cfe09b229dc67f0a75008e33f802290cf15147e74851825a400a3ebc46f1db51ede27385d28f03113c2e5473b97ea1cec01b865f0f011e46020838a8f031e045e141c980562da206ac14f039200f406a4781979e0b245f645d18aa6180c2e8477780aa2daa3b4c56d202d1cee3358bf48a93152401c82771dad1cd609e87ce8e6704740624727807a019c0e480a2818b09d406240d78cfe033406b40c98cfe034c06440799b0e33ac0de8d6a800b19fc03c80048e1f003c7b141b983722af2380c42915891be63b685008de736543b746e1820e0d5475946d986aa4102362c4f705dd1a2627886888cff19fc43c46a799e237640e18d70854303cc150467fa06e226a330c3491d19194e199906485432c74150437f89ce0dfa305c4430b46182a313c69f06ce19b4305460d866a36c22f6c69f0c1d179e34f8af88ba71acc33c45af875e0eec68045a9889e059c2e545918cda184a2c5c69f045506b608381ac8b0b0274574457985fa3a0a2b3c4e70cfd158e19f8ef0872f0e5c82742ef820e0bba2afc0b10289152e34a8510863700dc196831b050d14b619a835e8a27041c6a144d1860641ba248c34d0921131e34b8306897f0ecc68144918d2e418a246c74b0ee511c60c58b2288db0d5c158445b86b20aca20ec1670f21106e2238df4856317a415843f986b242121f2c4e120d10e961d68cf287370d6437943998b46184a1cbcea70a090e063b78e6920b90dfe216850286eb0d2c807437386923c520cac27703290cbe1aa9084865312e473042f586663ed2100c4e9067a0802177c3551cd50bb61dc87d685d72d0484942d5842a085c18842d38966140a14dc43b02ca1b843ab846085231b7c734824503dd09563c08678846b014409183bb010908c62f98f090e7608d2115c335209108a619a84c884270fd42e940338a9200ca0e5c54b172506e62148acc829715bc0968372813f))))) (q (q (q (ReplayFast.packedGroup 6 0xc46ff80351b7a01346ba80510c7637e2028c3bb025a02240e182471bbd00d601d8d51006237fc6ba8035000e15146e2805119ea02dc702855d00ea1e1c76790070ece34bc13980470832221c2eb8df905ae381a03accf51bfe031403a8dee818b001c6e28dff0442163c04680c50b1e01bc10d8fbb055216c413282e51d623c842fb85fb021902de67a80071b8a37fc01a822103961bdc76786c30f0e01d46f7858f011a405c0e485691b22381c5b18fba811b0e9c797407587661da2028c0071b8a37fc0288ecf0f0e01d405b8dee80eb01bc70d4051a00e1d9c0e58d2f04e6381420c8f6a807700c46ff803b1b7a151403a805119ea0f1c1ec8def1bf201747bc866880a301d41d3803b1b7a00c46ff8d75006a014409084212032023435f86c31a5e3814767878d0aba10643b382730bae03167038569202d01d601d8dbd000e37146ba803500ea38140e58ecf0f0e00c46ff8087016f15142b68594811b00c46ff803b1b7a35d401a81cb0dee1b0c0038dc5016e212c6c885a71bdd01d601d8dbd000e37140188dff1aea00d403a82991c0e162414785450aba1eac697811d014a401c13a80c70dee0fbc361838d0016010475d8cf504ca02dc1738d9080eb001c6e287331a5e01d4043cf751bdd01d62b685450f56381485181ca807735d401d802900e900ee01d807599ea094c6ef8d7505963dc4705403b8aca01340188dff1aea2fbc5f881210076070c0de8ddf1b22091c6e28fc70e061b0c11a846b1bf20e9c1d9840d1bde121c816403b80760e9c03a8def0782020e4288df880eb00ec1d390270d7a3c24090856502ba020c02e8e051c0e37e42d8840f0bfa173a01dd0270d7a3c244468dc502423b447ba8def02ba0174702840f1bf100c63338e0e80273744003c0071bde00c467a803b1bce02346ff80751aa21aa470382970026046409b80c51a5d004e01d8de7006233d40038def011a01041e3806b044208b40094075806233d40038def0076379c0468dff00ea37e41e382951f8e1ccc09286ff1a5e1c443d582b704ee381203ac03119ea001c6f7803b1bce02346ff856f0a8a01d45c78d5080eb00c467a80071bde00ec6f3808d00820f1c0358221045a04ec009403b806233d403a8d51007637e409d8086807701d46a8803119ea001c6f7803b1c0e1c1c1d383d3042637fc697856f1b7500ee03a8d51006233d40038def0aea07841098d2f007604dc6dd8dff07a60e820f0c0071bde00c467a806b074e0ed47658dfe810f01d46a88039006233d40038def07960a4c6ff80870ece1bc42f98307027b2f846c8408784e609dc13a8e051a5e104c58c4075800e37bc0188cf500d6088411680751a5e00ec0438119024a37e41e68ecd0025021e0188cf50072001c6f7806b010e37e432a8fab1bfd021e0188cf500ea34bc02d829501e6001c6f7806b045a0f341498735027a381c1578f7711e21bf476781cb1c0a104c479837d11ee12647f3407580b615440188cf5000e37bc13a9029023a029437880c70be60fd47bb8df900db0a4c7034031800e37bc03a8de700da37fc04383b71bf20f2c0188d50810f01b46ff80751bce154402a80071bde00c46a883cb1bf204b41cf83d70d4a381c1f783f304e63ecc702406d80ea379c2a8802b00aa001c6f7856f07721524036879d029638141478e070b0637e203ac02b00aa001c6f780751bfe15142b780871eee3f1c7038d510e0e0e9c1e0814b1bf1021e01586fd0be63b3c1ef900703960e9c69787ab1c0901d60038def078a155c2c08055010e35441e587071bf2381c0968f770e0616dc03a86c31aea02dc6c84087800e37bc1e28581005601d46c886ab0cda377a018c29500da00c46ff406d8ade0ee443380fa806301ec110806c800f0884003803100db19b43f04031800e09646ef82c90a4d001e0318dff0a8a001c0188cf50056052c10f806d1bf100c66ff8007006237e404390071b061bc2003cdff0af6088411683a707660ebc1d58cf51bf2379c00380870082004c80380650de235442f981e0810f37fc110822d1a5e01b41d383b3075633d46f380070076104400980e90e26402426f833708de3982036cd2f0af6018c1448cf500560f7c2f9832701f635441478139015204440368d9104622d4404343df8a8a1e142cb42898a8a1b5c119c5f31ce23f1c6a840318af639d46a880311bfe151433488310f0a39c469740319cea35440188d2f007639c409b86f10e562d346f383df0f56381412c81cb1bbe00d46ba82c90ef6382a018cdb71c0e15ec03182210162084c13a8de707be00c437885f304660a3c3968289148a17fc70740319f22149a003c57b027a04ec6978d5104ea00c40f080070bea1bf41f78de71d9e14dc3b38dfe8a4f198c70543a187423b7c6f782591b221cfc6ef439f825a1ddc792857e85af15a409683bb073e3fbc6f7805305ae364206acd7501aa1e1a232c207040a12e44dc440d871a0e3c206840508ca13521aec46f023d06d6007800b03690cb65bf904e84ff05ac3c04037806e09fa195c3490c9d06e638081b885db0ed417642cf80aa2dba150c2f910c101761d7805c835f0c7c0d74293879a3f62115c2f9059d087e018901e835f0cb419540f18d2603c2086c4f50c9a1a3207ec1730e61039e1a686970565009613586c6800714e411588750666) (q (ReplayFast.packedGroup 6 0x21d4008802f066609cc0588b370b72000c5e58dd305b60d6c12e860304aa2082017c21d04323ea4008402d9d4a4172014c37909a9009e30885b10c25004e0858109004606a457a40098b4a2e74131400780b202940044001806237fc0138de700020eac6f783a7006a150c3c780311bfe009c6f38001077233d41da8df9075637bc0038dbd1ba20a4c009848b1b220c1c0144013806237fc0138de700020ee467a83ab1bde0e9c7f340078026377c00080271bce00c46ff83b919ea001c0e982c71ae9001e00083a7004e379c0188dff076a37e41d58def077233d403587351a5e37440188dff004e379c00083b919ea0ed46fc83ab1bde0a4c70383a70a86001a009c0311bfe009c6f38001077233d41da8df9075637bc1498e0700d60e9c2a181d70e6a374469782531b7a001e714800704ea1bd46e287110b1e18247978d508003374401b8dc5000233d40138de7005a00e43c686c3084235440378013006200bc6fc83e3025a163c01f402f806e37140008cf5004e379c01680390f1a1b0c2108d5100de00c46ff87871d5210cc1f78ecf04362fbc5f8802f006606546978dbd015204e4799804502220d5439b8f3701d60a9419b833102aa0544026c329030100be0008cf5004e379c01c80311bfe1e1478480131c0a01342fe802e809b381401b8dc5000233d40138de7005a00e43c686c3084235440188dff0f0a3c24009804d005f381c2b48607005d01362c482a91e4100fe04280531d62122c6c840398062166c6ff4037800233d40138de7005a00c46ff8543029637e40098037005f0f246f74001802600fc0008e051ba200e46e280071b7a00c46ff856f004e379c0c780b51a5d00060188dff007237142b78dd10026009c6f385430b2e2e2c3c387851aa23aa403280331a5e39c409b80a91bde0f346fc8d9700023e7c0174039806237fc00980390ada0f446f740398072004c0138de7006237fc2a185971d321e141f78f09009a37e41f9818f1c0a34bc1e88def00ba35446dd8f6b050636f201cc0271bce00e4028404d87c2004a01fc3e11bf1004e01f8dd10f1a1b0c3c285f3009a37bc0138de7002633d401680311bfe10846a887071e5e381c2c7809f1b8901360138de7002633d40188b311bfd00fe0138de7006237fc2a18f570b3237bc01ac0311bfe15bc01a4013806237fc01f8def002637140138de7049209346de8ddf009a17e416380d4809b364403080311bfe009c31f8de6807f004c01a403b857e419a009c0271bce00c46ff8dd1002610946a84013802638140188dff004e379c2a18dd1007637bc41e8e07007e37e42fe813b0892143c707403f806237fc2b780271bce150c3348785031e08cc697403b9ba200fc01d8d50807f009c6f380311bfe150c32a805b1bf21e74036403b9ba200c46ff80271bce150c3838e070f3a017c09e4013802636f401f80311bfe15bc0138de70a86165c3c387851d5217cc0198d2f04a637446ef8fc71ab635447168d90806f009c6f380311bfe03040188dff00c63f2a015c1d10e9d009e0138cf5005637fc01b82511b8900de0158dff004e33d412b803a805700ac01383dd19e900a61248dc4804f00a401383db1bfd009e01b8dc500aa37bc01583a700f601346fc80571b7a009c123806f00e6377c6a881231b22017478b851880af01546f786051ba101361ea802a806f00ac1ea802b009a0e1401b86bd0be603ec147807b0052012c02b8dbd090a374437190551f8e05fc38b8fd11aa1015e01b86c30f1a15bc01583a7202d013601b86c30f1a00ac1d38029012208bc7054037807600ac1d380290aca37441678d2f006e0e1420886ad1bf206ec8124037805211bc80240279ba201546f780570ada086c01583a700522fbc5f88565048e377c03a8e07009a34bc013812702ba021470286c30f261e3468f8e0b0122061430e861b028600dc2e68687054e0452026cdef009a36440e0856d00560e9c01483d506ba37e4702809b10f90136014804b029e008c23781cd009a401203ac057005600a423783d51bf21a14045853f1a5e047c7024055878600aa028c2491b7900ae014877b1c1600ac2378ff1059236f201dc0131b7900ae014802b014236f2015cddf00521dec7058541009600ec0098dc5049a374467a802b08de3bd482b83ef1c0a072c13b86f51d9e1e543c385c50a2a165a026c5d91ded00ee01d80131b8900ee1268cf50766021a014c0291ba100d67ba8dc4805300a47b88e0b006a36f46ba82530596377a014c0351b7a00ec6a880311bfe35d45f78bf119ea00a4028804d1bde01541d383bb1fe23b446fc8469080a120c44d40559b8a33d46ff8055011201d42c38e0680ab33d46e2805500ee37fa026ccf500a2371402a80311bfe35d401483b3009a01de6fc812d200101360188dff1aea00a401a8dbd009a38140ae812701050136026863a80eb15bc02a804d052e1e7403b853f1a5e381420c8283110d01460188dff1aea00a401a8dbd00ea38140288def02ba04b40938df901070a7c6974051806237fc0418e070ad201d4702853f006a36f401d8d511aea163c04680890b2e37e43c686c300a1020e03a8e05006237fc01a8dbd007635446ba8589048e377c0e187a91bde0234041808987823cba03ac0311bfe00d46de80750d861e3404490131bf102266af885480eb) (ReplayFast.packedGroup 6 0x1ffc02183f9002101d624b8011802201d40ee837106de36b40558074823f1b743b687b503de09142814043808601d2086c07509ce00441b8836f211e3c3207dc0fb0021040e137805c81d704ec7354083869613dc041837481571394449406187ca036c27080e102da0432010c021210e05c40b6813a803313dc22984df03c6081c7358a5d00720c8c05540118022206c03080751126006425087fe80bf0cdc8264021833e42148438021063a0c4c0818e61162601ca00cc89309ce0dac1b8836d06de006443b8dad0a021dbc734867700be118c5e88bd707863b445df8fe9059a2dca02fc5010ee61d041b5836d01d6017c3e88b0f093e209a075c15b01d60dac1b68bd117ae11bc1e187e7161e2212075c36b06e204b202fc4f706d60db41ba834b170e02a40c0805f008e122c6f0408381060602065c34d0d323ab2030c011113a01d444986450086088c3498898808720b400cc4e900c1004640d80110272010c43b8019112a032c3f1888b09ca2e1c058836b06de049a065c07502e605c41b5837106da0dbc2728dad17a2052c5eb40438272004402180eb20e5010e00881390196053c0b68171023e010a0a8c13b08c9010e00c889f105e04ec09e8d4310d6228c31b8042829f00641b8836d023e227c417888f09ca03ac0f88021066e060c423847d0ec60822075c0b101b2222c421836b06de03aa0a5c3c30715032e27681df00c2032a0a1ca530cf1032e00c80cb113d04360fb83130276081452e819b021a016a09dc103027504f684480b5027703fc01141398022129c448807509ca03841b5836d019618b45e88bd717d6158480a413786aa015c10240cb86d60dc41b7862d019504b623087551e19004600887fe824b0cd45214123816a0d4426f82051cd6068c26280730122048205ac103210501861b8836f03be36b2021c4e506e20db458580b50d6a0c3c3e440119036048c08f8877066a062c0c180111cc2137c06a882e8023062c41681830316004419a818d1a820494030850d10d5004619a8175008620bc0fb834b0021049e2168501091a0ff2092c01700e205f41b5836d08de3782091c07506da0dc4272847d0d6a1dc42804121806e1c32086c4c50121042608181208103017404040f180d62cec78740d5869600446ab40c98696411203ac8950033006444e810910ee0a041a680750cb612d203ac81b024e006403a84ed01920354078818b100d03c643b801900ea032427680d5032621c41a3818303ba042417e902b062a04ec17840d583ba03c2064c4ed03ba21dc09d828080eb20b400c889d10ee04b41b68b7903060dac1b882810c6212043af875502710066093812d0032077409b86dd107d006640d801909b2049c2758109019221dc09684a906d60dc403a8d5708c6056c06a88270fa2049423087f3021a1d6206ac877003213646ab815b024e04b41b5837103be04dc3a984608033049c275810910ee006440b84db00ea049441480d50ff9006609384eb10ee04b41b583710246077c09e87470e921d743ab801909b6355c0ad8460803321dc1b8836d101600645bc413d8212032443b836b06de0fec1fe85c301623a7c4068b551015048e0938109019221dc1b5836f026e1d1c1fd83fd0b72170c0588e9f101a0ccc7098364819321dc350842710ee048c760889d084e048c0648126824b21dc096836b06e20db46ab833502b640ac09e40c98a2213cc2718877025a0dac1b8836d095604940648d57066a056c26b813d88c21d4c3ae813708f6077c31b88248193202c06487f0824b21dc09681dd024a02d4078834705fe135c3188183111104961b5837106de077425b80b50eae18dc23081650ff5048e0918124827718c405a412589b2222c26d8877025a206c44e889905ea19ec421412389b6048c24d812509d6224a092c877025a126c1b5837106de12dc3ab8461024a060c5bc813b103a202c255818b0fe104ee096837106d60dbc25b8757027305ac2304125825a126c092881d09560594400413786e20dbc2758722825b128c44840b586e20db405a41278936224a092c4eb01e1048e0ee881a81e30dc41b680f0824303fc01b83e4821b1d04086411f86d60dc482e811d8c5a3c4a05ac0b5201504361b5836d00fe0ef2084c69d113103ee1b58371053503c605a875f08f903ae10485c30f7a1d2c20040d789e6136c28840d589da03260ef837106de1b4c3af80c88197117c25b40c986e20db40c5847c818f29dc07c8a24808b09ac18a82bf050e39ec0228022818b399c3e1852e81830dfc75381da816f0ccc82240b586de0dc436940a5869e41b2050d05d0b961efc2588b82813f0cdc06c8e7a813701c43d9409180e63574057408d89e601740c0408b868e10548378237064a18c448582ac8113008c0bb817d019e2c0a043c33703ed021608382ae8027004c494816b12dd004e0b181671399000e00180128107000c544407780062af203ac0030ab501ce00180c880db000c06b4063800619fa030c0030451017e00186d480bb000c0d4405b80061dfa02cc0030bd5015e001873680ab000c078405380061322028c0030b8d00fe00186428073000c0d54037800621e201ac003019500ce001828c8063000c311402f800614ea011c003004500860f881f30626004625c81808007000c43a801100422c32001c21b0432))) (q (ReplayFast.packedGroup 6 0x2832160c4e914190a7646f88f3047223e212cd0710412170c259903c848b258483889408473139c83840a1853a2a7c11c8ab109ce41c451f80a1160a096211cc29d12c60914009823912050a7e83888e0853b258c4df82d31562139c28182858ede1b7c827425d887a0e6200cc4df09ee00640698a5c848b423427b83591a863e1c3ea80ff034a01cc0908aa902522a0a0b3c62d05f20aec0b382d084870a74170423994ca08ce54f8709147d08ae17588e6800b09ac0024049854622d2009c04901421a7c0094221853e19ba0d3c2c50489004e009891682230e0c135824704720a14358823305860142074ceeb038d001612080e9000a0cc2086c26b06663d041b985fb0ddd03a616082430219038e4bb8a2116c22a3a063cf3b046500ee0d3803a8113022408840138026012617380a0802702843358e830092028434f84a1093e0bf407483330cd60d7c19c831f0a1a125c33380e70026038c051806904ba0884115401382f609941318ff11d5e089417280c700262c8c6b5812b8382335a074c4fb0896243c0748dcd0f8a14cc09542fd814219ac199834b06bd0196037806504c5096e2138202845728944bf8ae113ba08ac54940e984b61ca407487ce804f184401385f680930284024869f05cf0d9c18480a0811314143b68e67011213a41b482a314c1022604489fc85cb28643598a1a8223254c3598954818f25c4359896e80931b8c050832b009213ec1548447018d037e0118233015d022615189348093028419984f70696134c0c087d501be06945c3808900920a1408880a085bf2a7c0ed89be85bb16941868aea859f0b3c70042db859a354a16bc42f15350b361668a0c85a70b2455740a1893e0282165c8e315ad028605082cb118e238c24b89128597125c16540c78226031a165c0a105960284282876f0dbe2aa441f89be859f0eac6f842cd81f22992165c42f1396238c55f42c98d26116a15bc42d04750a6e50782a312710a5e6f58df307560ecc6f1804119e10896112829707560e9214bcded077233ba112cde11bca0ecc676401b803623240b188b681cb13a446c40a18942125c14d822501ca028427a86450d26194414b8d930002124c24f8f751b8e0b7c47e429b844a039405086e309f6111c27a867d08ea1914000849f121a36346fd865f0cce19ac6fb8df31bb2185c2b586390f5a1c146ad8dc11eea0a5c249422581ca028411281830d26116c15983390dc613ec591849f11aa235c22184291bf5089607284fb0dc6111c14d849f091624343938224853713ec371844701ca127c4868dfb1ae2197c3358df705963762112cef51bd633c46f183ad11fd039624b80e4840713a410140c7818e3532072c0a10c8a19f419b84fb08ea127c072848b0dc6000414d84431bf637ac32f86670aee37dc6f986170c721d943c585f91bc63bd480481f081cb127c05086450cfa13ec23a80e51eea1b8c000829b088637046fd8d8d05be199c33585171be637643d687051ab5039624f80a109f60adc072829b0886402411286931bf5089627d849f08860a6c32282251b1a378c6f580010cbe199c33585771bee37cc6ec8617075615ca15bc4f50c8a0adc2494275885a2a92050c2750592125c25080a08593139c24f82750dc623fc48084290a061dbc7348497057f417448242b78976021a050c8bb1236059c050891a804b0094089413382661412154c42d15990a9e68982ed097e390a06fc0cf01bd0a9682e89848547059c050429f8a3e18ba14dc42f085a2aea06fc0df007108ce067823284eb09d45584297866e12ec22b80871cc2037c0be4275892e128413a86e307261db43e19047091215c473384dd0ede39a423a905d0cee19e44b28aa110f6151c31485bb031206aa14ac42d159d0a4e216897284eb128413a8a0c844b08946fd4275892e423413a896b051b2ad40948a86850b09ac142428981463b7c032820685070c7c3ea826c84eb1b8c24b8275050310b454f427589ce096628182578ede0956734905d1551094e21484fc849317a4151424584da0cc2088c4d309ee0d2c0c081a506ea0d2c3ea833702221ce40068089170d04a617c8128847713a435c801e846b005c005817c8467037c01140598c820162118c167038908be30f815708b108b611d85e906ae169434986c10d16190402840998b4a0c3404c407584d619c41ab83310d2601d202bc35504d60cdc10d804d026e015c02d87dd1cd501360cb816d009908a61a5821f8d3e418a10ec3331185086e19b8afc802300447d142198d321a3a109c33520c9078656d904b1555075e2f8869083a717843cd81ca83a319cc76e41ab8c7a1d940d540118f2a072a003c011000d073600886ae839700443a141c9802214720d5c0110e8906a67ed81b0833f17343ef419586661c520c7d0091dea39fa0c2c5c3017e1ef43df874b0eb60b4c1ff417f80ae20620bbc42d20e105d61a580b6825f04d414c812e8297052c555416580220d142818ef10eda1dbc3e18e69091219dc33c86170ae2151c2de877c82bb1a7c828414f90761dba0a5d03715b504e619a8714825b0c246d041278d2e2be2054c351011a02a477d410d80a2011207dc34705f614b2055c5e306d101d613583570bd2075474688330c4216340288e7a80870d140ef8e670f860b743904011821a227403a889101f6) (q (ReplayFast.packedGroup 6 0x5741b7811116361dbc11585028223047c00981110d3e004c27d84e70a061dbc36f8e6905be076c4ce85630bb619e42dc860b0c1d0b7e82788be8457139c088421989ce2ac20aed08d0075022e17d808a823f00ec27b82ef0069044652882eb13bd00ee088803b1275044601d897f006a092401d897f022200ec4b14111807600d41a481110d3e40e400984e9023e004c274803502ba0694838415d915624fc1bf87d90ed9047e45d81771295044601d8981006a0d2434f8ead02220d341a484e91242047c3ec8311127d0446088885b125500ee01d815d155e092401a403b845600ec10c82df085a236a16fc219045600ec00982df13ee031446e42df8076004c27385030ede39a40fd4219845600ec154822b04322b82169c76f1cd20daa10cc4e90a061db473387c3045600d426e8489030618c4268821884c308dc1304245a0e22962115c03b048a08ac169832684570914115803b002600d43b78e690b1608244f7424589d21404115803b002600d43b6876f1cce39a42c58775085a0914192864b06b50b4e21688d8850b41c451e422b8076004c1158285064e10b445e82eb119d0a7e17e8d31117a030c4674285845600ec0098374845700ec00984e9050a140c216822b118d0a1601d8013050a1dbc36f830709d20b7c14f4285850a0b4a183c42d060d0d7683889ec813f0d3c0f1809e807700ec1ae41d1869e078c10489ef013f0cdc135809f00a307441c18050820b0404082802286b70da426e403b80760d6a12cc33704d6036473d8aef0b9e16c450b403b84b2057401d803486d3060c268403b89d21404274876d1cce0da401d8a82864b0824520403b8ede39a4124803b04122904120c6790b72027a01dc76d007602ee1518aa880770d3c26f8e670f86267c05d831704de090401b803b03f109660ae825906e20c921bac76f0dbe39a41ba820913150dd621d9093092e27ca1b8c4e906da14021b7ca3f05d626fa1b6c285137d0d760ae8a0c84b309641adc15d155d096601a815d04920d6c12c876f0dbe0b121adc4e906b61404274876d0ede399c1b4826b150e26c44cf831310750d6e27485010eda1dbc3a686df209e271a192c99305d627c20aec03506560572088c3490a5a3ab419a809f022217ec330431d89d2107210cc76d1cce0da4549415d82ba00d44ee8a2505d6039c1a484e90432296408f899f0fb20c9451d82ff0e310866073885b15c1057601a821902ba264c169c69f01ce13a4280876d0ede399c73483690412267418889a28433039c175821913e20a76274825d850a140210cc333032a20ec374876f0432096614b8500843313a442d83691529083627a8218804f009c30941a5885a22d204bc43d012d061634f8d5282630ccc2864035863a00d456640a1a09e269a01ac31d014200d40738ae0806b00d4044c5c30f6d00d6044842d006a00e600988e6806b0c74044842701421c044bf8a4f02620d2c27b83750faa060407f81a5006a00e2098c3330a1a0b4a04bc5a304ba009e1c88026806b00d404b8148811304c404480c5817e0962044c0c50112004c05080e7053904c60628089002628d2062c0c50112028409881850e12039c0098a58830b04c4073891c8263004c27385030ede39a4098823b03f613dc52785030ee61b3c15a80bf041904c610488e8818b022400980a1026223d4073835b018a061451b435b8112004c09888f506fe1dbc7348209146904c609880890142039c1ad80130e12294217ec3651a6104c61a18ef101120284073835b06fe1a7c009835d15f204c214ccf4903e104c6076813105fa0a6469e435b9232004c273835a86d708244754365817e15521b0c20913ed03961ae80e506b50d7611d870913e10d6e83888e6869b0bac49541318ee61b3c3b786df060e0bf409882b503b62682194c34b0c9d022624f8088864f140c14bc4e7144d07ee10489f4818b082451b408981120284062903709f60a5c4ff40898142031481b80e714fe07ec05080c501ce0c9c24b8088864f13a4281876d01420d1c17f83270e310c461a382ff09ae0c5438c42f1844a2b12062c0c5063a028427d8a25052f0d2c27b8375030206941888441158a199c24582970275031618e82f10142039c06282c385862622062c5050eda03145498dd3079e239218ed03701410bc6050864b211a0c7451280a1068e192c17f8b2703060bc4193c3150a190c7617f83470a0a1dbc734869f032a3ab41b0831505e2060c593820906390c8e4dd8b6112610c764c5839712650c462208dfa841b04c4079820c861f0bf46984307918e424c47342fd817a02fc4d0428195e6233406188ea84db0a0448140df84da037a063c337018d0aa61548916811b0d4404642e78026052a078c3c701e10b96135823e85a72894161cb6115250a5614a89188143028424f8a9f08522a6a121c34103be0fdc0c482bb05f21ba4375879706221c7412141ab85221dba050ca6501420b0c725896308ea140c3b6876f1cce39a417283431de2093c2ee85df05a60da44398a9f0cf219dc2df862903550a7e009829e85cb0b0c55842d38142283201dc03b00e50a7e14f8900848b13a4281876d1cce0b4c3b78e69048a0da4170c20914710b4e4b0836915010b0e161865105a31a4c55742c381420b04281876d1cce0b0c4b142c5a09e263a161ca8306d2) (ReplayFast.packedGroup 6 0x174a028c0d909ca14043b886db066e16a402884df03f2056c541818d022101be06c83371f0e2c140da829880cb025c555807b09ca14043b786df00de2d8416286e10bd2019204bc14b065a230203dcaab09ca14043b786df00ca1394280876f0dbe01bc3b6871b012e063434982230c62413c171833b134901be82789b080a3283c0ae8a66808b0014028804500de027c27285010eda399c03d80b704fa241a05bc8d303fe03cc172409f806a245403dc09f04b101be19b8a42808b01440028035008a2aac27285010ede1b7c05b84e50a021dbc36f876d1cce01bc079810703fe0b12037c6df04d611b40324051800a00d4037808700a20b443cc405180a201ec477815d11a501ee323807b0d2606dc2e440878d6e0012037c005010e1394280876f0dbe011404b806f0f31025e27285010ede1b7c162815d209e2692022c0450009021e002803500a101ee509815d14d101be3498065a09e2712028caab008b0ccc521401d865a277a002c0971562025c00e800506fe00263b78e6901dd000e18182370012000c11f81031105007600e8097006a422c00285010ede39a43ba4005803a025c0608aaf006a052c481837f0eda1f0c2048a83006a052c481837f0eda1f0c2048045066e078c1a8806504d60144002406594ca00d40a5890306862d2c1bf876d0f86102402287730d9e10b4032825706fd019626f80870162031c097908300f601bc1818a48808b0cdc0a5817514020a6c26f80871cc2031c18185a5047a098c03285e505ca0bcc4fc863116b100161358351066e078c73d82870636033c00283310556042c02240c1806a007404b908b0a021dbc06480c1137d032636f80b7a09e230204bc01d006a025c0a584e5016e07ec216824502620cd40648131006a052c19a80b703f610b427284ff0ede39a4272836116c21c5414241fb816e00d40a584e505a6140205bc035026202dc19480fb058628c205bc14b032a179c0d9869f032a02dc184833908e228240c682f91b4104c601a8131085a07ec140824113ce268c27290708483052c180876f04731b7c0f741fb826210b417384e509fe1dbc36f81db13bd04c601a8915065a233204bc01d0262025a0d5c3350d3e135c47e4131826206ac0fd85e7085a139c115d071149d07ee0d580350296139c280876f1cd205d411581fa846341c44f5422b806a052c0ba84e70a021db43e18409026210b40d5813906b906ae0d580350296139c280876d0f8610242f3820c835700d40a584e70a021db43e184090356083607d8a92835700d40a584e70a021db43e1840902ea06545024131806a139c280876f1cd204c410488e68263052c0ba89170296139c280876d0f8610240ca85e711a1025e00e809709ce14043b78e69026210b41488209117d04c600e84e7012e04c40609071134104c6280876f0dbe41c416f4097812e0744098842d0356232a098c1d109ce13f43b687c30812025c0988a92812f0ccc064809683a300d40a5409789ce00d427d814b02ea14043b786df012e03b4373829f085a0d9469586671a5a1a7c22583d507c20f246938cd31a5201f431f4097806a052c04b81751332030446d40978666139c280876d0f8610240ba871504720304468401d803a2b8404b801d155d025e04b801d006a03ec549833f15b6043631b825e812f007404b81d109ca04320e8c097003a2abc27285010eda1f0c2048a9313ba1394280876f0dbe424c0988a4e812f007404b41a5820e0ccc7418f4106e63a2c7448793048e1ac2086c5010ede1b7c82789e8812f00d456d4063881226d200ec035003a018c2c5908b012e14043b6876f0f8639a4086810705de152c25c85c9034a0b842048324834b02d409181a300e61e8c09f803d03e504362c58241064a162c0ba840903a2280204bc58b1555018e00e8035206e422c04b8aab0a021dbc734806301df082451f4063a11614043b687c309f60cdc06c8b050b9207c425c8063051a1024541406386a239ac0c080ff00c600f40a4843d095d025e1188aab004f05d4506401d806a009c08689bf006a0d2434f81a5020e025c4408d4120920d9c00e81b5062e03bc155824d027d069651789db0a021db43b787c31cd208344ef410da06e0cb45554097820e2d540868e82804f00d404b81a5137e1a7c4408b5506ce276c272850113be1db433687c3004e10242139071133906960d2822a847305d4204898c8457271c4e18175131d069651789db0a021db43b787c31cd20694106c40902ea26341048195131505d61a28470812f00d41158097065a2ae40ba820c812f0cb4273803504562aac34f8b55012e08e42818429158108e63b786df21262932118ca1514d6057455c422b945e0972106c2eb14ad07162728adc835706ac18041a5935e266c0aec34108e100d60738035153d047e5058b611501039e01a90371599031682788c48077413c4c8403985f208c201ac035023e069401c811f006a031445a4039823e004c4a38035807200ec08f82a9006a0834136403b8072039c08f8013147e03144814039823e00e4154803a82230be40e2403b8072047c01d80c5023e00e40098a4e8077004c2ea84fb1222106a01cc11f0076044413685e7007210b417588c6807310b401c4111823e00ec08885e7045608e40ae422b8026179c51f415d818a2422088c11f0026)))) (q (q (ReplayFast.packedGroup 6 0x26fc4718aa8815b238c55a4093a0ba26da048c4a71225001e1a280bd000d016e323805a80e71b7c2af81ee80c320fc554405b860a06841a780e30045013623984851089008625381c7004201340938aa8809b016c0e38021009a0fe40938061029601cc08884e514de05dc51a4073838e008403081271205018601081c7024e0fe455581c700423e1c0cb8d430276024c1ac84f90faa01cc27281ca80b7071c01083f90a26052c272804d04fa0aa4016404d80c2013405640218042071c02d822915ad016e55480218d660082026c0e1009a065c0bf805a809b0d5409b818102da013426180de8043008404880c509a60cbc553890914821c2453540c5812200840a584e5052a00b2048c1c7094213840a5844f1562355c0ad85ca8043071c010809114962b540e38091018a018456c80d503ae1ed206ac2091542412c0a14091838e00840f081c7018a024406a8a83066a230a06ac11f1562412c5704091838e03140488a5f038e024453283350696013453c80ff030603546a081710275031618280e481230bbc2a58107097213140cd819700e60244062802283b712840a581d987020c020e8c3010295071e0e38aa903a227640e3c8e3038e26fa0ebc7c308122a420e8d04b15ae134c13f8ada839741743df875b09fa109c0a441c7a09627720e2c7b70b82029a0d7c6930d1d001e26e8007099505462748296826b092c0d740a783be14043b68e670ede0d145a5825f0996137416a85ab0ae218cc23b81cb1b5a029c1f341018c922a4a066c033006a054409a40af84de04041f580cd015d06de27381c4835f0abc155857d035d04ae0df812a834f24fc204894a821b04344b5419f852622d20cec2d711fd06666d48e41037e36020c9c03312fd05be0a38413027d00de0d980371b25056649c864912ad05464ac87af12ed051683f909282832c5c48b413d895a2a7209ac03312e904c625681b8825f13d4050412d83260802084c47900010026004810902de08143d281408253079410d8337009a39bc3ea880f0506069c0f883310d22407429180551f6104967a482350fa5048e5cf826282431fb45bb408181021eec6a0411f8c6e2d6208bc26d09f90446119890281cf039c041c4e11aae020c0fb410d8812255a03fc07f085e04d2063c42f0ef1017e02f85c9043605b425e80c6821710e406e9076820b35dc22e8de8820711e46f840ff8c6e10243b08618815b3e1c0cb8d4307f213e433881e509c2129c1cd80ad09aa1164291852b0a62190402a81d681df10e40cf40ed85721c62072c09d033a07640b681710279038e0cc88a68033042400c40df862a0562047c149028a023c08b40cb86a202d410280cb0289034e242841e8197068c0364085820e08dc11f8aff010a09c474740c984d207f2063c0d9027605440cd80de817f0cdc10d80d903e202fc0b68104818b05c40f940c38b42089c13240c1895a110205fc09d027d02f610a82170e4102de0c9895a81431a4c1a9409f9302021e4ad863712f501ee4b1897d0d4625fa01fc34f046e0c0c01f8a3280df16e43c44053924e05ac4b2403b807602fc05e8920807722a406188aa806700d4019803b000a014c0a58a81031a0be40a5806f12020c043b886db038e129454c405380a601440938035029600ec02880050366025c34b8a8b05f204b2029c005006600ec01a814b06021dbc36f80c506021dc436d832d1366063409482f9038e274425289c8806701ec0198051000a049c54f403380a2001401983010ede1b7c0228052806700d4002803b00f601444e9816315461a5c6a18f871aee06d4019407b807600d40d98051000a021c04b807b023d025e0c6818b1405021e5468a1d03122a8c03dc6971b2501be55185a9154100ee03780510fca0014028803b00f60494552407b80a2001401a80871546191c34981d500f6282a043c03b0196014201dc005007626f401a8005065a2b2a03dc15d14c500ee02887e5006a00140288acb06021dbc36f803b02ba028482789d50d323b8203bc33f021901be0028a9e80a30014566800500de2a9c028869f15f21a7c0288335006a00145698a2101c6057417f8d5514e501be0288005006a01bc180876d0f8610240ba80771502179c501407782722a7a037caa3066a162c34f871514e22be454682431439014602883010ede1b7c3b687c3000a014c82789d7081222044d94053a09e26f2028c005006a2b4c01a800513a600e6273825c806f06340c58a00801302d409180ff00a6048401b831501a601cc02e8454800b00d4028814b00de001401c8009010e2abc08c80758d2609f42ce400980ea00e403b81d1085a139400484fe80eb00e403b81d1000a2abc08c842d09ca13fc3b786df0eda399c03d81db131e078c19b807502320b343b5407b88e207fc19c80f3059a09ac158407780ee01ec01a814b085a1394115407b806a052c03b80050d3201ec19a809703aa196c6aa4097885a139408c809701ca08c204bc42d09ca13fc3b68e670d9641c451a407b823203b418740778232001421684fb05ea1a5c3664065831a062c468403980ca00e4028806f89ca00242804065806a2aac028c005008b1a5c79f4039808a001401a808700ca0cdc55584e50a021dc436d805111f606345b0803911a624141ac84f900ed01460378051066e036473d85b909ca) (q (ReplayFast.packedGroup 6 0x3860098a26819f050453b40af868e03b2055c1d912a501d60ec89aa80b7004c53c405580262b82022c01313bd00de0098918802318cc31a85dd0cee19e43158010802702ac34980130376011402a824904fa418401b814a80ab004c01980ab0d2606ec022805501de016c16482b3025e125c057405581561a4c00981bb008a01d40a14013819e01140098055059201d405f896680ab25fc009c0cf005a004c02a887f04fa073c16e40138026129c165401380262772067c04501b201140558693028608b40168962816b125c4bd40a19d7200b2009c0a1092e004a057c3390169004e022801301760362050c0130156016e02280bf1555004e05084970026011402d8aa90546258a050c01309f2011405081af155d0286009805b008a052c27c80ab0d2602841118631015e22c447788fb01ee0c02055c045155d016e1ac84f90ce200b402b81288027004c24b804501fe016c0678aaf0d2602aa067c04502260514349813c80b7011407f814b0026137c016817301fa0cdc26081f904da140c067876d1cce0384116805b0202284a070c04504da13ec08980e112061a4c166811d1ac105164838a13162e29a207ac03312c224e445882b7129903864838a1314d209d411d4013808a038400980f50d2609240a1c113027903d60168aa9054625a2070c0450582052c07085010eda399c0a180f50d26418401b81588287011408b8113059a354c34980f481c3038409fc6e30059045e0ec890481c30114019803501fe045c3b78e6901c200b458340e1808a00d407f81170ede39a415f814b04da07640708a0f045a08ec533413d85b6240a09dc15302f900d601a8013005904ce01689412102249a07bc76d05760be419d818d0d7501f603e80f7026504de2318072826300b449d40e981d204c209ace53107e2952098c4e5085e13f2093c42d151502be0a58963150602bc19d8a64815f063417c82bb09ca0b8c057871f0eb613fc55484a505ad02ae0ea90610c62258c54180ab1419047e1ce82f70a56088208ec4ad088502d605a896315060c7455440b5927227e44f78a0f140209a40b340af9d46186204cc315168d01b6762902d00e2081202ec09905de131425c854b015e02d428681a300ba0c5c03683870db23a4c2114111817e041e02f897e8197041c06540bf80e610e427281110a021dbc73486790b7202fa088c073023e118c5588475022216a408f811d00e6118c013411f89ca14043b78e690cf216e40398439023e1a7c2c88366823f044419689be823b01cc231843900be2aa4004c21106260f9406d8008822340dc06c410b89ca071206cc05f12c501ce039903701b103ee02f893a81b3017c04ec03312c5026628981a480e7064c02fc09d01b200b404c833306160d7c18f805f01ba0a2c19c816f029203cc12d405f895a036404c802d0666230c263815106160d7c19c84fb2096017c22081b90a06080c3b780f300e5036601680990666412c4618a248187238c53340c191c629ea05fc6930fbd02662538aa911c6017e01680c10132027406c85c9017e052409f84b9084e03cc02f820306820cf41a290371562028452d405f818200b404c805f206e283204cc4ad005a030404e858501320c3406185a502163dd41c682251395030601684fb01f6277404e846301b203040a440fb805a277475c8ab303b2128455b40e78ab204d2071c33501cd00fe291803e81bf067c03d4083866a020a028c1bb00a100161f78004806706ec01940d589de0592062c3d50819024624b814a805b129c0628a4f0122412c06f80d503b60244016849111422b94071842f095a2b2206ac1db01a900b60ed802d0042244c51184e913b21de421784ad157d037e0ed802d122503260b580a6818b412c04840a789d21bcc280402d894202448258091014e124406284e9014e00b40488213041241c43da87c301922b8c57284090419032610487b503be037c2278ae714fa0d141348721057603ec54b40c58042031451640a7805a008406480a713c2029c27481df20e2037c22789e481bf08243da83f101bd03264cc867b1451029e2748144805b024482580a7019202442318ad109d2024423181310059032604880a708c6008450f40a78122412c04880c9098e13a44ee88e30a021dbc73486770cf22b94571862b014d03260108999145a09fc5144091947e044424c8aa9012208242e187bd0f7e1d2c3ad80c9095a2a6a088c02101fe024410490710f7e10a43ad8301027903fe27284e9142103d60ec8ab281c713a411d81648123024454f40df823a0822064c42906fa094c25983fa818b07645144091947e037c0108aaf018a125c04884f51552283434980a1035e41741598a8314ca0b343da8339056a0322062c1d101be0314010876d0ede399c7348aaf01c603d407f849709d20e8c27a81af20ba299a07fc499057d03d682e8499141d038e062814b0eda399c07a80df0ede39a455780e309ca0e8c07f906114c903fe32481d9094e2a1207ac02101cb07642538a0e81c7129c15f40e18cee18b455940df8042031472585011206392c1f7876d0ede399c3e18ab1141a0e8c2658489208e03d42b880df04aa12643e18e6709ba12240ef814b08ee1b4a06fc5ad0bc218043cf4091894203140a581d901210316062837b00420b0434d8aa881ab008451140c5894e) (ReplayFast.packedGroup 6 0x66001804480230014012801909ce14043b6876f0f861b7c0088035209e07bc41f84090162257401687b70b723a6c54240118006006427385010ede39a43b687c3004a024c19f8409169600442ed80210d661edc4f085b90c4d00860018021124d009600180050032139c280876f0dbe009482781ef03da20fc058803700361edc72985b912923a6c0294037803a006427385010ede1b7c0308025800600944e0888113c100963598019802600dc00c80490159006601b8013003e009437287c10032004c1524049806e0014016801100730ccc0a78300806f000c00989e3054607640088930806b0b9c00880030a021dbc36f904f03da20fc00d9081129100ce00189be803f004c196801e804f000c00989c71212290484080130431009617380110026413c09a88ba803f09fc4c2401d800a15e4016401985462b62004c013054628aa001c019001202ec0488aaf00120074002801f0542000c541401f801202ec0488009004e0076019801986560012004c005003200242c58962803325fc004c0090032007401686e3000a00b402b8011003e194c0098a0b16863bb41bf401f805a001402b80110c1a039200ec013003200140168057144d006609f80090032007c00e801100321ebc093401f80220d142728005051e0094281401d803200143d0802c8033004c00c860d15610066008802d000a194c0098aa7150e10b4096400980ea22d4002802d0ca600442538116800b001481b8008802300b402f82e6800b0014532400994ee0016002800900320d0c01b40098032007427380350026007c002834b0012046400e80510376138404183350072355c0fb854f1e7603440408011094a01b43eb866705e1004600c801f003a001400980510106052c150836305f62a4a002c0550032002400e8091037600141a184e710e61edc2808b4b16b21db43b980110bbe177431984a50d9e0ad42e08a9b05ae072403f807d017202cc0e682bd08a2057c0c3814c80431dbc36f904f05462702004c049003a0064010800900de021c05f876f0dbe413c05e408789ce14043b786df209e02ba037c4e70a021dbc36f904f118d0026010801d0012007c00980510032020c2318915054206aa004c01d003200241b6839280130084009801d00a206ec00f80550012240a02ac0bb003901261c980188043007400c84e7004200d612e89dc80432abc009801d00a2118c48b401d803a40dc4bf802d003a087400f401d803a00844b18119005a0b9c4df827f094e2aa2010c96300be240a008c3430eda1dbc3e18e690d060044340401d803e00d41a58335003a04fc822897e803b007408c801f006a008400c83430092037c127897f0272021a024c01f0042052c1a581f503b2087c56b4035806a04fc4b14035813a006405086b31551007601a8137003900d606c801d803e00740ec8913014222d2010c4d301c5007617380211169006600980350546006402a801d02960124022904f092a1b7c3b7806e80ab007c019834b066a411402a406f8da22b1a00cc0350546004c56c8019092e01ba00cc03500320076009801c8033004c01a80510066118c48c4009803210e4004404980262b6201cc34b09c20cd47508d570a9e049201ac049003e00b410e8032803f00d400f80ab011200e44c9401f803e04dc01a8a0c8157007c01a80fa8113038401ac01f006a0a7402f88e312f2041c05f80b4806b00d400f8089015602dc0ba80bd892e276a05bc01f006a02240558497026e05d455540ab815602be15189d8815704dc05d408980be24ac09b8962806b007c01a829d00b500d600f8013006a277a03ac13701b101be0098adc80b7017c024c013130100d609b803380262ac200fc01f13f6033c0198343006a00de5a587b70d3e176c0374035803e2832019c0e1003f13a401a801f006600dc024805b05ce052c4d48a35092a031c536405b80b605d44a8405b802626bc196895480932c5c01bc01f006600d401b809102ea22d201bc01311760a744664033894e00d200fc035003e00cc47a8037094a28d442b8a6d085e035201bc01f00b500ce01a801f094e0b9c01b805b0dc60d14019894f004a0dfa01bc01311f205d4456402589d2077c3b6876f0f8602f473486830d021edc33b86350c6616ac31581d2803f00d4067801f05ce044c01280f9094a08ec217818503390096016834109d2077c01b88e7116a09a42808b6112061db447e82ff015d007e01a8025005a012400f8e670eda1b4403a84a502ba007c733876d0da20adc016810b128501d600984a502ba25c2024c025005a01241f7807502ba00b408588aa80eb004c0ae88ba809300b401980ed11660224455402588ea00d40678013009207d40ca869f036601d415b80f9019a00943dc80b71a8901d6024803503ea057445a4049806a1b8c25380f4806b033c01a8049015601d44d580c3018200b40bd895302c61a7c6bb40c185ce0ccc3d7871514c101d603a82e7005a0a8c471892280eb032403a40ab802603044d74049962e244c055802d009102ae0ec82e6806b033c07780ab006a29d41518950806b04fc01a40ab962e03ba01ac033006a052c58b80ab2096076453340ef819e03bc09f8049122503be07b904b01dd03de01a814b0066076445b40ef806a045c0a540ed8066004c4bb8955056e22ea067c0cf1449))) (q (q (ReplayFast.packedGroup 6 0x12010c021000904460c78004815302a4002410d89e2001206bc0d70009042e3448004811b023400241078f060012080cefb000903fe0f5800481fb3e2c00240fb9dc6001207cce7f000903de284800481eb141c00240f3893a0012077c49b000903b634e800481d313cc00240e5886a0012071c51100090386287800481bf142c00240d989b6001206ac4d90009034e251800481a312a400240cf89aa119c09d40cda0a60012061c5a508890256595802f812a0332002c02f0009023e21b80db0bb2023a05ac0c3122d029e05a80a6819b011c0a440cb90723eb2064cd8b1b1e01cc6c44011887e0042063c4d91fa9030e0408acc814f029c72740c18e1e3b7a05fcced00fa33ca05eccdd00ee336205dc0bd017601fc03e8cfe817b38e467e80831c7d02ee67c80671c7502e66d3807f1b4902de0298de2814310dc1f280db014102d605a806f00f2342205acd1100fe3922059ccf71bd201d46f840b19bd237ec0378df0815f40243c88148815702ac0578de500de37b2057c07d00ee3782056cdd71baa01cc6ed40ab9bd6378c0398df2814f345c03a8e5681431364288803b0e163aac0258088813b341c0378d0e812f393472a80751a29024e13182650a363fc402b405f84c6099428d805e8123002c1c7408b9fce226c0a340859bf637a403e806f010a3802044c4a30952415a043c70f167e06a2042cb5d1be100661df801881070ee400c40818856006203fc3b7003101f61da801880f70ecc00c40798762006203bc3af003101d61d6801880e70eac00c406f87520062036c3950031019e1dd8018807f14c401f4063891e08ba030cab311c6271202fcff10085007613980d300390176251850b0a0e3fda02dc0090005016603387a51e3e06c2026c04d0031015600c82cf1bd100f634e843f01b60f942548149007a00e2026c04d20f233e41d88e36805b00b41c740078806001c81b805480af089400c405588060012021c3e300860062029c37d003100be79f86a1005d006654d9043003100561ce852b0a523b1400a801704f500de03c812b006d01460c5818d1409011602280971519007600e8810809b38e471e83ad19f901261e88fe68087010c15382ed0b5d00ce2a68032808b025c0c48a1c80870a9c02183b707523432021cd050762391201dc4bd032100e626c873d0e16131482c403780f2337c0e18d62806b062c0c68a0680672dd457881bd173100be34f8006805b155c2ae86128007000c03d4027800610c2012c6730cea00ba00fc695003e00861ab8782803f0164835401d962a09dc13c8d328033000c5614013873a160408f400989560024008d03700090026003905f155d001e0018ade800b2ab4001c00500220024003801309ce000c0ee85010eda1dbc36f904f0032007419f82bb16961c842ed82670db2009a00ec05f126e0444362895e8033139c280876f0dbe20fc827805f0222259424b89668007004c0038009002201cc00180050066009419f807700321b143db8b4b0b72176c01689988033000c4ed4013802200140098019003a413c36f876f0a02138c1778150803b016c00840078012004400e8119000e007c010402d887217b2010c119000e0d14274805f000600144928501169618543b685db01e6010c49382672061001e27481df000a0a3c053850102d205843b6876f000e08e200fc00316c226d200ec0090022017c0018013003e03240538163003a261200fc01306450026008807300be0464002828f00260024273801f03ba14043b6876f0dbe413c0f781ed107e05a40b080070042009c08886c5110201744c1402780e600143db85b9004e04c2010c005051e04640ee876d0ede1b7c0f781ed02d20584003904f00be24e408881ad12cd001e7338006803f001400880130066007c0108881010900860108003054626544cc80bf092e265a013c0dd1d35008602f8003000a247c08886c51259007e00280330012139c17f885d0df10026008800500260064004802100be004c00ec01d092e261a00ec05f002602fc4c4400980320044039805f000a007c00e8163072e029c21380cb0011008682781630dbe029c3b78501004206b45134021802606da00ec05f002626144c380c9035a24f2008c011003a129c01084e7004e14043b6876f0f861b7c827802d006a02440098409034e394c457402d89ce14043b786df209e1db43e18003002622c4099810d05cd009e0088091003a008427385010eda1f0c0018062804b000c4da40218022007425380250042129c0018013126226ec46682f90122004c001818d01d212944e7401d8022000c013801d005a0bfc01b84e70a021dbc36f8e69209e07bc0f680b102b600d43db8677007616e43128039210201344a240399cd219dc31286df209e07bc001803b03da056c05888b308e622e4242869f108100de0088027003a00b4010c0350042024201ac00500720b9a016c0110122009c00e8011005a139c280803502ea00dc3b6875d0f860bfc2738005069e08dc431808b0c62060c174856708fe176c22682ad04e212940188122806f000c4408998806b000c440892e805b000c009888113d1007600e8027804a00b401984e70a021dbc36f904f12c50096012802d006a0b9c013403580260cb44b5402d894e0042012c0030026271a010c01309ca0cb445d90811295) (ReplayFast.packedGroup 6 0x16a006c00501a203bc02480aa800f001406880ef0012000c003801b001a003c06f80190092007605d81c1017e33c2007c00701de012400780f50e76006c00680070012000c06880ef01a600545e681c115e1003e00380d101de0bdc007873b0036003406880ef000e146c004800301a600740f280e9002900761798035152e0624516400f81da02c4076800f0036003406880ef000e0024001800501a60bdc28d82f3008a0074035805e803b052c0c580651446020405b401b81a223b4003401981a203bc00387b31fca002406980d901be20e404d85a501c50036077800d01a22d74003400f818a001a006c007000a034407780d3001a02e407a80df0e762e6400a400d800e03bc024400781a20034003800500de003c0688005001a199c053800f0012000c00c8667001a001c06880d30b4a00e406580b50331006600786670cb2003400380090006001406880ef01a6035c0a5818b14460064029804505e609440534019801e00340048003000e001432c80ef0296199c06b80d30316288c0c680d1140a113c2c982f30132006c23087590e820944026803b038211e400c401b82b60332007c00d000a0344055400d800e0024001800501a2003c02b80ad001a01cc0df80c8801b004400480d3046a2bda003c00501a2001c008800d0186015a006c0e10022034407780091dbe003438781e5001e006c1bb85b30f12111200dc73b01be03d407080ef01a6018a007c0d10022030a003c00501a2001c05585a5016a034405586671bf5001e00280d10156199c06885a50071001607e809101a203bc00480d3000a038404b814b000e006c00e800f0cb200a600080278206364a00ec0030f2200da007c0050e76037c07a80e101fa03bc069840509aa007400784591f72186c337401d800a1cec07e80f501be101426a80e501a6002407780d1000e006c04b8011071e148c22c8017014600dc4bf401b8e76037c07a870f071e0e2c29184050051001e002873b01be03d407080fd01a203bc069800706a20604080801b013a1014031401b8e76037c07a801101a2034c5958ee7080a1fb426a803f06f1001e00280f500220344077800901a6001c0138b2a800f00240688005002203d400380410511001e06880d31fe20992002c00901de001400d80e9000e0074013c1b5040e06041aa87ec803b034c00480d1000a006c074801d000e3fc41c7851f004e082c3f440278146099200dc00501d2007400380d101a6006a00ec0d101a6199c0578ee68037006c020835102023fc413087ec8037415c1c5808d0152031a003c00501d200bc003835101d60602003c00501a2034c7f88095017a147c00387e8800b034400480d300360364088810d0dc6011c1c79057004e028401e800501b6195c744897f014a2a4c52782f90039009e06980d10036011c1c7852316560364088873b01fa02440778009029600b4076865701ee012c00b80a3009e1e9c013404f8122034406980471656002407780fd0e7604441c785230096005c06c840b01e6033c03f897e8097011c06c87a308b2105a016c0d301a2006c023838f0a42147c29e8b2b01b204340488009005a17bc03d80a3009e38046f88dfb0d0a3822016c02d008f011c02580f88037002403080ef0296034404880d30036199c32b80270e1e3b7c0494027800203ec23c8dd71bd637b416c806719de0104051806905e601444ad401b8012018404880d101a6009c02380410096043c08d801b1ade335c03c8d70804f03bc0a5809101a2034c595838b07de38046f88dfb00da009a07dcd8b1b1e01dc6c6406181a2034c0178061005a00e2030c0d301f603b403040fd8012214c06880d31fe22dd45e082c7179903760a58b9902122f62048c0ef01a6034404840c581de03445ae407f80fe031457481bd038601e46ce40c580fe031457481bf19ce01dc671407f80fe03746be80791afd03ce023840b071e1494291802881c7000c05a86a680c713543d880630cdd037603f812300ce35ea05cc0fd0172020c0338da280f701ec08f80dd00f2346203dce5d1cae01ec68b40dd80ee047a062ccfd19f601dc67f40b181d2038a035c06b0161017e008805e817b0044017838e816300447f28f9d0c2102be06a80e2812f1cec06f80f51fd2012c2378411080a031408b8523012e054c0798458813b037c07a838b071200342918521041e0fb408b40978096054c3d1817881233b141ce851f0121022e762839d002e2c7a03fc0bd19b501d67288e5b00ea346a01dc097013a01fc03c8e46807300ec00880d3007202ba044c57d0aa63c8400f8ebe807703bc008808b016100e600880ef0116034c0178089071e00e42d080110076049408980dd0aca00446f8810b1bf5049600885a101a64024055412380f601dc66d411f9cb2019c688410b80ee397c71a86c91c5d03fe1bc811680e735cc6b780731ad9004600880ff155d008608580211f61047606980ef099e133402e8379006d04660708bf2822f1cec26a406f9b1a362c0378d88806700cc00140eb86a2068c07540fd99ca338403e8ce680e3079407e818100e2226c1aa8f970905026e7f2809b028d023e06a81e91cf100160478004818f031c00240a181420012044c0890009016602c800480bb0174002403d807a0012089c751000900e601c8004807700ec002401f803e)) (q (ReplayFast.packedGroup 4 0x20e4008814b0cca01c43358006801b363c6c4808319bd001e0c58a23020a3832002cec5001600540f481e303ce00cc41c802280030014001865b000219ac07780270295001600880030cda0344077800901a6001402b800701be03d40da81b3071e0e2c0f28523080a03fa003c3030005001600180d101de0c0c0154003801a0384001800501a203bc069801300a9000e00c800301de0344003800d16ba1964008814b01c2001400480010166009c090800f00b1006632c80ef01a200345ae8011029603840028009000202cc06080268007196400180ef01a200345ae801101c2001400c80b3014a00aa00cc00d01de034432c8b5d02960384014400381de0344003800d16ba1964072873b01ea004406a8005001215f40448003022a3a2c2f783e90846006408b808f03ca0c840f1831901ba39dc07386b1010d006600380d5000a034400680e5011215f400185ef07d2108c745811501de2d7432c80110e76038400480d3099e0de422c805d09a2005c3e78037013e01d2001c0d1000e003407280890b4215f432c80f501c2035400280ef0012034c00f81070042000c2f8832107d216d4211811d08b2005c39a400f8b3e168401280e903ca03540ab8155148e00c2006c00d01a203bc33380050109003600280d1001a010c47680b9003a) (ReplayFast.packedGroup 2 0x80030cd619b406880ef01a600146fd8e0100fa019c6f480f119ed001600080030cd619b40688dfb1c0201dc6f8400181a203bc00480d301ea037c39d800100920014072897f01a2000c3368009000223b406980ef00923b14005839d0a3e0e3c006801701be03d439d80050116046408b84070f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25316 : (runProg 6 (evenMask 217) (s25316,get4 s25316 0) p25316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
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
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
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
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h26 h32 h39 h46 h56 h62 h64 h80 h84 h88 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u90 := (R u26 Z1307 26)
  have u29 := Z1466
  have u93 := Z1467
  have u30 := (R u62 (R u29 (R u26 Z1507 26) 29) 62)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s25316 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4099,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z747 u16 16),(R Z5247 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1949 u46 46),Z6368,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2872,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2872,Z2872⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4558 u39 39) u103 103),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1139,(R Z5654 u32 32),Z1139,Z1139⟩,⟨(R Z2213 u44 44),Z6556,(R Z2213 u44 44),(R Z2213 u44 44)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z329,(R Z4850 u32 32),Z329,Z329⟩,⟨(R u84 Z1447 84),Z6008,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6839,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3503⟩,⟨⟨(R Z511 u90 90),(R (R Z5035 u39 39) u103 103),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1736,Z6196,Z1736,Z1736⟩,⟨(R u113 Z2604 113),(R Z7271 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4174 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5284,Z883,Z883⟩,⟨Z1974,Z6426,Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7513,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4657 u56 56),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1167,(R Z5718 u32 32),Z1167,Z1167⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6592,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,(R u124 Z3309 124)⟩,⟨⟨Z359,Z4906,Z359,Z359⟩,⟨(R u93 Z1491 93),Z6060,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3589⟩,⟨⟨Z546,(R (R Z5094 u39 39) u103 103),Z546,Z546⟩,⟨(R Z1814 u103 103),(R Z6246 u88 88),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z7352 u64 64),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4338 u39 39) u103 103),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z979,(R Z5463 u32 32),Z979,Z979⟩,⟨(R Z2077 u103 103),(R Z6464 u88 88),(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R u124 Z3026 124),(R Z7711 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z265,(R Z4757 u32 32),Z265,Z265⟩,⟨(R u93 Z1293 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2317 109),Z6666,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩,⟨⟨(R Z401 u80 80),(R Z4955 u32 32),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u29 Z1567 29),Z6102,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2524 49),Z7039,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩,⟨⟨Z573,(R Z5141 u32 32),Z573,Z573⟩,⟨Z1845,(R (R Z6294 u16 16) u80 80),Z1845,Z1845⟩,⟨(R u62 Z2752 62),(R (R Z7415 u16 16) u80 80),(R u62 Z2752 62),(R u62 Z2752 62)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4407 u56 56),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1039 84),Z5525,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6512,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R u124 Z3091 124)⟩,⟨⟨Z291,(R Z4802 u32 32),Z291,Z291⟩,⟨Z1381,(R (R (R Z5834 u39 39) u56 56) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2364 109),Z6769,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3454⟩,⟨⟨(R u26 Z465 26),(R Z5003 u32 32),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R Z1654 u88 88),Z6146,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2556 113),(R Z7151 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3719⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5174 u56 56),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u108 Z1862 108),(R (R Z6326 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7444 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R (R Z4018 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4122,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u80 80),Z5257,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1956,Z6390,Z1956,Z1956⟩,⟨Z2883,(R (R (R Z7485 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R Z166 u20 20),(R (R Z4590 u39 39) u103 103),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1144 u88 88),(R (R Z5664 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u108 Z2223 108),Z6564,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3258⟩,⟨⟨Z340,(R Z4858 u32 32),Z340,Z340⟩,⟨(R u124 (R u84 Z1457 84) 124),(R Z6028 u64 64),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u108 Z2467 108),(R Z6847 u64 64),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3531⟩,⟨⟨Z518,(R Z5053 u56 56),Z518,Z518⟩,⟨Z1759,Z6204,Z1759,Z1759⟩,⟨(R u113 Z2614 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4219,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z925 84),(R Z5294 u56 56),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z2041,Z6436,Z2041,Z2041⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7522,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨(R u65 Z221 65),Z4733,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R (R (R Z5725 u32 32) u39 39) u103 103),Z1193,Z1193⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6600 u64 64),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3319⟩,⟨⟨Z366,Z4911,Z366,Z366⟩,⟨(R u93 Z1495 93),Z6068,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3620⟩,⟨⟨Z555,(R (R Z5107 u39 39) u103 103),Z555,Z555⟩,⟨Z1819,Z6256,Z1819,Z1819⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z7376 u64 64),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4354 u56 56),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1018 84),(R Z5477 u56 56),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z2081 u103 103),(R Z6476 u88 88),(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u124 Z3034 124),(R Z7740 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z275,Z4761,Z275,Z275⟩,⟨(R u26 Z1322 26),(R Z5770 u56 56),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 Z2321 109),Z6680,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3375⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4959,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1581 93),(R (R Z6112 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3674⟩,⟨⟨Z593,Z5148,Z593,Z593⟩,⟨(R u108 Z1849 108),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2770,(R (R (R Z7423 u16 16) u80 80) u88 88),Z2770,Z2770⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4478,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z5538 u32 32) u56 56),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u108 Z2173 108),Z6522,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u124 Z3096 124)⟩,⟨⟨Z295,(R Z4809 u56 56),Z295,Z295⟩,⟨Z1402,Z5954,Z1402,Z1402⟩,⟨(R u45 Z2386 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3462⟩,⟨⟨(R u26 Z476 26),(R (R Z5008 u32 32) u56 56),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6158,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u49 Z2576 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3737⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5189 u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u109 Z1905 109),(R (R Z6336 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2822,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2822,Z2822⟩,(R Z4033 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5262 u32 32),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1963,(R Z6404 u88 88),Z1963,Z1963⟩,⟨(R Z2891 u88 88),Z7492,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u84 Z177 84),(R (R Z4623 u39 39) u103 103),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1149,(R (R Z5680 u39 39) u103 103),Z1149,Z1149⟩,⟨Z2235,Z6572,Z2235,Z2235⟩,Z3263⟩,⟨⟨(R Z349 u103 103),(R Z4872 u56 56),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R (R (R u29 Z1483 29) u30 30) u61 61),Z6036,(R (R (R u29 Z1483 29) u30 30) u61 61),(R (R (R u29 Z1483 29) u30 30) u61 61)⟩,⟨(R Z2485 u80 80),(R Z6855 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3547⟩,⟨⟨Z525,Z5064,Z525,Z525⟩,⟨Z1763,Z6220,Z1763,Z1763⟩,⟨Z2626,(R (R Z7305 u16 16) u80 80),Z2626,Z2626⟩,Z3808⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z958 u20 20),(R Z5309 u56 56),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z2051 u39 39) u56 56),Z6444,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2999,(R (R Z7577 u64 64) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z247,(R Z4740 u32 32),Z247,Z247⟩,⟨(R Z1198 u88 88),(R (R (R Z5731 u32 32) u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2302 45),Z6618,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3328⟩,⟨⟨(R Z377 u16 16),Z4920,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1499 93),Z6082,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2515 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3639⟩,⟨⟨Z560,(R Z5127 u32 32),Z560,Z560⟩,⟨Z1825,Z6270,Z1825,Z1825⟩,⟨(R u113 Z2708 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4384,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1025 84),(R (R Z5487 u39 39) u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u45 Z2096 45),(R Z6486 u88 88),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3044,(R Z7768 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z282,Z4772,Z282,Z282⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5798 u56 56),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u109 Z2325 109),Z6704,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩,⟨⟨(R u65 Z440 65),(R (R Z4971 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1591 93),(R Z6122 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3691⟩,⟨⟨(R u108 Z600 108),Z5158,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u108 Z1853 108),(R (R Z6309 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2782 u126 126),(R (R (R Z7432 u16 16) u80 80) u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4511,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z5553,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2182,Z6534,Z2182,Z2182⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z299,Z4816,Z299,Z299⟩,⟨Z1409,(R (R Z5970 u16 16) u80 80),Z1409,Z1409⟩,⟨(R u109 Z2411 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3488⟩,⟨⟨Z496,Z5020,Z496,Z496⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6172,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2586 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3760⟩,⟨⟨(R Z718 u80 80),(R (R Z5214 u39 39) u103 103),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1925,(R (R Z6344 u16 16) u80 80),Z1925,Z1925⟩,⟨(R Z2836 u103 103),(R (R (R Z7460 u16 16) u64 64) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4156,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5270,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1969,Z6414,Z1969,Z1969⟩,⟨(R u113 Z2921 113),(R Z7503 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R Z4635 u39 39) u56 56) u103 103),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1158,(R Z5708 u32 32),Z1158,Z1158⟩,⟨(R u108 Z2272 108),Z6584,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3299⟩,⟨⟨Z353,(R (R Z4882 u39 39) u103 103),Z353,Z353⟩,⟨(R u93 Z1487 93),Z6046,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2497 49),(R Z6873 u64 64),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3569⟩,⟨⟨Z541,(R Z5069 u56 56),Z541,Z541⟩,⟨Z1789,(R (R Z6234 u16 16) u80 80),Z1789,Z1789⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z7331 u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4330,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z968 84),(R Z5443 u32 32),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2072,(R Z6456 u88 88),Z2072,Z2072⟩,⟨(R Z3020 u60 60),Z7689,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z259,(R Z4747 u56 56),Z259,Z259⟩,⟨Z1254,(R Z5742 u32 32),Z1254,Z1254⟩,⟨(R u109 Z2313 109),Z6656,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3339⟩,⟨⟨Z383,(R Z4926 u32 32),Z383,Z383⟩,⟨Z1553,Z6092,Z1553,Z1553⟩,⟨(R u113 Z2519 113),(R Z6971 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3645⟩,⟨⟨Z564,Z5132,Z564,Z564⟩,⟨Z1834,Z6280,Z1834,Z1834⟩,⟨Z2734,(R (R Z7406 u16 16) u80 80),Z2734,Z2734⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4390 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u84 Z1035 84),(R Z5505 u56 56),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2133,Z6498,Z2133,Z2133⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7786 u64 64),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z287,(R (R Z4776 u39 39) u103 103),Z287,Z287⟩,⟨Z1370,(R (R Z5822 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u109 Z2357 109),Z6755,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3430⟩,⟨⟨Z455,Z4993,Z455,Z455⟩,⟨(R u93 Z1595 93),Z6134,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z7085,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3712⟩,⟨⟨(R Z612 u80 80),(R (R Z5165 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1857,(R (R Z6314 u16 16) u80 80),Z1857,Z1857⟩,⟨(R Z2786 u126 126),(R (R Z7436 u16 16) u80 80),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3994⟩⟩,⟨⟨⟨Z139,(R (R (R Z4524 u32 32) u39 39) u103 103),Z139,Z139⟩,⟨Z1111,(R (R Z5565 u39 39) u103 103),Z1111,Z1111⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,(R (R u62 (R (R (R Z3182 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z308,Z4825,Z308,Z308⟩,⟨(R u26 Z1416 26),(R Z5982 u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2424 109),Z6829,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3496⟩,⟨⟨Z507,(R (R Z5029 u39 39) u103 103),Z507,Z507⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6182,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2590 49),Z7240,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3764⟩,⟨⟨Z722,(R Z5224 u32 32),Z722,Z722⟩,⟨Z1943,(R Z6354 u88 88),Z1943,Z1943⟩,⟨Z2867,(R (R Z7466 u16 16) u80 80),Z2867,Z2867⟩,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4106 u56 56),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z748 u16 16),Z5249,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1950 u46 46),Z6378,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2877,(R (R Z7480 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z163,(R (R Z4560 u39 39) u103 103),Z163,Z163⟩,⟨Z1140,(R (R (R Z5655 u32 32) u39 39) u103 103),Z1140,Z1140⟩,⟨(R u108 Z2217 108),Z6558,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z331,(R (R (R Z4851 u32 32) u39 39) u103 103),Z331,Z331⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6010,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6840,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3505⟩,⟨⟨Z512,Z5036,Z512,Z512⟩,⟨Z1737,Z6198,Z1737,Z1737⟩,⟨(R u113 Z2605 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4198,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z906 u20 20),(R (R Z5285 u39 39) u103 103),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1975,Z6428,Z1975,Z1975⟩,⟨Z2942,Z7516,Z2942,Z2942⟩⟩,⟨⟨Z189,Z4671,Z189,Z189⟩,⟨Z1169,(R Z5719 u32 32),Z1169,Z1169⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6594,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3310⟩,⟨⟨Z360,Z4907,Z360,Z360⟩,⟨(R u93 Z1492 93),Z6062,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3591⟩,⟨⟨Z550,Z5101,Z550,Z550⟩,⟨Z1815,(R Z6248 u88 88),Z1815,Z1815⟩,⟨(R u124 Z2671 124),Z7354,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4339 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,Z5464,Z980,Z980⟩,⟨(R Z2078 u103 103),(R Z6470 u88 88),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3029 124),Z7733,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z267,Z4758,Z267,Z267⟩,⟨(R u93 Z1299 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2318 109),Z6668,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3357⟩,⟨⟨(R Z402 u88 88),Z4956,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1568 29),Z6106,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2525 49),Z7054,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3665⟩,⟨⟨Z579,(R Z5142 u32 32),Z579,Z579⟩,⟨(R u108 Z1846 108),(R (R Z6296 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u62 Z2754 62),(R (R Z7419 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4408 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u84 Z1040 84) u88 88),(R Z5533 u32 32),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6516,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z292,Z4803,Z292,Z292⟩,⟨Z1383,(R Z5839 u56 56),Z1383,Z1383⟩,⟨Z2382,Z6770,Z2382,Z2382⟩,Z3456⟩,⟨⟨(R u26 Z471 26),(R (R (R Z5004 u32 32) u39 39) u103 103),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R Z1655 u80 80),Z6150,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2557 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3722⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5177,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1867,(R (R Z6328 u16 16) u80 80),Z1867,Z1867⟩,⟨Z2815,(R (R Z7445 u16 16) u80 80),Z2815,Z2815⟩,(R (R Z4019 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4123,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u80 80),(R Z5259 u32 32),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1957,Z6394,Z1957,Z1957⟩,⟨(R Z2888 u88 88),(R (R Z7486 u16 16) u80 80),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z167 u20 20),(R (R Z4591 u39 39) u103 103),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1145 u88 88),(R (R Z5672 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6566 u64 64),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3259⟩,⟨⟨Z343,Z4859,Z343,Z343⟩,⟨(R u124 Z1458 124),Z6030,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u108 Z2472 108),Z6848,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3536⟩,⟨⟨Z519,Z5058,Z519,Z519⟩,⟨Z1760,Z6210,Z1760,Z1760⟩,⟨(R u113 Z2615 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4222 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z934 u90 90),Z5297,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2043,Z6438,Z2043,Z2043⟩,⟨(R u62 (R u26 Z2964 26) 62),Z7525,(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4736,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5726 u32 32) u39 39) u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u124 (R u108 Z2287 108) 124),Z6606,(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3320⟩,⟨⟨Z369,(R (R Z4913 u39 39) u103 103),Z369,Z369⟩,⟨(R u93 Z1496 93),Z6070,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3632⟩,⟨⟨Z556,Z5108,Z556,Z556⟩,⟨Z1821,Z6258,Z1821,Z1821⟩,⟨(R u49 Z2682 49),(R (R Z7398 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4356 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1019 84),(R (R Z5481 u39 39) u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2082,(R Z6478 u88 88),Z2082,Z2082⟩,⟨(R u124 Z3035 124),Z7742,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z276,(R Z4764 u56 56),Z276,Z276⟩,⟨(R u26 Z1323 26),(R (R Z5790 u39 39) u103 103),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 Z2322 109),Z6692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3382⟩,⟨⟨(R u1 Z408 1),Z4965,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1582 93),Z6114,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2529 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩,⟨⟨Z594,(R (R Z5149 u39 39) u103 103),Z594,Z594⟩,⟨Z1850,(R (R (R Z6304 u16 16) u80 80) u88 88),Z1850,Z1850⟩,⟨Z2773,(R (R (R Z7425 u16 16) u80 80) u88 88),Z2773,Z2773⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4487,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1070 93),(R Z5541 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z2175 108),Z6524,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨Z296,Z4812,Z296,Z296⟩,⟨Z1406,Z5958,Z1406,Z1406⟩,⟨(R u45 Z2394 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3463⟩,⟨⟨(R u26 Z478 26),(R Z5011 u32 32),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6162,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2577 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3756⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z5208,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u109 Z1906 109),(R (R Z6337 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R (R Z7453 u16 16) u80 80),Z2828,Z2828⟩,(R Z4034 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4136,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5264 u32 32) u56 56),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1966,Z6408,Z1966,Z1966⟩,⟨(R Z2892 u88 88),Z7495,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z178,(R (R Z4627 u39 39) u103 103),Z178,Z178⟩,⟨Z1152,(R (R (R Z5683 u39 39) u56 56) u103 103),Z1152,Z1152⟩,⟨Z2241,Z6578,Z2241,Z2241⟩,(R u124 Z3295 124)⟩,⟨⟨(R Z350 u103 103),(R (R Z4876 u39 39) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1484 93),Z6038,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),Z6857,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3550⟩,⟨⟨Z531,(R (R Z5065 u39 39) u103 103),Z531,Z531⟩,⟨Z1765,Z6222,Z1765,Z1765⟩,⟨Z2628,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2628,Z2628⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z959 u20 20),Z5422,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6448 u64 64),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3011,(R Z7638 u88 88),Z3011,Z3011⟩⟩,⟨⟨Z250,Z4742,Z250,Z250⟩,⟨(R Z1199 u88 88),(R (R Z5734 u32 32) u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2303 45),Z6620,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3331⟩,⟨⟨(R Z378 u16 16),Z4922,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1528 93),Z6086,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2516 113),Z6948,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3641⟩,⟨⟨Z561,Z5129,Z561,Z561⟩,⟨Z1828,Z6272,Z1828,Z1828⟩,⟨(R u113 Z2713 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4386,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1029 84),(R Z5490 u56 56),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z2110 109),(R Z6488 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3051,Z7770,Z3051,Z3051⟩⟩,⟨⟨Z284,(R Z4773 u32 32),Z284,Z284⟩,⟨Z1360,Z5806,Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3401⟩,⟨⟨(R u65 Z441 65),Z4972,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1592 93),Z6128,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3707⟩,⟨⟨(R u108 Z606 108),Z5159,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1854,(R (R Z6310 u16 16) u80 80),Z1854,Z1854⟩,⟨Z2783,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z2783,Z2783⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4521 u32 32) u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1095,Z5558,Z1095,Z1095⟩,⟨Z2187,Z6536,Z2187,Z2187⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z300,Z4817,Z300,Z300⟩,⟨Z1410,(R (R Z5972 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2412 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3489⟩,⟨⟨Z498,(R (R Z5021 u39 39) u103 103),Z498,Z498⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6173 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3761⟩,⟨⟨(R Z719 u80 80),Z5215,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1936,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1936,Z1936⟩,⟨(R Z2837 u103 103),(R (R Z7462 u16 16) u80 80),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4159 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5276,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1971,Z6416,Z1971,Z1971⟩,⟨(R u113 Z2927 113),(R Z7506 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R (R Z4636 u39 39) u56 56) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1160,(R (R (R Z5709 u32 32) u39 39) u103 103),Z1160,Z1160⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6586,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3300⟩,⟨⟨Z354,Z4888,Z354,Z354⟩,⟨(R u93 Z1488 93),Z6050,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2503 49),(R Z6883 u64 64),(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3572⟩,⟨⟨Z543,Z5072,Z543,Z543⟩,⟨Z1799,(R (R Z6236 u16 16) u80 80),Z1799,Z1799⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7342 u64 64) u88 88),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4332,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z969 84),(R Z5450 u56 56),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2074,(R Z6458 u88 88),Z2074,Z2074⟩,⟨(R Z3022 u60 60),Z7691,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z261,Z4750,Z261,Z261⟩,⟨(R u29 (R u26 Z1255 26) 29),(R (R Z5753 u39 39) u103 103),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨(R u109 Z2314 109),Z6658,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3341⟩,⟨⟨Z386,(R (R Z4929 u39 39) u103 103),Z386,Z386⟩,⟨(R u29 Z1564 29),Z6094,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),(R Z6979 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3647⟩,⟨⟨Z565,Z5137,Z565,Z565⟩,⟨Z1837,Z6284,Z1837,Z1837⟩,⟨(R u62 Z2742 62),(R (R Z7408 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4392 u39 39) u103 103),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u84 Z1036 84) u88 88),(R Z5521 u32 32),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7796 u64 64),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z288,(R Z4780 u56 56),Z288,Z288⟩,⟨Z1374,(R (R (R Z5824 u39 39) u56 56) u103 103),Z1374,Z1374⟩,⟨(R u109 Z2359 109),Z6756,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3434⟩,⟨⟨Z459,(R (R Z4994 u39 39) u103 103),Z459,Z459⟩,⟨Z1639,Z6136,Z1639,Z1639⟩,⟨(R u113 Z2553 113),Z7086,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3713⟩,⟨⟨Z618,(R (R Z5166 u39 39) u103 103),Z618,Z618⟩,⟨(R u108 Z1858 108),(R (R Z6316 u16 16) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2787,(R (R Z7438 u16 16) u80 80),Z2787,Z2787⟩,Z4002⟩⟩,⟨⟨⟨Z141,(R Z4525 u32 32),Z141,Z141⟩,⟨Z1114,Z5571,Z1114,Z1114⟩,⟨(R Z2210 u44 44),Z6550,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u62 (R (R (R Z3183 u30 30) u46 46) u61 61) 62)⟩,⟨⟨Z321,(R Z4838 u32 32),Z321,Z321⟩,⟨(R u84 Z1444 84),Z5990,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2435,Z6830,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R Z508 u90 90),(R (R Z5030 u39 39) u103 103),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1712,Z6184,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z7257,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3765⟩,⟨⟨Z724,(R (R Z5227 u39 39) u103 103),Z724,Z724⟩,⟨(R Z1945 u46 46),Z6358,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2868,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2868,Z2868⟩,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z771 u80 80),(R (R Z5250 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1951,Z6382,Z1951,Z1951⟩,⟨Z2878,(R (R Z7481 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R Z164 u20 20),Z4563,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1142 u88 88),(R Z5656 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u108 Z2219 108),Z6560,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3242⟩,⟨⟨Z332,(R Z4852 u32 32),Z332,Z332⟩,⟨(R u124 Z1449 124),Z6014,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z6842,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3506⟩,⟨⟨Z513,Z5041,Z513,Z513⟩,⟨Z1749,Z6200,Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3793⟩⟩,⟨⟨⟨Z35,Z4207,Z35,Z35⟩,⟨(R u84 Z921 84),(R (R (R Z5288 u39 39) u56 56) u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1976,Z6430,Z1976,Z1976⟩,⟨Z2946,Z7517,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),(R Z4694 u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,(R (R Z5721 u32 32) u56 56),Z1186,Z1186⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6596,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3317⟩,⟨⟨Z363,Z4909,Z363,Z363⟩,⟨(R u93 Z1493 93),Z6064,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩,⟨⟨Z551,(R Z5104 u32 32),Z551,Z551⟩,⟨(R Z1817 u103 103),Z6252,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u124 (R u84 Z2672 84) 124),Z7356,(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4340 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z988,(R Z5469 u56 56),Z988,Z988⟩,⟨(R Z2079 u103 103),(R Z6472 u88 88),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u124 Z3031 124),Z7735,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z268,Z4759,Z268,Z268⟩,⟨(R Z1304 u90 90),(R (R (R Z5764 u39 39) u56 56) u103 103),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 Z2319 109),Z6674,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3359⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4957,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1569 29),Z6108,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2526 49),(R Z7067 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3668⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5144 u32 32) u56 56),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1847,(R (R Z6298 u16 16) u80 80),Z1847,Z1847⟩,⟨(R Z2757 u56 56),(R (R Z7421 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4418,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R (R Z5534 u32 32) u39 39) u103 103),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u108 Z2164 108),Z6518,(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨Z293,Z4804,Z293,Z293⟩,⟨Z1391,(R Z5849 u56 56),Z1391,Z1391⟩,⟨(R u45 Z2383 45),Z6771,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3458⟩,⟨⟨Z472,(R Z5005 u32 32),Z472,Z472⟩,⟨(R (R Z1656 u80 80) u88 88),Z6154,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2558 113),Z7180,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3733⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5179 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u45 Z1879 45),(R (R Z6330 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2818,(R (R Z7447 u16 16) u80 80),Z2818,Z2818⟩,(R (R Z4020 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4131,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,(R (R (R Z5260 u32 32) u39 39) u103 103),Z776,Z776⟩,⟨Z1961,(R Z6398 u64 64),Z1961,Z1961⟩,⟨(R Z2889 u88 88),(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z172,(R (R Z4592 u39 39) u103 103),Z172,Z172⟩,⟨(R Z1147 u88 88),Z5674,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u108 Z2225 108),(R Z6568 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3260⟩,⟨⟨Z347,(R (R Z4860 u39 39) u103 103),Z347,Z347⟩,⟨(R u124 (R u84 Z1459 84) 124),Z6032,(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨Z2475,Z6850,Z2475,Z2475⟩,Z3545⟩,⟨⟨Z522,Z5061,Z522,Z522⟩,⟨Z1761,Z6216,Z1761,Z1761⟩,⟨(R u113 Z2616 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4223 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z936,(R Z5299 u56 56),Z936,Z936⟩,⟨Z2045,Z6440,Z2045,Z2045⟩,⟨(R u62 (R u26 Z2965 26) 62),Z7533,(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R u65 Z233 65),Z4737,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5727 u32 32) u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6614,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3321⟩,⟨⟨Z372,Z4915,Z372,Z372⟩,⟨(R u93 Z1497 93),Z6072,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3633⟩,⟨⟨Z557,(R Z5111 u56 56),Z557,Z557⟩,⟨Z1822,Z6260,Z1822,Z1822⟩,⟨(R u49 Z2693 49),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4366,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1023 84),(R (R Z5482 u39 39) u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2083,(R Z6482 u88 88),Z2083,Z2083⟩,⟨Z3037,Z7746,Z3037,Z3037⟩⟩,⟨⟨Z277,Z4767,Z277,Z277⟩,⟨(R u26 Z1327 26),(R (R (R Z5792 u39 39) u56 56) u103 103),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3385⟩,⟨⟨Z429,(R Z4968 u32 32),Z429,Z429⟩,⟨(R u93 Z1583 93),Z6118,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2530 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3677⟩,⟨⟨(R u108 Z595 108),Z5150,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1851,(R (R Z6306 u16 16) u80 80),Z1851,Z1851⟩,⟨Z2776,(R (R (R Z7426 u16 16) u80 80) u88 88),Z2776,Z2776⟩,Z3927⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4498 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1076 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z2176 108),Z6528,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨Z297,Z4814,Z297,Z297⟩,⟨Z1407,Z5962,Z1407,Z1407⟩,⟨(R u45 Z2395 45),(R (R Z6783 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3465⟩,⟨⟨Z486,(R (R Z5013 u39 39) u103 103),Z486,Z486⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2578 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3758⟩,⟨⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z5210,(R (R (R Z694 u16 16) u30 30) u46 46),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R Z1920 u103 103),(R (R Z6340 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2831,(R (R Z7455 u16 16) u80 80),Z2831,Z2831⟩,(R Z4036 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5267 u32 32),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1967,Z6410,Z1967,Z1967⟩,⟨Z2893,(R Z7500 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4631 u39 39) u103 103),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1154,(R (R Z5686 u39 39) u103 103),Z1154,Z1154⟩,⟨(R u108 Z2270 108),Z6580,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u124 Z3296 124)⟩,⟨⟨(R Z351 u103 103),(R (R Z4877 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1485 93),Z6040,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2495 49),Z6861,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3563⟩,⟨⟨Z536,Z5066,Z536,Z536⟩,⟨Z1774,Z6224,Z1774,Z1774⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7311,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z960 u20 20),(R (R Z5423 u39 39) u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2070,(R Z6452 u88 88),Z2070,Z2070⟩,⟨Z3016,(R (R Z7677 u64 64) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z255,(R (R Z4743 u39 39) u103 103),Z255,Z255⟩,⟨Z1204,(R Z5737 u32 32),Z1204,Z1204⟩,⟨(R u45 Z2308 45),Z6624,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3333⟩,⟨⟨(R Z379 u16 16),Z4923,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1529 93),Z6088,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2517 113),Z6951,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3642⟩,⟨⟨Z562,(R (R Z5130 u39 39) u103 103),Z562,Z562⟩,⟨Z1830,Z6276,Z1830,Z1830⟩,⟨(R u113 Z2719 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4388,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1030 84),Z5493,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u109 Z2116 109),Z6494,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3082 124),Z7774,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z285,Z4774,Z285,Z285⟩,⟨Z1368,(R (R Z5817 u39 39) u103 103),Z1368,Z1368⟩,⟨(R u109 Z2328 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3422⟩,⟨⟨(R u65 Z446 65),Z4978,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1593 93),Z6130,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z7082,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3708⟩,⟨⟨(R u108 Z607 108),(R Z5161 u56 56),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u108 Z1855 108),(R (R Z6312 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2784 u126 126),(R (R Z7434 u16 16) u80 80),(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4522 u32 32) u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,(R (R Z5559 u39 39) u103 103),Z1107,Z1107⟩,⟨Z2189,Z6538,Z2189,Z2189⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z302,(R (R Z4818 u39 39) u103 103),Z302,Z302⟩,⟨Z1411,Z5974,Z1411,Z1411⟩,⟨(R u109 Z2420 109),(R (R Z6791 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3491⟩,⟨⟨Z503,Z5023,Z503,Z503⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6174 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2588 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3762⟩,⟨⟨(R Z720 u80 80),(R Z5218 u56 56),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1937,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1937,Z1937⟩,⟨(R Z2838 u103 103),(R (R Z7463 u16 16) u80 80),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4167,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5279,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,⟨(R u113 Z2928 113),(R Z7509 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4647 u39 39) u103 103),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1161,(R Z5711 u32 32),Z1161,Z1161⟩,⟨(R u108 Z2275 108),Z6588,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u124 Z3307 124)⟩,⟨⟨Z356,(R Z4900 u56 56),Z356,Z356⟩,⟨(R u93 Z1489 93),(R Z6054 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3575⟩,⟨⟨Z544,Z5090,Z544,Z544⟩,⟨(R Z1812 u103 103),Z6238,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7344,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4334,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z970 84),Z5453,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2075,(R Z6460 u88 88),Z2075,Z2075⟩,⟨(R Z3023 u60 60),Z7697,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z262,Z4751,Z262,Z262⟩,⟨(R u29 (R u26 Z1260 26) 29),(R Z5757 u56 56),(R u29 (R u26 Z1260 26) 29),(R u29 (R u26 Z1260 26) 29)⟩,⟨(R u109 Z2315 109),Z6660,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨Z392,Z4936,Z392,Z392⟩,⟨(R u29 Z1565 29),Z6096,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2522,(R (R Z6981 u64 64) u88 88),Z2522,Z2522⟩,Z3649⟩,⟨⟨Z567,(R Z5139 u32 32),Z567,Z567⟩,⟨(R Z1840 u44 44),Z6288,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u62 Z2743 62),(R (R Z7409 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4405 u56 56),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5522,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2156,Z6502,Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R Z7807 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z289,Z4783,Z289,Z289⟩,⟨Z1376,(R (R Z5827 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2360 109),Z6758,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3451⟩,⟨⟨Z460,Z4995,Z460,Z460⟩,⟨Z1645,Z6138,Z1645,Z1645⟩,⟨(R u113 Z2554 113),Z7089,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3716⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z5168 u39 39) u56 56) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u108 Z1859 108),(R (R Z6318 u16 16) u80 80),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2802,(R (R Z7439 u16 16) u80 80),Z2802,Z2802⟩,(R Z4008 u32 32)⟩⟩,⟨⟨⟨Z146,Z4556,Z146,Z146⟩,⟨(R Z1119 u30 30),(R Z5573 u56 56),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2211 u44 44),Z6552,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3211⟩,⟨⟨(R Z323 u39 39),(R (R Z4841 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1445,Z5994,Z1445,Z1445⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z6831,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R Z509 u90 90),(R (R Z5031 u39 39) u103 103),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1723,Z6192,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3767⟩,⟨⟨(R Z745 u16 16),Z5228,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1946 u46 46),Z6362,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2869,(R (R Z7475 u16 16) u80 80),Z2869,Z2869⟩,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4119,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),(R Z5254 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1954,Z6386,Z1954,Z1954⟩,⟨Z2880,(R (R Z7484 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R Z165 u20 20),(R Z4576 u56 56),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1143 u88 88),(R Z5662 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u108 Z2220 108),Z6562,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3257⟩,⟨⟨Z334,(R (R Z4855 u32 32) u56 56),Z334,Z334⟩,⟨(R u84 Z1456 84),Z6022,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u108 Z2466 108),Z6846,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3527⟩,⟨⟨Z516,Z5046,Z516,Z516⟩,⟨Z1756,Z6202,Z1756,Z1756⟩,⟨(R u113 Z2613 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4215,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z922 84),(R (R Z5291 u39 39) u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z2030,Z6434,Z2030,Z2030⟩,⟨(R u62 Z2952 62),(R Z7521 u64 64),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4696 u56 56),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,(R Z5724 u32 32),Z1192,Z1192⟩,⟨(R u124 (R u108 Z2284 108) 124),(R Z6598 u64 64),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3318⟩,⟨⟨Z365,(R Z4910 u32 32),Z365,Z365⟩,⟨(R u93 Z1494 93),Z6066,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩,⟨⟨Z554,Z5106,Z554,Z554⟩,⟨Z1818,Z6254,Z1818,Z1818⟩,⟨(R u84 Z2673 84),Z7371,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4343,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1017 84),Z5474,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2080 u103 103),(R Z6474 u88 88),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u124 Z3032 124),Z7739,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z270,(R (R Z4760 u39 39) u103 103),Z270,Z270⟩,⟨(R u26 Z1321 26),(R (R Z5767 u39 39) u103 103),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 Z2320 109),Z6676,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3373⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z4958 u39 39) u103 103),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1580 93),(R (R Z6110 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2527 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5147 u32 32),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1848,(R (R Z6300 u16 16) u80 80),Z1848,Z1848⟩,⟨Z2764,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2764,Z2764⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4476,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,(R Z5535 u32 32),Z1042,Z1042⟩,⟨(R u108 Z2166 108),Z6520,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨Z294,(R (R Z4805 u39 39) u103 103),Z294,Z294⟩,⟨Z1394,(R Z5859 u56 56),Z1394,Z1394⟩,⟨(R u45 Z2385 45),Z6773,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3460⟩,⟨⟨(R u26 Z475 26),(R Z5006 u32 32),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6156,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2575,(R (R Z7188 u16 16) u80 80),Z2575,Z2575⟩,Z3735⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5182,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1894 u39 39),(R (R Z6334 u16 16) u80 80),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2820,(R (R Z7451 u16 16) u80 80),Z2820,Z2820⟩,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4132,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z830,(R Z5261 u32 32),Z830,Z830⟩,⟨Z1962,(R Z6402 u88 88),Z1962,Z1962⟩,⟨(R Z2890 u88 88),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u84 Z173 84),Z4595,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1148,Z5679,Z1148,Z1148⟩,⟨Z2231,Z6570,Z2231,Z2231⟩,Z3261⟩,⟨⟨(R Z348 u103 103),(R Z4864 u56 56),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u29 Z1475 29),Z6034,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2478 108),Z6854,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3546⟩,⟨⟨Z524,(R Z5062 u32 32),Z524,Z524⟩,⟨Z1762,Z6218,Z1762,Z1762⟩,⟨(R u113 Z2617 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4227,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z957 u20 20),Z5302,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z2048,Z6442,Z2048,Z2048⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7556 u64 64),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z244,Z4739,Z244,Z244⟩,⟨(R Z1197 u88 88),(R (R (R (R Z5728 u32 32) u39 39) u56 56) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u108 Z2290 108),Z6616,(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3327⟩,⟨⟨(R Z375 u16 16),(R Z4917 u56 56),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1498 93),Z6078,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3635⟩,⟨⟨Z559,Z5114,Z559,Z559⟩,⟨Z1824,Z6262,Z1824,Z1824⟩,⟨(R Z2705 u61 61),(R (R Z7400 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨(R u84 Z1024 84),(R (R (R Z5484 u39 39) u56 56) u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u45 Z2084 45),(R Z6484 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3042,(R Z7747 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z281,Z4769,Z281,Z281⟩,⟨(R (R u26 Z1328 26) u30 30),(R (R Z5795 u39 39) u103 103),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨(R u109 Z2324 109),Z6696,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3395⟩,⟨⟨(R u65 Z434 65),Z4970,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1590 93),Z6120,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3689⟩,⟨⟨Z599,Z5156,Z599,Z599⟩,⟨(R u108 Z1852 108),(R (R Z6308 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2781 u126 126),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3980⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4510,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z5551 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u108 Z2177 108),(R Z6530 u64 64),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u124 Z3100 124)⟩,⟨⟨Z298,(R Z4815 u32 32),Z298,Z298⟩,⟨Z1408,Z5966,Z1408,Z1408⟩,⟨(R u45 Z2398 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3467⟩,⟨⟨Z492,Z5014,Z492,Z492⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6170,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2579 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3759⟩,⟨⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R Z5211 u32 32),(R (R (R Z695 u16 16) u30 30) u46 46),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨Z1924,(R (R Z6342 u16 16) u80 80),Z1924,Z1924⟩,⟨(R Z2834 u103 103),(R (R Z7459 u16 16) u80 80),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5269 u39 39) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1968,Z6412,Z1968,Z1968⟩,⟨(R u49 Z2895 49),(R Z7501 u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z180,(R (R (R Z4634 u39 39) u56 56) u103 103),Z180,Z180⟩,⟨Z1155,(R Z5694 u56 56),Z1155,Z1155⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6582,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4879 u39 39) u56 56) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z6042 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),(R Z6862 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3566⟩,⟨⟨Z539,Z5067,Z539,Z539⟩,⟨(R Z1788 u39 39),Z6228,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2651 u20 20) u56 56),Z7314,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4326 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z967 84),Z5430,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2071,(R Z6454 u88 88),Z2071,Z2071⟩,⟨Z3018,Z7688,Z3018,Z3018⟩⟩,⟨⟨Z256,Z4744,Z256,Z256⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5739 u32 32) u56 56),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z6654,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3337⟩,⟨⟨Z380,Z4925,Z380,Z380⟩,⟨(R u93 Z1534 93),Z6090,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2518 113),Z6956,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3644⟩,⟨⟨Z563,Z5131,Z563,Z563⟩,⟨Z1831,Z6278,Z1831,Z1831⟩,⟨Z2731,(R (R Z7405 u16 16) u80 80),Z2731,Z2731⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4389 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1031 84),Z5498,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z2122 109),Z6496,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R u108 Z3084 108) 124),(R Z7775 u64 64),(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z286,Z4775,Z286,Z286⟩,⟨Z1369,(R (R (R Z5819 u39 39) u56 56) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2356 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3427⟩,⟨⟨(R u65 Z447 65),(R Z4991 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1594 93),Z6132,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z7084,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3710⟩,⟨⟨(R u108 Z611 108),Z5164,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1856,(R (R Z6313 u16 16) u80 80),Z1856,Z1856⟩,⟨(R Z2785 u126 126),(R (R Z7435 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4523 u32 32) u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,(R (R (R Z5562 u39 39) u56 56) u103 103),Z1108,Z1108⟩,⟨Z2205,Z6546,Z2205,Z2205⟩,(R (R u62 (R (R (R Z3181 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z306,Z4819,Z306,Z306⟩,⟨Z1413,Z5978,Z1413,Z1413⟩,⟨(R u109 Z2421 109),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3495⟩,⟨⟨(R Z506 u90 90),Z5028,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6178,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2589 49),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3763⟩,⟨⟨(R Z721 u80 80),Z5221,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1940,Z6350,Z1940,Z1940⟩,⟨(R Z2839 u103 103),(R (R Z7465 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4170,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5281 u56 56),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1973,Z6420,Z1973,Z1973⟩,⟨(R u113 Z2933 113),Z7512,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z186 84),Z4655,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1165,(R (R (R Z5717 u32 32) u39 39) u103 103),Z1165,Z1165⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6590,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,(R u124 Z3308 124)⟩,⟨⟨Z357,Z4904,Z357,Z357⟩,⟨(R u93 Z1490 93),Z6058,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z6887,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3578⟩,⟨⟨Z545,Z5093,Z545,Z545⟩,⟨(R Z1813 u103 103),Z6242,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7345,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4336,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z972 84),(R (R (R Z5456 u32 32) u39 39) u103 103),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z2076,(R Z6462 u88 88),Z2076,Z2076⟩,⟨(R Z3024 u60 60),Z7706,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z263,Z4753,Z263,Z263⟩,⟨(R u93 Z1292 93),(R (R Z5761 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2316 109),Z6662,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4954,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1566 29),(R Z6098 u64 64),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2523 49),Z6987,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨Z568,(R (R (R Z5140 u32 32) u39 39) u103 103),Z568,Z568⟩,⟨(R Z1842 u44 44),(R (R Z6293 u16 16) u80 80),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u62 Z2751 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4406 u56 56),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5524 u39 39) u103 103),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6504,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R Z7836 u64 64),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z290,Z4799,Z290,Z290⟩,⟨Z1380,(R (R (R Z5828 u39 39) u56 56) u103 103),Z1380,Z1380⟩,⟨(R u109 Z2362 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3452⟩,⟨⟨(R u26 Z462 26),Z4996,(R u26 Z462 26),(R u26 Z462 26)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6140,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z7092,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3718⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5171 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1860,(R (R Z6320 u16 16) u80 80),Z1860,Z1860⟩,⟨Z2805,(R (R Z7442 u16 16) u80 80),Z2805,Z2805⟩,Z4016⟩⟩,⟨⟨⟨Z159,(R (R Z4557 u39 39) u103 103),Z159,Z159⟩,⟨Z1128,(R Z5583 u56 56),Z1128,Z1128⟩,⟨(R Z2212 u44 44),Z6554,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z328,(R Z4849 u32 32),Z328,Z328⟩,⟨(R u124 Z1446 124),Z5998,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6833,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3501⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5032 u39 39) u56 56) u103 103),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1735,Z6194,Z1735,Z1735⟩,⟨(R u113 Z2603 113),Z7266,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3769⟩,⟨⟨(R Z746 u16 16),(R Z5231 u56 56),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1948 u46 46),Z6366,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2871,(R (R Z7477 u16 16) u80 80),Z2871,Z2871⟩,(R (R Z4091 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25316 ok25316)
