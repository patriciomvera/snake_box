import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s42409 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 129755526299716) (lf 57349)) (node (lf 15570616484) (lf 109960827043856) (lf 15570616484) (lf 15570616484)) (node (lf 1679437) (lf 8265096203806836424750) (lf 1679437) (lf 1679437)) (node (lf 108807751488355205487820872) (lf 7674476113383164837896) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1122313) (lf 3473761) (lf 1153049061109858372) (lf 1122313)) (node (lf 1482805) (lf 9298113855443775946768) (lf 1482805) (lf 1482805)) (node (lf 132506252353741) (lf 9298122889031309770816) (lf 132506252353741) (lf 132506252353741)) (node (lf 909359) (lf 82472767504396) (lf 909359) (lf 909359))) (node (node (lf 10035389073414974177288) (lf 13087522846) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 1108007568553853078) (lf 1130531059349127182) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205941) (lf 1107963581578018830) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1220745) (lf 1080959575597277230) (lf 1220745) (lf 1220745)) (node (lf 117111747322053) (lf 8855301933377975222302) (lf 117111747322053) (lf 117111747322053)) (node (lf 827427) (lf 13154607172) (lf 827427) (lf 827427)) (node (lf 141304224719037) (lf 7674728322658879438870) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1204363) (lf 3424567) (lf 135253889826896) (lf 1204363)) (node (lf 59926403964965) (lf 9150296708473952649232) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 9150449850652492824628) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241481) (lf 7305658325498614562824) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490069641) (lf 3195253) (lf 9003074066341757288518) (lf 13490069641)) (node (lf 1098981675319574676) (lf 138549069316126) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14430150867) (lf 8855401037858544992332) (lf 14430150867) (lf 14430150867)) (node (lf 1657386792662171728) (lf 936825693676175372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5570224147) (lf 13691543628) (lf 5570224147) (lf 5570224147)) (node (lf 16980123837) (lf 117661971955796) (lf 16980123837) (lf 16980123837)) (node (lf 1549304248956272712) (lf 1130493676490096662) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 7986896983) (lf 82473304375316) (lf 7986896983) (lf 7986896983))) (node (node (lf 14966579343) (lf 963877534855512118) (lf 14966579343) (lf 14966579343)) (node (lf 118210990497927) (lf 9298122870339612098590) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 16846340214) (lf 1990819) (lf 1990819)) (node (lf 141304224751809) (lf 11006312484) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1098986069003108408) (lf 9463472261)) (node (lf 1062952877763674252) (lf 9297942718657935556624) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449747527) (lf 9298276004821570879540) (lf 7449747527) (lf 7449747527)) (node (lf 62129722662957) (lf 1107960283043135496) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 112711552835723) (lf 3473789) (lf 1153052362060709992) (lf 112711552835723)) (node (lf 105015642742935) (lf 109962840309806) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 1130493675550572552) (lf 134704470319301) (lf 134704470319301)) (node (lf 1153054011731837136) (lf 1153051256375050252) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136283283) (lf 16643981379) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 6715389548831227346974) (lf 12953575607) (lf 12953575607)) (node (lf 1728667) (lf 1107970730551590934) (lf 1728667) (lf 1728667)) (node (lf 1112522164304265398) (lf 7674728321559367811092) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1351717) (lf 1080973874818842696) (lf 1351717) (lf 1351717)) (node (lf 57729259986953) (lf 7379562415175108132908) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638241445) (lf 1130533261996294212) (lf 15638241445) (lf 15638241445)) (node (lf 3252619) (lf 1153030367264423972) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 140753998102584) (lf 1543626759)) (node (lf 855780147877691534) (lf 7527136352371890192400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 9298167919530025418806) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091565) (lf 8781587002582412951560) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3154370575) (lf 878296495001272336) (lf 3154370575) (lf 3154370575)) (node (lf 499763) (lf 136351522422836) (lf 499763) (lf 499763)) (node (lf 7986667543) (lf 698140415009931276) (lf 7986667543) (lf 7986667543)) (node (lf 68727597867061) (lf 7305658328797149446158) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12282224791) (lf 878297596391964716) (lf 12282224791) (lf 12282224791)) (node (lf 140750441922748) (lf 8855220868584682405918) (lf 140750441922748) (lf 140750441922748)) (node (lf 16980353229) (lf 16845684774) (lf 16980353229) (lf 16980353229)) (node (lf 1153058410315284712) (lf 7674593214670058078230) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10847144907794593103878) (lf 1080987066810892384) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595147913) (lf 7084369475098456277038) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798663) (lf 1130534362313244752) (lf 7986798663) (lf 7986798663)) (node (lf 3195157) (lf 8560226090190170095654) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 286727) (lf 3309863) (lf 17181474884) (lf 286727)) (node (lf 15570600072) (lf 123154966773776) (lf 15570600072) (lf 15570600072)) (node (lf 59928551661581) (lf 9150548926545760272430) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196226605860044872) (lf 8707502788712033533960) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9740205138888510980100) (lf 3162467) (lf 1153055658179723332) (lf 9740205138888510980100)) (node (lf 64325524299813) (lf 94568603549726) (lf 64325524299813) (lf 64325524299813)) (node (lf 123709085524113) (lf 9298276011418640646208) (lf 123709085524113) (lf 123709085524113)) (node (lf 1080995317913796782) (lf 90169349013516) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 79724190736521) (lf 11678277678) (lf 79724190736521) (lf 79724190736521)) (node (lf 2056363) (lf 116561655005256) (lf 2056363) (lf 2056363)) (node (lf 8120885333) (lf 1098963530759962638) (lf 8120885333) (lf 8120885333)) (node (lf 139104664330421) (lf 8560172033800502018062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302683) (lf 900818886352863267) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 9150485867354883948574) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 16845946950) (lf 1925349) (lf 1925349)) (node (lf 9445872513900345131228) (lf 7674737329858134196246) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1597587) (lf 3309881) (lf 135255500439656) (lf 1597587)) (node (lf 11068532865973856059404) (lf 7822194185559232315408) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130306155323533) (lf 8265042163909842763828) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016073) (lf 107761266884616) (lf 16712016073) (lf 16712016073))) (node (node (lf 9597722763) (lf 3162487) (lf 1153056757825585222) (lf 9597722763)) (node (lf 1499191) (lf 105564659515436) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 9150666036628746534988) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363565) (lf 8560172032700990390284) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 1135012671898681516) (lf 138552693194836) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1558296054108602394) (lf 16845553686) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 136905775538391) (lf 9932570644) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1843359) (lf 1080971125167358006) (lf 1843359) (lf 1843359)) (node (lf 1035937878814244998) (lf 9150666011339979096094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 138001997414456) (lf 7852597349) (lf 7852597349)) (node (lf 141303956250849) (lf 127554355527716) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1062958370958917688) (lf 10000375941)) (node (lf 61026049810471) (lf 7527082309176361648144) (lf 61026049810471) (lf 61026049810471)) (node (lf 1504262754050588742) (lf 8855301946572114755638) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 68726792233005) (lf 8560172030501967134728) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552835717) (lf 3383707) (lf 1153056760912593012) (lf 112711552835717)) (node (lf 1107989974220161190) (lf 123156980039726) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 134704470204565) (lf 882790748243132424) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986913395) (lf 666610813934665742) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819292319) (lf 8264916051025648255006) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 11007123492) (lf 1810525) (lf 1810525)) (node (lf 66528440393785) (lf 8560181044298291658772) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10773348927598900822020) (lf 963882483530252364) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7047028805) (lf 8855301941074556616748) (lf 7047028805) (lf 7047028805)) (node (lf 16443547845) (lf 936857584546742342) (lf 16443547845) (lf 16443547845)) (node (lf 3482023) (lf 108862791794726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 8781541999571487998020) (lf 4765048839)) (node (lf 1071961176664227982) (lf 9150449830861283524624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 8265042170506912530496) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 8707908112678497615880) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96217938911367) (lf 900809545336029200) (lf 96217938911367) (lf 96217938911367)) (node (lf 516123) (lf 112162400469046) (lf 516123) (lf 516123)) (node (lf 65426780905495) (lf 936833944040112140) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434676557187077582389300) (lf 9076545759876487626766) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429905047) (lf 918841537910636588) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 7822230222052832739358) (lf 680003) (lf 680003)) (node (lf 14967038111) (lf 1130511269750145062) (lf 14967038111) (lf 14967038111)) (node (lf 140754200477928) (lf 114359276273686) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 15503581351) (lf 1135030262339436640) (lf 15503581351) (lf 15503581351)) (node (lf 128107132035209) (lf 9150404811357684154414) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577798375) (lf 140754334384208) (lf 16577798375) (lf 16577798375)) (node (lf 3211543) (lf 1153049059096592422) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3359023) (lf 130855172161606) (lf 1138821)) (node (lf 11611234443) (lf 6420178585559972954128) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 9150666020136072118318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145191) (lf 1153002877594271752) (lf 16175145191) (lf 16175145191))) (node (node (lf 1188989885118226436) (lf 3260777) (lf 8781587036667273412678) (lf 1188989885118226436)) (node (lf 99517816152213) (lf 105563719991326) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229187940496) (lf 9150503904843137646664) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 131407344877742) (lf 9395699724) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 114908697059465) (lf 12215148598) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575925) (lf 136352864600136) (lf 4362575925) (lf 4362575925)) (node (lf 6510256201) (lf 747682760227078164) (lf 6510256201) (lf 6510256201)) (node (lf 9298276040563618382004) (lf 8781541969884674048014) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 10551816850382935736334) (lf 1080962877555081268) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 7822338331541218279556) (lf 8265060166213724373022) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925351) (lf 16846225512) (lf 1925351) (lf 1925351)) (node (lf 9335178535360133824700) (lf 8560226081394077073430) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 17181802604) (lf 1409359877)) (node (lf 130303739125901) (lf 6641611572038928285712) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306960629901) (lf 8265060178308352278580) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726091) (lf 129751499767816) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624270987) (lf 3342711) (lf 9076843033735778336848) (lf 13624270987)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433491) (lf 8855446079352376918102) (lf 7852433491) (lf 7852433491)) (node (lf 141303419363537) (lf 9076689873965052117004) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 138552827412566) (lf 4362592287) (lf 4362592287)) (node (lf 2056413) (lf 1130511268676403222) (lf 2056413) (lf 2056413)) (node (lf 136905775308983) (lf 129752305074196) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1843393) (lf 954868685058244672) (lf 1843393) (lf 1843393)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693637) (lf 135250333057080) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 135250937036836) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221666949) (lf 3293511) (lf 1098992666072973368) (lf 13221666949)) (node (lf 11142328850567594852366) (lf 9297969740255699828752) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1504262753647902734) (lf 8265042165009354391606) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 132507057873069) (lf 7674737322161552801800) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891648401546) (lf 3506559) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 9076653868811560468630) (lf 100067638165556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 936833943771676680) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662515) (lf 82472901722126) (lf 16443662515) (lf 16443662515))) (node (node (lf 10256777031044682629126) (lf 900827138461597726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187619047702584) (lf 6641611579735509680158) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6241820749) (lf 1130512369127571492) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 1153035863748902932) (lf 8121131113) (lf 8121131113))) (node (node (lf 15369347237) (lf 963886881576763476) (lf 15369347237) (lf 15369347237)) (node (lf 5436416009) (lf 7896125292435443646508) (lf 5436416009) (lf 5436416009)) (node (lf 1892455) (lf 1071965573368102982) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 135251071254566) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 8560226106682844512324) (lf 13355786375)) (node (lf 7717969971) (lf 8855337954478412857360) (lf 7717969971) (lf 7717969971)) (node (lf 62127843418129) (lf 8855355995265201438784) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1153051256106614792) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 783713206245908618) (lf 1008895936393117712) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1548467) (lf 131953610063926) (lf 1548467) (lf 1548467)) (node (lf 135804653068487) (lf 140747891376140) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641320629) (lf 114358739402766) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 100615985488007) (lf 1116999921515298860) (lf 100615985488007) (lf 100615985488007)) (node (lf 1728707) (lf 7527091324072197799966) (lf 1728707) (lf 1728707)) (node (lf 15101321425) (lf 1130534359494672422) (lf 15101321425) (lf 15101321425)) (node (lf 2056427) (lf 134150485868566) (lf 2056427) (lf 2056427))) (node (node (lf 100617059360903) (lf 1135039060579942512) (lf 100617059360903) (lf 100617059360903)) (node (lf 1044949476249747592) (lf 8265006131814288850990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 13959299128) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 127557308317776) (lf 1138823)) (node (lf 15771984011) (lf 7379409277394614468624) (lf 15771984011) (lf 15771984011)) (node (lf 130305886871749) (lf 7379562419573154644020) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803301) (lf 7231862342004387381256) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731907717) (lf 3285391) (lf 8781695123058330501190) (lf 9731907717)) (node (lf 134702859460773) (lf 117658348077086) (lf 134702859460773) (lf 134702859460773)) (node (lf 8855446076609772716176) (lf 8855446071655795523656) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856913489) (lf 127552744914956) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14026940553) (lf 13087801408) (lf 14026940553) (lf 14026940553)) (node (lf 8389107765) (lf 123158993305676) (lf 8389107765) (lf 8389107765)) (node (lf 12691900407449786155080) (lf 1130511268542185492) (lf 12691900407449786155080) (lf 12691900407449786155080)) (node (lf 2023543) (lf 1153035863346249742) (lf 2023543) (lf 2023543))) (node (node (lf 10551816850382935736334) (lf 864791194952532022) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1630279) (lf 8855392005370522796062) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 16846274670) (lf 1990891) (lf 1990891)) (node (lf 25636487230) (lf 9076843001849941131286) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 17181884534) (lf 4630618117)) (node (lf 130304812884109) (lf 7527055287578597376016) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132620) (lf 8265105214304626065460) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 882780298319167496) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 3375485) (lf 1153055658985029712) (lf 42334217707533)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5704818709) (lf 9298240000213807661152) (lf 5704818709) (lf 5704818709)) (node (lf 141303419314385) (lf 9002947933666353479692) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10182981059645083369476) (lf 16107462768) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516151) (lf 136355548954736) (lf 516151) (lf 516151)) (node (lf 2056415) (lf 936833944711200790) (lf 2056415) (lf 2056415)) (node (lf 1117028513516142774) (lf 17181081620) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 1351843) (lf 1080969471201927232) (lf 1351843) (lf 1351843)) (node (lf 5436416071) (lf 7084369473998944649260) (lf 5436416071) (lf 5436416071)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549)) (node (lf 9482761497348356702400) (lf 8707745998485074772004) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1006706695) (lf 3490125) (lf 1108013059601662008) (lf 1006706695)) (node (lf 105015105872015) (lf 8264961079325340647440) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965261) (lf 8265105215404137693238) (lf 7583965261) (lf 7583965261)) (node (lf 139104396091621) (lf 9076689871766028861448) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 25840603766799) (lf 13087408144) (lf 25840603766799) (lf 25840603766799)) (node (lf 66524816023605) (lf 116560312827956) (lf 66524816023605) (lf 66524816023605)) (node (lf 5839151175) (lf 1130538755527983112) (lf 5839151175) (lf 5839151175)) (node (lf 9224480056519836713138) (lf 90169483231246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 1080971123556745246) (lf 10671546515) (lf 10671546515)) (node (lf 175926223028280) (lf 7527055295275178770462) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101305037) (lf 1130538757407031332) (lf 15101305037) (lf 15101305037)) (node (lf 141303956300021) (lf 90170020102166) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125906229502117) (lf 1008923977362178134) (lf 125906229502117) (lf 125906229502117)) (node (lf 128106595147973) (lf 8855446056262632734764) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274535) (lf 140754334302278) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 7674728331454972461094) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3539291) (lf 9076734940747651481668) (lf 11208417415)) (node (lf 12282388627) (lf 8855355968876922372112) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192721) (lf 9150539929242110165056) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 78074720927756) (lf 1957999) (lf 1957999))) (node (node (lf 9346855575561) (lf 1134996725959720976) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564851) (lf 112163071557696) (lf 1564851) (lf 1564851)) (node (lf 1108007568553951430) (lf 10403037198) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 17181032462) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7896026205551422750854) (lf 900827139535339566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 97926090784102505085681668) (lf 7379562407478526738462) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 140754334040102) (lf 17248821457) (lf 17248821457)) (node (lf 1711436585662906428) (lf 936831191234314262) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 15637733541) (lf 95667175669776) (lf 15637733541) (lf 15637733541)) (node (lf 15772262603) (lf 7896107279136445759534) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 140754334695542) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 2097208) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3162407) (lf 130855037943876) (lf 155653)) (node (lf 127554490237064) (lf 112159850332176) (lf 127554490237064) (lf 127554490237064)) (node (lf 42336231399437) (lf 8855392014166615818286) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044900) (lf 78074452492296) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 40133315338247) (lf 3490145) (lf 9003074065242245660740) (lf 40133315338247)) (node (lf 31339638464533) (lf 9150593946049359642640) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556881) (lf 8855446067257749012544) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192090799) (lf 7305586270103599759372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225023080250851340) (lf 11544059948) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 1466523) (lf 136352327729216) (lf 1466523) (lf 1466523)) (node (lf 9076798001593970114710) (lf 1130533258372415502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641074869) (lf 140747018272782) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10067542152) (lf 1135014320159031342) (lf 10067542152) (lf 10067542152)) (node (lf 125907840344261) (lf 9150449838557864919070) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 16845930564) (lf 942183) (lf 942183)) (node (lf 141304224653533) (lf 8560172038198548529174) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3178809) (lf 17181573200) (lf 1335435)) (node (lf 59926403915789) (lf 9297870661063897497616) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 9298023803242437673012) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803273) (lf 8707610875103090622472) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490069641) (lf 3228021) (lf 1153051260267364422) (lf 13490069641)) (node (lf 1098977826827436180) (lf 95669054717996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16309199059) (lf 8855446073854818779212) (lf 16309199059) (lf 16309199059)) (node (lf 1657386792662138960) (lf 140746884055052) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 10134659219) (lf 13690830915) (lf 10134659219) (lf 10134659219)) (node (lf 12685058221) (lf 123159530176596) (lf 12685058221) (lf 12685058221)) (node (lf 1549304248956256328) (lf 747682760361295894) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 7986896951) (lf 90169885884436) (lf 7986896951) (lf 7986896951))) (node (node (lf 8191210140077751713934) (lf 1008906383028650038) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127008023044231) (lf 8855446048566051340318) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 2097307) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304224686305) (lf 107763145932836) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 140750642249784) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 6715425569931664982032) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436399631) (lf 7379562420672666271798) (lf 5436399631) (lf 5436399631)) (node (lf 68727060930637) (lf 140746615619592) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 95117487743109) (lf 3506557) (lf 9076897090125446414440) (lf 95117487743109)) (node (lf 135802505322663) (lf 112161863598126) (lf 135802505322663) (lf 135802505322663)) (node (lf 117112149942421) (lf 10402988040) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153054011731804368) (lf 1153055654421626892) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12147925125) (lf 16644595832) (lf 12147925125) (lf 12147925125)) (node (lf 12953575599) (lf 7527046288075924013086) (lf 12953575599) (lf 12953575599)) (node (lf 2056395) (lf 1130538756467507222) (lf 2056395) (lf 2056395)) (node (lf 2039929) (lf 8560172037099036901396) (lf 2039929) (lf 2039929))) (node (node (lf 55528894341157) (lf 1117002669690388552) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436416069) (lf 7527136367765052981292) (lf 5436416069) (lf 5436416069)) (node (lf 16443613413) (lf 1130538759554515012) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 1153049058962374692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617368583) (lf 3195219) (lf 7674737355146901635140) (lf 2617368583)) (node (lf 1071961176664260774) (lf 7822284257551779889168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 9150666024534118629430) (lf 7584096337) (lf 7584096337)) (node (lf 132507057627309) (lf 9002947931467330224136) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 810737552788455440) (lf 96216999387275) (lf 96216999387275)) (node (lf 499755) (lf 138550545711156) (lf 499755) (lf 499755)) (node (lf 65426781003847) (lf 738675560435449868) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306044981) (lf 7674593210272011567118) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 14429708439) (lf 810742501865848876) (lf 14429708439) (lf 14429708439)) (node (lf 565315) (lf 9150368773764572102686) (lf 565315) (lf 565315)) (node (lf 1135030266232471756) (lf 91269867438118) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1153058410315284712) (lf 10066788374) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10847144912192639614982) (lf 1080987068958376032) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035269) (lf 7379517380278345973806) (lf 128107132035269) (lf 128107132035269)) (node (lf 7986798631) (lf 1098992668690514000) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 9076734924254977064998) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 114362497499206) (lf 548871)) (node (lf 1400875) (lf 131951059927056) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 8855446057362144362542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282196226605860028488) (lf 9076437670186895654920) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9740205138888510980100) (lf 3342691) (lf 1153056757691367492) (lf 9740205138888510980100)) (node (lf 64324987297813) (lf 95668115193886) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178546321) (lf 7822338331533634011208) (lf 132505178546321) (lf 132505178546321)) (node (lf 1080995317913796782) (lf 1153011673955860492) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731956877) (lf 11677491246) (lf 9731956877) (lf 9731956877)) (node (lf 2056347) (lf 117661166649416) (lf 2056347) (lf 2056347)) (node (lf 6510272585) (lf 140747891392526) (lf 6510272585) (lf 6510272585)) (node (lf 134705544077493) (lf 1153029266276384782) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269907) (lf 900818892459933748) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 9298059819944828796958) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 13959913552) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131196) (lf 8560181045397803286550) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 7158066364012550996100) (lf 3359035) (lf 17181769832) (lf 7158066364012550996100)) (node (lf 11068532865973856010252) (lf 8855211853688846254096) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 130306960629957) (lf 8855337974269622157364) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 108860778528776) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11476770955) (lf 3252619) (lf 8707908152260916215888) (lf 11476770955)) (node (lf 31339772698647) (lf 109962706092076) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309182611) (lf 9298122900026426048596) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107217) (lf 1153029266142167052) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14161207443) (lf 14228676692) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 123159664394326) (lf 1564735) (lf 1564735)) (node (lf 1827037) (lf 85222217941014) (lf 1827037) (lf 1827037)) (node (lf 136905775538359) (lf 108861583835156) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15101075615) (lf 1116999922186387510) (lf 15101075615) (lf 15101075615)) (node (lf 8486466154191170060422) (lf 9298239963929923944478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 114359611818040) (lf 7047258181) (lf 7047258181)) (node (lf 141303956250817) (lf 129753378816036) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 1107994367903711288) (lf 11074117765)) (node (lf 61026049777679) (lf 7822230214356251344912) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504246260973486094) (lf 9150449851752004452406) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 110016382146554406048989228) (lf 8707745983091911983112) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774698310208405636) (lf 3408255) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1107989974220161174) (lf 131953073193006) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1098999269653364932) (lf 1130511267736879112) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896979) (lf 7305577264003856629774) (lf 7986896979) (lf 7986896979))) (node (node (lf 954862087049461892) (lf 774708756708950046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 6510321749) (lf 16845668388) (lf 6510321749) (lf 6510321749)) (node (lf 8121147497) (lf 1153030366190682132) (lf 8121147497) (lf 8121147497))) (node (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4899512329) (lf 9150449846254446313516) (lf 4899512329) (lf 4899512329)) (node (lf 16443547813) (lf 1130517868967493702) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 114360350015526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 9002902928456405270596) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 9298023783451228373008) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 9150485886046581620800) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127393965) (lf 1153049057083326472) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 6420178585566483398790) (lf 900827137522073616) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 417835) (lf 116560447045686) (lf 417835) (lf 417835)) (node (lf 135804116164807) (lf 1130517865075179532) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 9529917454) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 100615985488019) (lf 954870334929666092) (lf 100615985488019) (lf 100615985488019)) (node (lf 1614019) (lf 8264952079822667284510) (lf 1614019) (lf 1614019)) (node (lf 123160269340830) (lf 891803996086911014) (lf 123160269340830) (lf 123160269340830)) (node (lf 140754200461544) (lf 127553416003606) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 12282290311) (lf 1135030264486920288) (lf 12282290311) (lf 12282290311)) (node (lf 1044949476249747652) (lf 7379562416274619760686) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 1130533264412213352) (lf 15638257863) (lf 15638257863)) (node (lf 3277079) (lf 1153055656166457382) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 134153707094086) (lf 1204357)) (node (lf 15772000427) (lf 6641539514444890226704) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082885) (lf 7379517383576880857140) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835915977) (lf 8707538817509052563464) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731907719) (lf 3309929) (lf 9002947965552190685254) (lf 9731907719)) (node (lf 134702322573477) (lf 109961766567966) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080978823225868432) (lf 9298113886230101524552) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (node (lf 4362575917) (lf 138551887888456) (lf 4362575917) (lf 4362575917)) (node (lf 8120967253) (lf 10403086356) (lf 8120967253) (lf 8120967253)) (node (lf 9150688575524852891828) (lf 9076689875064563744782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1288046537603203086) (lf 1080962874132160564) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 8412634141899923931268) (lf 8855355976573503766558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 15838961772) (lf 1990887) (lf 1990887)) (node (lf 25636552814) (lf 9076734915458884042774) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 135255903092846) (lf 2483101701)) (node (lf 103915460010125) (lf 6715398548333900709904) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 9298077846437966217268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726059) (lf 130851011411976) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3449251) (lf 1153049061915164752) (lf 13624500363)) (node (lf 65424633159703) (lf 123156845821996) (lf 65424633159703) (lf 65424633159703)) (node (lf 5704933397) (lf 9150593984532266614870) (lf 5704933397) (lf 5704933397)) (node (lf 141303419347177) (lf 8560226075896518934540) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1243022085866012676) (lf 15033720928) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 532543) (lf 131956428636256) (lf 532543) (lf 532543)) (node (lf 1810587) (lf 891795194289283094) (lf 1810587) (lf 1810587)) (node (lf 135805995245751) (lf 130851816718356) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 123158188507280) (lf 954870336271843392) (lf 123158188507280) (lf 123158188507280)) (node (lf 4899528773) (lf 7379508371979579588652) (lf 4899528773) (lf 4899528773)) (node (lf 7315693605) (lf 138005219033144) (lf 7315693605) (lf 7315693605)) (node (lf 1157563659344150720) (lf 17181212708) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 13221798021) (lf 3375437) (lf 1107999865461932088) (lf 13221798021)) (node (lf 11142328850567594819598) (lf 7084369458605781860368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1712209) (lf 9150485880549023481910) (lf 1712209) (lf 1712209)) (node (lf 139104127639757) (lf 8560181037701221892104) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828891447050372) (lf 3539327) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737953558581) (lf 105565196386356) (lf 35737953558581) (lf 35737953558581)) (node (lf 9003002017000365523092) (lf 1044920334828765192) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880275) (lf 7305586271203111387150) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777044239291965458) (lf 918841536971112478) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1441187619047702584) (lf 6715398556030482104350) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369941) (lf 1130533259848810532) (lf 8389369941) (lf 8389369941)) (node (lf 66528306077753) (lf 8707908119275567382548) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12148056197) (lf 1008922877850550356) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 8265060173910305767468) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1130537660177088582) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 17181229094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3391835) (lf 8707800059272789360708) (lf 10134610055)) (node (lf 12282405043) (lf 9150485859658302554128) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 9298077853035035983936) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 1153052355618258952) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 783713206245908614) (lf 1080953530431176720) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1548459) (lf 136351656640566) (lf 1548459) (lf 1548459)) (node (lf 122609976533143) (lf 140754333827084) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104664576213) (lf 127552879132686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 118208171532423) (lf 1135001675037114412) (lf 118208171532423) (lf 118208171532423)) (node (lf 1613893) (lf 7822239229252087496734) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 1107976778201088038) (lf 17248821471) (lf 17248821471)) (node (lf 2072701) (lf 135249997512726) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 1135043458626453624) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044949476249731208) (lf 8855301942174068244526) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040911015) (lf 140754334613612) (lf 16040911015) (lf 16040911015)) (node (lf 3473695) (lf 15570108472) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 129756331606096) (lf 1204359)) (node (lf 8633859947400709554314) (lf 7526983229984559317008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 112713566560397) (lf 7527136372163099492404) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145189) (lf 7305649318299359805448) (lf 16175145189) (lf 16175145189))) (node (node (lf 1122437) (lf 3375473) (lf 9003056051943247773766) (lf 1122437)) (node (lf 134702322458773) (lf 123155906297886) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728595) (lf 9150539935839179931724) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 129751768203276) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936828446616682632) (lf 13423108168) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8389107757) (lf 131955086458956) (lf 8389107757) (lf 8389107757)) (node (lf 1549291054145634376) (lf 1130512368053829652) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 8121147479) (lf 1153052356020912142) (lf 8121147479) (lf 8121147479))) (node (node (lf 10671546511) (lf 900819991971561526) (lf 10671546511) (lf 10671546511)) (node (lf 5839069255) (lf 9150539910550412492830) (lf 5839069255) (lf 5839069255)) (node (lf 1925315) (lf 16375832692) (lf 1925315) (lf 1925315)) (node (lf 210014640652350) (lf 9076897045045469675542) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 891820483057057848) (lf 2483200005)) (node (lf 846771849111306380) (lf 7822203192758487072784) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8707854107422429315212) (lf 8855446060660679245876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023324234301610) (lf 891787497708126216) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887797121270128132100) (lf 3391869) (lf 1153056758496673872) (lf 9887797121270128132100)) (node (lf 93696104730988573316399126) (lf 98967723868206) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 7852433429) (lf 9298276029010826690656) (lf 7852433429) (lf 7852433429)) (node (lf 9445818464107210014928) (lf 1153035863212032012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1243039680132456452) (lf 16107044931) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4228243487) (lf 138554572243056) (lf 4228243487) (lf 4228243487)) (node (lf 1826971) (lf 1130533258909286422) (lf 1826971) (lf 1826971)) (node (lf 1117028513516011702) (lf 936830091722686484) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 7822239236948668891180) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 1153029267752779812) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3359055) (lf 140753058463800) (lf 1543577607)) (node (lf 131404458746023) (lf 9150404794865009737744) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436448785) (lf 8855401025763917086774) (lf 5436448785) (lf 5436448785)) (node (lf 132507057823949) (lf 1153030365385375752) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 2080514063) (lf 734173610343907344) (lf 2080514063) (lf 2080514063)) (node (lf 1405189058262908980) (lf 117659824472116) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 7986667603) (lf 140747891343368) (lf 7986667603) (lf 7986667603)) (node (lf 2007157) (lf 91268994875406) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 1116999920575774750) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011896) (lf 7822203200455068467230) (lf 175926223011896) (lf 175926223011896)) (node (lf 16980386013) (lf 140748495478820) (lf 16980386013) (lf 16980386013)) (node (lf 136905775554793) (lf 7305649325995941199894) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125905692565637) (lf 1080981571400237142) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 9150593961442522431532) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986864231) (lf 1044949473161969744) (lf 7986864231) (lf 7986864231)) (node (lf 3244301) (lf 8707745999584586399782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 1153035866970128452) (lf 13355901063)) (node (lf 16308953267) (lf 9150503874056812068880) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 9298113881832055013440) (lf 123709085556937) (lf 123709085556937)) (node (lf 925807) (lf 639588116658765836) (lf 925807) (lf 925807))) (node (node (lf 44531361898509) (lf 1135014318145765392) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 999917328870719638) (lf 16845488142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104933028053) (lf 891790796243009550) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237141) (lf 918841538044854318) (lf 1237141) (lf 1237141)) (node (lf 97926681079912863791333380) (lf 7822284265248361283614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 458779) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1711436585126035516) (lf 1107967979624529942) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 15637733513) (lf 98965710602256) (lf 15637733513) (lf 15637733513)) (node (lf 13758980235) (lf 8265042160611307880494) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 76974940848136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195173) (lf 108864805060676) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 134153572876356) (lf 90119)) (node (lf 127554490237064) (lf 116557896908816) (lf 127554490237064) (lf 127554490237064)) (node (lf 44535388872717) (lf 9150539919346505515054) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040712) (lf 639585917635510280) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 40133315338245) (lf 3514795) (lf 1153051260133146692) (lf 40133315338245)) (node (lf 64325255864357) (lf 9150666003643397701648) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579089) (lf 9150593972437638709312) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192058031) (lf 7674521151578461880332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225023080250851336) (lf 11543273516) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 2056371) (lf 138551351017536) (lf 2056371) (lf 2056371)) (node (lf 6510272597) (lf 1071941932995690510) (lf 6510272597) (lf 6510272597)) (node (lf 139104664461525) (lf 7305793436785970806798) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1269787) (lf 819754099167117364) (lf 1269787) (lf 1269787)) (node (lf 112713432342661) (lf 9298023791147809767454) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 13288128539) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304224653501) (lf 8707745990788493377558) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3211577) (lf 129757942218856) (lf 1597579)) (node (lf 11068532865973856059428) (lf 6420241635954756255760) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 130306960662733) (lf 7822320306140008218676) (lf 130306960662733) (lf 130306960662733)) (node (lf 16712081641) (lf 1153012773199069192) (lf 16712081641) (lf 16712081641))) (node (node (lf 1646729) (lf 3277173) (lf 9076897071433748742214) (lf 1646729)) (node (lf 9002857884217955877012) (lf 98967589650476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 9150593979034708475980) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792527921232) (lf 7305793435686459179020) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 12013707411) (lf 13691805772) (lf 12013707411) (lf 12013707411)) (node (lf 16980091061) (lf 131955623329876) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 1130494776001740822) (lf 761931) (lf 761931)) (node (lf 7986667575) (lf 91269397528596) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302673) (lf 1080963977066709046) (lf 1302673) (lf 1302673)) (node (lf 1035945575462789314) (lf 9150593953745941037086) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 2097403) (lf 1876069) (lf 1876069)) (node (lf 141304224686273) (lf 108862657576996) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 936857579513495608) (lf 11074084997)) (node (lf 1062952877763625100) (lf 7084360451406527102992) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449747471) (lf 7896071254737473241142) (lf 7449747471) (lf 7449747471)) (node (lf 68727060930605) (lf 7305793433487435923464) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112709673787525) (lf 3539325) (lf 1153055660595642472) (lf 112709673787525)) (node (lf 135801968320663) (lf 116559910174766) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206597) (lf 16845438984) (lf 134705007206597) (lf 134705007206597)) (node (lf 1153054011597586640) (lf 6124985643284297842702) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14295408773) (lf 16912769148) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 7822194193255813709854) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 140754333909014) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 1153029266679037972) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10773132750418740527108) (lf 1135017068199903304) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874309) (lf 7896071249239915102252) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676933) (lf 140750642962500) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 11140530214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2617434119) (lf 3424597) (lf 8560181070686570725444) (lf 2617434119)) (node (lf 1071952929991475342) (lf 8265006115321614434320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 6510223377) (lf 7822320312737077985344) (lf 6510223377) (lf 6510223377)) (node (lf 139104127590605) (lf 9076734907762302648328) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387271) (lf 819744752043212816) (lf 96216999387271) (lf 96216999387271)) (node (lf 516147) (lf 105565330604086) (lf 516147) (lf 516147)) (node (lf 47834326425623) (lf 10403020812) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528305913909) (lf 8560036925811680657422) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12282159239) (lf 900827139401121836) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 9297942726354516951070) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 137999849816102) (lf 15101321431) (lf 15101321431)) (node (lf 140754200477940) (lf 107762206408726) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12282355879) (lf 1117015863829921888) (lf 12282355879) (lf 12282355879)) (node (lf 114912455598217) (lf 7896026214343152943150) (lf 114912455598217) (lf 114912455598217)) (node (lf 6912794663) (lf 1107999867945271376) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 1153035864956862502) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391789) (lf 127556637229126) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 136349106503696) (lf 3154485291) (lf 3154485291)) (node (lf 100344827885064449117683724) (lf 9150593962542034059310) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 136905372803303) (lf 1152999579059339272) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1188989884648439812) (lf 3178857) (lf 8560226107782356140102) (lf 1188989884648439812)) (node (lf 93091568025198314593337380) (lf 98966650126366) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353681) (lf 8265060189303468556360) (lf 132506252353681) (lf 132506252353681)) (node (lf 131957436268718) (lf 91268860657676) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 114908697059469) (lf 13087653934) (lf 114908697059469) (lf 114908697059469)) (node (lf 9224227824150015983770) (lf 123158724870216) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8120967255) (lf 140754333843470) (lf 8120967255) (lf 8120967255)) (node (lf 9298276040563618513108) (lf 7674737325460087685134) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1269899) (lf 954862087988478004) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 7822338308443889827870) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 16846028880) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345000124) (lf 9002902903167637831702) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1089541) (lf 3391803) (lf 130857722298476) (lf 1089541)) (node (lf 95119232770189) (lf 9150359758868735950864) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793800333) (lf 9150485879449511854132) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 114358336749576) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3277175) (lf 8781695128555888640080) (lf 13624254603)) (node (lf 65424767508519) (lf 112161729380396) (lf 65424767508519) (lf 65424767508519)) (node (lf 8929188018558074372242) (lf 9150593983432754987092) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419363561) (lf 7674737324360576057356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161436819) (lf 14362632278) (lf 14161436819) (lf 14161436819)) (node (lf 4362592311) (lf 131955757547606) (lf 4362592311) (lf 4362592311)) (node (lf 1810643) (lf 137998776074262) (lf 1810643) (lf 1810643)) (node (lf 136905775440087) (lf 114359142055956) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1581201) (lf 1135007172595253302) (lf 1581201) (lf 1581201)) (node (lf 1035945575395639430) (lf 9298275992726942973982) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 138004547862584) (lf 7047258149) (lf 7047258149)) (node (lf 141303419248833) (lf 130852890460196) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221601413) (lf 3162439) (lf 140750776483896) (lf 13221601413)) (node (lf 11142112669538808283150) (lf 8855247882485865283600) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1504262754050588686) (lf 9298023804341949300790) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 139104396091627) (lf 9002893888271801679880) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918813498284261508) (lf 3441023) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986125593821334) (lf 136351119769646) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 990909030104334484) (lf 891797947497889800) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577896691) (lf 7674512145478718750734) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237015) (lf 810737553727979550) (lf 1237015) (lf 1237015)) (node (lf 864796144030826654) (lf 9150359766565317345310) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6510321741) (lf 137999715598372) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295481) (lf 8560226080294565445652) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12148121765) (lf 1080976073842098252) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 7896107278036934131756) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 127554489745446) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3293529) (lf 9076689904751377694788) (lf 10134560903)) (node (lf 1466419) (lf 7527172381168909221904) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 7822338327135587500096) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 8781713103371979554824) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 711647915559436422) (lf 918841536031588368) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11584834534455200006170) (lf 117659958689846) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 118211661586583) (lf 1044920335097200652) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028083) (lf 107761669537806) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118208171532435) (lf 963877534184423468) (lf 118208171532435) (lf 118208171532435)) (node (lf 1630403) (lf 9150395795362336374814) (lf 1630403) (lf 1630403)) (node (lf 1843297) (lf 1130512369261789222) (lf 1843297) (lf 1843297)) (node (lf 2072827) (lf 129752439291926) (lf 2072827) (lf 2072827))) (node (node (lf 15503646887) (lf 1117024657037197379) (lf 15503646887) (lf 15503646887)) (node (lf 936859236700815496) (lf 7822284274044454305838) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257831) (lf 140753058881640) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 13153894456) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 135253218738246) (lf 1335429)) (node (lf 11745452171) (lf 6715326490739862650896) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323595) (lf 7896026217641687826484) (lf 130306155323595) (lf 130306155323595)) (node (lf 16712016103) (lf 1153003977105915912) (lf 16712016103) (lf 16712016103))) (node (node (lf 1122439) (lf 3342697) (lf 9076734941847163109446) (lf 1122439)) (node (lf 134702322573461) (lf 112160789856286) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653840) (lf 9150548940839411433544) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946281) (lf 108861046964236) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114908697043081) (lf 12886237248) (lf 114908697043081) (lf 114908697043081)) (node (lf 8389140541) (lf 116561923440716) (lf 8389140541) (lf 8389140541)) (node (lf 8120868937) (lf 16845537300) (lf 8120868937) (lf 8120868937)) (node (lf 9298262528114529304756) (lf 8560226076996030562318) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1288063580369010710) (lf 1116991674574110772) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 8412670170696942895236) (lf 9150503881753393463326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892547) (lf 16846258284) (lf 1892547) (lf 1892547)) (node (lf 210014640652350) (lf 1153035863883120662) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 17181818990) (lf 4630585349)) (node (lf 130304812884133) (lf 7084333429808762830864) (lf 130304812884133) (lf 130304812884133)) (node (lf 8117504253868195217548) (lf 8265096207105371308084) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040943819) (lf 135249057988616) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3187075) (lf 1153052360450097232) (lf 7453250302387237781643)) (node (lf 93694038668630720082395158) (lf 131952938975276) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241820741) (lf 9298167937122211463254) (lf 6241820741) (lf 6241820741)) (node (lf 132507057856721) (lf 8707800028486463782924) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1243039678052057092) (lf 15033172035) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309039) (lf 136354475212896) (lf 4228309039) (lf 4228309039)) (node (lf 1827027) (lf 891797948437413910) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 134150351650836) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 303139) (lf 1008911880586788928) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 8264952087519248678956) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 17181925432) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 140748494667812) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 140751447654456) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 7379517363785671557136) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436448841) (lf 7822338321638029361206) (lf 5436448841) (lf 5436448841)) (node (lf 139104127639725) (lf 8707754990291166740488) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 918828891648401540) (lf 10939924496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 66524279136309) (lf 109963242962996) (lf 66524279136309) (lf 66524279136309)) (node (lf 1098999269653250196) (lf 1130533257969762312) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577880243) (lf 7674521152677973508110) (lf 16577880243) (lf 16577880243))) (node (node (lf 10256777044238822162438) (lf 963877533244899358) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1441187619047702584) (lf 7084333437505344225310) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8389369933) (lf 1130534359360454692) (lf 8389369933) (lf 8389369933)) (node (lf 8121131065) (lf 1153049057888632852) (lf 8121131065) (lf 8121131065))) (node (node (lf 15369412773) (lf 1080980471888609364) (lf 15369412773) (lf 15369412773)) (node (lf 7047028745) (lf 8265096202707324796972) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 1130538759688732742) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 936839987327336486) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11208351879) (lf 3473755) (lf 8781587035567761784900) (lf 11208351879)) (node (lf 12148170899) (lf 9298059812248247402512) (lf 12148170899) (lf 12148170899)) (node (lf 53331750363153) (lf 8265096213702441074752) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 1153055654153191432) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 783713206178758790) (lf 1080971122617221136) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548443) (lf 138550679928886) (lf 1548443) (lf 1548443)) (node (lf 135804653068439) (lf 747682759824424974) (lf 135804653068439) (lf 135804653068439)) (node (lf 139104664576181) (lf 129751902421006) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118209782210711) (lf 1135014320024813612) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734412161093) (lf 7896026205547059920926) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305041) (lf 1130538757541249062) (lf 15101305041) (lf 15101305041)) (node (lf 1711436585663037532) (lf 17181098006) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8486322024707295297670) (lf 86871082516496) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 9150449847353957941294) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 140754334629998) (lf 16577781959) (lf 16577781959)) (node (lf 3490079) (lf 15972810808) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 130855843250256) (lf 1335431)) (node (lf 1417261) (lf 7822131135164449013776) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 7822284277342989189172) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835899593) (lf 8707601867903835865096) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13490004101) (lf 3457393) (lf 9076843028238220197958) (lf 13490004101)) (node (lf 846776247694688404) (lf 131951999451166) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 5839167571) (lf 9298113888429124780108) (lf 5839167571) (lf 5839167571)) (node (lf 13577312605488510992464) (lf 130851279847436) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1204243) (lf 13422362691) (lf 1204243) (lf 1204243)) (node (lf 12953559221) (lf 136353133035596) (lf 12953559221) (lf 12953559221)) (node (lf 1549304248956272724) (lf 1130537656821645332) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147447) (lf 9076897040647423164430) (lf 8121147447) (lf 8121147447))) (node (node (lf 14966579351) (lf 900827140072210486) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 9298113863140357341214) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925283) (lf 16846323828) (lf 1925283) (lf 1925283)) (node (lf 141304224751857) (lf 91270471270436) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 936856480001851448) (lf 4630683653)) (node (lf 1062952877763674276) (lf 8855220860888101011472) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854109071898083468) (lf 9150593965840568942644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 936823494652919816) (lf 1941613) (lf 1941613))) (node (node (lf 95117487743115) (lf 3416479) (lf 9003074085033454960744) (lf 95117487743115)) (node (lf 100617327796375) (lf 100067235512366) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 698134917183275016) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 9003056020057410568204) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 12147925139) (lf 16107724912) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 138555109113976) (lf 516143) (lf 516143)) (node (lf 1728715) (lf 1071941933532561430) (lf 1728715) (lf 1728715)) (node (lf 9150697582724241866934) (lf 1107966880112902164) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 954873085252239432) (lf 1400995) (lf 1400995)) (node (lf 7047028807) (lf 8264961094718503436332) (lf 7047028807) (lf 7047028807)) (node (lf 16443580645) (lf 1130517868833275972) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 8707755005684329529380) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3408207) (lf 1108019656671526968) (lf 2617319431)) (node (lf 131403384938639) (lf 9297978747454954586128) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510223433) (lf 9150548930943806783542) (lf 6510223433) (lf 6510223433)) (node (lf 132507057823917) (lf 8560226073697495678984) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154255887) (lf 878288798419763216) (lf 3154255887) (lf 3154255887)) (node (lf 1405189058732695606) (lf 123157382692916) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 7986667591) (lf 140754333794312) (lf 7986667591) (lf 7986667591)) (node (lf 66528306159669) (lf 747675607227482126) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 14429642899) (lf 1135014319085289502) (lf 14429642899) (lf 14429642899)) (node (lf 17248559295) (lf 7895990176750040891422) (lf 17248559295) (lf 17248559295)) (node (lf 14832804045) (lf 140754334023716) (lf 14832804045) (lf 14832804045)) (node (lf 141303956300009) (lf 9076536757075279380502) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526040113556504708) (lf 1117010368419266646) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107132035271) (lf 9298167914032467279916) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449927751) (lf 1130533262801600592) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 1153029267886997542) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 8707908145663846449220) (lf 13356032135)) (node (lf 16308920467) (lf 9298077826646756917264) (lf 16308920467) (lf 16308920467)) (node (lf 132505178579145) (lf 8855401031261475225664) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 7231763265011608305676) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361898505) (lf 10940039198) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 1108007568553951382) (lf 137998239203342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028021) (lf 936826793187803150) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10134659209) (lf 1008901984982138926) (lf 10134659209) (lf 10134659209)) (node (lf 97926681115941660810297348) (lf 7896071241543333707806) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 1269816) (lf 843877) (lf 843877)) (node (lf 141304224719085) (lf 140747555143702) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15637717129) (lf 100065222246416) (lf 15637717129) (lf 15637717129)) (node (lf 15772246155) (lf 8855337970971087274030) (lf 15772246155) (lf 15772246155)) (node (lf 1908841) (lf 630578718380752904) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 114362363281476) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 155655) (lf 3260711) (lf 135253084520516) (lf 155655)) (node (lf 15570616456) (lf 117657408552976) (lf 15570616456) (lf 15570616456)) (node (lf 59928820162573) (lf 9298113871936450363438) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757368004680) (lf 7674485120582419595272) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1188959098322862084) (lf 3539297) (lf 1153052359644790852) (lf 1188959098322862084)) (node (lf 64325255864341) (lf 9298275985030361579536) (lf 64325255864341) (lf 64325255864341)) (node (lf 132506252353737) (lf 9150666030031676768320) (lf 132506252353737) (lf 132506252353737)) (node (lf 131957436268774) (lf 1153003977374351372) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 1225023080250834952) (lf 13087637548) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1400987) (lf 112163608428616) (lf 1400987) (lf 1400987)) (node (lf 5839167561) (lf 1130534357884059662) (lf 5839167561) (lf 5839167561)) (node (lf 139104664461493) (lf 7674728318260832927758) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 253979) (lf 864790095440904244) (lf 253979) (lf 253979)) (node (lf 125908377215173) (lf 7822320294045380313118) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 13288824902) (lf 1892581) (lf 1892581)) (node (lf 139104664527037) (lf 1153029266813255702) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1335443) (lf 3277113) (lf 130857453863016) (lf 1335443)) (node (lf 11068532857727317475340) (lf 6715389541134645952528) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510062301325) (lf 7896107282434980642868) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175145161) (lf 9127264264) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 3309941) (lf 1153055658313941062) (lf 1138699)) (node (lf 1098981675319459988) (lf 100067101294636) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16309215443) (lf 9298167931624653324364) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 7674728317161321299980) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161191059) (lf 14228414548) (lf 14161191059) (lf 14161191059)) (node (lf 16980091053) (lf 136353669906516) (lf 16980091053) (lf 16980091053)) (node (lf 761883) (lf 10403102742) (lf 761883) (lf 761883)) (node (lf 113038991888536552793096246) (lf 7674593213570546450452) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581215) (lf 1080963973643788342) (lf 1581215) (lf 1581215)) (node (lf 963880284776317062) (lf 9298167906335885885470) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 138001863180344) (lf 7315726437) (lf 7315726437)) (node (lf 141304224555201) (lf 114360215797796) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 1044943972181000248) (lf 13221568645)) (node (lf 1433647) (lf 7379508356586416799760) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 8265006136212335362102) (lf 7449665551) (lf 7449665551)) (node (lf 62129722466349) (lf 7674728314962298044424) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112711552868493) (lf 3359103) (lf 1153056760107286632) (lf 112711552868493)) (node (lf 855784546461073558) (lf 117659421818926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510330671253) (lf 137997836550152) (lf 121510330671253) (lf 121510330671253)) (node (lf 1990771) (lf 81373390077966) (lf 1990771) (lf 1990771))) (node (node (lf 14295670933) (lf 16912449603) (lf 14295670933) (lf 14295670933)) (node (lf 12819292335) (lf 7895981169550786134046) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 747687708499165220) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147509) (lf 7674737328758622568468) (lf 8121147509) (lf 8121147509))) (node (node (lf 10773348923200854310916) (lf 1135017070347386952) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120437257) (lf 8265006130714777223212) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676901) (lf 140754334285892) (lf 15906676901) (lf 15906676901)) (node (lf 3350935) (lf 107763280150566) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3178841) (lf 8707755023276515573828) (lf 4764917767)) (node (lf 1071961176664260750) (lf 8855301925681393827856) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7583965201) (lf 7896107289032050409536) (lf 7583965201) (lf 7583965201)) (node (lf 139104127590573) (lf 1153035862943596552) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96217938911371) (lf 878301992559493136) (lf 96217938911371) (lf 96217938911371)) (node (lf 516139) (lf 109963377180726) (lf 516139) (lf 516139)) (node (lf 65426781003799) (lf 891797947766325260) (lf 65426781003799) (lf 65426781003799)) (node (lf 68727329169461) (lf 8781397854696597929998) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429642887) (lf 918828892922937388) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 7527082316872943042590) (lf 614467) (lf 614467)) (node (lf 15101321375) (lf 882796796832153638) (lf 15101321375) (lf 15101321375)) (node (lf 136905708437736) (lf 108861718052886) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11745419399) (lf 1117015865977405536) (lf 11745419399) (lf 11745419399)) (node (lf 128106595131529) (lf 8264961095818015064110) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040927463) (lf 140751448268880) (lf 16040927463) (lf 16040927463)) (node (lf 3162391) (lf 8707908129171172032550) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3457325) (lf 129755660517446) (lf 1106053)) (node (lf 11745468587) (lf 138548129792016) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947084) (lf 9298167915131978907694) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789404873) (lf 8707529810309797806088) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1188989885118226438) (lf 3211625) (lf 8707800060372300988486) (lf 1188989885118226438)) (node (lf 93091568025198314593337364) (lf 100066161770526) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898653896) (lf 8855355999663247949896) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 131957436235950) (lf 1153012773467504652) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 9731956873) (lf 12080930868) (lf 9731956873) (lf 9731956873)) (node (lf 1548349) (lf 131954818023496) (lf 1548349) (lf 1548349)) (node (lf 8120885321) (lf 1130493676355878932) (lf 8120885321) (lf 8120885321)) (node (lf 9298276040563618513076) (lf 8560181040999756775438) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 1008905283517022260) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167502018) (lf 7896125284738862252062) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876131) (lf 15570526312) (lf 1876131) (lf 1876131)) (node (lf 9445872513899808129212) (lf 1153030366324899862) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 872488965) (lf 3522875) (lf 135255768875116) (lf 872488965)) (node (lf 130303739125925) (lf 9297933711458680799248) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 9298059832039456702516) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3309943) (lf 9003056057440805912656) (lf 11476787339)) (node (lf 65424767508503) (lf 116559775957036) (lf 65424767508503) (lf 65424767508503)) (node (lf 1744981) (lf 9298167936022699835476) (lf 1744981) (lf 1744981)) (node (lf 132507192074449) (lf 8560181039900245147660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592303) (lf 136353804124246) (lf 4362592303) (lf 4362592303)) (node (lf 1810635) (lf 882790749182656534) (lf 1810635) (lf 1810635)) (node (lf 136905775440055) (lf 127553281785876) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1843345) (lf 900825489529700416) (lf 1843345) (lf 1843345)) (node (lf 1646665) (lf 7379481350381815316524) (lf 1646665) (lf 1646665)) (node (lf 7852630117) (lf 138005084799032) (lf 7852630117) (lf 7852630117)) (node (lf 1157563659344281824) (lf 134151425392676) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 11074183301) (lf 3260743) (lf 1044949469739221048) (lf 11074183301)) (node (lf 11142328850567594852390) (lf 9150395787665754980368) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1504262754050555918) (lf 7896107283534492270646) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 132507057873101) (lf 1153029265873731592) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 7527046280383705464964) (lf 3473791) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1107989974220062870) (lf 138550143057966) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1098999269653364884) (lf 1130512367248523272) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662547) (lf 9076464695083194810382) (lf 16443662547) (lf 16443662547))) (node (node (lf 47832447049751) (lf 878301993499017246) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581121) (lf 9297933719155262193694) (lf 1581121) (lf 1581121)) (node (lf 8389402717) (lf 891802896575283236) (lf 8389402717) (lf 8389402717)) (node (lf 8121147449) (lf 9002947938064399990804) (lf 8121147449) (lf 8121147449))) (node (node (lf 11611185285) (lf 1135019269370642508) (lf 11611185285) (lf 11611185285)) (node (lf 7047094345) (lf 8265042159511796252716) (lf 7047094345) (lf 7047094345)) (node (lf 9003074085041038983332) (lf 1130533262130511942) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3383707) (lf 130853024677926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3342681) (lf 1153030369411907652) (lf 11208302727)) (node (lf 3691421747) (lf 7822320286348798918672) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 7896125303430559924288) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 9003074032256896827400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 783705509597364358) (lf 963877532305375248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1564861) (lf 123157516910646) (lf 1564861) (lf 1564861)) (node (lf 135804116164759) (lf 1130538755796418572) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905641320661) (lf 108861181181966) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 118209782145171) (lf 1080971124496269356) (lf 118209782145171) (lf 118209782145171)) (node (lf 1663171) (lf 9297969747952281223198) (lf 1663171) (lf 1663171)) (node (lf 193520556802128) (lf 936839992360697894) (lf 193520556802128) (lf 193520556802128)) (node (lf 2056435) (lf 130851950936086) (lf 2056435) (lf 2056435))) (node (node (lf 15503515783) (lf 1117024662070427760) (lf 15503515783) (lf 15503515783)) (node (lf 1044945627757707400) (lf 7896071250339426730030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527)) (node (lf 3408159) (lf 13288128568) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 17181491270) (lf 1597573)) (node (lf 15772016811) (lf 7084261372214724771856) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082829) (lf 8264961099116549947444) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257865) (lf 90169080578056) (lf 15638257865) (lf 15638257865))) (node (node (lf 13490004103) (lf 3244397) (lf 1153035867104346182) (lf 13490004103)) (node (lf 103915996881045) (lf 116558836432926) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898621072) (lf 9298122893429356281928) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 62129856946257) (lf 114358605185036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14026940557) (lf 12885450816) (lf 14026940557) (lf 14026940557)) (node (lf 4094074925) (lf 117661435084876) (lf 4094074925) (lf 4094074925)) (node (lf 8120967241) (lf 137998641856532) (lf 8120967241) (lf 8120967241)) (node (lf 9298276040562678857908) (lf 8781587005880947834894) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1288063580369010702) (lf 1135006073083625524) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 8412670172895966150788) (lf 9298077834343338311710) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892515) (lf 15973179502) (lf 1892515) (lf 1892515)) (node (lf 25636552766) (lf 8707908120375079010326) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 17181868148) (lf 2483134469)) (node (lf 130303739076749) (lf 7379481334988652527632) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707800064226900869260) (lf 9150539922645040398388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943787) (lf 17180983304) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3219847) (lf 9076897076931306881104) (lf 1155085)) (node (lf 93696104730989123407855654) (lf 136350985551916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852433477) (lf 9150666047623862812768) (lf 7852433477) (lf 7852433477)) (node (lf 141303419347153) (lf 8781587004781436207116) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1243039680132456466) (lf 15033983072) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4228309023) (lf 138553498501216) (lf 4228309023) (lf 4228309023)) (node (lf 1827019) (lf 1130512368188047382) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142806) (lf 135249863294996) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 319523) (lf 1008913531800387648) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 9297969755648862617644) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517)) (node (lf 1157561459784024256) (lf 7305793448880598712356) (lf 1157561459784024256) (lf 1157561459784024256)))) (node (node (node (lf 1105927) (lf 3457357) (lf 1099005860212703288) (lf 1105927)) (node (lf 131403384971431) (lf 7822239221555506102288) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223437) (lf 9150539923744552026166) (lf 6510223437) (lf 6510223437)) (node (lf 130307900154029) (lf 9002902895471056437256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1171471) (lf 9664225296) (lf 1171471) (lf 1171471)) (node (lf 66524816023607) (lf 112162266251316) (lf 66524816023607) (lf 66524816023607)) (node (lf 1761367) (lf 1130537656016338952) (lf 1761367) (lf 1761367)) (node (lf 16309182643) (lf 9076473702282449567758) (lf 16309182643) (lf 16309182643))) (node (node (lf 10256777044239291965446) (lf 1008913529518686238) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 175926223028284) (lf 7379481342685233922078) (lf 175926223028284) (lf 175926223028284)) (node (lf 15101305045) (lf 1130537657895387172) (lf 15101305045) (lf 15101305045)) (node (lf 8121032761) (lf 1153055654958497812) (lf 8121032761) (lf 8121032761))) (node (node (lf 99517413499013) (lf 1135023667417153620) (lf 99517413499013) (lf 99517413499013)) (node (lf 114912455614661) (lf 8265105209906579554348) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 140750777180230) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 7305793449980110340134) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3490139) (lf 9002947964452679057476) (lf 13355835527)) (node (lf 16308936883) (lf 7822338300747308433424) (lf 16308936883) (lf 16308936883)) (node (lf 62127843385361) (lf 8855392024062220468288) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 1153056753664835592) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1187857) (lf 1116982327450206224) (lf 1187857) (lf 1187857)) (node (lf 2056381) (lf 109964048269376) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 1130494775464869902) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706483601589) (lf 135249460641806) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 118209782145159) (lf 810743601377476654) (lf 118209782145159) (lf 118209782145159)) (node (lf 42336097181701) (lf 9150404802561591132190) (lf 42336097181701) (lf 42336097181701)) (node (lf 17248821469) (lf 140748629696550) (lf 17248821469) (lf 17248821469)) (node (lf 1711436585663037500) (lf 891795194289520662) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11208532105) (lf 94567664025616) (lf 11208532105) (lf 11208532105)) (node (lf 630859) (lf 7527172397661583638574) (lf 630859) (lf 630859)) (node (lf 16577781927) (lf 140754334679156) (lf 16577781927) (lf 16577781927)) (node (lf 3522847) (lf 16509747256) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 134154378182736) (lf 1597575)) (node (lf 24741897609229) (lf 8855148803294062952464) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 8265006135112823734324) (lf 121510062301381) (lf 121510062301381)) (node (lf 16712016101) (lf 1153011673687425032) (lf 16712016101) (lf 16712016101))) (node (node (lf 1187977) (lf 3482023) (lf 1153049061244076102) (lf 1187977)) (node (lf 1098981675319574692) (lf 136350046027806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 102158438002440724053245970) (lf 8265105227498765598796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1657386792662171752) (lf 17181016076) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1543675923) (lf 13423370312) (lf 1543675923) (lf 1543675923)) (node (lf 12953559213) (lf 138552156323916) (lf 12953559213) (lf 12953559213)) (node (lf 1549304248285167688) (lf 1130538756333289492) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 66528440148023) (lf 1153055654555844622) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12819095695) (lf 954870335600754742) (lf 12819095695) (lf 12819095695)) (node (lf 127008023060679) (lf 8855401012569777553438) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 16510050422) (lf 1990851) (lf 1990851)) (node (lf 141304224751841) (lf 1153012775078117412) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1062957271447273528) (lf 4630814725)) (node (lf 1062944631225090188) (lf 9150368766067990708240) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436432399) (lf 9298167918430513791028) (lf 5436432399) (lf 5436432399)) (node (lf 68726792478765) (lf 1062924286098341896) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112709673787531) (lf 3441021) (lf 1153051262549065832) (lf 112709673787531)) (node (lf 135801968418983) (lf 105564793733166) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726246480931749908) (lf 698136016694919176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 1153049057351761932) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14295408787) (lf 16644333688) (lf 14295408787) (lf 14295408787)) (node (lf 516127) (lf 6420241643651337650206) (lf 516127) (lf 516127)) (node (lf 2056403) (lf 1130537656955863062) (lf 2056403) (lf 2056403)) (node (lf 1117028512710705334) (lf 7305793440084505690132) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1466531) (lf 963880284506996808) (lf 1466531) (lf 1466531)) (node (lf 4899528713) (lf 9150404810258172526636) (lf 4899528713) (lf 4899528713)) (node (lf 15638241477) (lf 1044942876092203076) (lf 15638241477) (lf 15638241477)) (node (lf 3219847) (lf 9076689887159191650340) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3457359) (lf 140753863868472) (lf 4764803079)) (node (lf 131404458745999) (lf 7379562399781945344016) (lf 131404458745999) (lf 131404458745999)) (node (lf 7583965257) (lf 9150593966940080570422) (lf 7583965257) (lf 7583965257)) (node (lf 139104396091597) (lf 8707800026287440527368) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 2080497671) (lf 774708755769425936) (lf 2080497671) (lf 2080497671)) (node (lf 516157) (lf 131953475846196) (lf 516157) (lf 516157)) (node (lf 5839052823) (lf 698136016963354636) (lf 5839052823) (lf 5839052823)) (node (lf 68727597867093) (lf 7231871352502177021966) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671546503) (lf 783720904101576748) (lf 10671546503) (lf 10671546503)) (node (lf 17248559293) (lf 8264925058224903012382) (lf 17248559293) (lf 17248559293)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 141303956283625) (lf 91269531746326) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1368103) (lf 1135024766928781398) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 8264952088618760306734) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449927719) (lf 1071971070926241872) (lf 7449927719) (lf 7449927719)) (node (lf 3457297) (lf 1153030367398641702) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 9003056050843736145988) (lf 7305658333200028598407)) (node (lf 8929043885775664726162) (lf 9150539902853831098384) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 9150548936441364922432) (lf 114912724066449) (lf 114912724066449)) (node (lf 7584210991) (lf 8559928838321111941132) (lf 7584210991) (lf 7584210991))) (node (node (lf 44531361882121) (lf 10603749406) (lf 44531361882121) (lf 44531361882121)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 1108003719927611542) (lf 936833944174329870) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641205973) (lf 1098956382189060110) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237129) (lf 1008913530592428078) (lf 1237129) (lf 1237129)) (node (lf 97926681115943859833552900) (lf 8265006123018195828766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 2056248) (lf 942181) (lf 942181)) (node (lf 141304224719069) (lf 7305793441184017317910) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11141415048) (lf 105562780467216) (lf 11141415048) (lf 11141415048)) (node (lf 1053954476615417994) (lf 8855355985369596788782) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 66528037642313) (lf 7305541231908302716936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 127556503011396) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p42409 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17402f805900ae002c00480010f823d9c7af8ed106da0f740dd825d1ed63dbc2d585d30c0a223c3df87fb10860dec1be8409017212e425b8f6d038e3c847b88f59009e170c14d81dd046a46823f1c0ff01061f8a8b4c5ab221b181c8a0837c826b147c43488b70fc204d23f1c37300b6017402f808100ae002c000900b1ed23f2c1b6817b0bf23cb47f880bb075a12e41f984d709ee07e48108fa70e9e16e428f914906f90646002808301ee016c02e805f00b2015c0c88491233a15e42ba857102f6405c02b836d074e02ec2f587ce832303dc0c8805b0fc606cc2bc8f749dab2244455c89910d5217e368827e8fc70aa402f817b232e15e42ba8571202e020c07b805d00b2015c1b683dd0f9e05e41d680210bf203b476d47cf80ae03dc8b184d709da1f3c2a388470fc51f3e68a87cf1b21211e05880ec8fc73b1c77987cf89721f3a3edc287186d1f3e2d5800b000e00041be8843108e1efc3e188690fc6147c09a87571e51001607f805b00ba017c02c8057000a1f3c3ed484586da0e9a3edc7c11ed11f3e02d805d00be016402b87cf0f8246723e7c4010106016c02e805f00b2015c3e08f671ebe3b441ee825d1ed63dbc8bc87c98eae3d8a3e0c19b02c63bbc8bf8eda800b10040c8837301fe020c07b80b700b6016402b8005232615b42ac87c1086a14f41fd80ed1daa05ec76684cd1dfa12e457d82d722d11f0623d8af70626443205dc36d0751001620080ff010603dc05b800b000a00048cb80bb11561f6c3e0884506f616ac2ac840106e6016c02c805710be458c3e487cf0af215c455591a5041e10548cd911ea33b3d9c1b6919ca34b017402f8057202e0db41d483a70bf213b46b08546a337017c02b82ef05ee444480b83a90be217e413151978322464e07b81b28f9f016c02e805f00ae217c7b38f5f0f9e45ee1b6919a8f9f016c3e7917b07ba05ec7b5517b8f9e0f7425c8f2ea2c744fc67c515f861a151c2b0855d0f5e1d9c8adc2930b961b4438a47ed839e00aa3e5c02102f112d68c987ec880719e413341918f96069c19c80ff010603dc05b84b50802100c0d8805b00ba017c02c80570322456c48f84912016466c7e5515b841e0c7c11d837300ba02048ad8fcb03f20fca8adc1b122b612520c8ca89030e0644225915da2ca1fca8adc343063e447c35b83608feb458c3f647cf86e6016c02e805f0102002400380011ece3f240bd8f2b07de12e409a81f90fc63e943e185b90ffa071a3e5c1a7067203fc04180b909691f268bd847b232d12d602c805b03621f245498b0d030e06443f687f50f9e1f2c43e88d10969217e005800700023da40bd915b1e5912d62b78797096a1c74392914c8f9306c402c805f00b60dcc040915f030e06443f687f30f9e1f2443e885f234a45748d451a58362017c02c91a908fa469458c51a9a34a2ccc33d844ea2bf2a548d3915f1539469e33d844f0f3243c6878885ea34b112c292856ea34718bc34351a1841e06240cd80e71ed23d9c7af8d29092a00ac2fc830d0ca209f42d1519f8e9617548a1519d9ece3d7c8cdc5f9075146660dd81f4a32f3bc41fd80eca32b06a4548485b90b6464e464887ca32304fc0a2802aa31f1664387518d841e099a455c00b000a000405d88ab06f1462e2ae84cca31317d48c3c36d075946162a7856ea307069c54d5181a2c215ba8bfc36d0bf20eb28bec1bb0bf207d28bdc55908f610d2455c84511561f6a8bcc5d3228545de464885aa2eb22643f148979156225a8b9c6cd0e1945c62ac8434a2df452428d516d8ab60c948b5c76d0f1d45a600580010a4645241bc5167916e210a8b2c7c910bd203645e880ca2c71f3c43e856ea2c322ec43f515f88fa457631383f2a2b712e41bc9159908e1f0c3f18134a2af002c00480010b720dec0e49155909221ec3ff51538ac210ea8a8c31f223d453e31483f2a29b002c00083792297147c8a4c843116e21a28a3c20f222945163148768a287002c00085ab06f6181c8a0c843116e223a89fc189031a03b289ec333067a2faa89dc6e106321de2463d1270d41207640e88b3117d206646388c9103144e61078262a26f17a43155135841e19a40e8823ca267161c39c51318b261664343512f8b0e1624343512d8bde1ce2895c67b224644a63519127918e232444d489d8f922272892d0db1171448e33d879285a30b44180826aa24306f40df830ca23f083c12050d78cf6435a88ec3fb0a8d446e3b683270cd61e4288cc7c90fbe040a88bd10506a544560e683230475444e41a881b917a206a888c36f06e2151a887c0c903ae090a886ca0122122a4a885c273220d442606d90e6a20f083c191830ca20b22ec41a51038646073412151018b920e5287fc7f921fb22d4401468fa1a20d62346c68d0b221a3a87dc0db21c103c6078801901e543e64198352a1ef234c41ec3530f9b1f3441e48178f9a205a87ac7bd11121612879d0ed0f3143c644f88cea1df0944876c8cf1027227c409481191922042091c123005543ae25084cea1d3074c10248bb917a22ea873c18706620d5c0cb90e59066438e46487eca1c3061c33d833f0f32065c86fc8d121bb22143fa50db9192231a86cc3230479435e19990d58f32434e1ab90d1918e2324419435b88c615ba1acc35b05be0d62867c18706620652866c3f90865432e31d83070a8d) (q (ReplayFast.packedGroup 6 0x1477744f5858a466a002c05f032200146c48d8700ae03dc0cd8009234203b412c802102f20af418680f709ea06cc2bc901689eb0d7c80b4005800a1d0c0c8808301ee017c0bd8f2b1fde1d5c3aa900d202e404c2f685790d7216f431581f907c63e947fd828322ae100424a4009815e0954075400589ae0644002808301ee017c0bd81691e5604d47fd91a104aa097402f8d891b0e066c02b80ed108e004400483e31db6314c2b88625092d002602f90111fde3cac040900d00123e942e69011201a174c7f78d891b0e135c0dd81e91daa33dc2b884f5202a1f3c41188270f7a1f0c45488910e4e15fc3034ed586d6129c25085a31daa0e5a792c02101d9002e005800122d13c4613d830c914f157421c47bf8e061d9a16ec273059106460bd82dd06da03fc04180f700ba016402b8fcb1f8a3c9445384b9232e3f343ab8191026a3f3c26b87be9df70c541ab48899112413c3a5905291131d5c3a790b08fc73b2c41242dd8bf2222416e43a7864a0c9c0ee42dd874e03fc3f18ffd00b23bc42fc81bb000a020c07b808100ae45f412e825504b23bec10480531fe240643ab901d0ba6066c6c58d8d06da0eb442384d709e613dc276854705ba1a4c35f86091e223b9e44884af10d71f0c435851e85bb36346c58547204615dc7f890190eae3b9c17882dd0f6e1ed43bf876685bb014c2e6834f03620d8416e915f10520e5c3e284af10da147a773c5cd1fe240643ab901d1b1636341868ee7203618ec34a85a318c61b643b4877f06be15dc3da47e3874e1f8a444c36d00ae222276ec36d111305a41d64723963a02e455b45db8626435a212c0b9154d0e9e07b805900ae109467d8cf90bb60e9c77645db80b210942fc808306da015c8cb83ad1de6135c27b8ef70e9605ec09a8ec6884b17e41b68005010603dc02c805703364684423916301760eb412e83d709e613dc2768723200e400c6c185470aea465c7ff874b0bb6066c7f68425092a1a4c30488910f86209c3e7c2dd0f830d3c0d944258aea109480081b30d2a0d3c30482dd11222264413472380ae17e41b683ad01ee468412e819b09ee13cc26b8057232e020c02c817b0f9e15d43e087231fea3ccc819874d02691f067978ff320521d3c09a472381ee1c8c8cf874b0802102409a84951e621adc79c47239fee1f0479b400581fe016c02f80050e463d9c02d8f6900b601747af805b00ae17e476e8f648e4703fc02f88892016017402f88890e463f22772c36b0372014c0154edb86d60f8c2df8edb072a3b7e25085468e47222407b805f00b21c8c8d08eee8e47222402f80590e463bba004c28300111c8e12e82550e453b56210863a8013002400085d30eae16b4772472380be22247f7817b1e5600147fd836b202236240cd81bb0552020c07b80b700ae03b44238011004205e439183e30b7e17b476d8393072a108425084cf03f2403c31d8fa5047e168c14182230dee2eca391c4d700be3fbc1b58d891b0e020480685d30eae3b7c67b857109ea4054391900f0b8a108424a83970d2612bc3048ed50a3d33de67b85469dbf0dac27784a1202a1c8c80785c508420e5a67bc4d706d615d420f84950d26182410488910b9a1f0c1cb886b095e147a444c005055203fc07b805d00b2015c444917d19ee46847714cf7855245f407b91a11dbe33dc67a83a787ae0db405d83a70b0e164427984ed1db6151c20983ff00220e4a76dc575083e1242444c889000a03fc02e8edb1f953d862e2842b071d3c9e1ec91789e23171421583969db703dc02e805900ae229e1b68fc71abe3b6c6b083d7033603b442380bb074e00442c384f309da0e4c1ca855d0a8d222600280ff010603dc02c808102f6222477880570bf23ff479688a720323bee1ec80ba8fc322dc3f048a784ba40747f8819b0bf217f410485cd00a6229a773c0530b9a10ac11a839703ba155c18e81b2914f1d5c6c58d8d06da015c1d6884709ae13cc27b84ed2042151c391901b08560e5c25784c50a3e407c43682870b521b2437587c5114d2226002808301ee2222683cd071a0a151a772c60703923b86765888e9113015c2fc805911123bb476ec3d701753b162e680530725222602b85f906da01640cd825d22c6465c42380bb075a0f5c27984f709da360c7f690031ffe401c2a387570aea1c8c8008425092a1adc80447238bb6002c00485a70c5a181c44687bd11121c8c2c2484990f621223dfc5f10759001600282a901fe016c02e805f00ae1efc7628f8922fa3d82762c0ff00be05ec80580ff010603dc02e805900ae45f47718f271faa066c075802102f2135c27b81350e9e3f8a3dfc0050552016c02f87bf1ece0aa400287bf00b6017402b917d1ebd1efe07b817b0f7e468476241358972001c00081349d9722dc3fd4ec58106017402f805900ae3b847658efb037607d425c85f30bda3c440c88f0e8f7f015c8be836d010603dc02e805900ae002c000919723423b1476e8ee5097216ac3ab819106fa3b9c42185f10f7e0eb443484d70a3d46860cd80f0a3371b3439e519787ba45e62f580baa2b30494186510d8b56002c0038001097245641be48018ba616ac004800122f2181c05c8895038e1f1e3e38800816b063405a47c18972064600580010b56174c3ab910c800b00143f1819101ee06a424a869309220d2c07f808300b6) (ReplayFast.packedGroup 6 0x210a401c4c7030502461568803012149b602f811f23dd49ae01080f4a3df0acc27491ef244120ae464882b05d91fae3f588990fa949a630f85a2a46317ac91852678d9a1cda930c4df24c1499631786a70ce149861b285e524c20aac910451f86c6147a458c0650bc647c2457c36d0bd60f841d4484381221b242bfc7271162202a26ac73105991346268852d09a9147e25c803d0a3e21a443688b710f6210c457837d0afe1c9a92cc06924b1498e39884fe872b0dac1ca5261a42a0e7292fc53d0a6e13e23f3c8b50fcd4976024814a8b0316042be925b8556078a922c36b009a491292cd219242a02460db8090a4af210c25c88b710d2148a325c62d0c95495626f839ca4a7047c0aa52518b2a165c015524f86ca0acc8fe9221242b4854428524d833646c2925c05d0119492642188b70fa60232923c36d0b7601341ec9245885e0e4a921c42d0836151a918c5bf246149062758546a47f0124066523d916e210c280523b834203b291cc05f243148de15f82c3061948d6353922c916320c44585233800605528d6c1b700ba02462f191ac811f023c0008090a4630f64315522f86c600d41be522d8c5e1a2a915c6a70bce1a2a914c6cd0efa1c32913c2170619455e8ab8842a44b00d42805223836e178c15981e2a44306dc2f281e2a43f03bc90ec1a501e9486e1b281b70bca078c1ce82a909ae1cf290cc3650bc213741ce521780a2060a44ac895101547de1558753050e200c8fb521590f62022909c537086548462f7912d0b321a22907c5a70c0d48362f787412417166434852098cde1664386450186c616d425b837c89ff13fc29a8500a2f701f48bd5207894213f2902c6cd0b92168a901c4b906f944061b59100a40301248db51ff856647da44ac831112a180a8fec5e109d20e728fdd1e500be224c04687d790f61f5a167c5f500e20eaa166c2cd05f20b3a7e6c1b51f9947e638682770ced47de0db91f2a3eb06dc0f0919b011947ce2ec806503c50e961b683a4a3e306dc08f82ab03c647be0aa91ed900e47ae44c87eaa3d301dc1d442a783a60524151c2a705e20a8a8f3c187067e1e5c86f8194976f058c5d8c56909f91c5e1f185bf0c551c463888c2306362ec2388c31506220c4c5db46778e2e162c38846738cee1624339480f913e203a63dc6e10dca31ea8f2c5d70c0d478e2e681dca3c3130c2a351df8152032a8eec6cd0e1d476e36685c90e1d476634886be9ee30a147b851d7868e0b1a8eac5a10055413e8e691d5209d474623391d0a09f473482751d58eaa42ba8e9c4ab0a8d474606e867f1e2d43ce8798250a39f02e458c4ebd8eae1d5475e41c7836a00dc11181c6a39b1d5c3a89050a3971b3489651c9815203aa39fc76d0f651cee39d85930e7d471e80d901d0d2a40628e2c1bb03eb17dc0fa51c3868646328e0c0ef042202a412151bf86d6155c2ac8396905f234c176883f105d46f615c88b3919a20864598820a37708f41228211019946e639c8737058a13ea8dbc0a9019946d60c680cca367128c36c48a1916e22828d8c0a901d946be0de8211005546b615681e2a35700742d151a98ea21d5c82e51a58ffa229644c88a4a33f09cc186519d837617cc2d1519ba1fa1f428b4c06b1edd458e8b18a510dbe292a8b1c6e10dca2a028afc08b0ff71fec8abc8b70fa5453687e888ca287022c426c84d116a1f42792c01b1e4936be10782609a3b36bc1418d1c90cb22cc432510d8b461dbc3698546839706d48aa81caa0670cbc1a947758a9e1dd21bdc36306f540a645a884ca02714cc2a28434a00f06d40e3500184c21a2a7f1c5e70c553f3e3b78fce9fab0d8c2d583c506f53f3e36785469f9b0a0c2d6803b03913f1e2d583c90c0d3dc60db806505560784401c2db100622d44114f6f841e02bc0754f6d8e121e3279bc3f70a9a102a06ac1630ad2068a068c0d100220352799c55d070210d2798c187067603840cb4f2f8c4611f43624efb865e3bea76dc7050de6168a76ac31b0c921dea768c3150a9e33de2b783570823220c442883a881b1034292841091531db42af86fb0f211e3e2b0878e90bf118c33d90b4904f1db43c6878f0d9a170c2d1480180a20e423f2c4a90052006c27e84fb0bea0ea23e7c021003615a407647c98c6a0ffa3e2c0ad082e033a0c8c07b032113d62b78799075b436c43e419186da13dc2fa83ac826b13dc27a40f38b7e0e3a005c5ad038d001602d805f000a3d9c00280ff00b6002c7b440838f8a1f92005c00500b601747af800500b6015c00591970f923daa005c00b0bf20db4002805b00ba017c02c80571da246747b79197075a0f5c12e8f6522fa001402d808309ae04d479080591da2015c07b825d01de02bc010801101e606840cf80810412135c6948d2703220afc186868d052e1aac0a58f6d095e10248a64191859613f413984a10295002e2fc836d000a03dc02d805d00be016402b8ed1233a465c1d683d71ed6135c7b2819101de004401087c9000a016c0418f6b221a3c842e9800b100212bc25b8f591ee21f0e14d814a8323001402d80591da2020c12a82590f92174c6948d270376450c0058801026a102425b8f591e423db47b8804f0536170c0ee81e5046a0c34092885e800b03fc02f81912016064402e805f000a3f22262c4c1098a151a3dec56d036500160c8805f00b2))) (q (ReplayFast.packedGroup 6 0x4d360a6871905954d2e0f282609d831924760534980f621128a5c7df0fe5213602e83bf0bca023442681e0807b12e401e914b06f949861f09260a68f4c5414287e2a68b16f42df9082a68700fc98a91550a01048e0398122a683049413f52e980ea4ba2935c19b00e649ac0bc533f8ffe1f5c002c00501194cf6054810b01dd4cee03b9294a40700d49248500a2af00c493a915724054ade25e92b6a67317643ab8fc6a5e700c41e592f2a66f20cc1ab532b8b9a4caa3fdc7fb03914cd6368827ea66701341c8533189e6461a997c5cd00a60e5a996c5990b121c4a93bc02f00b249da002c005011d4cae0298394a6531f448149254a2eb45d40e4524d82164932993c3d711154c8e2d59322a64b16fc1f1888aa5530144954488b809a222a991c37d06f6154424e8871881e215c43853098b7e4c22990c4d7230d3c9e03e8f26a62b0a1498a531f8b7a1d7c315531d8fae021a98dc07b22f14c662dc837aa62f17ac985519b8bbe00bc07c919aa62b16dc0e452298b7248a2989c14705414c461fc863aa61f09cc16547e38fc60b6a8bad17502714c362ef805d01fa466e125808b233606da985c3dd23d14c261ec8392a60f00f414181c8a60b019415592789dc300fc1da81c91dc24792981c273068e0b2a980c52b09f94bfe2c380baa5fb0c8c88f52fb818e10da97cc14721d54bde0ae812ea5eb00fc2dc92f30506212c3e381c8a5e712e41be52f189be0ee40f052ad8bce4ab2457c071115d21ae92a84df10d6213a977c07122f14bb676581c8a2eb45d43fe443d8af2125a21bc4370a5e10f228fc4df0bc20abc28f52cb807a4b2a975c6630d7d4ba612e92e78be646627aec4df1eb94b961a482caa5c71d0425586d5025d4b86447916708b63f5292ac06724a94b7e37685a28a3f1d3c28f52dd89be4b6e0bf8f58a5b31a647d652d784e60a7296ac27b23654b4e10b85a2a5a31d6435485ce8e4f138439352cf89920e5a8a0c5910cd93efe055821a9eb73efc7ad4601a2821802966c75d1f654b2e25c8378a59322ac42752c3a432137496152c7a2621d02962c55b0f114b0e42788ab0a414b062f89186a4b7019492d5257a4ae21d2305c0a50c154afe2ab84cca57b156421952bb828204ba95cc5a90ea6181a8fdc03923f54ade2da837ca56b13847d852b3808e4ac62df83929ebb13747ae52af815a0332956c6ad0c55493e2f4924e9f7f137c2708fbe8c17182c76c44b389661fdc294460ba5363e9c2218fa48c13182c2be8608a5531324880529b80e22112941cc95029e314a930c0712329493e366875b0e6d35461fd80b49a9f353c6a8854685a30d1c1685229880a0dea90dc0fb1d1148162d58604a3fb16ec31551fb880a3f528fac76b0d9a1da28f7c5c507253f8e8978fe2a37344c494751a78bf20eaa8cac5eb0755432e034921a9edb44449414f378bee46e2464c05d23e922f61e091fa916f017404848b580d247ba456c06924c1227e23191a691331dc4865488b86d64aa2421c2ad108516060328580910b0dac902488380d2493a43dc36523f9002e0da800a90f31db47b6487788ae3cda1cec1b12329065e0c38196838b06d40e241c9836a07221bcc36306f10dfe1b1837e8333061c0cc4195830e06520c9c187032507861b2839c836f06dc0f0487587924a6a41fc75924511fde41f87f6905b22144164859910a220a418c88510b11f6641887d890db21ec436485190f6214242bc89f10ad1f7e44f87de8f7722f43dd42ed917a0bb242ac8bd10a9218e4648862903f232440f4873913222b224fc8b7093d003645a800c8b0b222c2c2452990f214a2438c8750a51218e4388528905b21dc29447bb90e614a224fc863093d0bb641682ec801b1eec00652098efa170c90452ab8be20e92910c06924410b3e1b682cea4730efc91c51e986da47a28f1c1b923c546ce3b791b2838f16cc0e340d5831203523e4c36f0f911e3e3b6878e90030dac40043a783720e9a7b0c36b1ec103ce1b580f2801301d4004412f831604ba36cc76f0db1086e0de821a87ff0dbc1ff41dd837207721c8c36b07210e5e1b583968c771dc431d478d8eda1e323c5c76d0f151e263b6878887570db41d5427f837e09fa256c3710959068e0c481a28f231db43c8439386d60e4a1c7c36b071d49c62fa9270a2fb01f48be4ec586d63b1288dc56122354aa62118392a54f0c0417d82c8a54b27f438e8a0ca547097434652a1894213e294fc159005546862fb8244821f043c8d0528b87924a2a944c7b70df61ed2122c6cd0e81078e2ec81b72512078a11fc23f05e609128f9c3db017547b603281b724a647b48f952038792480a94ec07101754a6e01e9202a5330084065529780e24a562f880baa52718bc33652458b8a4912885c3472215202e418880aa5230fec21c528f8bde1cda946c62f0b454a2e01e8fc72282480a944d14d0c0d480e1b185ab24054a1e0c781b2a50b06ec102525586ca4952941cfcf0a8e04ac25652818042052a93fc1270a8d478626391e0a4fb06dc12581e0a4f701ec8c3437d86c60df293cc1b703c5496e0db85d924b549de07c808a83eb01e40dd82c503e948a62e19228a4eb00c4046527380ee461a8bfc07d22fd4906278924087530db41d4527186da01ec27b83aaa3e301948f8526f8aba133a1d4c3af0751210e02e85e30e92) (q (ReplayFast.packedGroup 6 0x5e41549220a453062c0c6925094930f2c3e987d122ce40a491292391b361d6c6cf457d8b2219d2088d2651b0200b40e385bb060e0bd408886a70c5e15f46618045008608ec6a48d130ce216e425c840106fe212c3e393071af915f608885e7038e16ec00a80170c5e168c35392651b0200b467283cb0afa465c6c380051193017c1e587d30fa2459c81492252432366c3668d9e8afb02046c08ce51b16404c5248671039e0152088d2651b0200b4672811119860f2c2be8d8b080a292468988c9259529261e5802d009e352491488c990961f64002457da4ca36040888cc3079600b40e38ce5060e0bd435a857d009e08ec6a485b9000a1f4c8b3922506f6366c20086730efa368a2bec1c70d6a49946c0811119860f2c6cb802d0b76339418382fd1a26015400287d322ce4bcc965857d080207e40e78d5f04c619c4464933f0b22092c6c3930b19f104469328d810a6615040218d13099a12e452481fb1b2e0c1c17e8d5f04c6044467c824b158929269328d81008601146728d8b20261014524533f80d206340c483b723365142524cd491a260c1c17a82fd060606340c4809903f6098c6be829d01d60a0c67c80fb149149960e38ce5060e0bd4029823b008e330c0169265267e17b42f585e91abe361c6cf84dd109949962dd838507c60f646c58d87088249946cb533f808e330c02880531a9214cc2a0933f0d6a108438b80f30ce61bec267533f805a362c07f83d1011e1f4c7658da30d664c7c6cd93151af9259e3598da2838f259c6c98ce528b636040238cc3038e0ebc1df83d528b1071e0238cc300a63524016933f038d516e6728d9312ce1514299854106e6102421d945b044635240278d13099a12e458a5459a8b2363aa2dc5330a8a0dcc21d8ce51b26102417a830704822ab2a2cd1791b0d515e1d7808ea63b4c743ff545581da099a929c05b24a504460c681890221514607a8cf892cf0bd418382410a8a062c299818d0312364c67294551a92088c4b3843b06d600ac0dd85971296357ca2881c71b0e1fe42f2806921fa06dc12380f501c233e24b3cd490446062c0c68967080e10246c58d8106d600ac0dd858f07260f941f18202a8ab33946c98545031614cc0c681b91dca00ac21d8d8108122492a29c33106a9259e0c5818d12ce25a401554518176513e1ed83d90405044608880eaa89b07ac10348798abe0c9443c544b83ce07a48c3544983ca081aa23c1470305511634280baa88714442898a72a88318940c1804f041150fe327865b0b4550f61b8836d09f550ee2b4873102ea13f215ac32d056a0d5441bc821106d50e63b886350a8d50de23e838507e505ce0b68173005550d623e865f0ac212841c0941f0996433476d543389421332a18c29b282550be10a8266a85b0dac1b78432a857196432685a2a8531bd438385a2a1e7083406e90f2a84f164c2c38712a84b0fcc1f685eb230d43ce19e868121e5508e32f843aa84307948eb820706021ab4131541f8c1e0e7c1f5422b8a7a14dc27e422784560b8c113541da0e239741db908ca8373fb41e58e26878f0f1c1e28e6aa83341ec72783d32101505e31883fea7c7027c9f153a585e60bbc0f393a4a82b17f43b354138b960772a08c1e703fd09a60f581fe84cb09a417d8264a81f197c219540d83ca0b32a05d40b185a0b5c609540b85b20b4c629540983ca501e9538262a80b191ca01c45927b909463408250a80343443cb50ef8d0243bc3cd4811902209329ffc54f22754ff6254812ea7f70c848b553f98a5a13f29f7c33f0e4a4fba9fbc67d27eb0cfc3cc535d84a24d7422653f38aaa1dea417c71d04de20bc3cb4127824e4fc636984aca7df053c3cd90df0331100e06b8402902b094486e8814a7db19f43ca53eb83ca098a9f4c81104a13b562aa8ed4a7cf1b9c14753e583ba172c3b353e38c4a0822207c3f7081d4f863cf93df8dfa1e329eec333276d4f6e0f891d6a7b3197432885a2a7af0ccc9cf53d586661e5a9e9c3190dce1de29e4c1cd04ea0a729d1c3272745030e06193c8a7a30cfc9d053cf839a0a729e6c5ed0c554f2e33e8798a79302f401553c781ca05e29e2c1cd03fd4f0e13982a0a7671bec9d953c18a6e10e29dfc5c507294ef688b8778a7771c640a682cca77344143bd53b78cf6231a9dac53d08714ece193879f2763156c3c653af91661e5a9d6c147099d4eae0ef82b6851f0c6414787788fe320843f853a38ab64e8a9d4c5c907254e9e252812ea74b039413053a38f464e1a9d0c67b0f314e7e38d8796a73b03840cc539ba2c21dd29ccc1cd272a4e5e3be823ca72b073414f5393894213ea9c8c8b3056d4e3e89d8ad4a71b01d4015538b8cfa231a118c231061a09fc9c4c58b269d4e1e330916aa70b198c9c1c0c70481231e4638798a703457422652c78bde4b1a9bfc33f0f2e437c0cb537d8bea0e929bdc0e10d02113442e886122ca1eec3fb88cf0332139c3cd5379a1e211229bbc3f726e120763408798851f2074147537591964dce45d913aa6e31e64878844ca6df0c0411e536d8942132a9b5c2fb04794da62a986df0ef14d9e8928778906320c4468482d905a23429b2c34304cd4d8e3928796a6c30ce49afc71d0f2d4d7640b8860a6b717d494e53598e321e5a9abc83111854d561ff8546a6a7133c265935180a247ba9a7c5990cd9) (ReplayFast.packedGroup 6 0x22a02bc18b031a015c02e802b0372351a671c18506da518404081c1040533866c9818d01ee032c670915519c519ce3e9916719c518160c2836d28c216a41e9818d01a646d410e80f70c0a002c3ff87d70116017402c810b19e918166c9818d01a608dc6a445a987a61f1c6c9418587a6364c2d4862f1b2606346c3805f0bae06143e3808b0fa61f5c8b38ecb1126338467180d3009a01248098d811a2618148f2837d256e1a4c3a184af1b3648243394ce3880210a42178d8b1faa3602670cd93043a08dc0058d488f8f0634670418580be364c0c680f7030a00b401a80cd085e36020c2c0f71b2606340c280cd28e6032c200842f1b16087411b8d811faa352442587c70015061607b85d7016e0614026804b202636046a48ce301a2087400587f90ffe40a442481e106f60fdc22d932299c701346c085d71b2610a46c592e108ce4812345c21d01a516a634583d31b2e338c2d44ce1805a3382671c07519fe043489f468b87a60c1c17e82631b0e365c223868b19f1338601a80331b023524217823701a51a2e0c48cff021a03c21e9c0050d1601d46af868b07a64c3400280731b0e513c693468b87a6361c002805700da363c1e08ce300f23384017808b0fa240a467c800500f2364c2218447265234e469e862f0be61aac0f3868aa653175c92a4ce18bae0f046709329011d338e671930d805e3392671ccf9078201b417e830704c2364c22384431b2e362c31786ab28de14046cf468983ce09822d4cd8719f2111c6cb43d387a6001403e868905fa01dc1838261001e364c2d4927719c6357a93bc3d724c9338e6cb8ce3000a015c03681b710121f5c04591ff9b1e0f346c041b78bbe06dc1258cf88d130bf40028077060e01f413080571b260f4c2d486891b2e36046af8cf91b1e33941e6919a8d130f5ca3b45a98c5e17c4355868a87a70bf40028077060e01f4130807b003a364c6af8cf91b1e33946938d8b0bb200bc1e9930d24ee365c3e987d10fae18bc2f8916721fa224c8fd91ff1b02367c4428d9b0b5218143498688a30346043bd547788423b12a3ac11301260012a39c429236919ce17a85330ce619c42e1878ca8e3062c0c6859b0b3a00aa66fcd8b19be33e2a37c5ef0d1551b62898a9e8f8713243e151758b6e0a2c8ba546ba1fe401aa34c03f28cf4c6442587c7200d519618382f5031a0334068804b0479518e02480caa8c3062c0c681bb00fa00aaa2fc3d92559457e2dc803f22be401aa2ec07707e1516e1d780889ba301d407a4cff9b1611046c34ce9829e1c946a04cdf888a110c6e84cbf901e20e265eccbf197a03e407d8cd0997b32f407e8ce8997f32fc66f80ff19fd51660c481b2a8a33cc487cd0e321f122b61df88ac96eb17948f8406d800a0c1c29d82fd0a823394a288cf901f2330c036806f00e2349c1308d8709f6137c6af8d2705fa0c0c0c48d7d058e0aac5ba80d917c95146035807700ea01cc6618d871abe349c017944f89be2132a18c4fd25353736a1883c91b9950c66db83bd1b7d37361d98dcc8a8b171402383e50a894cfe0b48731059548ae317922aa5e7062c0c6836b008e00aa946c6ed0db147562bd83610365463e0b481829a0f19ec6835143a31e19ba7e3c3bf079636da671c033005e338a4b3c04f2861140602f91432471071e35485ef2345044602f81e0807b18bc8ce4005838e33940888d8f1afa1d5c01e8cc3005e0f5400287d30fae459c76588930a020dac1b68d811b0e175c7e345018eae259c6c085ab0a024ce47e391d51b36357c2e885d31b3e170c36681bb251a365a4b3c18b031a3b944b38d49005616b40dd86070bb2357a01ec111007a49460dc81bb040100f60888d8f1afa071c92892f30eae062c0c6802b06d60db46c08d870b5606040bf8d131a4e137c01e52f3808e01140218d811a924bd4689525187924944979530b86d60db41f752f3875e0f241e792cb9b02362c932c5c50a8949460238d80a3ab17543a58606a02716ac2d68d8100a635224b3c05300a235247e68d129083062c0c6859f23a915162108392822315140c58533031a0444420802b06d6259c6c5843519ca0dac6c084051249259e672818d03160444420802b06d6360401c836d1b0e166c91481c70b760c1c17a86b50766259c11d8d490ce216e4200837b10961f64809898d1985404e1f4891e931b017c046496786da361c1b58d81076600e42cf896707d2330c4c6805f03f235f46af808d24b21f446cf90fd2052432a4c6c36d1b0e0fa4661805f06d636041d98039031a0624524808901ee03e40768cf892cf0ecc31581f903fa357c661806914920232420cce50372352401b82f5060e08ec2ce81bb022248a40e385bb12ce0ebc3138671080221046c59013289e0f9c6c38cc300be494407f87d1011521061d781b91a920f8c1ee8d811b0e16e4928884106f5259e0dd8d5f0372352417a8307047616742dd818b05fa14cc18189670d6a19c4337862b084226343c6875b0df61bf46be82c91b3e052c1568d13050626124c6cd810372352417a85330606150498f8d9b099635f414f84b7050a26324b3c1bb1abe06e46a482f5060e08ec2ce85bb05fa14cc18189670ce219bc3159013072a1bec6cd878d0eba35f4164829f1b3e0a141568984a4a306ec6af80690bca062c0c490fd205249540f08d2709ae)))) (q (q (ReplayFast.packedGroup 6 0x2a6aa4dc30105e60c1c969549986020bcc14f549781ce00aaa4ac1d5014a0822a49c6290ed5524613b86d8a91f18a43b349e193c2278c2d1548d8c8a2f4aa45c6db0ecd522636d87030ef2154c59154878ef6521698388c4a90707341515481841e348e1918d22a8ff09d4015547d8646441c89082770b4551ee0bd81a2a8f315741c092e109952056798833b102951de05880a9086951d62aa8b18a8e7461c1f8546f87f20fec10d5469842a09aa67cccf916694b4e89092d3061933e667c8b22a8cf012c8ef545f865e517aa1ed43d0b4551867b791c92229517e1968be6a8bb09dc186542386d60db41f5525781b2065a152d25705492d7e06e80db16bd4fce0ec823ea7a7084407753cba382517403591c0a76f01341cb53ad8da6168a9cac49520454e361f983eb00e2461a9c5c38108654dbe06d8196a6c707940528206a69702e49a2c45b081d4ca625184caa647084c9885319865a445a986c331032d4c1e3e68356a5e30d2418652ef839a349c14e52358c4e48d2972c14f03294b8629e8432a5a3190c9f952cf87024b2e0a384d0a56f481435e52b384e60584165527787021342932c5a30e5e07cc16452578602090a397c72b0e5e168a923c27325c948d60529229839a0822912c32303b24826107823ca40b1a0c34285a2a4030cf49c551ff8eba4b423e9c3b50fa526361df898c8a030efc2804ee18b723b828f1c3c924ad475619e93caa35716fca2f4269812a09a28d4c5612845469e1919394a337019c978449f86d2127a8afc33926c534ae1928d2aa2af00fc98c50cb8b764d12809c55327a5401e1e59224a00317c4998487b80ce21ea7eac74b235129262e38a4891df0a5447748e78b92239a7b8c36d28c137961f392b29bc701f48d34dcd80a6478a6dbc33f21c6436c6db4dc9a7a20eb41ad4db79b36065438c814d09f936c62a6846d0add36ae23193b69b3f3b14922823a9b370cfc3cb4d97864a051c38482a09b1f07948eb4d8b8ab212042bd4d8786260d426c0d0e321b6065415787969afb17d427583aa9ae71c0c2674d6f9ace168c3b78277220d35ae13a8d129acf07a434291389ac7065c8a581049abf15bc27a887d0cf2438c8e180d7032d351e1d687969a830d1c9a54d3d86664e2a294c3f70aa214a269cc52b0a6a34d638193ac9a5f05841a482c69a571bf43c54d2786020bc4691c1cd0479344e131826701524e3267fc32319fd344619181cd19ff4dbc9ca4cf9862a4da267ac2fb05de198c1204ce989ba3b5a672c66b0f1d337e37885a299871cfc6f44a49809608dc0ee49a5883210ac2a348bd8b8600f23e9c0350b56175c04688bd0fa61f448b3902906fa1424088499b82164802477c1252669239e02892ce91bb0f9c97745a9831606342d448c98c5e17c4343468b801e02ea28fc38107e5078e15581e2848f1bec3c641b7884219b2045c07301e9015e02b808b1985045608a8dc9078636da08ac3b3077236ea045d4751492364c08a83af036e00148da88c9085e022a0dbc097022b045404a8004822b29246c98115248a06dc914807100d6091c6e685e719bd091e28f8d92836f364c5249245119206dc123836d28c20802123cd931192091a2f0c5b928d1091e6e6808a836f02546c98a49022a1a2c8da818d019619a4315929d03f6062c0db802b048e1d740c4818b0a8214ec27c82fd06060b240bc8d930d1617844cd88dd08ee362a46ec18911ba23bc67488e6933706244ac89db19d226a22f0cd93248a147e464808a848f0bd429d82fd0a6606248ea41b785ea14ec17e8533031247546c9818d019646d4334868b0c561d0c92288c903160bd429d82fd0a660c0c2a081890ebe1d74265829f09f20b240a58179036e472412385e11336147c69a8d2f1a46350469583b324b1147e672851e9337266c47284771349339615582b31b61147e6b58d671ac635cc68883b90a3d06de8da8d93031a032c32b868b036e337a671c17f09f929260078041000923260c682370195022e6a48d81007e022a2f0cd6f1f4e37946d58d391b92378c2f08f70822b0454a3947c7807e16e4803468b831a032c339c663019906de18382fd2001061600f91aa8117364c0c680cd0196100410e82371a9216e4a3340578116362c6c981b71b0e015c22086731b2d022e6c98ce3036e361c345805f00ae06343e38d81030a00d46c3805f0a761504002806d011614043e88a491192367c87e90290bd2432c6af81eb00f213ec39e47c787c64992345c3af076e0eec96541b799c6364c0db83d10796362c93b8d80836f1a2c03b8cf905fa0db46719461060e09846af805d00ae17ac6c981b719ca466c67a41b78d160bf41b68ce328c20c1c03b82611abe017402b85eb1b261f1c04687d121fa06dc67ad2351b2d1a2e1b68ce328c2357c02e80571b26062c0c6800500561f1c92381b91b0235242dc83cb011a1f4c8b38ecb2632401c200868a99c7003c002804d1b020f2c00780050092344c0258d49009a360497a8d7c99c3042c8d846738d4e179c8d146058cda032433743d38b724c1a02bcd9307a6015c1d7924523fd015e02b8d8e8b5306e4025802a830b10a4a3980d301ee087411b915f1a91015e1e98057001e01340248d811a26061467c805922ad061608581892361015e2d4818506da0f4c6c994610c0a338467180570ce6) (q (ReplayFast.packedGroup 6 0x33a60bf81fe96bf54f419183612a7607340d38b5f04e607ac8d3832304e60a7449b817b0286051c09e82cb235e20fc11e4b5f839a0c8c1b0917d19d208242f6919900ea01e40e6832301ee2d7c54d8aef1da6469c14e95470ebe051c59a870d0d9a13fc595814f0e3e3b5a769c00f00320c0413b8d27222a16ec0668657030933a68be80f72a5e01bca308b5f15362bbc0bf84ff1656053c6748ed2aaa3380c73c80ff1de1551e19195469bf7380c6fd80fb1c595526386829eaa770c8c1b081cd03fe0804aa481cd064602540528181053a0a8c0df830104ea349c3af85bd222a1acc31585950b2254eaaa7c6110b453dbe7b791c90481553638e937eaa97069c0785549839a0c8c021804129ad551e0ec85bd053d342e6858cdb01f233c2a90d5211d4555162f48738aa871c643b25541867e457c0a794feaa7f0ceca95429185220c32876c1310305094e340825321da1e6aa9ec5e115fd54d6020823aaa5b083c130913901ae19e4a77819699bf060414e413b8686083c88a81cd19be04eca9a4cdf839a0c8c107823d0c7a015c10091390c3e1854317952d0ede51f209dc20f222a01040e68323047a07a40c0829d19be18bc09d553b805603043365539847a0c343b793d8aa6f48943288d6eaa6b08243af91a7054609dc13a80492a5a344aa99c76f0b4554c610482012a5f01bc8e2552d839a187c30a875f0b4618bc67f52e780de4b9a2f0c34f0bc154ae33e925729df437c9fa54e7a9c6168c39781ed0591489632e922484a71a0412954df8e6205d416554d7a22a0c0414e54c780f213fa129c0dd04a5499613994e122161dbc93254b1a2721a9c1005489a34a1baaa3dc3150ef14d7e0a681948bc317849af93eda206539a9afc0f70bc24fb4881833306ae20cc86d94ef291217849f6935f16322acc05c80f701a23a44a5d879d1d3d4d7e88183250666540c3ce83571066438c86d935f04e64d64a5853ed8bc23ed2881c31315653ed6a6f8ac88bc31784a4486fd2986446c19280f71f6a083c0e691a705f209dc693823b0cce195406691b7004a50bc8ce82609f6b52242f08d3d0dfa530c88d8333039a469c151949905f209cc5778b33163211c47da863d27b93ed6599911b163211c4564832501ee1e44881852b016e46dc7da87dd020651ec5af4fb5a1c6436c92b915f153603545954d3d8cc21e7469545e1a9120c943b680f727da050c2f087b719ca51640e68d3d041e08ec11e80cd036606043338655004a0d2ca6381fe9a7b07342f09489064a1edc67293ed043a0a047da827329ae18f45648b33163211c469e5509959219f459954d78f6e03dc8b5852b036605846978349034607ac8e04fb5a97603dc5998fb5030205ec7218f7d00b600cc0e287ff0fae02341d7847709324152a0dce9f01f23be22f0d4890cc24fb40a1813d064a17840e68269047a24dc8d745e1843a03dc0e69509246a100488d92a929763e847f68181283617829afcb3526be2bba9f6d489064a4fb413993cea7db4fb41079489064a0734151823d0efa535aa40c66129014fb6a448325039a0a74a958aef29760ccc1ac883321b62b2459a8b330e3a4fb2a95c6611a4d09261248794a4cb09cc88583470ee24992a94c1e904c5549e3819525828e0a8aa91c5ef0e81337ea6a8cdf0545548607c8e42aa3f05840d9551d8c460fc2a8dc70103aa0a8aa8cc663047d327e2388c9eaa2f01cc0358182aa2b14f427d551381b23be2a88d111104d543e0e982a2a9af2cd4a6b8aeeaa1b1c2493b5489a9122cdaa85c0a50921542619281cd0cc246ec693950782860a72a82cd871565540e32f878ea9fb013426654a586624dbaa44d489062a539a6b5c167074213fa09dc2f9060235aa09bc13b000604daa44d4a5062a0ccca44827329fa0d5aa80cd9b29ff437c0ca54fd868e20cc87190db29fa2a6c9a6cd9b269a0652a7ec83321b64d62a7dd32b29f314b429e843aa9eb026ca4b548986660c541ab8833106a436c45d948929e953de1a580d4a9eb0ccc18a83571066436c577879726c21c6459a86250ecd53ce31286bca9a7051c13a94d2a9e306fca3f54dd86665372201d3f50806065aa77c27303664d661a3816126b20b2aa76c52b278153ae17c829ca9d3198c8db54e7a1ae2ccaa44d489166a4d8457754e583120d240b082cb0e5e538e3b882130619538619181d90e020a7aa52cac9294a537e8798ab2a9bb22e44628d819b0220f2a6dc3152959505638c9414a9b3188c3b3529f82be4a7aa52cac9062a3bec41a88bb294a051c5918cf90aa652243bd863d1a21529677d883511760c5419181cd2949535e16b8ff8a9ab076438082a2a23344643f954d382b24e9aa68c6bd0d86198c24854cf89221b02a52c29d0546349c36d94a4a99b0d44a65d0e50329532631282eb839a0802124c2eb04920adaa63c1e928f953160c58275220d525e0749496a987075c0a182a2a9833f947ca82ab20a94d2e76a9357269552fe06c833b032d52f603a80eea9772cd416b8aeea97311f497554b783ae46daa5ac3230cba07641214811865e3bec1068811106552ce38682a0a9634dbc54d54af8aba4e2a9b1c62726c552b68719336a95709cca54c1e51a5d529e1c08436a94b18f43bb534b8aaa19249a554a3a65e0822a50c14d0305527e1918301052208eaa4ec3152212) (ReplayFast.packedGroup 6 0x35c105882127560982b0bd359230558567da881f2c270c84af056118d9a1ce296fc6650df21e22371c5610f1e1e34329866525bd1b761a083608b0b1b743718584ac1f17ac2d1451f8c4e147ab06d55127a9581e37d876aaad31bec3c454f5801e03ba94cc3492ad14976024929924b9527636694270e712f1e2af8712903f2cdc5e394f5103e527457f558d9066361a40fcab3103e2a6c9ac958d0c4a1eacaf3c7692b7f1c64ad0481f95362b2419d820d103d53d65e39590a80f18a41035359868e07949ac90dd11a2366c9fa87190cf2501a9acc33f2b82065406b814d254f35041808d8e978f2f1c59b4cf9860209e4a7a8260978f069c09d95e715ba2bfc5e38b3505b20d64419883521b622ec9538cf8849b0834197824d05da077c1368d2ea54f2bfc199936127aa4e7c5778719165615a40ba9206978f2bfc559813b15ba2f1c1698aef0c4a2bfc4998937066656fc86d90f315924d64b039448978f2bfc09d8add06b20ccc5e388351176404c59192a715de457c59584a127aa1c645db52a782762b745598aff06b220d445d9013164618948798ac903ca3fe41008207254e37340c0875909a1582e13c9496ac1309e46c7560781360c0413c94971a8158161978d86abcf069c59995e70632580e86b8afeac030cb46c355ff808a504aafec1df049d4a9e0f292a7281a066c6a051bd86721c948de915ea287170c8a155fb83e20982afcc279061957de37791b2abeb06041f9534da1c6436c9a683010805529e23e94a6abe756a429e8f328b9f0e2c2e755f190360a32af7c0450305541637f876a978f234c86d87cd2b7e54145e34403867e100a972c33725c957b62c3870ea6eb4dd49b055eb86724e82af4ccb721ae32123f8c5e90e810ae60a782b90fe20652889c35122260a32af3c13b15b957962de870eabc70b4c7fc55e186860d82aefc6ff0b45577601180150199576e1b8836b099557660258049053932ce38e8725196555deabb88329d433a8471e80f91df9575e19993a0844b0c4c11255d584c218bcae9c1e90d0d08a61898228aba30cb438e940106b1473e06891cf1d3d573e150804f053d573602181feab9709841339559233957260d09111292d328e233845b1945571e01280170195541e0e99506ab8b0cfc0ca55c3864a1c242af8790ab830cfc0cb55a588ce56924f1c67b13c556fe18d8833066a2bfaa34c5950bde51a401555bd8c92328aaddc39f07e156e62228798ab6f0cb41a8422184421ddaadac5c10b7a0a8aad9c3332b630d548689360ab5f0c5486b55ad8cf2035c13255ab894256a61c0918aab4f1ed47fc55a588c23262ad1c39b2015568606d937eab3f43dc3cc559d837a06ec131559b913a1a7aaccc26704c601d48d8559780d646c2a9ec1e904c904ee09d953caaaf19e43c952278ee2489a09dd557034e04eaacac67b08ce231aac9c4a10aba0e04265413b8276564654d90fb166504ee18e813b06860d843d5958dab1a036c54d417182e205ac015555782760d0c0d3813b15360794aab558f866e4dbaac6d55126fe2a6aa2ec76f28b9562e024804b0545554659a871d15dd3b7e2ae8edea39f473c5594dfb9bf6554407c80fd1d2d562636691330e19561e2548546ab0b4344ac1c31306ad56060dc81bf053d537e1a494dea69b0cfc87190db269955fe14e85cb054155f60ce8f6ca5e309cc9785565841a5592082c081020955ee06c937eaaf3158432f8790aaef436c6cd413b827654f2a87c1432a1d04ee564833d02762acc10681a71536207e92b87f31026094219ac33306ad092619a90db103e092441555758bda4662ab9c569034555c6311876aaadf18943b5556d8c4a1aea128c33d01ba0942ab5c55d086555a62b481750345559e2fa8738aacb19fc40a55638c4a1b12ab0d12d09fd557e29584ccaaa714fc29884cc9c0b03fc702497f80d601bc130495782ca4f6a3bfc301052608f209dd53d02760c8c07b81cd0efe0d0c10783612732445411e82770cce19ac3be82a3133648fc1338261004a00f23bfc32302760734aaf876d01ee55841b087a12aa609cc8d3829d27321bd4383877f060e06f4109817b1dae0b2c0f685a313c21cdc4bf9111067a15a4a958956aaa704ec07b83232ac20d840e695630cd61df4a4c82a32aa64452ab1c1cd0646349c11e8cff053a084c37a8707030207fc10485ed030a4662ab0c1cd06460be417d8341053a4e6488a8ce52aa7554c0c081feaabf1e94330955da6d60d82aadc397265e013411d55598b2a166c34355358646075ca9a5557867e09cc1648ed72a031c640a695008bc31e9433086bc827704ec2f083430696464aaaac71d20c1337e38d937e8bc3178457f813b06820bec17c832301ee337caaa81cd222a469c11e829d0b8607348be95530cae10a4217818104120fb42f691990c561bc40c2555582760d0466f82fb05f20c8c07b81cd222a08f414e86632aa748fc00c9199030217b41044cdf82760be41918cdeaa8f129c39486f12921337e0e68cdf03fd54ee3af87aeaa6f05fc7ba54ff82fe13fa5afc33f29fe4fd209dd53d2a762d7c1918361037624dc09d87af041e0c8c0e6823d0c7a015ca9b4c5998be1c6c62c552d83060a6c3b348b38f2a22cc15d5461876a3942a0dc33f2a593b5e13982c69da7506c71b46738ce608ea129c33d04a5))) (q (ReplayFast.packedGroup 6 0x8ec3308655039e58bc3c18883a31a574c1304783827606241a5820f0eda0c3401486670caa1984335912101ee039ca4b83ff092a328ca73812d0252168c0f48615227223242f78783048e42ec7f28f952166425caad8883076a41eab17c34b041e07946a0827922725564a4b468983120d2c3b69121041e0c3409d80f70d1200a4b1c879d2c5d58e609d834b041e03dc3449639231a09840f4963d0caa1a1a15ac2d3056958f6107834b04c206243b6830d2412073c0fc81f72c7a446c06680212c8b09fc36a8766ac7b4cd44778129030558e607b868903120d2c107876d061a04ec06b9639227244c413f8013236e339488d875f040e020405b80a52b4a04043ee90db166657ac577563981ce04ec0c4834b041e1db41868029224203dc0f4963b241219ac32a8667092a328c8db85a307fe495c7d3804d00921b5cb1e87838f0658e2b1ec247217241ec7a884bd2c670a2c61a468983120d2c3b69121041e0c340f28d4104f244e4b1a91b7292e33943ce95588863207c0ab93910696062410789370862447c11d81b9039e1a246b3862527b21dbca73830d292e1b54368918d0d521d8a344c81f02ae083c88f834b0d125756aea918c8d131ed440f8157041e08ec88f80f72b96083c0c4834b0372073ca4b94e70f6a0744ac88657227258cc2d14431903e055c9c88689126e03dc218963d2c8706e4aee8663241158f610786890696062409d962f2c7a463413086a90d62079c90481d1039e48143b794e7061a00ac36a86d101820354a6c944b2c832b7457f8b1915de2cac586845b05a60e6c822563d8696062410780f701ce03a4b1e81d1039e58ec015963fa272539c902563d81ce189407b92090cc6580c104563b81d2039c1a58189041e07440e780cd0056539cac8562f8c4a0d2c6b38189041e03dcb17443182ae0d2c0c487b52c6e24dc21856379b4a4482218c7b501ee10c4ae5c4951946408a118c34b031203dc8db84951946004c0e78de904624822218c1570696062440f820f226a03240608431231a0984898803d03ce572c904802b244e07dc0948125030510c60ab881f041e032489a87b506960624a4b811d29ce564489c88b5060a04a409681252c6e107421896398342151ab1bc1570696207c89c80e90f6a4824b19926d8f6a58dc07b91870e821da431481fd092e56947338f511fca42ec84b926d1f2958de2b4818309f6029499d56338c2a17bc3b448b586960624913830d0d0e35e42f785f1033637e46ec88b51a89564610781e904ba168c32b9310a9cf1dbc13e830c8d130d2c10781e51a8244e407389370d12447c11d862f037207440e795908d13083c6a080e70696079489c80f72c6a1a248db87b5226a189434192512b211a261078d4101d2039c1a581e52272062407b9635236e44d4a73862524a224dc34454e7aab244c4b1994e6ac6b073c02081feac67165c2ce8686a9cf00ac13c94e68053167c014827eac63008400980ccac5f58bc9ec8a492a721b543688762ac5f1894344834b0312083c90486bd03a2073c90280cd0ede008418693350daa1d8a344c34b0312083c89a8663223e4adc06480c10ede0c3413e94970d1200aaac8c72f02e250329c8c157103e04ec1a181a72b222b7454d8b3526b20cfca0d8aef2aa2077c13782d52722366ab13d0e321b6100aac8c31f06865854ac852578da24cd4ae58013236d2f1e904878b22d607443688bc684930c448c1415784922b2419e8a9b24ae4374468881c82a7055c003815284932b240d3833d049204ec56e8aff166a0c448c1883321b62072af1c6270d7909261248ac8a9cb1bec88d4249a9ca04ecb1395e304921e74b17424982762b7459b8aef06323bec13782d3106620d486d88bb22be404c5958b2309422edc6bd87190491444e13782d3222558be56e8b332c5b0c4486b55e3ac4e539409d8add2bc62bbab15c2d318c1589e0d38afea9cb2b24b1381a729ca1e74b1554e58692589c3b68189103e0c9c89080f719ca58b4330862522d61e2c362852b0df20584b1481a3236e124412080a506024c2ca72562d834e58ae19e813b15fe2b7418883571066436c8ea8b32ac4f069c564833d2c4d58a60e7809b0411589e3408b3715fe3bec4199625a1b61e62b11c1d10e2958863988768ac3f1a3481a561d8f420d82123c55f048d586e1fb845b089958660e780c9047d58563d58360ac1b03bc0d15603808203328e7c2790595460e1998fb585b20d5267cc65f0f11207e40f8ab2905f1c74417481f81ee460c0d9918302762b7418b91cf1f6a207c57f8933126e0ccc1ab883321b6435c59993d50f3a33e4aa8542185a60b5c61e4c5f85b2317a67cc34703ca05846978cf9284158060528182ab1b438cac651cfa3063ed440f80f703662bfc09d8add01ee580cb0a8aef05a6580441990db239e24cc49b85610cbe1e24b0692df0c4a1bb495b5615831204ec0f29614ac0704ec56e83172c062cca8d4c36b06de571c8d45617934a132a96fc56125bd5856b0a834703ca1db40b08d2f281a4d8c0df82f1060209ec6a0826303424cec34186852a221cdc29684faac2b18941008207008a504c3b555ff840257fc10353ab8df61d9261dcc1f21ae30ea8c1cfb5103e04ec1a196150f422b7459a83172c2e2bbcaa89183105f0ce416a826f030e366c9bf882f119a) (q (ReplayFast.packedGroup 6 0x56dc218c71d2aed00a69c8802923250ad615a8c1f2842305a15ac2b52842317a15acc8505aa311a146c27b059108e60f28347283508c6137828c82d707941a3913882af0cccacf412989561b62014c157103e083c0948029064e0bc41a59391027605ac0dc823503a2073c11c87b3056a24dc1188d41136e2bba118d2050f6603a412e8d2f292e056425588b50342060410382310c4e1ceca2284fa856b44e40fc86bc8473207c014816b0466073c0e882350372055c107812905e20d2c9c8813b0c4a08e415a918d04c2079c0fb80d5289624dc9028431034614ac29b91f50d620fc421c96408863035409d89370372056401580b507f647d435883f12c810ad640f815700520bc4094816b0372073c31281d106960ad489c8207126e525c0ac818111690ad60ab813b103e4e4401482f1064e05ac0dc81cf047207dc5778937033603a407381830262464456e826f15fe2cdc59182d30aa64f9a122c26f056908e61078d411b1e039c49b817082d7055c40f812900520c9c178834b272204ec12287b302d608e411f8aef136e52c411f80f704ba10c40fd86b51c6e3a7c07f9022886322cc104423982760bc4193816b0f660d2c6b382f704722bbc25e89b70f06066c441861b227207fcb1a8181116a16844da843113c922d645a9204936f1ecc1a580d50e7632cc830942115fd220e0dd818901ee09743c181a10d82189c30d84912b220324213841723a6525a0b5c20f0696359c0f28d411b1e0b2489c820101ce05d43538737126e08fc2d0816a848b055c1a5881f0252359c01493910c4a08040f28883047e26dc8c686a901aa1da4122876a936f207c0948157272200a4441823f0c4a0824928834b1ace0bc404d819b030224dc9ec88b5a92e12ac09748b3814a5342441c625040207940f3820924a20bdc178834b01ee08e43c1918d126e220c35880d5014a512c06a813b126e01040bf8181034614d4097802b01825902441c6250412010410081e503ce49441a58d670d8a03540528491018200ac0ac818125c61da23c1c209008202dc040820103ca494407b80d704ba46dc35f94b908a6109c08087dd21b62bbc8af8041031206840cd95c90fca2caa118d551207104a609d8157103e4e44014830f064e04a4178878304622bba3c1c34b03ca363c164913902ea46e2344c0a50c5512f62cf89b713ce10c639c94212aa908c6ad38c3b05aa57a20b5c1e52c6a05c46c7412982ae207c9c88029064e0bc41a5820f0252073c0b58431231a09840f481f9226208c2218c157103e4e44014832705e204a40e7816b15de12f40ab881f0862073c1a591392ab2525c57780e90f6a03dc0cd86890c52125cad294c08d13066c89887b5040e1da40c085ef0e8212a493644bd846a0c9c187813b04ba07e43da95a7187640c4815903505a61a54641416b88620d2c10781e51a82363c89c955902d6525a094c81f272200a419387b5025110c61a585970b3a1a1cace42318f6a03543a08768825303dc1188629025108c610480f7014a04a624b95a5204500a60ab834b03124e4440f820f086200a488f823b037207440e781291ace19843d98783126e4f64a9994e70daa525c81c80d519663162094c81f02ae00a488f843127221edc094866b01ee572a094c81f02ae083c014911f0696575409d881f02ae4e4421887b7041e00a411d81cf037224dc0e8834b0312525c08e94e70e1e08c40948125252607440dc80f72b22572a118c34b041e54cc0f488b5227100a621881570696062440f820f027603dc118876d061a448413684bd0cc248245e381d1039e1a240148883231a098433c920503be1b443c8852b0346053406a8aef067232cc4594883839e07441a58189041e58ba344c6610696083c0f28d4104f244e48db94970d621584a1644bd8312055c1a5881f041e08c43b6830d224210c49c8813b0f6e33945e386550cce2924344888303120d2c3b6830d01ee46dc24a8ca324ae01340248fa71ea241ec3c690b9097a157cb19468986960794344913900821a1c2f38202846310c40ab834b2722207c10780f70f6608c46b396430f0624dcb05918d04c21a0ca9c81d1233a574ca99553986961e0c49b8d670312083c904953927b2574e57786d501aa574ab05c0f72c8624dc1a58189041e582c0e881cf2c5f58ecb1f9496ac17039c07b9643126e083c1a58d6703124824a9c93d90cc6194418286d70da246dc1ff804d009206240d0854709a2158a3c1c20f0696359c6a089370f0607440e7960b2a651e0e1a58d670312083c904953904f64f62118d39108621ecc0ab834b0312207c10796370f0658bc90495d5241204ec49b818906961eccb1b820f046244d40648657292e539cac885a32272179c100562f8276207c0ab939108621ecc0c4834b2c6e1e0c49b820f03a258bc8c6826103d254cc898912d04fe04a40d185692ba62bbaa99c34b0312489ca99830cac5f207c0e781d10276055c9c8843101ee1ecc0c4834b2c6e24dc107963b292e44e408e94e7116a1c3c094812525274e443d9929303fa060aae9ccb320714a4e07b8207014a125cad290551fca3e5485990b923ee3d423c1c34b03ca44e48978689039e032494992088d130d2c0f291392ab2083c6a080e901ce58bc015811d116910c60ab834b0312207c10784310eda0c348908689223e) (ReplayFast.packedGroup 6 0x5a5c2a493fb0f1a194c76d96e9140217fc85985e710bd5ba6b4b94632d42152c50288d911aa0c842a4878d27f6194c76d86172dd21d5c85956e9a8c64152b73d46320460d3cb7087432dcb15b43db56e38bd60e92b70c54b140a5a84b4b865f2dbe2834b6ec54b140a235446c96a12d2e145c2868a01286a281aa31c54b140a235446c96a12d2e152422996dd08c611745058a010cbe0e04269d66b086e433429e83fb1db6134c88d9462adbf1e74ab456ddadba114c2a58a052d2e118c22e8a0b14020e0430783eaadbb114c2a58a0511aa2364b5096970a92118c22e8a0b1402197ca1a8381086e4334b6e85f11db6461c88d96b6adbb197cb35853d086e02b450396dd064e5adc0659187009217ac26987810d755b7632f95c313f6540c45487a52db728344ff962b86220b64b1556d98ca64c42b6bc6650e0a1e42b6ac33f273d3ed61888fb4ada3149423196d113f23cc433f96d381c24e02b68c54b140a1284b4b8517140256a409f96a12a1a15241c084cb26b24cd29afc8d121ba0cfc9af56cf8f9a0d62a86c1472a191f4e02f87d2931b00cc4c655a7864e569a8e5c759239551d62a79474903b0cf440e412984fa04a2800c07b20015b3618380570c7a0bd41204d5f867e357a689d59d1a254dee19f937aa7330c8c9cc51818a9e4602a20c09b28815b2e58b850516292f8619c8be0a9cf062ca73568186da06ecb4056c9853e5b1e954829cad8b0c6c3bc56c382d2498a655d4dd1da9324e6558c970a0a324a655c50b0a2232aab60c5f50e815afe00c800f01a52746285851113a15af6a368a968fd704f43f556938b7e5a4ab5dc5c9072d2fbe5f0954117dd5ae643f856ead6f006400780caac9f593c2b756b58bf2168ab59c04d07254ede21793b6ad63086431d56af8a7a14bc26756ad864a1e42b1fd63f11a1351e6a3856ead570be4177829ead530ccc67b569183725a42a5bc323047a52dc12056a7866613d2b52cec509a1562eac591b6ad474d8457a56a18a9e283ab4fc54f16255a768be8206ad3711bcb4cc475160d4aee25292baad2f1534501565b84ee596a978c18925e15a5633095c2ad2701341ca477f8646075ca61877f05395a460de823cad1f15342a58c6cad1b0c5419a568ba65610da97bc63d00ad1fae25492f682a31fac0a85689923e145c4a156879556145c55b5685960e145c58e56839582145c56656818bf250fab3fc54d0a9629da648c1691dad322e23a846f1916144c648567d9d8a0e3c40085c9054559ee3089198acf316f42e0829eacd359a453953af8b7e0e5263fc71d0e4a31fa15dd3af057559de8729582aceb0d041a1917cace715342a58b14ace31c74576477f86461dfab37c27502f159b619294290f2159ae2b08432a50b06e49425655837259520c9c7f5032559a62348a7a80ab074c02a5667872600542d14c6798ce145c63f52838a1614349415665818a00aa95dc27525754bde13a92f68afb161c2be56638a1a2c0ab30c33106ad597e385829eacbb153c2a68b1eacb71bdc8d956598a9e153453e56578a9e152c5945655837607fab29c5c5071d4ede2e293b6aca30c4c18a8ab8ac9f12d40ca564d81722a520f1c06503c5592e0cd8182ac931724386564784ea04f4097564382c613eab20c07300ea3b5a5cbc54f0a9a2e5a4b9c313062a25ca51bca3f0a2e28da639c54f0a9a31caa3fd12128fe0c32b1fc8590add510ea218a7f0a2e29bab1ec5930b0e1c32aa4c1b9037e5522b1dc315290a51eaaa4c5a10b1e5522b1cc3312c6f15bc25a8196ac6b58d463c851118d543e687c8196969f0cbc77d9583169d2fde23a846f17ed58d628b851318c958ce2a7854d0a963272a59c2a10d9a55fca594a2f86260c545174403a1b6438c10783470805586e04f86152c3558be00d800f0295577e37795deac570ccc87b939eaad3157cab4559bab36233a0b2c16503e20b32b0dc1ed040d3c7e254959e9e070c548734c358b961c3a441cc35110630fa61ac6e1186900260049236978f3c0c3aa8f1e830b2f1c0c285a2ac17171c0ee55f180f24662af4cdcd03ba171c21955d5ac5630faa90d5211e0553d600894f4aba7004400780ecab97008400d80eaa75b44449d68546830b061401280eaab93172438a55bd84fe0c32ad3c6670df21e2a344c2010d1207fa79ac28505063cd2ad2c1d3013607faacfc6d504fd0ae61378337057146e606e91b8ab23061c54d5577abe2232aaaac55f099555461418fb2aa9f056cb045539a1ee457aa99c703262546f60a791bca5034a0491f5501a2ba586aa68c569240d4d361a3934c986b1b7c61a54b186420d04b0e548d8642091aa22c24b1fa550861888356a7cf0c543bd52578e52495a9c8c4a70a8d4a4e71783bd1c5549b6394872d27b1495e396943ea21b17d488651d3841a0c5c17651b98d02586a672c593241532e645d92d0994f0d1c0f2833f1b1e54041644bd997b2329c5ee864719712f665ec864329192f66ade8bd899670c9c672483784de0cb4adb8837056d1e0e0e78782995f0c9c376878c994719e40b54c83864e0c3262fc0b1116931660e8823e916b157421d88b50871311e0e882009877186caa74c1f8c4a081a5e3c023003a03aa4f3c0b107fd26de010801b01dd22d61c0849691670c7c1b048838dca32ba40fc6d10e1d1e0e064823a897b))))) (q (q (q (ReplayFast.packedGroup 6 0x4cba761d0ff0f8d3a3e19096d09d1700641ff4e87891a120406886b11d3d38562e496a09bd31eacaf04de788da190c8c04da3896e16d43754d798eb647726aec67d09e9356e1988cf699e70384ab24985863619148c048238a9e58da2dcc3250ab64f822c1c2d72b6d072e2dc81ca806f5c343ad875d0e860ebc31280370b06208c4c281fd03f63f947ee8feb1f3e16d425b96ff007e4c5493087fd0ffe135c45588490a3a0dfc2b68401023212624c2c75d006e261466ed7172e36396a4c2c75d075e00dc4119009079622868bd8e2490471d7401b90090eba00dc1d7882324e25c52411c75d0796228441181fd1c6d22863a1875d0eb65c3401b858307660f2c85390b92e0239d2411c7430eba5c3401b83b3096e208cb6e8f8f104b0a142c048238e861d74b8684b70796208c14285811ee9208e3ae83af0bd24a7470f4583875e114cb8c970903fa07ec930927109ae160c1e190891f764c147c38823055601943f39233268d160e1e18fdc806f1d7401b8583104a0ee4450971d03f63f7a450c8dd07a23c9c71248259fca07ec793971c8b0700dc1d7970d0c3e1d6c3ae85832e3a011c0fe8395104a5b8485c84af0e8616040bf8f94904b00dc3ae85832e3a0ee4b884583806e1d6c3ae88a1104a160c6f38d5b07a207f466d45838eba1d6c01b8985114220941d792711aba5c3430f85e90e8633741e88fa703724cac76284af0b020a1c7a883a506d6160a66ec98511ba1d743ad8037114220941d792711aba0dacb86861f0bd21d0c70f81b926563b142578581050e38441d285838e5213c467985a28b030aac16d88230b0643f42c048a1a1720f4446e8e74904b5c343ae8037075e49c46ae82ab0c3e1d0c14285b719ba0e5425782db0b07209441188a121fa160a6aecf9507a2237470a4d4586060bf41634cf387f2478266ec02d268d261601b836b075e5c3430f875b0bd21d7417b876f0ee237dc6f485a307a20ee40dc81bb2b0233746ec8d5d1af2498493882850e6235141558984806f0dac31283af0c3e17a43ae9325006e4c5c6798da305fe0bdc3b783090ee2343434385a32cce37d40dc81bb0842090c6ae8d7904d637cc111824b12bd368e3ae8da3075e00dca9b8037075e17a43454cf3806e4c943ae8cf31e4e3a3a679d3250eba5c341d7803724e23a1c678875b1d8633cc3a182ab2a6e00b402993471d1554de966861f0eb617a41ca8393083e104c8f0970ea59b13c49be4037a64a1d7474f875d2e423f4cb8f81fd0eba4b3401b8fb2a59b5c7c3ae875b2e1a4b3481b8743268e0aaca9b52cd83fa4b32b8fd7230eba5c7ab91c75d1c6d5c860fd8e372e3f0efc80b571dae3a0efc1e89096ae3b399c1dc8e5aae135c2484b83c320dd3d5e14182851ead5c56b8a9016ae370f2c8375719ae32393c1e18e66ae330f441e5907aae2f0ecc1df8e4eae2b0ecc804570987320ee4b84571387f210e2b88c8dd202d5c3e87583a4ae1b1d747fc570ba09a0ecc8215709a0f60ecc84b5305a08642247dd8f871fba0aac14282da8b071bac2c19304a34b46940e457079f4e4144b82c28b1e755c0e81d83cb1c755c060389196a8030ccca00968cac7f58fc9ea56ff9fbe0ecc7ee56fd9c520ecc71556fb8ade0eb46cd4e199c320ecc70d452f8a7a14bc26556f98a56132ab7bc56527255bd629a857aade75bcc538846914f15bce23a846f191d5bc618e96ab06c15bbe0898436addb0ce46a356e98aba132a0e5c1cb06fd29b6239847914d95b867d390b9050a4152aaec31f2ab9455601f931522aa0dfa909c559242615eab6ecfc107663eeab68c7a70f195a862ab90ea854b0c8c0e682a4ad2f1eacab8548b862a15bc43e887f21b622ec9ea877928c71c64a45531384e64c4a9dcc3150c8a4ee4ac154158f424fea87bc6fd2d591a86231867b06b61a8444e888089a75a5cb50854b140a518c26989ff066643dc50686fb223627dc189946914165b4431e8357106620e486d889d27aa505435256d1ada25a84b4b854b140a43dc50686fb223627dc26989ff28d2282c18983332b8622a44fd82f105de0b4c4fe933f2dc2281ab68d6a12d2e152c50290f7141a1bec88d89f709a627fca34935f141551a632f96dea6bf0c4c5d850f789a627fc19996a12d2e43dc31e865f1b56282a87bc4d313fe152c50296a12b8627ec18882d921ee5b7450550f793fe2ec619990f72741134eb50854b140a4ca450696e90942134c38c871d13fa4d7c4fa817517614d7eb5096972dce5ba4505867b09a61c64a31852527a2233c8b2844907324d7c27f44d3ad425a5cb738a0b2246234486e88cf22ca152c50296e909425a849948a0d2d2e5b9c505854906425b5c26994630eda235446c85250ada125c33d8449089a0e04ad4839901ae132c37981a7028a04fc4fa96d123ce3cc40a689f909fe13ec1a1853b25a617a42fb9469012e0fbab74d6a10a9628149948a0d0a1a281ab73c3210f4a540ab70d0d323aa457c9ea89f913fa1c640f282c889a7152c50296a12d2e5b8450584d3141a1bec88d89f7265252362ed89fea6531e84a4644d38a965a84b4b85492dce27fcb7496eb09a6152c5029697070215242868a07073e50cc0c083ec89a728141c083212dae235446c84d30ca61df499485a2add7145c50056e9ad420c84b708a0b28c6152c50288d511b2) (q (ReplayFast.packedGroup 6 0xdb44cf8dd513921ae466e49c9877e0f541e59064933f37544cf89cb0d7227224e5c36b06da33724e4c36d06d649644d9c3b3077a39220e5c03f0395267e4cf8feb06d60db41d7859507660f244ed8e52933f3fac666859b0b2a16341b6859f133e135c1d9850b13a2278488889b3139619b44f586431ca926ce1b583712aa9267e7f58ccd0b3616341b6836b06e20ecc4cf89d12222132c2af866d139239524cfc58d0b2a0ebc1b68feb07660f24729862b1cae0dac1b8899f099614ac01b84f8933f16342ca83af06da3fac1d983c91ca618ac25b96c31c76267c6cc926b136536663a1836d07660f24729836b05a600dc72c86c9055a366471081f91c3149ae1d7926a93a327444ec850713a5276e98f8cdc939327244ed864313bd49ae6ea8ccd035a125a7f5c36b1c5133361b5836d1fd6375466683b3077e332492552599c8a3f1e1e48e52999b37541b5836d1fd63f1c666924a9f8f37541b5836d1fd63f1c925c36f06e2492a6ecc36b06e2142c2838937257e24aa6ddc3372c9d0b262ac942c822b36ec1b6836b0592496408a85790766375a164cdbb06da0dac16485790766376292cc36d06de0dac1b8910d2e12492e2ba85710a8d36ee1b6836f06d60dc46dd84532e1215dc2b982c9022a151a924d0ff262948ce1b6900a9bab37541b6836b246548f61e69460a46748bc72283b91c8d48be1e183b31ca137561e58dd4a44309cc19193cea42b0c746f451fb81b657028d2c1cd047d44462ae95da9b8f0db41b58629014a0fba6ddcdbb0af215d46e34dbb86d641ec6de8dbb221b15cc2bb91109d1f115c23189cc9bf302841f64df78ad2590a6e3c36b1b8a371c2b891109bab0db41b583d1077e418a6e5c47d284518068fd83c50c01370e317863304cd368e2c385910ce136662db803f234a368a6c6c0f9010d360e250955f272535d638493129ae30c6c322854f0ef535b626693a9099d0df601f837c9ad3156c7474d658bea22126b0c72d09f1350e33d8df499f749546964cef873e13e2662c4fb0e753266311942298ff19ec4ed4c4f91f6190c4764c439b8640bc2048cee937f1ae46d242c985920f0c1d98dca859336e41dc8dbc836f0b240db83af22f6313a0dbc1b71b12310c6a182c903f206e42fc89bf0b8e172c6c88c9918fe365264cc0351afe36743a98609247a223a63fc7710d261a543438d989887360c0db82c90372310a627c1b71b11310e2e68d89137f1dc43b7836d2d6906de64c81b7198921ee2a7948a836f0b240fc8d9105921dc43b785d7078226fc1b585cd233a35fc43d8757241e18243498c430ee21db46ca81b71b19310e34c8d9890f70b244df92330bee07b40f487710ede17341b5919d0782175c44690290222135c6d08d9910f6111c694926b19f527763b785f7058a1d024dfc7d31b0526f63b785f70e6d21463b7956689d301dc07742c99932081c6a18d7f0a720bfc182853f0372170469b84e90c2a18442f486170592214427c82f705fe26f41b089bf13ba313c38d8df893bb0b5c63f8df8937f314c64a87251bf126f63b689a18f5e06c43d8499da816310c60c82d518d521460dc85c11a6e0efc6c444e98372170469b8d431afe13a464c87710ede48cc2d188511b7200d47f5876f133a35843ae8dd8933b35b46ea91ad10121f5c92548518a720bfc182853f10a20edc4de82c91b422684314899d0e4a13e44df49a1934214e429f87250e3a13e44ee49a1860a0bfc16485390a7e13e44d049bd90a20edc298853f1aca1d743ad8629099626f425b8df69acb1dbc6b0c73702d21ce2428c76f1ad217944288dc31ac21cdc39c84d705523fac9109215022135863ae8dc690a335a48d6880910a248e26a1cc99198934de3b8876f06da583a692c36d22193176924922e8f87014c3e14c5b8bd6081a5f2c67b17f922de3a788b69357169c34a860289d30c1417f82c7193214e429f81b9040e17046b089ab0c2a18442f385eb0a0613a466c8db31aea350c4568dd489d30bfc18282c71afe362418482ff04c631746928d71055e13a45f2867d18b5317662e8d2897cb2fa438d8be498bb0ab4274874f18b926ae0dc830505fe0b1c64c82070b8235843b8876f246634dc2d149a193421c6c4d54d3786da0c1417f82c71fd64ae43148d37198e35946968da92672369a69bc5390a7e0db42818d371a4a35b46ba84dd055e268269bc36d1fd614e429f850327c2350c92c8d36a7c30db415589a113561c6c66c8dd51b864ce601a944ea57314e429f836d0a060c1417f82c7133a26fc3928db31aea0aac6a14feb9fd6332c1df8db89fd70ecc1e58cce9ac31dc43b785390bd250f43a04c9999320ebc6b08feb26b60ef46c44feb82fe358464c81f703fa4ce429c853f0a063fac18282ff058e0ebc95c83bd265636a46b68d371baa4c1415584e123e2317468d84c90ecd4ce60bf8c99075e14e429f9430a60b1d2c3ab8db2a5730ef41e48db89ac307f46c84c9983fa364495c81f71ac1323e64c8457191d35866b090fd1afe496c0bf8d28a57307dc0fe81b9111a36446b08d7f260a36842ec92b91b3a1dc499c87571b06182490788851b2a17bc2a28d990d323632982c5d90e9a1824303920f0b5636546c192330a8a363492c86991b1217c46cc52338ee21dbc0dc836b0b9a168a7f5c5d70bb235b27cfd32b08f6) (ReplayFast.packedGroup 6 0x3ba00bc115002e247a086c1150eda271c4b2859b0b1a19d44dd86491b29005e18482e505fe098c4b0810d0a721db42cd858d06da167c1b88dcb091619d400b86bd1b2a1eac4768f3709f225a4492836b2696310c4b8871b12d925a63b6836b139e27cc83689de92c30c2417f82e504ce043422981150eda270435b8d95123e372c24588ed12c225ec879898292c325a44b083f713ab0cf434080dd26e125ee32490f312f523b647688fb0c9223824e0c2e51b7a34342238df4821b0434313810d0eda06c42cd858d0cde2704086876d0b3616343378531220a25ba4b5c9d513ae19144b549c18eda37cc31487ae937f069c076410d88a604543b68965138e26fc0d88937019f26144e04017802e009408680ce9b7b0db46c44ceb86d614c41b795c70869229600b8025019e06dc1b5905f1f4e36f44528cea9d1f166c3b6858d0cea14c4747896f1bb941a618490689f6f449476a42e5939a19e417290c91bb25a9c48c90c905ca19e47db50c985ca4324886c45708ba26ea864d0c905925562864c2e520bf119422b88ec9f6f069c7db4c998cf25a9a495c33909e920f62b6849085cb556449582e50d6220f2495c92b0cf225242a784f506660cfc48c81a712010ed672783b51cb524ae1b7836b08a6417cab5892b2ab2114c22e891f0a2632644a1505faab21a9c229836d06d611741f5891e93e30cc4ac1474993e2417c863874920b5417e3a2875320c127c682f90c90e9a43124bac9ef12e219144f943b5876a39aa4b7c96f13e225d432389cea20b005c1b7836b004a10cc21d847f019541b638d8c42a0d306dc11e43c7878e5062807c32527bd0b7e16f92d09fd706dc18482f704792dd647a8b749faf44640cb4fb79bb213d419f89009e370c549684e8f86de0dac22984331d1d38662a78e18997332e441a4f178a9624aa536d6f308da29b272cc3c11c8d388642b88809c330c546ad483d907a32cc8d44df988ae15ba6f7d0e325c937869b9887e9bbf02949854ce999d20b1a6ecc54d12493756a7583609b8f0d249594daf8e064b2a6ccc3270cc21e2a475c327270d20f624282e58ac223aa147c2d90dc20c5489d828f118a0b9441e4815841a038440a440f88b2103a6b1c55f1a871e9433093fa9a0f19849044d038f4a21e245fd10528a5219643288bf28f5340637e8325054133f618a93bc99bb0c6488b9012999b157c2664c4f8c461b124f1c14d0e3213fa4ecc5fd07dd274e45d9012939b06ac49b49cb822a371c48f495188de15ba164c36d06d6122c6fc41ab85922dd431381aa91d70dbc1b5940e8913038478d42c9835e23ac08a82c913a6254416489cb091123ae16481ab16ea0fa424482c916ea11ec2bc801f11d6272c89f8d0a93971db492548eb8eda005c8da924a85930dbc244855b06d623ac21a8025002e0b2433580ca91d712243b688eb221a254600f8017236a0012475c59b0b2a1224343855b022a15ec2b389cb11ea27044dd88eb12a219ec22c89cc91eb0db41b588f492a70fdc22d937a91eb02941f64489927a254c08a84890b36165434389d9139e116433d8de11bbe23d24ecc59b0b1a19b42ca8687124a19ec321902c92a724f408a8489059218f42c6859b0cde0dac2ac836f086a015c06385950d0e254a4e6c0db1e2d254e46c84670cf6378447ad10d216912262cd85950d0e16342bc84890cda11ec47a89c1031219ec6fa924a891315d42b884530b361654343801f0912492c0c48c4f1b2623d449e818912a523d64e9847b138243ec4a844898b361654343893d0af2350a0d5c36d06d62dd41f783eb023223641b5836d16ea0fac1f789cd199a492c3b684890356246449e95af129112265ba89cd0b3616341b5836d07d611ec1f785790ae23334925876d0cda16542ba8687036e0c2417b83050232045400f859f004a03b44ec848912de090c91f89e3053a1c543b588f4999b114c04081891202036c19f8d62989f045c0024b75822a247a4f5c56509f127361b6836b090e0faa4aec7150ed5122622989c713e2273c244895d189d25be4f589cd0c9225ba4f5c6430c8a25a247ac4530b3616343368595003e0094244868701da27644a988f512b227bc06d8cfd0eae34024a9c025003e03b41b78371189e25744a980db1a0d2576321895d07ee19ec19f80db26e127661b68d031b9e111c6f749d388f6120c475499f8aca13ea421d00f1f4a088c74a47e38232125a1e9c3431b5d04563f183b9022a0f4c1b58ffc87a71f8c1de811506d63ffc1e986b9075e267c21e47e3822a0db41b58ffa822b0ecc1e1923307a604541e483b310860ebc1b68119201a1ae424b43d393b227ac421836d06d604545ba906f079205fc0c0909f1f1e3d2c0fe81fb09725b74b7f89d305060f4c15585170fc52dd61b6836b07660ef4840817f030207ec7c38f4516ea5bfa4f5c36d06d65c2a4f1c36b06e24afa4ecc843030237624e9c36d06d6274c6c189d893c340341e48ffa93b7156c4e8c5650af5229611188a49397007c012923a933f046442148a5881225a2374c033262a16dc14287fd114a1ba2421c36b06da267c4e48ccd075e16542c683bf0796272c31587432e06337401b931f20da41ac421859b0b2a0db41b589e30d0e41a2421c6c907960efc1b6836b0a1614444218fd703f23edc01985b7262a0a14a4449cb86d6))) (q (ReplayFast.packedGroup 6 0x14fc2d682ed0b924aa42d1829d0ba217dc30384f9111e3b2c0008c27039207b401d8c130e4a347a000c017124a16b44b4897912321dbc3b881bb06fa0bb42e485a30ba2181c44888ab111a40a44478ecb0eda06dc18282f725520a7438a84af0a7e14e42fb84f90db624c44aa921909ba000464b8519001607a42a796c517f222e44b8d0db103925566d482831a3524c64988db285db005c49285ad12d225e41be89190376077c2fe81b70ee21dbc17b8539060a14fc14f89710b8a168c2e885f70c0e13e43b3888d192a30b481481ed12aa495462984dd06720bb24b8c1b7060a0bdc14f89250b5a25a44bc89190bfa25c46d68dcf1be2175c8f28285111e22346168ecb20521d9c0e49255000234ec0f084d713b925c649285ad12d225e448c897112aa250c2eb91e5111a224c81487d724aa25ec0bd8d2c92f70a144c68d3f02fa335a4b8c1b7060a0bdc14f892512d225e448c85fd185a1d9c38c897120d22eca4b8c9190eda30bc6d2864518561eac60c83330fa756149ea437d923225a44928da512e225d42d6897906fa369c6dc85d723ca223c44688931d9640a43eb8fcd24aa263468c8d3102fa332a1bec97906fa36a42eb85ad0fa647949458cc7111a345c0be902919f525e63b785390a7e1d0c79b930486fb1d5c9a1897906fa1f4c6c4437d8b5a1dbc29c876d0a7e333c66b8ee123ca0a0444791671d960df48ab87c7095e1c5433b85c30eb2335427c8cd90c92137464b4979a5ea060468a4975836e352a4b8d17b12d124664928969077a24624b7c8b91186436c42c87990d3215ba4b6d1251b3525ae3e682d32b6d214629c853f10a125a649285fd036e0802428c851198925963b785310eda14fc38786770b9213324b0c7590cee476c26649559ba60a146d449259b2224944aa495b802e595461d495592aa1dbc3b88937802e595449b49558eda36944aa861b134125660d887ae92ab005c0db87710ede59542d185ed03fd25260db8d7f1a960a146ce49259b2236940db876f05ee0bfc3b6830502fe060414e81fb058e24944a48943129f1d7caf249498a7e14e427e81b7060a0bdc14e8d7f05fe0c141638d291b420abc2708c14928706dc4a18d4d1aae0a1c68749439a3a0a141458d16927b1acc33749378c2a49a2498c1b71ab20a0c68f49258eba23ea48fc05f077e4b0a48cd17b1b1124363408be4920f17a439b4901822e034247dc76f2a8923d62c3873691db11942b748e19df64394a5f47ed88f233da300c017048208f405487ec8b53005c1a3820f04e6442ca62818d2d9a576401596412bf5163618082f305390dc600b80bf2cc90db600b85c700790b8600b85a900090b265598647166506ae1708354802f06ac49b89cb002e5a2208ac81d21be3cc200bc11503560dc400b82c9036504564e58601066606ac49b811521ba23449ea879911da31fc2868942822b06ac49b858d1202180486788e10a9e005c4e587b706660db447a81151066436c2cd93d50f32138463f48e18356376449b4115ab8211fc47d8cb311c20452476c9cb0c020ccc1b6871909fe05340b48907219e437446887990cf623b2483c9cb06e2256c38e894e8b1b06ac49b860106e223d4229856f10fa438c86d858d0c0206ac49b88f508a615bc43e90db27aa438c48390cf09c224c2483c9cb06e2256c38d895491f747ec47d490186e22402470c60111b30cccac14371939a0dc44e5894286e30db41b8850d1bee24c2452c39b2129180600b89188b571e74a81459f8f6e32ca2cdd0e321b6433c4f193d48b2b1cc4a06458d86660db49ea871909fe053486793a112b10dbe2d5860086d71e8465942ed84de0aea172c47904db0cf46ae40259df2511481a401f868644e200bc017035a069c48088d9121a52fc86e88d11039005e0d6801705ca007c01289bf2385086e24588a4830b1e84695411581b62382086c7ab0c461da200bc10d035a005c2ca859b0b3e16341a28185120223641ae8114802f007c0d695c7000a04342cd85950b1a167c0d38185002e240446c8115aa26243200bc0250b36086c5ba8453002e06c449b835f061a09b408a8901030e24344838949041a0c6c2a7833b05da5ae208ac7a511b2243449e953f120104360d68b75036224dc08a891f0d7204343d081a706d6134c49e90fb12010dae22989370ade1ae424a8881113a21f486d86b90bfa007cae3845305ca0dbc1b5802522a603b431e826503ca1a94476410d822a2dd448f86b9035a571c22981b1126e166c2c6836f0cde272c24a88b51e2e249443f810d12ea144c4b54925836224dc78b856e923f007c0d6834305ca0094af082f3034e515208ac1151bbe247a476c9ef26c226a2086c94911760432452c6230d8504363bd831b120d033e111901a802f166c2c6876d021a19d46ca81b1126e005c086811511da033c16488a491db166c3b6858d0cea44344b289c7137619246ee410d836224dc00b80cf05ca045418482f705fe14c43b6836f06d610cc21a863d021a25944e3831b0a9e1dec45c90db103a25e4133810b002e33aa086cdcb0d660d82067c5310eda166c2c6866f285a3a3a00bc1150eda06c449b859b0b1a114c00b866f019e04344b78d94821b1db42cd858d002e19bc2989104819f259406789c6802f007c0128961002e23b4086848b01dd23b600f8025090a) (q (ReplayFast.packedGroup 6 0x1419088f0800b001448140238f321a5c2b74005acaa008c0de801d037e0c3400a800480470d7cb2a88c5002a3a7c0dc82231f65005600a80230226032a478c30d035a3552462c057224224f446248e9928a1b8449f48c5acaa0c74187858f0b420d7c46288e90e1d2316474809f118a40da474c8e9013e23e2474d2510c521894259809f11e223cc474895f88e6460249ec057224216742c78d570cde24f435a9250927b355cb2a859d0b1e19bc00a802301ee032c18e801d0b4206e4928895f127a189438781a7030203ac5e389771ab23e9c6aecf351fe1356690d80fb1e6a3a425e3cbc7127d355e1af90309aab005400e8023019600124f4c1bd037e0c7cb4892f7061927964f2898f0dc227a2462c8f711f21b84471480f8cd60c9cb48467387261332173c31f002a06f40dc80230ce65a42114c8c1118a203c3e6822905ce0d4a6a9d0d12065353e4a286451205261e04f9654896706bc46a81b1096624544c389969a9b0b4c1ac49878662261ca104997835223f24c3c833129b438c9b744b3835e12cc4718997036206a44c3894d1a97036c7814d3f8aae15ea438c18710e134ee23d857a896706a447e81af09662352698c0150046032c65995dc92a7189492844b38f3e06a44a981af002a007401180ed09664e8c0658d2d1242345c48180b91cf512ce3cf81a912a634a419884b31966240cac6936e896706bc00e80230f3e06a407689531a5200540138d31029624841988187124e154468b936f07ee12cc7644d318b3a163c1239569064e19c2696c55b1b16120432f93c09a5306c448a4d279eba3d6a4a9c8fd12a6243c0d88d21037606fc163817f2ca9254e4878d27036206bc48a879f05de091c48782d31a52540c4888347124e23544848921125a15444a94d29865634841a3893911aa54ac4844d27837606c468f8d21922a0b4c4884d1f82d21352438c3f710e1347637d90ea938b165c0dd85a10e6e0b324e1c9c313161b844e24991932e19144c84977929a03644bb4d1b817613fa68cc7b722d5345e06d88fc92bf06ec0de92510d4e098a4a5c719037606fc697894b02d2475cabd895e9a2b0bbc16342b985a60ae2538c09b039e07fa302c70925f10c0e22e846314e10b760f282dc852b181418e8303052a4f3a686c53b0a8213e2675d0fb154118166758343220e349c1a1831d06c20a548a382370546083ca2e85c319d6344c3028d0d034e3382302c0a9046e0a8c2e1877d041e18bc35486052a2e2702689c267007a0982687c66b0f5d2e2622b8a1a832759cc8278193171134368e18075003d0a561078ceb063a0d0c14a949f2d9a0c3214ac20f052a348a4c1c9c9245e25664d98e44852b0a542dd818124510a561a18ceb0c7a015c8838295041e0c74a2e8049298a25541b086a90c5e260c2a185ef0bce0f4c08591b70cd61d9c4ac4ceb83620c1418e81b7053e1db41a1836119d61ebca9d8701036e1dc43b7820124a207a41764ceb86860c741b087ab19d533ee133959d131133ae18e8305036e0a7414f80010ede1db40a3870d2cf2525266cc1b7061241a411d86a912a9335e00c800f0199333e6d78ec52a4d332e13993da998f051cb504cc58aa61eea660c4610736113a657cf2109be3caa64bc2172db132562a683310c9230ea63fd0e51e61314e2de9172988747ec25a88ec92a7061c4a9416d895205b427e4c3b862a521a1b6c20f06d930be107918d06db098488f836d047530ae8718f30984f5b4c7984c1980660174a359278982b08bc11a830c982717a436a82ec97f30abc1558fd097cb3dcc1568f5e802f02a4024801697671c248754b75864e32bcad3916b0caa0bb21bec5ef22d618bc1be49f3917a18bc379867493df01dc42249e38c5e17c417649df80b200bc6c649dd862a59824ebc3050eda0bdc0db829d0e29273e2b292a0939b012c11982992825048e31880ad07fd005e00b81229397005cb3649c7802e53c24e0c01728fd26fe00b95de82e3005c0b849bb802e4a7a4d4c01724ad268600b926c8dc7005c3714989802e525a4c1c01728f925ee00b92d292f3005ca4d4969802e49924aac0171a25250e00b8d6e807b005c01e48bd802e22f2498c01727b1249600b92049233005c95b472f802e1cba0b9c01702e5223e00b9190904f005ca15463f802e50d2303c017287d16b600b94288187005c06145a3802e46ba2a1c017233914c600b8eda86fb005c41342ed802e168a015c01700550aee18e8dd484e302ec2c883fe822301c48f9400b808e0e42000c96922f6005c1be891912d206ec49285fd036e1dc42a1876f0a7214c429f89790002353c2eb800b04e20aec2fb85a3110a16944a191e5111a40a492a81111a4205f466042bb802e14fc2a181b70a7214c46a7800b03761dc43b784f9192a1d9c2e4919d0b4635540f4868117f109c64b480010a7e150c0db85390a62353c005892512f20df448c85fd05ee0c14138871909f2325461396c70ecd09c600b8969000214fc2a181b70a7214c46a7800b124a175c1b2897906fa24640dd81df0ee21dbc17b876d060a35642fb8f370b4622142d285c5053e47946a98989185e309c44684fb0e6205340fa8c1324120ce45d982bb0c7e09c487a400b836e135c26e84df1ab227746904001802e24944b4897906fa24640dd81b70ee21dbc17b8539060a) (ReplayFast.packedGroup 6 0x542cb858f037606e40d6965505ce02940bf818104021a24000893d06ba00126bfc1b91ff2554479c49ad8a9a266618896a8901f266446f89ac803b06e40de8015003a0c9c11d880f035e57726bdc565230d35e6192871298ff31fc77d4d7588c619fc07089212c71122633f8488878f50641e390b3079a399a694c5551875007600e8d28922b007448a4d6f8a9e23b26acc4791309355e9b396d49aab438c86d95c52776366a6a7c1d124111b8e3d083210dc534c62b087909a5f1b0c31786c49a5b1e7c9624d2181d2039c01581712c110b063128045840e011410042bd85820af4186400d823e0184006498d85022922451c27927f91fee2db8033131a0a143fd4897912e228a68ec11f22e9345e395827b0595341e2af86fb0f3a5b7c32c864d0f1a1d84178860d23660bb23e4c61f2a09105e05684170f9133a63b280370ed5320e2de85bb0f11317601a8c5c985f0f2c9014c15846608b491b4c13823e0abc0aa4bf986622f96a659582978f062c06196cc97670d1c107826103e21db41938bb30186062cafc4bb3864e1db41a3820f2d9a3c4461749e9868e0c0413d8d12819f033c74b4837862220da4a4c311129123162ae88c493af1dbc4eb49d1836e30524e2c7a31a5926d62af8bb293670efc4d943c5878a48f24d5c5d3135526c62ab89d0935f06fc60949978abe34720b6c56902d9264618f95e0931f155c9b6498b864a35d24bec5612dad24e62de8d78883b0bec49c4123883a048a4bcc657264525de1ef929692e71db4a884943a44a250a4b1c4d7250520de169883692930cb4889477f82861dfa122c3110489251616b95d0927f0cf48774939861225e236cc27b0db124de9a68832924f4ca40d94921865e1494226935d10c20b8c9834911985621f2487c3270cd64e0a484c0c72a31240e3b68c8291fb15549f34137826e514a47bc26f237900164f4800487531a3c9fb4351864e341a121c8f701ee1db400a8327048644844f49458848703dc121835d1a6223f2121c32b002a0c9c0de81b912060d2c1a48351124e0ea448782430c7a24e49008908921f240c1a5832b0692249c1a883a9002a0c9c47b80f7016e24dcaee85610cd6248487b88a9250a020405281070fbe20e448883591a42243a49bc8f701ee1edc6984927802a0c9c330969086a323dc4d1813b131e26d418882d306a220cc86d892692670364b1c492d86221fb2493c81d12f924863c787910ebe1eda48dc4d1095924464d88511135d240e8c988f791ee4e8c00a48f7835223da47ec1bd03720c8411d800491ef23f449c8d1721c1237e2a78c3a918f19ec22c88c691b719f45af48d5ab364fd2259c1bf03720c8c14e42b1a7f215ea09bc83321c6436c3e9401d826e007415888d5096600dc314891a8967027c94242b191b624cc00e84b3128a23dc48881370562249c2a9832d062a06fc0dc963b18760d5c36d8835053e22ec19189031a9e237c76a89390aca2484474c7a91b15236e4a288f71222007409b82b1124e154c196831506ae1c7e41d859d90b223b2158c719065a0c540dc9527121e0b4c1588352875311e449c4137803a23dc488859d03761684928893702fe23c2013c2d3062a4c643bc401d91ee244449f80270e3a0072013c8f70b2e168439c401d804e23dc488893f05ae251419681b911d20a0438f84af028e0a8c79e86db026e1f84434801d0a9e33f200ec4af09ae165c00e89330a360ea44e7471f927e25142c785a1124e1c3446d402791ee244449f82d70b2e007401385a1125a1cf438f896302f2252447e496391ee244449f82d70b2e168439e892d0e3e41841a7818f132e1eca474c58f0b421c3c48788e920b922fe2a7831505b222fc89d48f7928a06ec0df8d2f11fa0c5447b814d0662252ea56819491ef06ec16687192801237e488832d128a249c2a9897311be52144a2890327ce5b146a786db127218943d4876a91bf24444968927128a165c2c785a1127e1c3439e82d70e3e236e36f905c9163153ca3d47d3ab8256b49fa424b84963f2a10fc54f2c7500560dd81bf037259544588181130e05fc4b180151a5e33a416689c505de1c6414e821f12960cac3e942b19066436c9ea421f91ee237c46d88e30626366c8689182802b240c49f831302fe06ec0dc801512220cb416b8f631b0e35ec7d08fc51d220ac4419821f1055258e002891492bf20ccac14949829e3dea458d25111621d74b2a81bb02fe0b344788910916349443149655030205fc458493d9ff21d0c0dd81b91eea3f4c7d98f3900ca0aac141803b01224d1c81c875b206d22c60dd893d0eb63fe47ba8fd320723ce427088b0927b06e4151876503725c3401b898b1eae3eca478c8f1127a2f947b1493d85662fe47e248f19fee2fe47b9400591e2001417781bf03720a740c0965491f30c6c322895e91e300141a288fd11f200141a0890f122206b40c38005065609bc49e87ef297e23c446f493d800a0cac8e9890291f300141a1890891e71a0407093ee91e309bc0c391d30fde52fc0d688d4918b11f49c54005800a2314478858f0b421db4387890f11d23672478c8c5000a0bdc1b087ab24a216742c7876d0cde16844a788f10eda25244c88d9491e325244b148c5800a0bdc0df81b924a223141b0875f053d231600282f70eda06fc0dc829d028e5522002c1bd037e)))) (q (q (ReplayFast.packedGroup 6 0x1a04b53506d88c6417e33d96a6930b118c4c248238676118c07088229ff320cc45c83550eaa22c27fbced522c237e27e9c3312cee3cc2653c273194d3f4618a8fcda6c243442c14e19867e0c441ab883321b61e6487195c1088a38626f8c7a52bc13626011968c928f48540d949418f561b7249dc385284924d606b80d4925f129c0df4929864e32cc1c796530b921e2a491c5c9071d247637e83252785245e13d928c9227551c69586fd0b1e1cb43b2490b9312196432688ff8e5a1ca40df48e3842a05c246bc4a729212196318916a90b7199c3c843638e8e1de216ec2dd06c624d225fc09b2a9e025401541738ad205cc0d14369842608449aa436386c615342a5854f124624a44a3836928d24ca449d8df1122d0da64a08369122e0d8c2a589290a2e24742a789470a9a248c286892f0a623f4a1b4c3630a9624a428b891d0a9e251c2a689230a1a24bc298893b034e23fc19f8ff886cb1c0c967436390b624ec1b2845308ca115c22e88d712462474050890b125e0d8c4a08513125212841c095a907da051409f83a100560dc41fd8f3286c7216c49d836508ae248c22e891d08ca235c050890b125e0d8c1b481ad0c46362448b83811252238c0b487312c42060c3b3879d02621b6c4a38865097d238e1b2845d123a115c491846511ae028442d893b1b120e0c229862307e2242c49789130db6188c05094d9183e238c394917d0c7e1afa489c91306ca115c491845d123a119446b80a110b624ec0d68917121624bc699879d128e0c54a3d94dd1fa134ce311876911c63cba485c50d0a0a25044948367870236221b2c365125e15bc43e91771fee035c86d836906ce2074431890b030e53dc47f43658ade21f48bb905f0cf23fdc06b90db06ca135c7e682e9030e23fc40e915f0f2e242c489871909c2058416881f303e2461c6994fcd9f9a21f242dc67b08c6216a834c54d11a221646fc485b86b6216c82f506188a245740cb505f86ca0d9c224505d8eda128437d961711513fe61b283670cf61e64467916508c611227fbc36506ce112a7e9cdf112753f460d288fe9be3118c6f84fcd86d20d9c4314fc5a7ea1114ae04f7b856647b27bbc3f9037d3d7e3d188789ebb5adc4224f5b8aca481a79ec59700560e342664f378e12446a79ac6c11e571bb431f4f21809a440278bc4e11b353b8600085469db71e7c6594df186ca0d9c6f84ecb874a21142c3800f07253b261c9898e9d3f1f341244e8f8bea47a26f9c391071e003c97f4ddf8b120ffa6eed1171da927b6008839293730e24a1949a784e6537a16ec1a905ba23fa4c9c45926e1260636d877b0c7a51e2482d0cd04850b766f98ddd120a1e8c3cf87a7067e0d9c06d8dd3137227b408a936f26fe260487187190e3a20cc4d38249068e0b744c94dd38cf6119c9b849059bbe248c6ee8df319660cfc9b790e31066374cac189049beb59dc9b74ddf9bbe37ce0d788d69be3575c33d93789bbf036cae087f322ca0d941b3845b089537764a38dd3062a06bc88488d69a77156469d4dd98142060a6eac3fb0b2d374e0d889169b9f15a49c94dcb863a467a6dec0dd01b62d826dcc5f5022130661598c189b67074430d8208924303741978465124233dc47682e327d221f26d6c8850345299609d8a649b53115c53e43cd868e07941318301194d0f061e09081076e427a1e0c3cd078241ba4eacd1d0a4a27526d3c63f29e536860e695309b3b15544a84d95868e50226c8c55d0df614bc265956b0946363632981be9b13188c23e83f29aff1a8c89393f4995b156c3c84c3dad563b5a441c883187a32b43738cba9acb097405494bc9a6f1ad489b4d298842594a692c3411b1e50340f283010e32555c1314d2186660c542a783550e9e1d549b393d49a3b0cf42328d078d0213d267cc66322a12f1e1978cf6976715344a84b7586265aa24f2c4e109ba3dda4f1d11b0f69008e41d88591066436c199854f0046237a4e5d6251135270e2318e18937f190c69449bba742119c89449a99eee13747bd428b8516268a393c6c90e8e1c9a4d1d489039126862f4875d0c551b8e2e18631037d001600286e2932b00146904989800a341a4c3c005176525ce0028bc6802f001400b4969800a278a1bec00506f9254e0028b748b5300142d44601800a18021b8c00506e1250e0028d64927b001469b4931800a272a492c0052759246600289be922b00146924171800a05c2472c0051375238e00289a8911f00144d04885800a2622413c00512d120560028972901f00144a1472f800a24c231fc0051249181e00289188b5b001439745a1800a4bca0b9c00502e5165e002888e8b1f00144134531800a18fa259c0050c0d0bb600285ac8187001406142e7800a2212121c0050a6106fe00282ec80570014015406580ca488a0dec8c50a7a56a20ddc681102906e62b08cf8803b1174ad14015897600ec68e4005800a00540dd81b903fe261c0c084b3003a090c6bf88e2803b06ec0dc81ff030205fc0029251127a00540dd81b903fe060425980a5000a00742c785a10e1e40dc6bf89e51386145c4ca4005800a00540de8327122906f6002801d002a06f40df96910c7a015c173912112061cfc4a987b485cf0054b48832b0c7a001400e85970b1e06ec0dc820103fe261c359817f0d121d7416688f113462394121880e800b) (q (ReplayFast.packedGroup 6 0x5a629b9c38907dd4dc6018884ca6db011c8f75367806e42cc1e483d520f636e4733535d82c61ed41939250a5874b0c53f4c37ac6a145c2888999186d4d5694c8738a68b062cac349e38eb2278a62bc4a70cd1216e19386f910b52e6e28b851118ae36ec5cd5343a47e060a89ed13d1a8d4cee19386130ebe48cc3c85259a4b20304015533988c6115c53c532386623ed298cc46d14c1013e120823f009e168a985d17d04094c1e72e8e610d2a397a982c27d27f931ee8e38dbd1de1279e31a89e696db2db45cd4c7982ee05bc0154c2181b62d9260ecc1d184232243738c78983b31ec61186df18394c0e23c846f18e14c061248a12a5fb41b48648a3ca5f341b453c52f7a5f2144c97b52f9822a28ea53bca7b0a2629da97bc115147d21de05b8876a5eb5b0c979d17b1a3d3606199887d1b02221a53aca810a2229d2969d0c91481341e5308be1146a115c68352d18ece1d9431187b4a59714b498052c3950e1b9c52752b98c7606fa50eca1d0a26288295bc1d9293252d2334c6690cae06fa92cd25900554ace34886bca53f1bf488d5297845618ea2e2c397265e16fc2e293ca921b1a3448690b4a51b1d641504291836e0a42945c6b70481396605a822b07fa23fa1e2d41d078a3964831528586662f8619e8be0a507184c30e81be9b5b0d2c6d65279894e13f2936d3350ecd49ae1d083eb0eba13fa274c76d0ad21284a688dcf0de6151c2fa873904864a641fe84e8a4a3534492888a8878309c42a343b587820ed24ced521133a11d475dce671e3203e475d5269a87225e2932c4a1123223fc92ec38b2dd149662d18d50a4a3199c32a88fea49745ec99d9138a37b2434b53519382d24c0a8c8c1cd012a504264fc167193d301e3758c06a307199c38951138cc2447a86fc39909fd3f5e1ff85990b221ce2710c3152d5137d6107823a9b4f2dec2898b82971b152c2a68b8c99631bac6024ca18942157469a4b6d8dce1b7c5b64c9f82ba00aa637c3a107d92f4651a833b01c228d48898a60918b01dc01545e1971e17848d48227139a0c8450386dd11660d0c54c8ac7232655ea2f0c9cd235223146cc82270cc232cc2b688c10dda18942f086c52a46451424848c5940e15b44e691a9196623149ca4b8f834e089a4e6d1a9044e281c3d28b2d034e43ec54c49c58b1a4e5c15148c5993e328465844ad83ca0a32113c2272352369c5c788c5138a4e8c3d19503064a281c57e8333156246f4ac684ac938b1e8ca8183250ab6197c3c4848127464b7ca3486ed138a484c4e6925d009a0e5431186bb0c7e0294102919103052e3e4628a072352089c6d393a3230631bc1998bd11c4237d45c74e21a746460c88c8a9898df31bc88c8b7c97a32f4488c8b469bab036c7eb4da7965a2bf450388c5066619ec86f42d183e20b42499c0db23f619eca8048c58352089e1138b2a8c831e743308d992b4e1bb46d3440d9c421032113d259044e190457e8a0724a246a432f8933165e144c5908517161606f6a5388c5037a5adc6ea49338cbe15843ce92df2ad21e24376863f192e06fc30686bb08a6492c4995259844e46a43208a0724a206cc92bd11b06a2172c10781890696240c6b386d10c7e49564bc81bea4a31bac563464195fa281c320923b162e11bc499cb751561190657e8333044e46a450383270cc248ec232856f2d4e21f433c90e30c820d44107911f009646dc133834b0959190691d893324a25aa469e8640a4a315bcb54887d0c82436c9ea87191b8e464a499c4651265089e5958b2d2352281c57e82270bb62ac2113c479064e089c2b08cb30cd61edc45490f70c825aa4925c54b164119061888ada844f48ec83641c38c82070c1134933a4762b1c4998a98a47b0c4c884523b8a9a2c5a919c6670caa06fa917c88712d70c444b552238bee1d0290dc1e7012a307a90cc6250ed236843b591f52c4654c2902c63d29ba4f9a8d4d1a916614796a5f90e310fa2eca8d4d1a903624792901ccd7236147ce89895bca3db0e3426851e5a352281c0d48afd062a442454c440b86ea102a8d4d1a916562bf450391db862a153c8e9c4652d5112fe30d84bf289146f656d82d9165d46ce1c28436a35f59049e951a99656281c2328a07034e44a454c4de19bc223b225ac8ed096a563a8cec54f0ade458476a5193ace22cba8c8c1f50ed146360e682050ebe0a8a8c1cb1701722ac23fac7f5297d327e23c8c9ea3031ea4ab1511988b6036c88c512586ae4494419514b8c4a1d8a86fc4ad21be1e62788c76f1e2112b69b78a9885bb12b41ca400d85ba00322c2c2dd0b092506108817091830c7c4a048578c320e52429c34b0312198c191820f244a4bf4a2e8feb019218fca628cfa85bf190c2aa934510a6215c86d88c105be4e82080d5c12296040288cd1192b8145d61f585f52719459e31386be9243198ca53467f8cfe24828aec67902ad455e2a68b74a28f18943df4ca188f211bc65048978632379a375c46513a9192e32588970dd526064c08778a253153c2b7912790fa449687191faa24311e46af51178cc63cba889c68108ae4dda6d0c6251b421da2888c45707ee443679880e10d024e02256c0130959441e19990d323a944166599289223543d620882489fef0ccc18989cba1a620724b7c54f1fed008e0118efa8d3f272c4b7869ea1df18fc13350c988ae) (ReplayFast.packedGroup 6 0x275457c854d1bf221f486d917726c213a457249d5ab2614c49448cb2926b11942b484a120ba50ec5828cef15ca35bc18c887d10fe436c8bb88bb0ef21b6cac98af907ee275419c892b157e1e5c33c820f06961c6413384f901ae4582227c3ad089e2bec54889298a96310a227c44f075a219657d85131605113e1d6881508ca00dc57d854b11da21f443f90db22ee22ec8098b05089e2b94af589d51602190455f4815875a2b4a274d29902ea035c8b08dce875b11942b681b30ad2062475d80370ada24d46e984a1075a1db4193855f0a8e058c6fb8bb70bea20543db8661125213a43c8481590ca20521d6c4a11bee2edc1cc85f50e3244f494c80d7075a14942a7844b167a3a7c430513d8e325844ac9965d075942ce2a68ae89ba724d475d8dd3216644f42a588ed110e1f344ea824912522b3289ecdd313aa24a456250b39d7624d46e9856d0f6e460c659967327822eda6e9d65711da21fc44388bb0f9a4e2c8098249167924d62b481891d762b848598ae30eda44f456c84a10abe151c1fa833313aa2aec1a5892915be24d46e951618732112a89ecebb15c242cc571854b13aa41b455d892915bd42ce6b788870f9a348275dc4650ada3aec0d9505d864e058c9284ebb8ad2062475d8311006e42cc2a4854d0a9633bc19389d521ae44f49bd905d163544f65628641164933be2a485690312595cb2e84a12b2649a40ed8cef123142ce4cc8eba889f1cc41a4929902ea50ec93180d704564b2c2538399073e4cfc42d844f246606fc18086790c753aee2b681b30ad2062475d85490a9e15342a58ae315ae2b64193905c9d7700dc476887d21b63aec19989d527422aec3208ade9d7723b443f88bb10fa436c2b68ae328f61b6c19987970e324b4201bc03713fe00dc7908eba9433117450c4f2188ba280275dc56d250e00dc75d96eb14193aee01b84d313f627d42b788870f9a35344fe873125324bcc9ca4c8b95a62c146038b02986f27545b14c2595422a3454f8c07a7fe2f868b08d6e92a325444dbc54f160925466218a90925f152c57d40378ada00dc0d9490d8192496201bc465006d1f960ed94d0806f00dc250890d0ad20624000856d12a21f940b18e8f176e373c94c85f526b61ecc05d96110032003c49789b68fcb00dc25085690312058c7478bb71b9e1cb49ad80bb0032003c3f289b78ada12440668dfa92a30624330855f064e4dec3c88163125213a2497c55d2dd2151c92184131d751f962ae926903b71cb4932403788ca076c01b963483b7076c48687e512530c9c1a5925706a2444c9c380d48fcb15b4486803703b60c9c33087e50922446ca138929293a1ccc9aa8713136e53d42e5814b2a2e4702494d42702c62edc27f84a723d21c4c06a85cb26d51f96486803703b6058c19386610fca4a64747852d094e1e443899427265a1a449c147e59916446c2b0949d045659ac790843883b700dcb1a81632cae076c1a580d5249613fc38c963e83b7309401bc465121a15b40ed8491006e0f1e3ce8cb2806f595c48681db0ada124401b856f10fa436c3f28663125212a41e380c1019200ac4a8816317c21e5c38c84ff22f601c460f4037acae198c9618c07006e30da3f2c1630cc615a41a580d51d1e1f941e380c91b5900de30c860d006e1abc5db8979125d30de64c86bc980f4b0c0b186630ad21ae449484a9078e03246d68c3692a307ac68f492982c615a45db84fb0e5a4d6c475c0bb10af58bc0c143c7a9f608fa0edc90d0ad2076c3ce8641125232cc4758d992ce614b40b18bb709f61c643ad935b078e44f20edd1bd0ad2076c0b192c312a2035474784a910ae36b492593bc90af254442b80d497db1894b104951a5861444b2b834b1c42301a0edc90d02c615a48598e8f094e12a442b834b1b5a492c9ca888f0eba1afcb0c863f03b64e048ff48579d1e243496194f50a2214f429689510cc62fb442b8432a1674b0c06a834b0c4a30de2888bed90f6301a4a8c9512d1a301a486c56d092e11945f68163186e53446e784a126b617d4747935501aa1edc2c5834b1cce18ac48683d5216530de5f696350ada2fb461b87b71966322a8c1c3270a5a129c3c6918322d53a3e0b18569176e3a3c27d535d8b8218aa61bc4652cae30dc961d65725853c7e1ca90cc97db11942b6849717da12849ae8163176e373c396936723d253dc4864bed9e3e46f25f5d67317d6144463b826d17d92fae4ea8beaa37b2bdc2888afa9e3f4eb4232939719663c7c8de5397a75a11942b6849702c63c7c8de911b0cd615844f1822b2cd610e406491009e3f058c2b48189041e0d2c06a8903272e4e54b618f1f09f54e5e8bd8d1f23d2164c396816d04fd46f6b39939723794eb6b2b856d092e1ed49d6834b01aa03a49dd939527831c641d6c8ed075a4f529ded71d008e5c229ddc0bb22f2164c2c3872d0e2a1d829d6c56d0f6a1194b2b890d272f14444cc8ad8a72b066c27f538da0463be407e8e3694bf29a428b8a5ea707186c35f4c2d95c2145c56a4c25acae4e0c9c68c250a2630b29c6c3112cae5a0c1978357106a22ec9c5851120262c4a9c5cb2922762c9a9c3c04b236d322eb398c8b27064b0e4cc8ad4a2c7458c961538388ea30da9c0d333047d4dee33096dea6f311bc3fa537782c62edc9658767094e57242194951acae20ec42c856f12a2))) (q (q (ReplayFast.packedGroup 6 0x1bac55f490d854a020c0138bd11a0e28d408a8a1713c624325e8c2a5004e34f4b2b808317a2341e15280271a7a322e04196571a3a2afa5e8cbd11a0e269c50b491192220d6a302c55f0c092fae06d80dd16a90a962b687b701060a945338a3509a6009c2b687b504da4a7c98c42a58ada1edc013856d0fd606cc0b1856928b20c8caa38cef0f6a4a7c37e8beb19161254396875d2466495c06a958b05492fae04180270ada1ed494f9303036633bc5f5510f8646443a893c26503f21afa866c52d25c13c7e0bb816f24b134464fc8f3113e92ede0a395aa94fb0cb41978a3294ef4bdc50e4a7587fa49022e2c213037d07669198d2a81130fc41f786b7265e08fc02691ba810715b40d98083004e058c3f585691b5a0224064820f004e0c8c0b187eb0ad236b40eb823a810707642b68027011244f4041881483b3009c2b681b3134e076404485c51b42278e33187591a21171604481d90ada009c89e81b301062434a218163259608ac331847d1ad610e42e287eb0646035492c82fb221d24365db84a702c613fc9658663121a1d943b487010c4618348bc81bf001e25e41ca86af219924360b184ff04564b2c5db86630fd6278c486847d1ad610e42e29258921b129c33187eb121a161c1d1839524b203bc06094f8921b47a448680d505f253824f1c32303ae03240a194d6921b198c0df80bb12f2003c3588f1e83b3020c2b68027011244f40ec868d12f220541c1c9e311fe1c0430f876a83b315b4013913d0366058c01387eb064615b45db84ff094e2754346897928860e7c6b58669037e07641c191c1121a53e24eacbb7094e058c27f929f0f6a1d943b487010bd606fc458c68d12f1171606080ee811302242b69126823f0c8c97740898112009c91a811e82a317d42f483f0823f17140419442811317142b68083092a22c499c856d0366009c0b187eb0ad236b40a1802d031e020c26b96e51ea23e54a21811f075e0274733805b02a20222458c5c50106134c97e8a76854b53d419196ad0a5a13ec1d091c10b460a4415245c58ada06cc0b180270fd615a48d78027230634f42b6808309a6171422984910c4621ec9698a7c8b8b15b401381b3134e460c6d080270ada06cc8c18d3d0ac6516404184d314ea171496892510db636a445889d51185171631181630fd615a419187592986495c06a91b70b8a4adc93583eb11fe00ac27587710162151a92bc75905f25aac946932f2be949462b680271a7a06ccaa381630106134c27f92d104560e7c380872f037e084c64c863a94eb009c8c18d3d010629d479092510eba21ea928c0270ada06cc0b184ff22f653228ffccd70481460e2b680270366058c3f58569230646be107834b1b5a03540a195352c95460e04184d325fa4be2645d2cb1915458625084f900f6481a89ec55d094206cc0c4856924d212840a38163176e462c93789431b9d449e89381b2a0bb128482e40838ada06cc04191278942009c82ec163176e373c6e9d447014a4d6a677c4a1028e36bc0b18bb71b9e36e40c1488197260b945ac44e98bd613fa0e2c4792401020e2b681b30106009c440885309d207143b68cef0a9623b443e90db1ba533be3758ac4838b595c476887f110e22ec3e681c489d3214c94f965709d12206041856d11021edc659965711da221c3e68cef1a4241b459d4cefa0da2ce2440c02719de020c232929f2cae041647688810fbe0412677ccef20ba144c592867f1589417659c867f159933be0418027253e595c47688870f9a41b467740838ada06cc82e967311da21fc45d887d21b6009c19181890106449c107834b244a517431f826304ce52dc31e86610e5e4f9c59e81f32d45449eb3988ed20ba221c3e6887f117621f486d8027038a1db46e9c323224e1bac9ea8acd0e3a2af20e2c1c519872cf42898b28838b3beca3d8acd0dbe2b12099cb3d05ae2bd2041c569110e1f342328027050208742b684951986374c1a594c50f6e058c6d68f95005a075c0a18fa71ea2047c09980830ffe07126e9c56d08ca1254661802706460d646e99127a5e20d248d792989ba7449c33f8dd2a24f2ce416b8af0a0bb15b40d980272ce623b444087df08ca417469e81052ce613a647688870f9a1bac274505d91da22043ef8465004e4174082c34b0fd6058c06a888501ae050c0828182a0bb347475dd06d15953a7e54794bf157937de6fb8513152e52fc5624df7959a52fc54f4dd3959a0b5c55e4cef96763bec5654c8ba6761d9a49aca9d297e2b2a274d68d159d113e2b08930875b1b7cb1d428f851e144428b8b26851f2c242898b1082632cf428b8b12804f0eb44ff856d004e06ca01bc3f708ae112a013c44f006e13a41d68027141a04c450790f509a60d6c6fc8a0b0a62280a098c4d322760a3c461813110b256ac49a4027889e00dc27484a1075a134c82e943b141e27f40138d4d0db620ecac989d590b224d66fc8a0289d30eb42748815941a144c50244e98ada06cc01b844f075a134c8368a0b0c4613a432083c713f2432450144e989a628148368a0b141e1b9c43d802708a6115c4fe816314061cc4115866326ed113e4fd83ad806e0eb422784e9152220546458c430ada15344ea8af8902b449c4768d6f0a9a2c14a728af889d311942b48189006e113c2508815075a15b449a8b0319161db42af854707ea) (ReplayFast.packedGroup 6 0x258426740eb804e0c7c07595e1082d2d5e8a893870479105e0758027063e15b436e841719660d8417d8b570cc2090466b86252ac61da424891c5084f0294a03441796ae18940758027063e0d8417d8b570dba1da4447872d0482105c88b8cd72332029460f4417804e15b4075831f16ae1da43b5888f2aba172c36286bd06c20bec12084170cf2114c19582ff05fa1b74248888b084e490490c84a1099a06041da969f09e92d5e07580270ada2d5c18f81a701e21a3436e91450c522d840528979092a37ec1038cd723892d5e232856d092e03ac8114a678ed60fac53383f094db29b425b84b903023d3a536d077030212ec7a04a67808e5aea38ad31b09f1135603a806b040d03ae01380eb0e2a13544d38343041e0c7c3149135014a082410381b704ba07a403a8979227e06fc47f830d0da21d9a26ac9a70c52135405281b70411269e1a1820f0f560c7c8e183d30be604bc898868706da1dc406480c1193e079c05282df8306220492c412f87a6470c2f98343052a083c3d087ab063e04bc898912f0d0e344c3b8823d03f2350416f495581e224d60d38026921b14ac29b843a8e2b03ac013856d034e03c4339c629014a08240e88207245258a43d087ab063e1a3433983a122fa59d43988169267e523c68b818304f21c542649259092a453a339c3ef07e212542118979084223fc12084ff1ad605742d145d18b0e4502094cb571b762f8a075c001004e1eac07583430252069c26a85d1019203047928c9f041e2554015924b1aca025427f875d040d174618f9135034e0d0c107915100da37d432b830d11fe3c9414a92f504fe4cd4898876703f2007a26ac343052a083c3d087ab063e135466b91b7002658a453886010c3e079431e866d00ae166413f922689ab0d0c107831f22a201b46fa85c70cda0c342cc862f02d6007c13f934103ee05740c141298686083c000831f23860f4c2f981e70252135406480c124b2327c44094e7030619a40fb920889ab083c6fa836d1aa2073ca73802a8253083c6a083d306860a5400087a10f560c7c09782df0c3e07e4094920885bf58a48da80cd061a008499a9644825f0d0c107831f22a2171c094cdc30cd903ae0138001063e0b7c094812f00d6069cae591691ede03ac8e485c7222a08ec32b818d03fa07dc47f8d1f0ece4cd41ae830c825f04a416f809b012a49640ae812f0eba185468d412f89aa04a404d82df012a49640ae84a9004e069c3d5856d030204bc13c8c47040208dc346849708ca31ea26ac129030204a404d82df012a49640ae84a9004e069c3d087ab063e135c2b6812f060209f413c82410b8e311c31e86570cd223fc2e887670d1a125c23286db1ed219cc6de84d50a9e33aa26ac56f27361352339cefd1d9a47c477144d59b7a47446104129804e552c16f80270f5615b4339875f0eba187c30a84d50192030464f8183259613fc1158497004e069c3d087ab0252165c03e8d1f0d1a1194486854f159e474459d490d8ade21f487190db1d3e57ac49a4129872a10cc33495470252052a339c001063e48a410482072c52074433980c1045a327c0c1835d110249640a581eb00fa4e4c27f853b134d22060c591588ce71eac26a42df8ce622040fe86150c3e1d7401387ab14da1e84b2e831f034e026c04a91bb0cda084c11d80bb0dd602dc27f82df029a299a440c027034e03c42b680270f5612646fd8cd70ce61d74536888122f213fa440c027034e1e84b2e87ab029a05a40bd890d231a1bac53388808ce7009caa580270ada58a43d5849917fe322c0c0817f0ce61cc43ac96a52a6119ce250876725961bfc3394c8b8dd62b142888ac097ff58a4000831f245208241038dfb046e519466b822d019a0d74186802117fe4bd4623d17d238a13fa5ffc16903ea49b25e8c6c31a5e1a424aed1f512b92d868a294930c5254c42e588fe85bf0b7c5b04b5991fe1da22e3c2410b8e08ea26ac4971bf507c6a73866882ef07c40bb84d496a3083c8d8823b0482171c336862f2811299e2b7887d21c65712440cb6516a22d8444b8b5885bf2d9416f888093ab11e42378bfe934f23fcacf94e292a305bc2d182bc921b45f43ae85ed2be213fa3b0c61b188d0a9618c8b0483b30e841f841cb8c4a1af44478768820b19742c485871a9e4aca041c3d50792391a013c56d0366009c82e808310ca009c2b681d9020a06cc3f589e302c65102082c083004e04142698a6708c619ec6e4892b142e269c5294105820a10040ec82a5004e0a0410e856d03660d2c3f589e301aa075c0a1964b013a011c3f1846520f63d447d384b9039504160ec8083004e15b4b399303020a06ca0ecc56d0366009c15281d9134e36821c1c0e12c6d07662b6802703b21a344bc81b3070627520ecc0832ce6076451a8a6714c20e8e236826c83b3009caa382a519161bf480781d90a5a14ac3968d610ec20e7c1d19178854b009c2b682a5121a5a543d9890d004e0a94b4a808319de25444ff42a5854a009c2b6890d17a2214c0d94bd1854a2434013856d17a252043d94bd1854a083c013890d244a0c8caad954717a2348c35b941f0e5d2f4604191bc93c715a40b18dac921b15b43db80270f6a1bf43b682a50f7a15a41a594c502c6530c6d642a5804e243415296950ada1ecc0e69526921b020c48689e314c6144c53449e38106)) (q (ReplayFast.packedGroup 6 0x207c24b84650cd61a3411e81fd18f5010e03c8089008602940bf84a1013606040b9852b1ad905ce5cd9392808701e404480eb02e6010a0ecc83d159905ce25080a5013602540bf8181188e1d841c984cd09a2360c965807f8bea5842021c08900fe157c03c84a1008602940c084cd099e1c141c94043808e010c266407f81d615b43d740798112009c1ae80eb063e15b403c807f024a198c6d996191e3e33fc39987351d3e06fc120897901821ab40c1944d0b2d04963d7911b0cd6586478f8cff0e6a22c4121407f811201e42ae84a1004e03ac2b6807f0f4a36cc53681d90d72081c914917d024a108c0608c9f0996477427f412580f215b401380eb011201fc0ec86b9245211f4229866314da1e941ae831f048208440b980eb02490766013856d01d6022403c807f14da1e941ae8dfb018205cc64f8183028e165c094862703b104a62328125ad0604942a78130824b1fd4612407f89420d7418f807f1bf601b424b9593070256a447794e30f5e0336121839f0c2e0fba03fc0c90182327c0c1859700fe0e8462d407f89fe01fc2fb96111a3501e6044802706ba03ac18f856d00f203343d28db3024a189c1048207036e073c0f681eb05c2254409486b70d623a7c7889237252e06fa094c2e1036e4a640758dfb182a59742328889159a22243fa8c36824b04942488dfa824b05a40008db3024a07b48bd939309fe14ec39985c5246d04966d98ed7059a081c0ff8be3058e47743598ec5045a26bc297863a819b0d7418f81290f5e12542af831f1bf605a409291b50d1a3b8c0c1813f019a168c0568f11093205441cf861703da17ea24cc55f24661e4431d82428253000424c8dfb0f5e157c0b48125236a04a427f855f0e661cd49198c210f2248dc1098242824b12840268049099901e6044802701d615b40928bff0f4a36cc3138207245245f41f8845300f213fc6e787192cba15bc43e90db1b36309203cd17d094207d403c84f9233214ac2c9817b0e1e133a5ffcecd06ba0c7c24a8dfb236a1ebc3b6855f0d1a2ffc91f8cd71a3a008410881cd046e0c3499a879097ff157c25084cf099a1df45ff83f10c2e090cb08821324be18ea5ffd17d2462081a092c56d092204946d9802714da0e4c000808909420d7418f8dfb236a33bc66b80cd0d6600841088d23061a567c8bc93352df213e2536c00f039e0824b3d81fe824b009c075856d09322ffc6fd4089811229b40928c8b82d2026c645412594da0224092802706ba03ac2b68d0708fa1ebc346866b2c3225e478f8cff0e661cd40df86211a19358678f8cfe9a0f29b40448125004e0d742b68169092e198c35c86b11b665864103897919fe07b46fb4a6d94da02946834a6d811204940758a6d08fa32c40c18d6122361584335868d12f23d44914861712613d46b17949d188e13fc1ee82069ac3009c0d380eb2cae3582766c00f039e3472658c16702ba34740e7925894db0224092802706ba03ac18f8a6d0f4a1ae491482070cc65864658928b0422327c42b8c4694db04942b68496907b2b3c89d8aba81130494013856d107a542c0b4835d063e124424a86b91b660224536928b073e3a7e1808213059637de39981be8db3129c36c483d824a15b4a858027024a0c7c2b6883d092a1ae4b4e8088907b20f40924dc383ea13ea68ec20903fe185c8cc4cff859a33fc1654d0d83a2082267fc27903d649624e2c1cd1389316e8be8c5a92c32c4c45d896099df335c103827d0b2646625ffccd700020d746778593025209f42f485ed1a1a29c40ff93c50f5e03341168903004209fa13ec35d063e58a41049229236a033411680212b7904a68bd8c5a824b009c1ae80eb063e04943d281290cc658645ff80c1193e09f467f8c8b812a322a67fc0270cc658645ff80c1193e3fac1ae831f0306341c91a8627029637dc104427d8cc658640608c9f1962029404a818124b24ff4180827d047a07f435f92952ac132c6b0c80c1193e060c74f962f039a48a49e28cff22fa314c27f4bff9bf608fc21b80a5265504a601381250f4a0d7418f96331b8604a40b48a6d00820294b0191b5000208440568f112d3615bc43e90db173613fc38c8735246e1e4c39787610cf24ae25cdd17b26b60b32536cbff0d66228e11b82088253370c0138cd7024a1e941ae80eb063e04a402080a502fe0604b0191b500024ccc623802104221d8418691f92d3629b427f94832b3d04a66e181251736228c0944b9b99ae311c0c18a71278a4a02094c027034e1e94b1980eb029a5a6c5cd8d1d0251228e313969d114529b604a80a526b602ec8bc88892c7a29b46584d658a5a14ac965935b09f50496013835d01d60c7c2b68d071aca370c06480c1014a327c76681251dc70e840f5807e824b3b3405280c10192327c0c1925903160494a7182cb058e1ebc0a887330eda06fc60a862104113b3605280c10192327c0c18e9f074235acb1783ed02a248440e693b712f20b9c67f4e9f8192496462381ff036e37de11688809b87341c0528dfa9acb009c07581a72ce63586476887d21c637da451c3ed07e20134310839682df05bc4514d1ba2361eba683c0eb051d33be8cc8c2098b7316c6104c8b8302228c92c46d98e661b62610c20726ba07fa5ffc31f02d2060c024923f237600840e6814a97c7081c0ff85c1255925869c78b10882f) (ReplayFast.packedGroup 6 0x10c0b98d63034e072c269878301e2128433980a50c4e07ac0f68db30412060cb1482e11d3e06dc09f92591e2248dc387872f037e13fc965822b009e132c31d93270cf212245c493f511a24374688448989ea222419e8a3e868b010c01380cd02e6358c0d381cb09a61e0c1a284530ce60294313917d07e10d162b7887f11760d1408a84888f0728dc3408115067a286427a4673814a189c10341cb8086009c06684d30f560c7c1b0832b039619e43128769111e558c22984f4891328fc52093ff14610d165108a1327fe288a0b9c0270086069c53b80cd004e05cc18f83450dba3682213c7191a8d05ce0218027068a03342b6848902e60c7c6cc932d0cc201d4213944282e736643308cb3063e1b74ad383610dda0becab181cb02e61242244c043004e069c53b8027019a0d1418f86dd243110a62f584f8884f1a44af143458086009c06681a70f5629da037d229039a0bac0c0829d04e601ba0f7c0e1147d07467988a3e839f011c1cb41298a9a0e8a092c47304d90336013954b004e0c7c06686dd008604a409281a7014a22cc26982fb0d1a073c2148cb30f0600948be81d1039a2edcb7887eb2b1235ac92c41d19966009c0d3804314ee56acac9838102f60fbc49c84fe839f1a3499c81ce824b04a4013831f019a1b740218b6106c20d14092417396e2109a092c8b102e64ce409241cf824a153453c8a390912286a0b9d67f26525962092c125085209b48888a78824b287c1368a10819b009caa58173019a322c02181730252033494c8027068215b40e7812514ed073e1a086290e6208240e78d60819b04a405281730252009c2b681d10d1a25e4339883d0f5e446c0668935039a113c0f78d1c926b446ca138934819b0e040664935a2fa4664b0894c683a305cc09480270ada0c7c1ae8ecd280e07fc10381d10c2e1a3441e87af12f2446c0df9611126a32c427f493587420f741ec9259086e08b4a7341298086009c0d383030251228e399828c885328f46e48a1080df01bc0bf8c4682e7010c99c89350253134c2b7887d21c63442082c5e3183103ae5ca89d0808703ac0138043132103ae021810501d6009c09481a701e20c7c1b082fb0f0602946598ed3271a03042148c9f2aba060c0e881cd02e6564c2cb91dd1ad504a6013831f0086041465980eb034e03c41b082f905f61e0c451897f0cc6348c094497f81e215b424b938c914705fc0c0809527fa496242fc681182104160218105004e069c078885f12fe029431395e311463b4a42fc0f10ada125442f497f8ada5a6c248902280f301e427f485f88ca3c6442f8dbc92ab037406d8b62820b2554082481f8c3606fa082c043004e0c7c08285e724561a3434886af042626bc11e4105804e010c075831f0dba0d8417d868d103e33940828b71040e25fca7f4b718be600f48ff9198935f07f49c6497f92ee17c45e8481fa25a17bc905478b86823c4203ad16b0f16157ca13404b850a5c12021c0270086083c1a181a7009601d467c95990096009c021807519f2083c2b680eb103e069c1a1825d0d5a46c44b0c97f040d1136107912d04fe13f42a0830c80eb15b401380eb0086012c40f81a7089a007c03a91b1107a4542226c56d004e03ac021804b103e035c14a81a7041e0c7c33c825d0f5e20f488d9151047a172c3c180c1193e44c48d88713012a01dc5f184ff07020fb48968453113e149422690f11a49227e2b7887d21b6349240fc343063e470c1e9875319f203241e2c20f226a079c1e2863e8ea7470c1e98295041e0c7c3d7912f107a44c488d9151047a1c4c3c181e7018207dc2cb85fb993e060a1e2d4e724b1012e01380430686083c075831f0ada01b402581691e222ddc1e28a6d24661cbc3d743c58086012c0c9c20f1a81012e013831f00860a541078343034e03ac02580d714da064c3d286a90d661adcb2e801f00ea480c11d81f71ace0f1423283f1073215bc43e962716e10f16b2e863d041e5a6c6cf80bb078a15bc43f88bb16261dd458886e115a9064e0138043009629b406b806d052a069c1a1820f01d60c7c2b687af12061df4901849508ca3c9411d827f2b3e164c898801f00ea07e40fb819307e2413c1cc8bff21c2227a0c9c20f1b3e02ec1e284ff029a05ec2fd81928097009c021806d052a083c075831f0ada470c1e985f3172e1a4c3d286b10d5a1aa44d791511fd608f466b804b03ee36cc13e881f0daa1194b2e84d71fe240643a9856f10fe25841d783f30c123b9caad496181760e4c1e28960972f010c01391c300da0a541a1820f01d60c7c2b687af120644c413f963106d91d4e3a68753216d2e569a7827e96ef07cc0444b71972e23b443e90db22ee00dc5ca936116e1227e5bb8339113d2ffe6548ba916af15346214a6d841e0c7c5ab49af8686083c48189510d0a1eba4a8c343041e0c7c913830d0d0e1aa47f5483d8cc6343a036c05700da1d8631e94648e731b945ce45fb894233322e2c39f0bd213fa0b9d65702e623b224cc4a7134907662c5913282e721fc45d96570dd60762021c0272a96010a044c735059901e62538738808701e4052804300f20224250802701d605cc3d286632c3202540bf818119164964623926f023e4ff43b0881e82e7010c03c80890942009c075831f0ada069c04d809502fe060492c918b24de1fac9fe838b0602)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24de49b8354984f069454d910305b2079409b41bb83762b224b0c02b0b2e258260ccb3529761c74b02883321b6366c5ca4c0b8f3a30620ddc1bb172b069454d41bb83762aca5a4d6df172a4eaa45ec1a5169122ce04f8c1e85932cd416c88bd1e6105de1648b18827b05dc09e88b288a30ccca9c42c995fe114459982c914e2069454d8aef2a822cac5d18add06220b4c5d84ba38fd605da164cb330592500a228c09f034a33ec6868cff1746302c798868107ee03843f98c2722ca114c22a8c8f08a218a41cc83f099ff33fc5644d0d8d1a1edc6868ba3022a302a686cac91a0f19f481a4cff813e069454d83330cfa441c9fb82e30622233c56e88132bfa4f1267dcac91666440c8834a7183ca553c0c980e501c629c40154177841e05da4b4c4ff259625a48b54cf981265042677c13d028600aa0bbd19102ed229637083191aad20c638d88a489cb1394228440b9062102a672cfb7273d33661ba8eaa919b0fdc466499387ee19ec4c9440b8aa20fdc22a840a919b15446544821a7ee0c4416c8d5289b7155c26742b78fde136c3dd41ab86621c7416b937f27aa035c46688d304ca20843e681df03560ada666c455184d27be2238e94874b27bc1d24cb1aca603cc3624cab8b1e45aa654c49d105a4e7a15cc7250571322e1898caa98f710c41244c5ba0e20f2c72e49ef93de314a4acc9c912b1314e2f88c4fa2f6099261bc3f30bd60fb2117c22f0b190a2e2db828a984b118c90048bda1ca58123b1c6250d861b1469786590b5a1d8c37688bd2bfd306637e8d2b0cb219342d6914a91c70c8c0c4834904e64f0cae7829f29c6538414885ad11c53056330956297ff104448b4bb9a5ca2ee21c1c4570705240e10a8a7882e309cc1a481891206084419194e302e1265618082f3054125063b685a891c7250492342c183ca0b044ca8d4111c64a9a5f1cda3234505c637e94e12b9e16b40b8930e89c70fdc33d91232742112427182e90f752e5e8af8a8e972b196432685ac904f1a045b1430b904e0c2c2d44363862a0ccc6908ff9106a436c45d836327a92e4e2328b74971319ec5af4b778f42403a2cac4910d8505d60ba859496e3074c1044b61818620f25a8c46f23392a16342953c94f30d1c8cf4425884a27f253bc0e301ca00aa536c315154129064f88aa48217261c085883c946f11b42378a3c93e727ccb2e4a238e62043250dc463172527ce994967293a31a0422e84f4937302e4544472f94921afa165c65d27e5033616582cd060209e413d81ed03d61cbc06643b584123b141da424ba03a092c77849af8dfa1d924d3cdc309f126469e88a8a92ff0bb4a4849618abe26e24a8c87d122d013e232804e926b153486449178a9a37e2181c4650605244e32e93829217119499c4291852e0a42256c347095922ce19193c8916305148f6489f8f56445a447c79d12250d061a08dca911316ec69b42a586220a9241ec3272225178600f85e08e571cac48b47918eb6314a3c1c073249901b607b806c849b0c4c1264229862608a23b0c33129991d4e1a58cfa8e23170c4f945a9864616a2387d69515ad1b4619386610f211ade18a8b1e8be7118c58045c788c6115c63844d58a9a2b0a244c64311bd0e0e19d8382889b1c746a343d3959e3b5455143c5865e560a1b6d5d715950d1655e8d4d15750b7e48596de84fb122c627417781864452066c0c3048103262a78e2080df15346a3404f88ae2982021c3fd2d6100f6b2882a50e21009e6e683ee803f009c18f804f2bc2009c027801f007a069c67c820f068656643568043236209744b0404399f2032418f8343078a0f4a01ec027009e007c1a1820f063e01bc01e81691e222ddc39780cc807b010c013801f0f4a5964027806f034e0a543d58343041e0c7c01e80d71e4a574c66c830d266a29b435986b702ee15bc827887d2c4e28820bbcb89254a4dfa097c71d13f900f6013804f003e010c3d2965900de1eac107831f23860f4c33c86850d521ac4356895122a23fac11e81f704fa1b4401e80eb88ae280a01ec92b209e296a00fc027009e0d0c1078043063e15b40d38295003e05a45bb84d3007a03ac3a98f250f5e20f488d81e502d644d4a06860109aa228c34389a10e2618d4a578453113d03ae0b48b77034e0d0c0bb8d1725ea19a44d38ce122a100f60278027003e05a45bb8343041e0c7c2b6806f1e2200f43d79233019b29b46a0403d834e0d0c18f87a102ee1cc45a8812e803f013c02180270ada007c01e8295034e0d0c107831f0f5e20f43a9876d22a23c94300959901d6059c898853b089900f60d3803d01ae03320b9cc9f00ee13ea075c343041e0c7c8a88feb23e65662066c9f521c2282a01ec343041e0c7c8e183d3134e44c42f980010cd20db4b0c823d018207dc64f81e705bd007e013804f052a069c1a1820f00860c7c2b68495267203ac3d7803d01ae29b4792920302e61df4b66823b120609fc898801f03f2413a01ec343063e470c1e9912f226200f41b69465019903ae14a81a70686083c18f87a1025e29b479292032d9a171c075823a857707dc0c14173950a438451040cd8686083c18f91511fd658c4ade406f80ae1d84b66404f804e05cc027814700de073415d406f804e03340b9804f028e01ba0e5c11513f101be18f811f0d6601ba027c027063e03341a281690682) (q (ReplayFast.packedGroup 6 0x55c455480d115f63d8457b80b919b1071637e8325103634c40e28b0086cb27fc5828bf7003e261c57e8ae522be234442c83651b3a2be21b2c98715ca457c46791650d0203742828cc115f60d9457b4bf7a1e62aa25ebc98115f52ef638d8af2972b066c95d41c58c7a07125c8c33d23aa4e7c59c4b7f917626020b8c1a502e12d86236963e94fb2b6c2858ad494a3031c331968b1211050695d8141025649ba526c1cd1211291e2868513164128e61b891b2946315843358d0c945302d4472467f842235420b8c67f157605c433f89f882e319fc0b88a29146217842868acc946f14145624a31959a2a8c232894516ea2af42a5898b158928a633f8171159a28a4567467f8cfe1bac4fd4a298a9e0d8a33fc6eb0cfe05c45188a37069e143428982270c0a3fdc5144a379fee28b2518c01f069e192c1134a2f8a9a2c724e5c50b1621238e2a58b268cff05c43758a0f09a60d3c1978a0d075a1434113905d1409192e2868a0c82e3192c33f85e111c6272c5188d3d253e05c42698a3914fa28cc51b8a2e9397238c33f864b13f634f494f84d314160e8c50148e38cfe178432586eb157634f494f817113aa13541998a2f157919fe471867f13f223344fb467f91c619fc2ed8aa291c7192c1a788e3139628f4518879d111e21e411385051475272e471864b13f60d3c50589f718161e74447831310f2089c19789ca945f1c946a348e38c961bac55d86fd15962a8c40d879d2ae213545fb8b7491bf457c553464b8c96237c4fd8abb08f20cbc7688ae291bf238c4c38a2f11be008c4fc48df862a153c23c87ed178e237a517ca0f0cfe2b3a471c8e31b122b3a471d651220d16be19985ae8c97192c4714987864606241a482731b8e5384a7185ac91c71fc44fc48df865a2af23f8d1db159d192e4c3864b0dd6294452685e1065e153cb1d94010db6142c38c94d9148d16be2a78ed108de14142d7464b8dd6192c50547218e0654cc989876b0eca09dc3f8464b8dd6261c50784d3065e1784b1d94010a161b6c38c872511c6536452a45af862a0d5cb1d88df1066436c2d794010f321c8432549878dd6261a4e5c3571066141486d915f14ad261e1978a2f139525ce349856d05ca07142a4863d1a192336189910690371e742cfc561201d09be259859e84630cec9ce422184de0c5c41a8221103608c2451c48b07e520ae24583f09033157479e4221906620d441588bb04411b460ad91ce8b3f10dc453838b1eed102e009800f02f10b1e9a083290619020e163808318b50b1e1e183cf07a23922105ce5d077a39420ddc051072505de5eb850717a903d62f781be81271db44c3910b01ca25ca039c1bb064e05dc3308093223624249c2848504264bec039969505da4cac30794b90be202841f8407382ee06ec0498661090a031c19393850422447cb7383c7013e046c0d28dd101ea01cc12782b504162bfa127c2fb06020b1a049c1ad15fe069454d81bb02ee093c5ca89411a7a20f405b83512d2a4cbc2cf87eb16c2024c59a8aef0e3a366c58c8b2308162c32049c093091631ba2cfc1bb02ee093c69e81a52b225a5459a833316322c8c4668b2a849f2bfc0dd81770b3e1e74330827d0c82069412786d118622f7c6668c288da306ec0bb8641177a2c622cfc1bb02ee2e541a881c102160ad42cf855f15fe2bbc56e817703761b4436d8b3506221c74118881927a9167e0dd8b9502ee042c15a835103822bfc56e8b3506222bbc591871d04de1b94abb93d485931cecb0885f51b9d093e5bf8b91177a2daa105cc2715b905de0bb82c90376446c37c86ed064e031c335911f0d1a25e40df8cb30ebe1e8404f82072c36077c0dd890f04160c9c063866b223e2ccc942867b0f32233c409824f159105de0d681bb0b3e05da164c1ad02ed06ee55981a51a3206ecb738aff0592346419281bb2af21bd438385610cbe43dc6a98aef11462a6c59a8ac90c7e06aa6a9c2c91536354c64781151591354e1998d19059206ec2b0865f21ee2a6c59a8b2b273e234c3e683c5194e2b2269bc6350a850b2668c82c90f3a06ec32f84852ac506ee0d68aff035a06ec58c42c985922aca690d6bf01a6165ca7e4d1581c650ba60cc2f11a2909e613c813f274d0b260d68add034a2bfc1648aef153631ec59a48a398322bba164c2c915b90f361a3809f03ca51241e688a30c3618fa164c1a505922bfc59a833315362b2416c8317126d0b260d282c915fd34763ce85610cbe121496f8f350f1127a63ce83472dbe091c326865913d20bcc2d695f71a25346e1b88cbe9a3306b49f68afe9a2311fca3c4d0f986e090a164c2c91535343619290f71a3133fe38c9192997f10dc21c838d07f600aa46bc6f511ad1c16382925c889f19942274225841a0f1465f822499f709a41088cee972b2b2408a8b94977b06ec0bb8cfb1779333634083f7199933ee330879d04fa2b24586845507ee44345ca4c27a8be0c4457795b116692ef659a82d915920c44819897192e220ca45ec2f9097b0c0413b8d12837712f40dd81770f3a027c9f18625183e07a43b591f50b96163c30344bd984e06ec25e8bbd17b6440c45e82d722ba06aa25ecc27172a2bbc18994bb097a2cd2613c1770376309c654c09f0c4a5122613c1bb034a56441998b35184e2b744c58b230aa2323c59583f71951323e13981691b1d) (ReplayFast.packedGroup 6 0x25fa227c5870b12113a062c5370a5603145d0440f8c86103a4d9c46327b925664ac89c913663f1a5cacb951109354e0f48615040d028e31284850146081ca2583f08b9f1bc414c85ce94bb119452e4d3d8a5a4ed25b8c09916e1325e13282610bce10722e7d15b12f5150e2328a0e842f0c745428217096631ac13082670d06150c38581d50b9d31ae1808c6b0839085e18e86ad26ca099418082170bda59e40df4931864a197cabc85610e0e1bd431f8c970d7e18444984cf7819610ea639c6170c4206fa615c1892af930960e995cd0b190bb61a58189244e0bb41504c0983d2185c10340e981d2039c1a581890412081c12a81d3138101e603c84fa97e70c74af04bb7890a0c9432f95790e0e1bd431f8c9704ca1afc2f682ec9743046c0238434888f425c78c844721692e3610a8d509717162c2c3874096fb2e646b88b4496c718a41044b4f855a2bc2490c0c712412d3691d8a9926f22c5a526c62707e1287650182e51635286e58a8513163928663bf86728047084c01148238a262832011c02316aa05c441149a7a62206fa4b8c4751431208e0d68822824b2eac0928b8a90471bac4fa402380462d540b88971126a208a4b8c82322222a42411c1151529206e3818ccf028e188c050848b1bb2536427b83f08eff45f44d3435b96060b2e28b8af6843f02a401540238046084e08a8b5483af0bec17793850bc1008e0118b5502e2075c1098b7d10362e844b88efa842705c45aa802303ae3284011817116aa075c0b88b551522206c10f84850fd625c410983c51511084e1918663270a031c1658a510efe168c10988ff1ad5087e00f8971169d075e54c96bd09422a440eb8147176e49bc36d821f149a178210fc211065e594410f8cf708ba2e2a108c54f1541075e1ad83252af2197cae18823090a286c9c2890914a2084414d81d70bf702842fd4a1b94363fdc5a24a1b8a263fdc5a648238dd628721d1c54b152d0d6e32f95c31b4d008e0118b2d00462d541ad923b07462c5a1adc02310462d540b8835b1aea286a5adc54f1661286e5ad83250dfa34c431e8c2486b7286c5d0854f16fa3bec41d885906b5286e5be929f119a2d1a46acb250a222c3a244c4571635008e0b88b55004609b608a8a9c8047208c5aa817111aa008c6ba826d065e1222136ca1b0c0a2e341364a1b88da286a011cd7500452446aa383250dfa34c4332865311fe2d8c0df402380460c9437e8d310c7a0cbc6d548d596aa05c454888d50b8e2fcc639891097e71814b47826c91ab05c45aa882315222fcc19286fd1a6218f4332865311fe1d9c2fe867d11a92fce650965712212d96063823e9047208c5968b5516ca208c6ba8afc90472d545b28bf3104635d419d8b3b16720c546158ff890472c045aa882316092fce5b28bf317fa2ce4289860516492ff66ba8b5497e72c045b28b550c0a24bc4884b6582e22a640b88b5516ca2a4454e802380462a82244ca9509122a825b2c1710c0a5af25adc8231901287e2328463143d033606384850c4a027c4598cf525d6046c974873102d24cfc17880cc96ab2aec519cb5b02e228cc5aa8b6515152fa618e8d532a652d960d6854f188627e25aacb55159e1bf44478b3f2d2e2b1c2838ac096ab2a2c5658b3f16a7152c6e44b3f959e4ca45624a3396b62cfc5b28323157e2d4c5198bfd157928ce5ad8b3f16ca2afc5aa8a3316a60aa45f48beb158e2b146b081472a4e36bc65083af29aa075c1c94be9967e2fcc55f4a3396a60c8c3b98be914662ff61399533158928ce3f88a3297d355042f04b53975e2fa45f98abd18122d4a5f4cbaf0552360c5f94baf8a0a17825b2cb3f0a9e2d6c0b8856d16aa2afc1988be90e062ebc8a38b650f792ebe3b987b5292633a45d793b917f92fa65ad8be91a7a367c5a98ac49b3f30245628d838a22358656080a10c4620ac8be88b29a7b2cfc55f91db13f130160a1818297e736245654befa28e2d96459809f03ea511a5aac17115152d4e2828ac6967f2d6c0b88b3f159e4a7c26a8a8b16a64a7c26a8d3d1d752d4e69e8dc917e52cfe6c18171180a2b3c04f9447029a18144c58b3f16ca2fba59fcb5516a62cfa686c623105530160b88b5b151630145674c098e6205a404f86252a5a4f8a602cbe9111e302c5638bebaa822af25f4cabf1b3a3aea5b2d0cf21c620cc5f54b638c2a1d9a5a9c33316ba2d4cac2915e96b72b345b181ad16b614342f04b5b96b62a8c686877313f22d44561850d23522edcb414b63959a2d6c2a78363157d2d6e0b88b5b159e35845b18c090a0a30144c5954117d12d8e2868ac696b72d8c5b2850d0a262d743028b5a9b3b152c5624d8382e21ef2208c41113e1359e0b48735059a17e427f4991a1b626426b0c6051a1a2b326abc66b018e46926a9c2f92c292fae4f88aa2838b2fac51a4171838a05c40d38abe9a3315845bb4d0d8a262b122c9c5932bd907160e28171034e2b4a13fc6d704fd33665718aa51ab22b7a666d6c51549011610080452c1531be43c8147138b0c8c4e24c6b83aa597a0e2c1a50389319e97486be98b7319c286850b18d530c622e8af6984b309463e41c582e2069c0e243658a0a143459341c5838a0d9400f8c27960625ce2868afc86cb2fdc4ff41c593fe0d940e28c2712e62c02613caf90dfa0c944ff879d1a7a223c3908d2b201e))) (q (ReplayFast.packedGroup 6 0x48544ff8afd15ee1fac050862310560e842e7896f15f11ac6b2b86b11b922cea358c68502be595c2b6831b0d4206b43da86b106624ee446a8b250a0a2cb42c68af129ba5b1436d94928d63271c58046a1930a282a342c15f2cae15b41478815198606b43d98685091621941b1833106361a84579934d266d1a86a6e877b0c7a189c36246859986261459c851316491a0e8bd859a8b9f02fca1b802a8b3b013c2b687af17e606ca2b1cb251ab22ca20afc15f2cae310a0afc0f72cae013c2b1859d02be2d1490a850516962d1c23c858d12562d022cec563009e167490a8aa11ab22a722cec0f702bd163639891928ac7013cb5e44b5948e0d945974447955e144c55b406b80d63382180cdef15e50ab636d821115425b142ce88c2854f143455b42998a9e2ae20f9c503096a2efa0e7c9b92c9a2d0a0cec46501b658da0a1c27312ae050c677415f8ada013c0d94143831a240a027c1a5009d03a628689ca809f52ac0f981432cba069c1a581890ada03a40bf80a50302026c00082a7009e057c667951b054626542b181fd03ee1dac3b3826104c61ed40d0868513ce1a0c492415f834e07cc0a1965d01d205fc052809b054e013c04a8845044e15b424887010e06073c6b5856f10fe22ec0af97090a0a2c220afc7030de21c0436d856d0f6a1d7c31f86bf0c7a1dd4649404f844e15b424887b30e762e84027969b1b520d8cb3440e9828615b4074950f054e057c0ce876b0eca524c312937d199e1244b3e890b212e42e483d8e6700be30ba0ced50f054e07cc0d3834b031215b43da8c1f24361894a2582091276069c153822701a20d2cb2589950306099c47286b1016a0fc46fd96af2cfa25646d5415f834e543c1538227028607cc1a5856d0f661cec6c182ad028e5494b2d8b95132a075487740e9828607cc0d3856d01d22dc438086f10e06089c2b1815f06020824314924f0c2a06fc14c8625092205ec0ce4299869615b4b25818313ae30ac2c690ef2636242c24a8635088d057e3818701069606243af8d53041206dc2e740e9834e0a6407481471b0503a60a1829903e6069c2b687b3044e0ab4068964b03062a14769815f230e03a431384912e3a143453940e982860a640f981a70ada1ecc11382ad2c962a140c1815f230e0344769965d01d215bc286845307e259a214cc163180a0a9a074c1f3034e15b43d9814301a208240db829901d23b4c6cf419d92162e820a1c14303e6069c1a5856d0d423584a87819d02fe060415181fd03ee1dac3b387b5132a098c130868525c622120cecd61044e1d0c2b6819d292633a43b587650c4a5c349be92c70606125c85a90b91cce425c2ee850510d61fec7ca8fa7033607e4132419daa1e35841a581890ada1ed460f921b0c4a512c3b38209244606dc369819d12770a4410a8cee833b15b43da8227069606240c1964b24de0674472942f171a1ac4921951d130614146498a6f18ca1c2e232887a8d43050c0f981a70e062dc4113850b0a0a2c24052862904120c060e9834b031206dc14c915b05362ef20a1c1f3034e15b43d9834b0286543c15382270e76360ca69814724ee596ca928b9503aa1a843a485030e16085418090ef060615ba385c02b012a079c10346a183f2325a153c7eb13c5050e0f981a70696050c11382a729a6051c38586f70a1a140c3508b951276085418090ef0ade114c17683029277534c472802b012a511a350c1f30a06051c0d382270696003c04d81d32c96163487783010ade114c49d83028a07153c59e430190fa436c18042a783e6050c0d38d8282870d2c2b4816301aa1fac82e89e32b1258f40a1809b03a60a9c8f48503094e1c34ada82088603457c57942ed870256a4af985352d6e50940bf809d1b590a9e04e818283e71db419282a704e605844ab92f123ae08540f98cef05d90a9e15386fd2a1e0c9435080d1060215b435082a71a72125451486fd2a1e069c6b0822718ee142c6d5c50514dd34e637e879d2add31de0528629229e1d9c5c5839694531a8415386fd1452242cb4d879d292528a635080d1054e1bf4a8781a71ac2089c192850518ee0c06a698d39028e54cc5ca8dad2d5e0c045144c77ace615bc43e90db22be2baa350c2a70dfa543c0d38d61044e0c946988c771b42119415386fd2a1e0c946988c770c7a55e43504c77a9a634e46d78b951b5a10bc5c688e48d43069c6b082270a0a1a849ee8b248d4324bc3508c769b4f19ec63b4da18a0a28126b0c56902c61fac6d681432bde0a8a153c1a71ac22dc439d8d830696570c38482a72cb6365c32c8b950602344a6cfc87d21b627fc8af93d714b5360e1b282269ad7115cb4d8a029ac3069c2b687b716e2089c6b082ad8e7615b4485849521760ab48bf84dd212d358619285610f1a1bd4227878f0ca606fc0f488790eda0d2c0c4856d1ac20ab418180a518e643a4102829b05262ef6186821511ca060a156c73b21763f9482a82ad1779358637a844f0ca606fc0f485610eda125c20a80a518e630ac102829b03052e867ca84e121752dc62b481630fd636b40a1809b0305289e6538af29393310c513492b8cf624aa4e3c54f1b9127064c28aa08293550457540bf842a038c1fd80bf0169026623f8f3280ab0dc4015838d0292026402a497f840e08240f382e116e2081c01589c7138207a4913841d0956) (q (ReplayFast.packedGroup 6 0x51c027856d0286015438195270b3a05fc0ea80e3029a354c0728133219e438c43e81e703e605e40a0965d199e15bc314845328e5079e38181ad0c0a328440d8ccf0f6a524a099c14301460154071952703aa167438181ad028e013c0998549136e43ac0f941338146050c02a80e50b3a05340718703035a013c09981790282333c31487bf0e32479a072c1470e06265407281e7274a098417c953283e7570c68082f904ea4f1c25e41338b3a0534099831d0add04ce650881b0b8d01560a180e303e60cdc2e783130146050c02a81330a9e16345978af3029e4b946dd87ef08a6142c45d8b111daa260458e458d8146050c0f983370b9e0154099831306623fe487190cf029a1672099cb3d0a1a2cc202ac31306621fac2ce814d02ce433c3b087ef21c622ec0998ff91daa2c7405f805483e7050c0f980a30c0a16322e7c0a303e60cdc55b85cf05320d8c55c45cf90f2570c4c586a903562a9a2cec09f288d0cde0518143035a051c04f80e315522b9461383370c0a060c582814d032a1fbc1ad88bb2b563b5457c458d81c6027c3b6832510f2570c6cb86a90d66196439d82f91a2a25fa0f9c0a3028606b40a3856d013e07cc2ce80e30b9e0cc42c68183029a2f922c6c3310b1a528486740e384e60794aa789572b4a00ac07182151a81173e4db85cf0d0a15bc2298c5b0306053435886d31172438c0ca8337188a143462546d386363b546b8898118e11ac6640850d19111a1643e887f063a438c45d86851ae231249728c7c8d0b32040a78c4c8b9f2f2c2868bc48b3b06b43db887883e7050c04f80a3028e18146478183029a07cc19890cf21c6257c2c6d4db157107ce0a181ad0146181418e84a1028e26dc2b7858d160a0c6c0f9926f0b8d07ce36d87791172438c0f9458d97962f2428b8db1178256ac5e1431d90fa438c86781f3832a0cdc572414383e6013c2b68947028615b402780a303e6098c8d4831d0366051c38184270ade27cc28592772d3d109e485927706050c76027856d0f82329c0a1856d009e028c0f98263235221f487192e510fe051c2ce84270d61098e0a38ca1199e18a405281b30f7e060c90a84f7092a0fc210bc14d2c02258a0f9c04f0ada06cc0a18217235207cc2a78ca72a822bd20f9c58d06860c740a182172352173c0f980a3028e15bc28684530d0a22e459e96c506361b6c3bd95250542265431e81d504ee18fc35f81f904c5085e027856d0366323c05184a10b1a050c0a3831d0686578436985490a9e140cb2e84cf15ea1c7437b937f01ae085a369c31d014612842e781f30b1a051c2b784530eea0c6c36988b92d8a1dec36d863d2a4a0a84268926f03aa09dc762863f22cd1dd664780a30286051c3ba90dd11a22cf49b08a5c8eeb57140a68183014a04c2369c0a30d0b051c21345cf90fa028c0a3804f0ada06cc213c343063a436c87196270fa607a421341f3828607cc15391a883e7050c0518147191e0a642e781f31459173e28b89c90e3a479c0a68183014a2aaa2cec8bb15ea35c4578458d82861672213cc6b0dee26520a1c0a3009e15b449381431a0606ca0a1c0a3084e181443c89cd028654340744427814621f43848147132a365c17c96268287242c2868a2f0add028e02784271512028c2e781430dfa109c2c6888f0f3a33a4ab88bcd0a0a55045dd45cf884e111a2c6c427089f2abc5a98ab4884f028c027844f084e2a5cb5e8505111e2a62213c04f089e0e8c0518a97153a109c54883132d7a141454c8911152a11b4b544427889e013c54e83a3014606b44fa84792d7a050c3d08a8f135e0ce421344b5973214145cf444f8146113c69c844f0b1a0c4c3428513144e028c289854b0b1a36042b78453096a208c2378931163912d625a87eb051e173c48b8a1a8d0b2c9c7e68ca715d51636051858d0d0a223c6058afd2a822b92342c58d10c9173e245865f176e02fc0728a39005516361928df0889f028c2c6844f0913176c592444f8b9e050c189854b0d0a2bc46c095410ade2cb446a844f09111a162a5831308c6356a2e7c3310b9e2c9cac1883321b64f5c9b08d9b164233fc57545cf8a26176c59c4143864a1db40a1891c8b1b163457d8b25035a43ec502458d8a962d4c58081ad067e0674505444faa8e1bf4192844f1a62194c47f815fa5061d9a051c04f01462a24051815f2cae163434289f7155e06b4554965106c62adc369856f0a0a14442298ab115561fac05086232a3a0e842e7891715591b4e43e8d81269a2a9a358cbb917891a162c680a302be27dc55a81ad13862aa22c6cab90147057cb2b804f01462a84b5e8a9713ea141428881ad15322a4c54887eb01420ccc9dc8a9d0c4620ac1d085cf12de2a52051c15f2cae1a1435892150146283c5948b050a0a14441898b3116261fac2c680a10c46122c57a83f11b020e842b785cf08ae2c7a051c6850d624854b2b831b0da62bec0518b090a162c842c68aeb0e033604378c45d0add028e358815f0da62814342921501462bea369c31b0d621a140c3815f2cae141428886d30e02028c585858d15ce3604a6e856f2d8a1b6c25886250de21d9a051c77501463254b6547758c46122c05083f307e21fac1d085cf29451c0628285110da60c6c0c38a071402163431189fd10f65374b6286db09625364378c71926fe366c21f882c8da7) (ReplayFast.packedGroup 6 0x2c020a1c04f2cc6176c552962b156d02760b8836d06220ccc1ab883321b6050a009c56d0292069400981a70512058413c809d058e11946d6853506522c041998ed116761becb74850b07022c3a194c329084e0a648368aa8884f35642ed8b04813b1574008800f028a0e3440c81830a7a010404e87e308690ca60a4804f0df622c46d685352dd20e0425e85db060758b455242c7941652344fb4289954e2bc42ed8ae482b33da426f900a8027004c02781a702b214341318b028347165cad441859f26137c84a415985522a9413b8ad306725612009c1a7034a052425a801304c60db2009c149034a12d40d382a9009e15b40c287b506520a2437786ff002605640d3856d0f6a0d2c15484d7034a05241638dad034604fc25283032c950b1e0d3856d0f6a0d2c15484d7034a05240c4804f0a6a0b1c0c18303ab521f8c1818ba124465302163c5390a6e0ca42ae88ef09920b1c91382150cde33da0acd413069606240ac817f266a489c48c86150411004e0a486ff0dde0d2c2ae81a50312013c2b680110026003c0a2838d266a2064aa992270a7a25ec33794f90866010424b928326e617d43b442898292069402788b1084e0a240a4855d034a013c2b684cb1b9a0e0424b83032dc106160a481a5096a013c37d88b1084e0614144c535094a36b20c2c1490df622c40d284b5034e1574027856d0e0a132c0ee8381092e0c0c7d3853320a20a24285818515ed109e45881a7033605ec4728b8d09a249dc2138dcd08463e9c025853320a10db61b689fe8a670b4c25ec50b15ed12d602789fb154a2b7c19c95950c7a1914571932911522b4c18790d688c702841b344518df60284688838108fe30dc3328d9088971a343da90350d0219ec51e430188c628f217cc1a7155105260a481a5155e281417c81a715f60cccac188331076436c8bb885927aa1c641808163140a0d2c06a80d708ca23b42928337a1be112a17cc14905f2069c57d42f982922c840d28a05155e013c56c833304c6560c575883321b64f5417c8301a1e62b1217cc1610601052617c8149034a0cdc0d3836d97ee2afa19bc1a713fd0be60a48171034a05d4188854b23a505d64fb8ff713f105260d281a70a0a089c0b182f9029250343988864829306940d3804f0a9605240ba89f7063b11944cc4175809e06942a581a70a0a089c0a482f90a962e4c0b181751066436c9ea83018e3250320bac24902ea283217cc04f0a96069c0a4834b01aa035c0b182f915ca27fc19c88ed08ca13d46a3887d10fe19e433d87190e3a45dc45d8b011606404c27f8b0507321e7401b8af90cbe53ca17cc54b05f227dc553871f1a990be60b1854b11b220cc41a883b21b622ec42c90130ade150c9ea8719045605b44f1856f08a623b42ed891714163c84501865f070a59aa0a4c14915a50ab646f88d9054d05260a48aa4854f457c5724277a2be2b420a4c14916e9098e8af90d11a9908965638b1720d2207210bc2d305b22bca0f3cafd158e3fdc5584195941e43cc567418585a611420a4c46513f5050e40e836c8267368c8fe412588165afc3e580d281cb107431d405588c619ec6bf404f81ca15240a180550502013c0b88a3304222ddc807879d15122a444668a9c81cb061409980e502860a0402a804f004605c451981e7024a2fbc2828194824b0a040278023146605c40a180e50266079c28580550ada1ed40a487030eca524c38c8b79280204920f3c281009e008c282813301ca050c02a817114662a5ca9395c3038218f41128a90832b142c0a48b7b170e2e7419794012c76188ca3141858502013c0b887bd026706b4099414989ae141425a8b9d16fa191433e833d0d3d04ce140804f01ca050c02a8171026605245f481f282930a0402780230a0a050c0b88a9681cb050c14080e482870a04027811514650506282814882670a0402a804f0046135c5bb85331a321e840c286fd0eda1d943b5861f0c4a368c33885990c660d043a0405580aa0a04027802302e20ab2072c04f02e22a2202ac281009e008c28680e500aa28cc099814118fe2c0a0a0c50d1fa63222072c1ad00aa0a04027802314661434281833b033a283202ac281009e28cc02a80231316039428681332cc60f14180883282670a0402782a70045039614080551a06262c0278a330676051c0118217032a43744688b908147141454b40558502013c1b28022809f15b402780a300aa04cc38181e704c606b42ce809f01c603945488143151208445508a8f02f20cb40a093b9199e2a743149407289620aa131c56d009e028c0998055124e098c90a91470e322a44a008aa084c7013c05181330ada249c02a827683cf079c1314143828e262c30289271a021674072966e82670154051804f02662a2454f8313028608441b18aa082872a7c4c58fcd151d04ce02a804f026606b454841338266050c8d48055009e0ab62868a9e84ef2a240f9caa1153a35644fa41438146051c38488792b86365c4ca82f904ee050c2c786a92a51050e051813310f2273402780550ada287c0a1950d092e262c54f8a930e760e9441841438e1254940ea95c30ce218bc0a1850d1705050e3848147132a262c9b28a8f153a2a5406b8339132504ce02a80a3028e013c2508605151204cc93782ad13e904ce02780a300aa2a243028aa113ea2d4454a40558146)))) (q (q (ReplayFast.packedGroup 6 0x7456a962b162114ce2868ae089a31f347da89f1156d12f61568055009e0caca34803d0822114497a84b10912153c5718af51a9a0b4c25ac8330d0604da258c04f1626386456a4489809e11fc378836d910e1f341b6447f8e022b42228c04f15b638645984411809e135c2858a7d1c322c4a1b6cd4d13e22a9a195c013009e2a3405f830308c6111c1958a9e86072a4c285851708ba2a6454f82df25ea0844547922f0add01561818b0106062aa402a836d060633cc55f405586da0c0c15680131602052402a8af8829315346e44055817e2c042f981491b9219ec467852516be459422484df15fa111c57b83bd00a90db61b6830385da0c0c2088acb1fa62ad2208c30308220bb221fc18d01d510462088d75154510464f888330626004c88389908607104418182ed156a109c58d441186062ad4176804f15be104405f82ad08a22cb42238b0f0a2e2ce422e856f0a9e10fc59d44518a1a142c59c8b0f08a2113e70c8b3a8607113c0278302889f0bb44f888330897436c9e8444781420e0423f95ab07da0e842cb443f8df622c405f84a1132e1c142cb81dd19f10f4e2a68a94878b2b1cb158acc865758ac54c42f980262a22156c2ad05f22bea164c2c903450be628882ad0656013c43282f915ed0db60098a90868b438c86d8f172b890cae1568013125e2a446e48b00855b0cac1b6804f055a2abc288844705f22aaa156cfd3087e0f14b398331009e0d143f790e3117620cc43e8d4d1f6a15bc22982ad078a113a1a2c3310896257a156cac3068a0f4c1568acc889f245cb6583cd15d1112e1988197078a59cc208856f21b656e221fc3c5009e10ce56b84278822245a1e2c331009e12141e28aa5155e109c41988b91a9a3ed48098aa7156e0ab455c44278662438c86d8197084e3cc45514427955e152c21395b90add109e0278aa510fe221c45d87cd20263ed455c8d1d156d0f1619884270866152cb2b843f10660f147da8ac51a3a238a21fd0e3087e438c867814d21b6197c24283311a3a2c9cb1587990f2e1f4c59086790e32166c11586bf22f60f64b35443f9e622b12219c3312cee0cc40cb84110ade11144af90db27e9109e198804f15b2257c871854b0662061c02781971e622d54208856f0a26111421f8ae11a3a2b8c3cc88cb117633142588ccc86db0cac2278489065610442a5856f066227c441990e321b656e40cb432b85da004c0278a972d7a144454982f98142188c4518dcd27c50bb60098a890bb62a72164d3e30c4a1cba156c79d0ec50a266548a8e8347027c08d4175a7422b7a0b2c14b031649fa0b1c165068e1b44015414996024f4454841438e462832075c55d0a8e0fec40c4013834e052400981a5044e15a40b192070286068c07584652cba1c64027856f2c7e0a2443f873111762c0c554817527fe0bb2144d63f1a8e0ce457240eb8286069407581430292004c0d28227034615a40b192070e325974b1f89fe8347052400981a5044e12840a1804f0ada157c15682df0df6265c24a890b0996051409f8dcd13c63e9c0b8901f050a3fc20a1c1a70292069400982890312013c2b682270ad2058c25084fb240e0be43d98143034655cc94c82ff05923b7cac996e926b6490c209899c8347068c17c84a10ad2058c27d8e8f00ee03bc213959307f602a48a188b4828705240d28013044e068c0b882f90ad2058c9038719051215b4269844b084e55cc94c836d06560b243cb959311a6297c4b58142884f068c250856902c613ec2ae8e8f00ee03bc1c0847d28ed0db60b195730656351a0d1c4a10ad2058c27d834b01aa3a3c03b80e703450be6250856902c613ec90385f503121db476f83f90486564cb748e8f134a55cc1778d30855b15a40b19207094213ec0c4876d0abe4904156929904f23a3c03b80b112c10ab62b48163240e128427d855f0592133c2658145027e37346dc8dad26121dfc1024289971e06f62ae81890ad2058c25084fb240e1f943b883f9248105d6232817518364d2c611417596ea03242a68c328027004c23281a502ea03ac009c01302ea2ab42a681a7009e2a944cc8aa88027069c0098175009e06f4b31962b145e2dd2009c1a702ea004c0a4804f037a0a24156965d05da2d445ba8af885db2dd458242ad93121e7438c8b49055a2be4572854d2dd90ab613190b316e906f656b915715a505d60de8175002611940278aa502920be4b158ab728d2032455c41bd834e05d423282ed037a153c2868b75160506f617681490026013c1569663034a0524b158b3d0cbe06f44e54329ac56098c57942ed82920694009804f055a0bb42a78b750ade21f486d82a705820db2176c14928d20694582833304c6560c57a883302c20d2486d8d1727aa1c6428584dd09c20b34589847d037a5a047c442ad95a60cccac18ed110662b8c86d946927ae2b820bac1a513ee004c1568329034e069426b8149009e27fc04e826313fa058413c817508a63c841b3818105d90ca60d2804f13f50ab60d38289834a134c2b788870f9a21f486d89ff055a58fc1e281610e3250344fc414388ba2952009c013034a242c2b6849501a2069c144814306522c6c8ab8ab48653013c2ed8aa5135a2ab2144c1a7034a0b1a0a1caf915522c0432380b90cf63ad45f18eb6813b5b6c4fd4013834e0694027809d0026050c56f8b392c56) (q (ReplayFast.packedGroup 6 0x7400282df02064ca410887ab19d21b6c0f988c32d8a2a820f9c013042221644b8856e8207004c54e810300262702081c013153a004c00e800505be27d423c804f151a4ca454f81f3075e12bc052850d15320ab446588cf11a220343ef9165113a2164081856f152a14941c0867b08921a8c1cc89d8855b47549b08a8b151e05a469241f385be004c0f9801d0026001454993290a2e2a7a002c2ad000a2aba156c005055a0b7c2a58c4313ed0be66e48a2a855b0be4002c2ad000a0074009804f152e0e0c20684252cae2c9c56c8de116511096b7396730f4a0c845938b15067e11bc6a3871d0dba2baa156c00505be00740098425140a2a5c2b1965716520c6c3d5912908ea2c24ab8810d0db61c641564425800a0074009877306420e0c20696e71bd22a5cb398b1526f22cfa206c0050706004c54b90fb16490e0e00282df140900160028383081a118c5f09012881b013c2344383800a1092172c8af09fd001620682e5003a5a5c00287ab009e188c4ae85c30db6043438c854b05be004c231831b0ef222e486d850523520e0c068846d1b3659347608a9488db152c18d96970db61de445c90db021a1c646cd89f488c700142a582df0026283c6218aa087071eac69942e585ca24a416f82e50a96372450542e585be001400981f2800b0074002840d0a960b941c1851308c65b9c3d28321163a4de4af08acc88c700742a5810d0e3200741908de92dce55ec561846f2df50e0e17282df000a0074b7387a50642152c50183832bc227e2172c40d000a0b942898013153e141400e96e706420434b4b8de90d9a118c511872d0b1e5054296852b1431118e0098b4d16b90016231854b1886004c002946c88d3144c570446385be001441142e585be004c4fa4005881a152c16f801d08c60b942368469091211bc24f8005143a275224fc505165912263fa8aca88db007423c854b0f42451438c96fa800b1e84190800525be1e3c329861316b10b9616f840d08c6004c54e801d0f420c842a580132bc20b94545446394160074027801313ea141450387a10a96118c2b7845308d202948a28629229e0fc43988dcd261511a600e87a12c25118e225887c884b0b7c40a440d80260b7c288854b1402310c54943cd88ea44a21adcb9715310cde2128ae885db33644fd42df835a0072051c0a315310ab64b6877884372b644b6936883872cc42828b28820711bc05c86470436041c08181c300b23172144c88d135509e631188a2844b1cb43b4421b88da10346d841e78a0a143464d415b867e036c232936f11da4dfc3f985250e32459419b415785a61d8200ec01d00261ef202ad0ab20e21024759401d80260074548833f02ae2be42a6805501ae115cb1b415780260074548805501ae570486e88d1067e055c0278ad315520c5c40e8abf02b630c41ad96371a3a26da0add5c10fde22ec242815b136e2c148098bd682b734741e6886482af007402a801315222c0406b90e08243056c13c401d802615b40d98121003a004c02783c5002600741768a95044a004c0278a8d122e221c3e68d4d05110076009801d0f79048602a80d70662065c8718833009e508452040df813e512202ac0130ada06cc0f380550436055c1568aa915f20cfc2a68187095e245c22b83f712de21f4b1b8d4710c62c1487190db01be1b2cae284e702422bf424f82df0fd22c0c9b081548437004c0ab821b1522114608a8abe888f0cf44e84427a1c6436c7e2421b83ce0ab405f8157067e086c581835b088e25ca1e6c48501420e0461b855d0cbe241468842c9a6c22b9210dc04f02ae0ab402a848528d2118c4db8c31059213d20f3c0131522055e0ab8013003a0154156856d03ce028424584270c460f3410d83032cba10ce1c1845710f62b3a10dc0130435109e00982250606084c208c54d0706245c87a8acc879b157c4c4879d2dbe0b7ca8e8151048e1964326856b230e0bd47458914844b2a5449a8a8a83cf055c00e8013009e089401e965d04360c0c0f3832b88d2356a112c1570026007402a82ad044a013c1e683c48607045456142258f3a0b7c5a48225060604545f5415780aa0cac156801d02ad0db6b2e8b1f06c62c720abc1570026086c2138411122e21f49a6836c8823386458f421b95122a544b78aa082af122c050811b2d7e157c10d8411009e004c1e284d1122e0c4458e8fcd2c560b645748b1702ae0d1c2508679285e3482208c04f00260f14027843315490f165468a95078a2a7a10dc48b014254743ce82df2582086a1e2cbff04910cae1568055003a0c0c02783c5065600f4b2e841108a24bd424484b0884f013c5528ad712de2b8a1e2d687084e5a12195c55f13121e74b6f86fb13d20b7c5c5824705de0bcc68984a326a50c0e009804f06062a320f3cac118fe2c4a00ec32b003a01540f382ac874b0f145aa41e7874a118c08a8b55159a22fcb158acf0a62079a1d2c3a5079b0454b4143a5a8d20e945558ff715810e96027803d0a16079c97a8115157a2b3c6c0845d23090cae00e832a859319e4164432b80262a247fb8a8a803b0ab402a8485003a028428f401d855a0154027832b090a12f400e83a515562b545858b11062614e21d2c32b074a145c59783cd06222bcc10b84b51a9914e612482d90969134619884d1110d0e96027851715c1007602784d7074a) (ReplayFast.packedGroup 6 0xa3e2b796392d4e21f46c080d70cf2100c132868315d9065618880c9034a0cac18d41318192061c04980130262198c06384850532229c0d183f501ae570415b937e826304c42858b0682630d144a840c98046069454f8a93028211740648aa082171534b2e870f2ce5008e0d681a50026024c0118a91022a2afc085887d0a26245c57d8af912420b2a085d0db08060b22011c1a50126004c0988195021615342a7819d00460a3c1078148833b0e8c1e9410b8026024c0d28131032a0eb4011923506c60cc4571828f0216115c2268ad080470cc40ca819d065e008c09443ada46a2a320cac0930262122c0508743034a004c140831105b206542a683ad066243e406b811b018e0c0cb15840c875b0f141d1c9210745065616c83110502024c0988743034a004c1d6819528a50eb61e289212d7904c60d2801301260eb41da820f079a04c42a6854f02920a3e107890f06a2073456b4131887e004c04981a5075a0ed41e6874306c60a3c6168605026110fe21f8517161510fe3a180e8879b14341e6854d081b0cc47da8833041e31ecb13840303ae2ba21e6c3311f6a065641d8859032a20ca1dac013012606941d68331033a438c197819709ae035c13f81291f6a20ec42c81950a9a0c0c06384850345067619888331f6a0674094432f8e86436c40e832e875b145c549436d88062bca197cacd273e2b1a18dcac115264444583427d841e05242a78ad715f21adc5838a950616117418d856e82932b8c58f83232709050604981ad00260c9c33083c711521e7413e9673013e558c459862508a645ec1da86bd19322bda094c1a504262a32049c1ad012606945488b0102521144009820f121e052457c4129936e3722049c129034a2a74049844f0252069454e80930026050408a8aca82830c44107890f1636245c43e8d8108062bc2094d62d012704a40a0832f16360db40a0812901262cec2a783ad06c62ce21d6c14100262b7c1858af1065e2c6c094809316760c546c08916865f050409480931676153c56f8013065e31fc5aa432f818e0c54191820f223e5b3411d863d036e4f9c53c94dd15e1024e56f8013065e2c6c049836da2222d52049c01301262bc4aa08ba316590cbe19180c70cd64a7c88f8b39033b143413f4141825205240ce81290282270c5714141833a04a45fe814100260c8c1b680c7223e18f44d9431b9b022ba20a0c013061615b43da814120da1524b2b8b5b094234d20a0c0130646135c3908140833b04a40a48013033a2b5c5fe801301262ba4aa08ba3162d067619380c70cd6447c5fe4129834a2a74546831b033a008c197812904222a8418a8de72c762f1c54a86db08e6028c9678a9282530c6c0ce80131aae04a454a431b86363624550431b8026083c48783d320d90c5e21f8818844b184c11242f98aba32fa16fc55d1a350a662428a508047135c011428b96aa2f7a002c21d000909fe1408022825b04b413f41f3818219fa0cec2811465056e0c88dd28207154c1d6403b8b6e268a013c67b1375007601d828a8027001400e802705be056c0ce810300262ae40278aa513ee0c64237856f10fe22ec89d8779156e1b6c3d5969719d22aaa0adc0050026013c0ce815b1571067600280271559056e55288971569004e009801d0642001401382df02b61e940ce81152bc228920cec33f020606720adc33f0206067417c41038a9a2ab2009c013000a2a22013c005004e0a6416f89f7000a004c6218a88804f001400e82df13ee5b9c55a801321f62a22002c02705be056c002838312de280a002c00502060f3423e815b0636153c4c088c310b222e40138195884e15ba0adc2df03e6009c00e804f032a056c1e6801d05be07cc013804f081a0c5c2128b57060510963d29612862f1e9419089fb03960c5c1a1882f0dba27f2206ca0d145e310a0cac2df079a07cc013801d009e5b9c0adcae3167a0c5c507819523f614341a1882f21c646a457a887d02b50f3616f81f3004e0f345058b390a1a036c8fd8b2d26fe438c38e887d15e2056e0b4815a879b0b7c01390fb055b134c6e441f3803a040c01382ad03e656fc08641f3804e0ab40f983838a9e310a156c2df003a00149948103004e134c50782ad2d2e043436d871912da5b12156c01d000a4ca416f86a1141d040e16f804f055a0e0c5008ad50206301c58841038706007400282ad004e0b7c5008b51160e153c081804f0f5618943b491f50ed657fc3e486db0bee5b1425988b90c0e438ca5f8ac087070ab42a782df004e013c206838310fe22ec1e689fb22762832206c2ad0a9e040c16f801d0f5633a436d96c5118621641c1c56f08ea3c82156c103055a04c400e82df000a013c2b683210f4a5b9c2af878d27f61bcc2c786112bfe1c442ca42ad803a001401382df02064ca43d58a0f0c4a579a081c2df055a040c15682df004e23e41e68a0a819f033c7d342ad803a0b7c0138005009e0ab456a8b0f14022c4c18b9329162254fc560834326b220bc57342ad85be009c0f98517167243ec50641f3803a001401382df2652283c87d8b3a82072c3c6ac8a00804f07cc16f81030026013c0138627014a08246e683f308fa2a844fa934b1529009e00281f30206007402783210f4a157c3c693fb0de6163c3078673014a17e4013820883e7004c549851700262a7c0098a930026))) (q (ReplayFast.packedGroup 6 0x79e0b8850b03460c64b2e856d0f6a11942b7887d10fe436c45d87790db61d9438c93d50f2619ec58041a38026028c5018a01112e282c0d189ff063e37a20d1c8971416188c22b887a833b05c4b2e80a3163e283c2378bb310fa21fc86d9177068a457c5508af509c60b0459d40e981d2057c0b8850d167a28346b7887d068a0842074c1e702be028c0b8850d01d20274281821306524d8c0ce415f82be0c8405183432c3a068c0b8850d02be05c457995410423069c54f41a382e214340af8013034e028ca588239153d057e011815f0422004c0b88329014619041318333034627f457894e5216624b2108c15f04210a3e19c872508f2351a108c9ff03ce004c0b88505054e2bec46894e510b22ecc57c41e796060656286817082bf008c0ca850b0a0a028c00982110c82057c18881e721ae2c920f3c3270abe1bec0f388a882bf0c9c57d815f15ed084628680a316060d9404e8211145e2c742378ca32d4d057e37d88a90cce19542d692d502bd0a3605190db2c4e0d6a108c327223609f44be86f30c7e05aa0f3c85b0caa16b496a87670c2a48ca0d1c263014627f4575854b0426068c57841d78642004c1b5911b0cd6509c6a79267095a1c4a0d1c0130c820ca2051c0a302e3004c01185e08147068c0d381710532008c26b828d0422028c0eb87f08147075c0f380a28423075c4fc41718346008c108829903ae05c4009827d051a0a3c0eb8301147a134c82f421183ae13544858211146a417c51e429983ae28da147cacf1596153c109428d83ae2afa108c1d709aa0842109c333125908460eb81a302e22afc199892d1595075e10886eb0426068c0b883110026008c2f0828d051e141450284d3067a1a0440e844709ea232c0eb8a00851f068c0b8828d0046004c2f0962b0622441c5058a0d078e283a146c023126a280a13fc161059909f62b691048427008c4ff4211834e068e01181a283af114c5bf41a383ae068c54541d78dd627d40d1c1a3039604541c18ace8347068c1088115032a079c0eb8d630025079e9bd801283af135c05141a3834628dc0ca41a38396084c10881d72cae1fd4a5f90dd11a20cec3cc86790346114c00985e10cc62ca40f386c10f560d920f3c8e115f5075e5d780128347068c8d495412c6652fc8f281e721c6004c282883310fa327462a8efb1182075a109c2110ada084c13cd6e70365084e0d182110ada004c2f0827904fa14341098acc84fb068c8f296ca84f3084400985e1034615b432582138f3a04340d941e7a3ca079a108c21104261bac545421393ea08461098acb21f60842109c6eb042304541568a3c83eb27d406e8a8a83e707cc0548c5e83af068c11385050ade298c2378c6c8347007c009419d8a1a2ce20cac5e1002505262f682cc828353d48ef9712821b23040868c1482631dac3b495ff2a6254bc0fa896703050436248810d2d2e468433941298b5a1da2085c42f1aa103367628958819345fc103403789b200da04cc09907020fe448c852e81470e9455f40a191722602049c65f0f3a3cba045c663018e121453888b30c4a319c0d14023804606b40d280130126022c5818a91022a050419f8abf136e028c050848b04f2188c1b980c915f2031c06694b88193115c48b80c92c6d028e0d6808b00462c0c0a089b7034a2a4408a8abf067e004c618856f2c6e351c27a887d01ae1c6433c90e321b6100c13295c5054e45ec0a684ff15f9022e01181a50026024c04580a3033a042c1078195121e2484b2b410b8a9a0c0c49081151b39033608d825d1165032643f80d710aa21dc08d40a38126022c24580a10026028c06481290216024c0458013019a0504098923515ad04c604986230026115c43d923515c5033600980c90146024c045848b00462c740668457062a58e4b538b3d01ae19e4330912706a1042e06480a30126022c24580a10026042c094c0c7023633d4313936328364ba4975410b8622032405180930116008c00980cd0282188c0858b1f10f6109c4198d4d14e22ba2085c457122e21ec43e8d8108062bd2066cb1d122e21f46c0836c8193024c0458013019248d409440c98146024c045848b0142004c0648303018e046c31380d725d6570433c94ee8193028c049808b0822050431184328147024c0458023034a004c54f81410c462a8443d8457152a248406680a281170324098854f0a9a024c009808b0216031c109820f107a0522045c333019204c42a780230026024c188808b041e06540638485121e068c5388af501ae0b4c87c4195acba1904517408b86220ccc06481310a9a069404980130606198c06384850532229c0d183fb01ae374404590f926fe22cc38c82cd042d04c601181a5153e050410840c98192024c00981950262075c107827d270a198c6918a71061e11fc56a427d832a04c40eb8023035a0694049801304fe2c740a0827c84ff065409881d701920cc422b856f2c725a9c6a3887d01ae19e438c90e304ca433c8bd814d04fe0c54146814109fe2cc2146c1d70046004c5978ba315c109fe147801283af09fc094419581920cc40098093062204c40ca86631212031c2428299114e075c0d183f9013e035cae090f926fe437438c88d10f3219e4975862503f2256c1468216832b04c418880c9002606541818b0708ba0a3a0cac13106220324009819508ae) (q (ReplayFast.packedGroup 6 0xd1416c8342856b0c6c16c832e809f0ad402782b5068e0ad403782de868f0b5c03783b484f70c0c213821305b20ba2127c34703ca0584a5492a7049e09ec07393eb097e18fa219cc25043200aa213c06f05c110466a68212857705a415d8d1e881b0f9c023839482ef1d5c1e24005800a05da201c0052a1101ce002807287eb001444143d3800a247a1e6c00517b10ad600282b4878b00148f143b5800a29621d6c00519750eae0028b36874b001465243a3800a146a1c1c0050a390db6002852086d7001428c4367800a148a1b2c00517cd0d8e0028c5086b7001463a4353800a30021a8c00516550d2e0028a9a868b00145b54343800a2e9219cc00518d10cde0028c84865f00145da432b800a2f72194c00517a50c760028bd4863700145ed4319800a2aca181c00515fd0c060028b1885db001459142e9800a2cd2170c00514110b7e0028a828597001456442c9800a2fc2160c00518190ae60028b32856f001465b42ad800a30a2153c00517f50a960028bce8533001457787a715ca0a940028333053227f45778a8f23f643ec8718af110664e8cac18aa6854b00140d48aee853300140d78aee852b15e41f9428f8ece1ec2146c65d18b1042605481092c0509fe2ad879f0af509f63b78771037d09de07b833684cf0734191911519f64b5a118c5ad04fd08a63928221800a2bba108c0710755057e69194e9222903ae0028aff0047001401181af00e603ac61f8cb506220ccc0d28ba7220e057c607934d1066560c5388bdc81d756bc011c005035e01cc59b81a5035e0ccc0118213000a2cac54d8b230572404c57788b921b61e649ea881d0cf21c646ca8ac8819b00145864023800a06bc5998211035e06942b58221013e4f8c459862522fe34340668023000a06bc11082291656098c5774023890a4f8c0db81212c36008c16f82e10966128c07540cd800a03346464229800a06945b58229022a32a4145415f800a30fc0af88f718c108a60028c3916d6550460b4211800a06bc039822115ba2cac59b8b33034a098c54d8aef19522b242aa818707ee207446588cf11a21eec8b290dd0421088600281af04262cd4002962b1655084e0028adc842308c434080e109c9083600281af00e507ce1c094af0efa132a0f3c1e716d21b7c5b741e78dc21ce20ebc83321c652920e1c1c31faa415c3a790c283871b6c3a38fd50eaa41620d1d3a111a61f346c3419d88464cca0cace271fe203fc748417581fa3baa0b8cff31fda0f240028ff31fda3ca443a84b922dd058e8f48c4e82bf0014aea413b96da2eb2074c55526e900a6002802881470cb418c835319fa149c11040a18c9202e41148ed480df001409d404f800a299201bc3af0119008e04a81eb183d007e2a888708027083449f400580260624051834b000a013c00f820f10a6008c191945d244a18fc13394b70ca2203a00fc005009e05c410e828100de0ccc01b854f06c60c5400f87ed0b5d007e2b68005009e028c14a80370ee61ed4037854f06c6008c00f8171064628343908da0806f00140278023003e05c40518295064615b4050803722be234442c85051766143407487b516521c8459e40e9800a013c05182950ada28c46378b14806f01bc002804f0146083c011801f00260d2c01b82950ada2bc457a8a3101d22ba2050c06f000a013c051820f0046007c009834b006e05c414a856d09a6283c50589fd14621c945b08a0280df01bc2a78005009e028c1078023003e004c1a5803702e20a545728b01051e27fa037c005009e028c1078023003e004c1a5803702e20a542b68b0515ca2c044ff8a3106721c9423c806f15f100de191898725e205846e389bd1dad004e0028023009e028c14a87bc800b008c05080a3002605c401b8005063e37a42994005806e27ec0508171000a1a4c569815f15c614342d7415f806e05c400980a30c8214ca050c03702be004c05181a70142153c4fd8adf22422a320afc0a1006e2b7c6c48ad28143028401b8ae302be4ca40ca8ae082bf00dc5698adf0142004c13e8ad701d3153483640a181421dcc01b8ad9175e0bb2050c03715c600dc56c854b13f62b7c23c856f10fa436c051801302e2007c13b80a103ae2b4c1998174814300dc2a589fb15be11e42b7887d21b605c443f917709c62b5a01bc02302e2142c00980e902be028c01b81a303860c640ce8343063e37a40d380a10a9e05c40518013041e007c2b684650ade21f443f90db068a0a3445d8a9d0ef21dec89186db0c7a1c6445881f302c5028605183430a9e083c50089f51abe589c22980a0833b070c2a78013003e079c108819d063a2bda108c56d0f6a0c642a7831d0a9e2c0423c856f10fa21fc86d88bb0ef21b6caa1912283cf153c009801f140227fc0ce906d1415070e009801f141e2c4c0ce8b3b0386069c67541c3854a435c58241a382e2142c2828013003e028cb2b81c3161228140d18afb113e069c5929121152d068e1098b250c461c2a0cec38106ce188c23e809725d64b041f5403782e2142c00980e902be028cb2e819d034600dc18f8de9034e11942b7887d068a2a5444b8a9c806f05c428581a3063259740f3803715ee5a6c4cc40378026028c0b8820f0c4611942b7887b10fa21fc57c90db22ee22ec1fb82a70ef20d1c36d87670e321e4c6a3867905d2099c43180d7006d) (ReplayFast.packedGroup 6 0x1dac3b48a671286127a094c46f162902e6002879d0cbe02e435d40dd81ba193432c879d025205842ad80dd0f3a1ad4306858f2dea1caa0b0d4b100e606cc06e864d0cb20d240b082311a2e07b42c7420b92b203320f1cea503730f2406640dd8f3a0014a7940b98c1a1864002879d0372540c37682f3134d001631287730d2602e403a879d000a19643268128800b00143ce86c4817302e4312879d01ba1e1c3b540dd8c4a1e742ad837d0ed102e63ce8625000a1b12049c20b0199004e1da80cc800b1aac3b98693000a01d4240848d2746121c74383630f3a55a416f86f9071e34ac357801322f64a544bb800f2826080a002c2df0df21aac3ce95690d5e0014240848d2746121c743838f06c6004c5f692aa8027094c4f04005a9620b7c19086ab0f3a55a4357867900e602e41e3809305c21da438c873126fa089c009800501ba141c1a9400585c2089c1cd8cc11b0a3bbc42e8861000a141c078881706a609341ad4013854e0a9406e8012817301cc16f86f909220ebc35582e100da52c43ce86af0e86588409487690c6e078ca8f80b883c71db419380a5246e307a05cc22705c202e40688e991d363a4474085a703c6137c746917f1d290b7e355879d2ae20b7a190c6f91e550b7e3ce81b91a5a01cc24840cd819a06c457b840f161e0c8458982df162216e4b168ad485bf03340d78a0103622bdc2078b0f05be06a4549953f1582109446987cd06b20b5c6538ae6884b103c58780cd03522a4c0d78a012a7e2b040d88af705be5b549ea8b0b0e321c748c98ae6881f03340d48a9303622bdc0d78a0106422c4c9d18365a47a075a16fc0cd03622bdc56a81a9152606bc16f932286430c8457b81b101990d8699596c886430c841b08a9286430c8416f968c86c306a40664321835e033216fc83321c6529450042c9866611b2156c3931c2a0e42145d1010b920b9c26283f9072509e644a925a84a70ecc1de8ffe81d706b407542418e7e36d2114c029035a0b820e0c02905c105063d189da827701dc960413182622c9c3738b3c826304c40d883f482630fd409881a9027504c66208c1d062a0fd40d79109149d03562aa840f26ae3c6a03ac3ab09b20ae403a80d502610436110871d05d10356b7384e501ee18943ce810d028211f40dc86db2dce0f1c2d582ef0b3e090404d94f501aa089c0e0820503be08a20e0c00f29ea035442281c11b9a256415642418c4a1e7408681b90dda0f1c2d582f325be167c32f941304824c440df8279040a17dc3b442298452094c16542798b56197c3ce8625021a03dc273814125be11f41ca84532dce0b241778081012a05fc3b4871904f202dc08387dd21b60b2c340879a84f3454c48682de848357fc973820882831e742d582ef25be0f1c32f85612ada1da490680d5028223fa098c4d901ee0ae41d5827900e9043632f879d0c4a4b7c0dc86ed0c0d01d626c82b9075612b403780f703661e94190842506c20bec0988d630cc209046cc8cd7021a01d499691990d2219cca67410d9a8614ac2968661084a1e94086956314321242098c0f701a202e4145862502610a2e07b80f11cf23a4406e828a817303dc05c428b86ca0b0416a828a895b136415c84ad0755139e3129606895b069c181830109ce12b407b822105a63534419917709ea03442378e9089eb19048dc82ca89cf069c272c4ad060603dc13d822105d20c44ad944d989b20eaa271c68f1b35136603982e0865302cc18640b988de02e419444d59fde137c7b14261842a50bc05a8261225e44c469b44d398a64a72268c209279a07fa25fcb3d0dca2ca225ec58b11e90c6e96c8fa8856f0c6c32282b6896b409434b90268963156c03944ad80de084a05cc2e101720c021b1c363160d127e3d484870c460fac3b491f52d81122623a8ec888ff177c93e447988de2be223ac98f00a25a82239ce710d2a39ca19ec33d1e7e0f247a4436388de280219ec3bd07663d0a19cc611103d0b26199833d05910ab6156833912920d8a237c0b903ad11b61898ddc88d3580c9a144658cca3632231c047242d11764008391008e060a201c6930f6a100cb0f44579e360c02228c56504fd113e5c1811517e9082e10583d1079e0ee47294449862a1122105c20b07aa0efc846444d93ca412a19dc4dd09be3e620ccc33b01c2066434094ee889332e44ee436988061a348604307860e0da2223d3bf07224404698443f835e282a123c79f048d0ed6b7e83cb077e3fea1a3d293077e0f54806434589de3f5c2a3431988f609fa0ebc1d7151206a418c41d7887e27dc1a28347156e0c640d88aa903ae1e8c55c8fd1154e594408a8aa3067e329c49b82d915490d1e18c84470632075c3d48345a1f62ad20ebc319068a2aa40eb8ab7087e27dc06d8f0321ce2ae4188834683af075c55a83b5087f06bc18c41d7887e2a941a28aa9063206bc99181d713ed10fe1a28aa906620c6421f85651b162ab42248879198e2ae436d85552c75112618c8565068a2aa41988aaf0892121c2bd855b02062ae2224caaf0a2a2aaa21fc319156210fc223c1af13ed10fe38d954126fe2a9c06c8ca715450ed687d89f6868f16e4552434583620c620f3c75706cd062e0f3813a82e7062c29d8541031a05cc0154305860a06dc14e42df87f6583215ac27b01c6069416f8a7103ca35544af82b485bf))))) (q (q (q (ReplayFast.packedGroup 6 0x551c11687b280c317e49168060832b235c232406180c2023e0d782b880c345f41548403045a15ec3d882b10e860b6c41487d7011e01820b6c5f924e505860db85cd00a607e47b8917b000e00a499780e701de0f5c2fc927322fa17e403e933d024f34f4a76843909fa0fe46fb40efa2fa0f5c2fc807d0ab210ac2b082e124e64b2c39982bf0e6206fc077868d0c6e1b140b087b281df010c90e40e7a2fa17e403e8edc809f13b427989a4805300a426180e7036e014c003804f027e02367b8807d005629dc05882e1045a151a027c07d036e014c7b880e70052130c264917b070207e490f85f900fa461c06b83990162151c920822d0ad21d9c0e183a506860b041fb8681067e4182014c5f90222060c0db80531ee217e4073807d033600a4046804e8053014c8bd85f900fa00a48be8a7702ba461a073c05322f6001c2fc807d0aae131c17080e714ee461c0ae8dd881cf17e48bd84c7000e155c170917d005337640b49272800f06dc0298f7122f60f5c2e685f9022201f407b80071bf600a41cb80ef22fa048401580b102da039c401812682db014c01485cd072e17e4088917b07ae001c0468dfa827308d415e41278a8e068407840ef9ee217e403e808d01ce060c09f8597110a02c48f0822d0151039e0bd819b009e155c054c2290365013e2679331009d02362509272809f211c2624029836e17340298f710bf204448bd83d7000e37ec07b807d0052373403791bf045a013c2a3918707f20fec42381bf005603bc0cf819b260a0954148404f836e014c8bd83d70b9a17e408880070052373403791bf045a37ec29e804f268a49ca027c0291b9a014c2fc811122f60f5c0038dfb00fa00ac027819f0336039c8c3917d09d64c3a027c0531ee217e4088917b07ae001c6fd807d005602bc0148dcd01ee013c148825901e101867168e2f0d3238ca02ccf9109c242c2027cdfb030613b49394029836e014c7b8917b070217342fc811107ae001c0ca8dfb01ee07e40e6804f004202bc058814b005214b429a8d3d0cc6195c33482350cd6245436786d7061a1d9cb3a827b051e02e2014c3d71bf603dc2fc807d00520164279818280b326942a386010ab20c7cb2581b2809f17e408883d71bf603dc03e802b005203b4077816d04ba07944bc88ff009d00a61eb92731bf5001e07b80531ee217e403e85cd036e001c054802b0052519c02c92430f9e461a02cc4a9095604ec92a402981ee46da003c0f7036e014c7b8917b07ae0ebc2e685f9022201f40fc8175000e0d243ab802900c20164046839680c300a400380f7036e014c7b8917b0bf204440308381011b060c23480ad23c101860db80531ee245ec1eb8ef1000e3da403085f9022238b4014817503f20d243ab83af265e490c04686091122224c45587d706da49d426b84e11e5a049c810408d80a64cbc216917b07ae17e40888007011a07e41a4869306b64e3409c922900de07e407b8f71036e032c055818303620a5c14d82912d5a096c147923722f904e602981f9036e45ec1eb85cd0bf20444003808d06920d6c34981388053014c7b881b70bf204448bd83d702ea07e41a48757000e02341d7807d0a5614dc014932f230e135c920836d10da224c02c901b20421754907405980b203f41a9435ba38e1a6434d902c86933bcc71780fd203108b62fc807d1af5079e35f82b9230e15949a24139a65e01f40ee9259046608b40c1888104b61a32014c1b700a63dc42fc811100fa060c2cb84c3098e02b42a391870aca00a2046ca49288e4eda003c0530b9a17e4088917b07ae05d41d7807d03f2001c7168e2f0eae01641cb84af06ce21b444986090d261a6434d8e331c6218bc11b867080b310bc1a48e30800f014c7b881b70bf204448bd83d702ea0ebc0fc800720323bc43ab805902f63cb493a87d50fae22ac44981e706da182425784bb09ae4cbc9db901f085a106c8e390011ed9001e02985cd0bf204448bd83d702ea0ebc03e81f901fa3bcc0bd87571d8e00c41a98397095e0d9c434886f10da1f843ec8893011a1824003869b0272263477a4353885e3bd41a4c69b0c122244455932106d905d67f881751c4d03ee75080fb1c0a39ea19ec4a124be151a190c95503de2882136c26d1595020e04183f301990b7e23580cc85633fcc7f886991fe90a9e0398426854b12c42ad842684a706dc762932b08263b7a126c39b0199069e32d84b304fa4e42027c1a9034e013a07dc0fd01f637f2062c3250f46540a049c3f1012502fe05f80c5005508c61ba80cc839f02c4462416186ba0d7c186414f8aca1e8c6c540dd867e438c86d95c50f2e5b540a687191eb6089a05cc52d2de901d62b282b0800b18943b9869301ba01d405c879d2c0e1dac3b486f902c212041c7800524e205fc10540058f3a1dcc34980dd00ea1da43b586f90172581c0b08481071e15c49d1845323ea06c40d781a90b721d0c002822726fa488c126818301021dcc34980752746033419e81cf0a0e08c40a78aea839f073c4fa81070fbe20e4548850716e635345b4424d8302259c102400581721dcc34980dd00ea156c3ce85b9000a23fc396864d22d60bcc31d853d09f64a74475423184623e0c1d98f8a84630f141de8f7e839f073c4fa41618f3a001436140b98ee61a4c06e80750f3a0014243862308a202e435d864d2c0e) (q (ReplayFast.packedGroup 6 0xc1e11b8ffa860b52941a542dba15207c484542d589be4ad41678fa4857f0ebc1d142bd875e0db2158c3af06f10a961d7837a852f0ebc1b54291875e0d9a0f0c3af03c103361e580cc810b0214066428f88c2033213dc45f019909e622a80cc84eb1454066426188ee033212dc377019909661e880cc84af143c06642558a0e0332122c3bf019908de1de80cc846b0eec06642338772033210ac3b7019907c61d980cc83df0ec406641e787aa03320eec3cf019906de2ff80cc80530cec01441ab8bb209e20d3c309060d068606d81ee833f018c23f40c5818a0a9a0cdcf5f054d065617b830482f316fc206416d854a5ab20b0c5b9054d057613e892482b74a6cb718082827316fc0dd412d8aae15947ad84a12d4217d426680bb001e0a2a092c0cd076a03cc1a341238786033208dc457075504469f28208821b154c176410b829a2fe2077d20709421c52076c4ed030503a68b58d790f11034e4e6822727f646a2061c4a122c2481c0ae8316816b1ca493c40b389be13747b940afa14a3e3427f84e1044e35a48d4408d9ece138480a40618ab208fc7cf843880533e2c270909c80430fbc049847b11cd001e02985cd00fa17e48bd811107ae00a4010917d000e046c0308397011a0484061408d804245f46e685cd00a601841cb85f9000e01f476e859c80c306dc0298f7122f60f5c01485f90222001c08d807d03f2031c1b8842f085a3734030808d0952461a046d2432002591a003c5f90b9a014c0fc8f71036e45ec1eb8007015e034c03e802905c246fc116802122fa02d41cb808d0c6206fc8c383ff0db21ccc05986f7045604e40ee408d811a151a069c6bf01ce282a05ad1bf230e02d40df83f9268a00ac10c810b008502d636c87331f9e08ac1fd8c78815f17e405780210d2102be057800705c208b42e68053237e06dc7b8917b07ae15ec010917d005217e4088807d03f2077c1fc862f0c6e50e48c384a92532490427692591b9a0d040c1868d12ce1e8c8c081c3147e2a1c2278321102228b2057c00705c208b42e68053237e3dc401085f900fa0e5c3489439011b12848c340218052001c0db805322f60f5c2e685f90222079404680af004218bc05a82e1237e08b42bd86a9119102d62e68053072e069408d8a49046e16740a38675136a0492010c5cd00a606dc8bd83d7000e00a404680af072e17e408880210236292411b88bd016a0f5c2fc8111023606941cb81e5024a511a05ac3d702363dc409180d31a2a0bbc05a91e1098a0a8205ac4f3288d00860db805322f60f5c0038029011a02bc010823701a1008600382e1045a173402991bf036e45ec1eb857b00520234057839703ca17e4088807d03f2077c0768215016a18c48c381bf0042056cb2d4021842a02d4318853d26ca014c01087530b9a0b848df839701de05ec7ad8e590e3203a43d18a0b056204340968a45149e06ac509412d906e0b54534410d94a6296c16c8a4281d327ec4fe883714c229a40748a6a81df133c0c1877d123205344fd812d14c229a453580e914a503b600382e1045a173402991bf036e3dc48bd83d700520234057839700fa00ac25280bda82e151a057c5f9022201f421784190856046c5c682e1015e00aa046c0ed0d2606dc2e6805303f245ec0038029011a096c12b85f9022204340ee80bd237e08b40b0818301de4cbc0b283f90d0d03be2fc81110306096c03e8597098603bc13041618b9a014c0fc917b000e0794046825704b604340ee80bd036206bc0ef814d13f627fc096c24513f902f60148007036e014c8bd83d70bf2044403e82e1023602f40619187046622042fd410d836e17340298f710bf204448bd800701da1a4c0fc802903ca023412d825707ae01f49148291030604b408d81af00e64b0480084ed09ee490c1cb83cd0f7e0434817412d84b601f4170812d2582098464f412d835201f406580ef004213b40bc40ed81da06dc2e6805303f23dc48bd80070052023412d825707ae17e4088807d025a0a440c1816101de13b48c3416185c201cc15c81ad0d8a43bc3d99547230d04b612d825703ca00a400381b700a63dc403e85cd03ba08cc186812d01de0b8415c80c329ce43ba077cf71237e08b40d79243255e151a076c5cd00a607e47b8917b000e00a40f2808d04b6095c33c83d70bf2044403e81df02360b84505822d035206c48779181230e03b40a68b5f13e903b625381b7030613f414887190daa0c3418789f513f603b4534883714b503b641789fc811b0f5c35f80e7087e0ae2030c0e70836079a014c00700a645ec1eb81f900c2097401486bf01ce0ae45058a7700fa001c0d7808c81cf471c1ad84b4811b008417081a901d900a62fc927300524cbc215806104aa096400381b700a63dc42e685f90222013c0738535011a03bc0ee823503e103be13a829127f9039e2158419036e151c25386691b9a0a440c140afa30e08b49a2406180524cbc00381b700a63dc48bd85f903f217348be80e701de058420c816d248201842b492470a8e315c0ee4061836e014c7b8917b02da00a49978161083217340fc800701ce03bc8be85f901e237440578061039a243c11a86690cc61e2c25386d90a8e19dc11687b512b901860db80531ee245ec9978419248245f400383d7075e17e408881f91b9a0a041a0819500c217e425981a717a2) (ReplayFast.packedGroup 6 0x6e475940698cf6304202ec4bb0eaa1f6a024c1e5289230842f485e71b2900e62ab84a12726073c2a34037806e09640918e28806f38b40668ffc806b00d47168245201500d611982591c5500be71b8259204500860da85df033e18b4402880b0b0a4bb200bd0ff033d002600b8e1700121d0c01081e704b209140668fa91f4e3e947d185eb06da1c5a010c0211f42005c70b805d1f3a017c7d285f900b63d6400487430eaa1d3c7d781351f6100860048373002e385c034802f1f5217a400480210e86005c70b89751a920f647d18035185e00dc7d787d50b7a1b3445581bf057e12bc3c883670e26156c192924f2c2249040ff8639246d002600b82091f42005c70b80391eb2016c0048fb1256a0f4c1578fa5021e0af41ec83dd10ce21bc7d18fa721fa1f9c3ec8035235a304c0aa945b1f3a3c8c08e80ff01fa01f47448ed90092087a087c0171c2e00247d883d306e23e92004c0171c2e07fc09d8f230012043c1b54009802e385c01c8f5900b600247d283d91f4600d416280371f5e1f5445583b68277005c01c90ec821f005c70b89751a92096412280cd1f4e3e947d1841f082649046f14039802e385c03480171c2e00e47d1807b019a00bc7d483dd1f4e043c744942509ae0af443787d928ae03f4158410f819a03fca2b87d511560af426b9424807300bc7d480171c2e00e400b8e17005e3ea41ec806980123e9201cc24526363e92017c0170bfa082200bc1ab00720f6c7d283e71f52175c00b802f1eb23e843ab82bd10ce40a4034402f835600e41ed8fa507ce3ea42eb801700ce3e9c8cd884f115600bc15e4039835600e408783e1005e3ea2087cfa50356019c1f582970356019c7d28fa3002e3e9c0bf8f592336213c455813a80d3005c0338fa703560784221844100d23b647d68f9d04ba043a09dc29109720afa01ccfa3002e06ac01c8e8902763e94152831b06f2213a18dc0671f4e466c7ac844305631e0c76c42a58356019c7d1813b07d63e9414bc5e503f63e7209dc1ab07c23ea40c08f2302ee3e8201ccfa30356005c01c80671f4e101409d84b9052104ee14b91490561005e7d0806709ae182c7d381ab25ba3e941f083db02763ea47d18fad06361d5c0bb85d306de3c8c74480171eb245d495a406783560fa41ef83e51f523e947d18fa102ee3c8c15281ab07d23ea47d0875707ca3e8c1ef8fa50bae05dc791817d1eb20af4033837a86f322ac15e42a589be05f47ac41ab83563e9411b8fa904663e9c1b681ab1f4a0a9411987e31f4d0a960d58fa5046e3ea40f88fa31bca05e42ae82331f4e104c2a289751a92120c16a82a501a50b562b28ede854b0a9496d41aba53a0b547d389771f5a17ac2fa85f91f523ec47ce81b902fe1d2c7d18f590a8a3eac2d3869503563e8216ac12303ba3e8c46e8fa8854b135c16a40218042135c152837386e63ec2152cfa10eaa493c7d7402184ae3ea43a58fb11f520084017c7571f4100860108f5909be3e947d4802f07b63e8c1e2829183023c8a017cf5909be3e9426b917f040500860bf8e1700123e940109270801300241224021801206447d240099f4200247d78291076a3d6426f805f0eaa0af4433886f20521f6401b9457074a00bc1d88e8880130a947d18291076a3d6426f839b06f2017c1cc808112ea35242e486cd004213241f185e90eb63e840d787910e2606a47d388ad07460c947ce94572c22002407e8ed885230ed47ac84df07360ecc14843b5874a05ec148c05f1e4600c401b87d511560ed47d784bb05221d547d043b586f202041cc809300be0e8e3e890291f4e3ecc1da83a2876f0af41dac4d7249d0e961528fa307c60e921d9c5791f650ec607b82a51f46017c1cc80811f4e024c07e8ed902f6266c7ac842f085a137c069839b07460ebe05c899e874b0204104439b86f20a947d1805f01023e841d283e31f521d5c1cd43a59f660e647d380930b7e1d741d1884f11560af415f8755095e0d9c7d743a383c217742f284431f5a3e7476c86ad25450e6e2eb82bd06f74b240f043678d9a0d9c8b942a5854a0de67d883d306e71d3c7d042a5873202041b983ef054a1d0c3ad8faf058b12dc803914905210a961cc808106e60fbc2f483ed054a121c01a805f12ea35243108c2f006e3ebc3e887d50d9a40a445581bf058a21340f082bf1f3a17742578fad0f221c4c31786370ab60c94074923723950b1626b84df0e7a3d641628688854b00d402f82a510961f6401b42a5873202041b983ef200e3ebc15287430eb60f4c7d84367854e1c4a152d0071f5e0e64040837307de0fb401a805f006e1f4481492391f62189c1b38fb308020a9415885b1095e20fc7d54367892a06b41b3437780ca0acc2bf4375854e109c0d687b886e345ec0ff436d8d723eca1b5c1e7019a3ea409c8fa286cf01cc3dc8fb281bb0374419436385be0152187c9a909be1132057c30f015d0d7ea378fbf08710c5e53d8a2d0c922a1a07ac76b0ed203d436141f3a11e07c4839409787021db40f9831709960fe404b8d0e81eb1b3407a42e78bde0b9a1aec04705590d6e29692cb26b6267a1a9c9ff0892283a1a4cead09be3a121a3ceb109c23a0a1a0c341046607c483b4341a0d6048c849433b8aae35b218fc12320fd033e0678233108504b62b2812d27250c3e26f84dd1f350c267ff81f12019))) (q (ReplayFast.packedGroup 6 0x3f34645824f141d098e0f682971d0e034414884d313de3a72127d3a3000a050a11ac55b195508560028a0c83e706c401141ef846242220f6c48d0045077e0ef8123037240620efcffd03ba3ffa08cc4b303da011208bc33321a64f52085c397010502ce00492ac811b02cc04640f783e6048c1199066811f098422d8b1a810b07c47e0405f80be40f2019c1ef20ed002604785bf0c42002401981fb22f606f2019c0090c36188430f858700664a7461040699fb241d40cf8f0680bf033471e4033811e16fc31080179ffa07c48054009802e00243108587253a01a200bc017006615e417040338232002600b85c10b7e16ec30d86210c3e169407b917b03be0b84247807308020024085823500be12bc0198e3f2092085481f4033810a455401940859f7a387410a8fb880bf0dd41fa4033a0ce392c02f80328013005c0ef82e10b761704310861b091e2d942df85bd010a401403985c10b7e093c19580090446045c749424f8c3e186c12782b90b8216f432286e10dbe0c74a92832e849f0adc1d6408583be1704310861b091e100407b917b0b7e16f42d28084846b16ec2de90a12196085473741df8c4203dc8bd85bf0af2078207bc61b0c42187c2c38c20806700cc98e931480cf019c73a40178b7e188400b823501ee077c8bd81e083bf38940668fdc81ef188411a80170b7e161c0fd929d1fba07c47ef4085819a093c0f884b71c36455471d40178c36188407b84970af2161c310801723d201a62df8021a02e07c480440178c3e188430d8fe30b7e008400b8e0d019a3c2a00bc5c10b7e16f4034808500ce17042df80cd20863eec8438017262901a67218e731cea393c70f819f007e4922033c0cd211100867f185bb0b7a17042df85a500ce077c1328ef92062402481b8025206a00fc010806883c3078412280cd20dd093e1278e4d03e2395a127c245019a41aa120d1b1108e10ea11ac61b0c4203dc21e42218bc60dda0dec1bd1c8e09148314213a4824df20f7c0cd1cc506f671682152015023e30d81bd0c42023c0e0c28f1415023e30d81bd011d068e34b81a2837b188413d41a3a00607bc8084199837647840b8c58702af031c00c80ba827b02fc86b4137836e0d8a08ac3310229046e3cf9568822b02fc4a54111831a00aa086c4bf15c5042e73890a3042a4212075c3290a8d038e8558237211d03568298e41046a412a063c58907160ffa05fc31303ad02a6054907b04b2393a054c123019a399a051ce8f2531028677881231dd902667b581dd1ed1022e011855702d215d42ac845d006e008c0b4835a80df05c479c900902ee40aa011c023011608a418180a106960cc403781d701c60c2c2d482b50481008e0458229060602841a581c100e60eac1098023057202a405193d1119622ec809811b017e0bb416c82e925ea586c04c40bf80460ae411481c100e60c0c1d583151761008e109808b038208a41818023017e0b64174809f27c622cc97a96c3000e0a448a740bf84520c0c0e080bf059602841a5833100e60eac18a9450817f022c0e0806f14e2075a045c2290606070403983ab0442022c7e882e88153070403983ab00de075c1148303016e031c06a8300811702a411483030382088403781d701d6042c1148303038201cc1d5831501420d2c198806f03ae57ac3cc82b90cf2022c148862328ea481435f40a984520c0c0e0807307560c5411080a1069602a41a880bf029a03ac0868d9b0e320abc27f917b026d043607582290606070403781d70217234c3e6813d082103ae050834b01c7045416540bf81420d2c05f8199059502fe1148303038201cc1d58315044202841a580bf02ae084a05fc1c100de04f40eb40a984520c0c0e080a1069601bc0eb84d711e6008c09e82ca814306940e0406f80de08840508213084e02a407182ca815306941a582290606028410982a718fe0eaa050c0a901420ae4140806f044208741148303004605a405f82d905d21cc4312809f2882044205fc06f044208a418182810152008c0b4807307560ccc05082b906260d541648833106a0c0487190db1176121480982ed034a1284090834b1b6e4c349fa8d9b1fee035c33c871905960b4405f40a985c2028415c806f044202a4879824f0595028e14080ea814308a42ed830280df01bc16283aa80df08a4181806f05d202841a583130862160a037c229060602841a5806f05c2042c15c8c8b06021214312809f11664f8c04980070105028603781a505c101be114830300de084c6a6883321c60c14037821304520c0c169832d19ba0bb405083010146084c08681bd06a1028e114830301460ba2086c22904c60c0a051c6e10145042e114830303460b4c109842704520c0c0d182d304260cb40d2834b021604349dc410b813e042ca2341a384520c0c19681a2858b01cc0e042bf812615e409ac135048a396c0f3909e857b38dc122901685630c240dc8306854b3dd426f9016852f1244148c48709160702141ce3501fa408212ec4c52c9106160c284e109ba3e2210fc2831e9d079670081e71d65078e75682371d65078672781f11cb5073e73581b91c9d06ae0d58f1504663c3a0d5c1dd046e3c3209dc13b1e0a06e4787413b83e208dc78441359cd608dc72d411d823a1d3c3a38efe823b3c743aa8f00821f39f40dc8e7e81ff08dc0f1407d9d4e) (q (ReplayFast.packedGroup 6 0x8a19bcf5b00450cbe4748022865b26c4011432b939e008a194c98f00450c967438022863b5a84011431ba426008a18bcf9f00450c4e6c5802286174e8c0114309a37e008a183c39d00450c162b280228607155c01143018ace008a17fc7ad004506a60d4802285fb120401142fb88f6008a178c79f00450bb62bd802285d315e401142e18aee008a16cc57500450b4e2b9802285a315c401142cb8ab6008a161c55900450b06091903a857f008c2bc80a28577079c0dc8e28841b08342e841178e36045a15cc0230aca26c43ae80ee82c717ac0b1429f93d6008a114c5870729023e312849280fb023c03e8a0284170fbc105421b857e008a01cc0230aca00e20f6cf7d09be41320e7c0090c5506c63a783d2835f46540d6c00f256101de03b8846834b156c3d1857a824f0a3c6ea40eb8952267a074c6270049001e003820881bf1ea401140c7864e4ec48b592330d9a49e2045d009019a38da03ec2df00e7023c505405da15e06e483b4033824e00ca012c023004a15e404540498cf6217a012c025035e05a497a808b004a07b4024800901d10126045802503da0ae403981ad034a4bd402e81b7013e01241d68337068631fc160405d811600940f680df06d100960128023011601f40b48f5b2dee263c39a917b0176351400c805d0826000416a405d931e5a8423a85650002031a012c08b00fa1b6497a8169004606a42b281b1004a0a7c0c08b9b09fe1c6439a80eb1b1604dc0b5805d0ea208dc82682291e95017682d805d1ea905ae8538237218903ae249835d01d60224086d0a703e24222044c1310316307408683150dc2086a012c169004a022415f81e10293118c9d74089a2f6022405d4025811606a403e92f502d2003c8c7962f199615d401280a3057e3e7c8bd8c3c804b000407893af03c245ec1668d45187a04dc92081cd0d5e1f140128ed303962842075c58f2589028e0e781e7019a4202045c0a300461594045857a81d304dc0a4862a814703a497a816901465bdc6e7816a81d34bd40b480a309fe03a404981370d6602cc000807d0db20aec19c80230aca267c2bb853d0c760bcc075816508c600da15dc16901d2060a14ac2590466048c72241eb8f46008a074c169014613fc03e86d925ea027c04d809500465bdc4cf829f030212a401580e9026e07ac0e0c27b03810a2e1478a4e83d7413c0d981eb208a3d1c114c4bb0fb507ae0f8823720e23e447a6932b002a3e9a074c7a3008603a482781310367424c11b90ae81d30774119812301d2426c3aa8130808702cc3598043067103a682381792075028e0b48b9b02d245ec166917b0146081a063c8010726031c8f040a389d6028c39a80bb09e245ec97a813701d205ae11487b300e606ca09bc009226d03a62bb800100fa1acc074800f275e00da093c25902463932074c169099e263c09c85bf1a8a490c093407d82d203a400080230aca15e403e8f5b03d64e4c399873526b602ec0078129263e1e8c4a7412981060a2c07fc0ff1bb6079c66840ff84b20774669407d82d201f427f917b059901f607482bb0f02008c3d185790e6a4c7c03e935b0176020c007844680fb03a401182bb0f461cd498f87330f021df42bc81b1046a06a497a8169133e024c29e818105360a54b35932d0e261a1c2e5807d01a2480c0d5816b064209d454b80db1416292c5318821147501f611f80ff00fa050c0948a0b026e280a15dc0e9004615e40d892f502d219dcb1e82730f620aec94e84ff22e620fc3c88589058503fe0688275028601f607f807d04663aba164ca0303ae0c5c324827515010b0e6c791d885774bd407480230af205a40c192a901060b0c3c884fe8537011c2234235835e008a074c02325ea05a42b282bb01d2155c0d789b1240e4e4c399873522f6060c0a38c19046a30d4af28204846b45ac11a8465092503a615d92f502d2060c95480e9041645ec1668735017658bc14d820481d303a416184ff11120eba161c5bd22f645e42f582cd2c5e18ac39982c30f2103a62b280e922f645e4166962f22da1e42074c5bd09fe13ec39987910a5a03a215dc56525ea05a41ad857b173613fcb7b873305760b24641888901d10b2615d8169173613fc39a87332dee0d6c97a82c908ca03a42e482b085930aec0b48b9b09fe1cd439996f7035e15941ad857b25ea124c161858f046a4cb417882c8857705a45cd84ff0e6a5bdc97a91730f2219dc2c485c304e60aec164cd8f25650b0e1928234857705a45cd84ff0e66022c0d78d670aca15ec97a8493057611948b642bb82d2159427d85410a7a13fc3998181032a0974010429f83024f0c15182ef03ee324214ac27303d6359c2b28169231e4f0c96b957f0af20aec0fb8ed7059a475c17d8733296620fc0df81410d1a2e6ca8a863a83d715940b4814727262e6c8c740eb8e6a1ccc398827302d203ac76b82fd05fe19cc0f58147025907ae11a94b306c206042bc803681d71ccc39a82350e6209cc0b480eb0522580431380a5028e0a5404980072c920a7a075c7eb04e6541c0f5802b031a0b0c3998735046a15943988001011648dc0758219094213ac19c94b306c2060410542358f4608d2162cf8f09c242a215bd06f0372427c004904d226e1d3c16d42b5847e075a157c7a90c4a120407acd2f01e90a9e8bd807881bb03741244297817e) (ReplayFast.packedGroup 6 0x1ab40d484a1060a08d40c0817b028e0514264920706de1c642fa930907b224f401291e902c602f46fd8175248603840fa8d051a121d5441340e1a6fe038455d8217038902f60e589f481430c1409d832902f6051c49c920680eb01d409d8181010501d603a817f017901d62508007063d01c6181833b01fe00441e0403989420c0c182807100ea06040bd8145240e0dbc2fa803900020c1c07f81292482020c0ab8354807301d40bd836f060a481c2fa8145027e051c0c08071065a0c0c0d48235009e0e842cb818d0142020c473838704fa00e492087b107fa02b43b98339037e1a1c1d383270d8e047407d8151163611bc75e9119175105461d59307209e3e9c0a186e91d7104765058a0308b2413c50640a1831a17d41819309065224e43b68a75048501d603884a1063a0da403a838901424c24061c32b06de17a40b49610814312841b4807507120c742e48305063e0e7c1d0827d0142250ca3884c507fa00ac0b7961081430c7425083690b9201d418f839f04fa0e241828337193e063426283fd04861ec4196407589420da418e8071060a0004183835d06760c7c07f8011001e09c4262407189420c1403895ab063a0da40008307071a030c18f85f5253a04a2038c32d09420c0c182818102f6051c09f920700e2564c1c080971272020a038c17b06de0c1490385f5028a060419684a1009e00940008307025203fc8bd91e901060b541c583f9037e44c43d8833905de0bcc1d3826b2615013e182807501ea0e941d6804f0942564cb74831d00020c1c4d2818101fd013e1d2807503e608d41d9866b009e0b1a02ec0bf0669013e02e804f074a0ecc3298305034a036c0388c73094e13f438c937e80e3069406d805d009e0e941d9866b075a03d403a81a903e608d40a6816700e2028408e811521f6321a050c17f00ba0e941d9866509de06440a840718ca61db41618305108e574c0b98547094e31ca02ec04f074a0ecc335830505860bb40d280f500ea07cc012837b029a0174ae290dd11a2366c38e829880bb0454581404f860a0e9416182ed07661e1433583ad01ea01d40d48235070a0094027817f053601740388079063e13fc160853d038e17dc3aa836706ea5adc6708265009101c61c283ad060a0e9416182ed07661e14027829b034a03d40d4823500e24a749ad83b103860d9c67084d303420282027c38507661db41d28093010603fc9df804f08c50e161d9876d074a0294add809301060e5c23283a1070a210402743b3874a07cc18282c305da03d403a87b087630e94182853d0832497c67185eb01050ebe161818d22390eb618283a505860bb407a807503e61df43d843a5874a07cc57c823503e60e944ff83a500ea07cc580893303490eae1d58a0308ce2c6a1d5c45b08b2282a1d2c1a500ea18f41d283ab075a52943f788bb11fa24cc59d43ad86621adc89243ab874a069403a83ab21f62c6a1d5c3a5034a03d403a83ab12662ce21d5c30505960bb43be83a5034a01d40d4863d07560eb413680db247a55340eb823905310eb623891cd0d490eae1d281a50662253444d43a580ea08d45018a0b0c7a500a0a8c2c3060a13e41f68151083210bc1c2827d0a8e05cc65e43a3860a4d6c671431f86d605fc0494307860a073c09b8428834b0c1c0d4823513ea01d40d48a9d066618f4aca40f580ea06a40f9863d060a09fc07a81a5063e2e145d583332b290c7e19f81a501ea0c1413f80750c7a565459d41a581ea01d40f9831f1a96069218fc307035218f418a8335066620cc41a8c3b21b622ec2aa85530eee4f5454b8a950db61c64194838105721d9a0d2d0fb160103d6182827f00ea07cc11a80a99416283cad789fe80eb02a40bf80750d6622bc1b64075815203d4052807481eb037c3b585c301e904ee250836880eb01d4054817f060a009494e807880eb0e8c054817f028206a411a8305283e04ec903822b00ea13fc06f86b3034a17e4b1e805d02620bac2be836700d62a1419080a080bb01740ee831e82770e8ca0f80a902fe050439685f50bd217dc1b5836f058214f4b1e83410eaa04c40d4823505d615f41b3806b150a0c8409d43a3815205fc02380bd014a4efa05ec36f1b720cda054c30501520e8c1d2809301fe0eac18184a10002269405e91ee8757594c9df84630002013a1d2c3050d660cb41898cb08747189c054839d8126001e0038206817b0c14008846309da02f202fc05f0246096471c40a981061acc31380a8872f024c041876d060a0e5c1c283a108ca210424c439b9e2a079c70343978b8a56ea1bdc1cf026e13a21bcc0d1015643621bbc30509890b061bb823305810dde81e81f12089005e00b823302463fea1bac37503ba08dc8484375a13208cc85641a58bea58f40e14023834a008a075c0eb0045031e063802281bb037401142af855e008a14bc2970045093e127802286e745b4011411b8236008a1aec35d00450dbeb7b802286db0ebc01140af815e008a1b5c99f00450cee19d802286d34afc01142d585aa008a116c22d004504b6096802280c30184011414f829e008a1b3d17100450d8e95e802286c3136c011435b9a76008a05cc0b900450ab615680228283050401143558912008a03ac07500450d4669f8022848f091c011434ba766008a1a1cedb00450c6618c802284ff09fc0114339995a)))) (q (q (ReplayFast.packedGroup 6 0xdbc27f836b01d605e41ca932b220234f401582a3016e03040ec912f04fe0dd401e8079066a2c046d389ff04c2038c0d9869509763d3203cc1f3046a02a441c87df051e041a034c0a5000202542d0809b02fe060405d812d0451011600680a5004a025404d817f060a053c19782fd013e007c1ca85870089007e027800d014a05fc18290cd074613ea006c0a501360604156800d05d2007c034876926b60ac2034c01f001a029411a808e80bf1d0cb868f451f0e3f7425d8055850e160200fc0a5004a02540bf8305003e0dec3088045817601e200fc01f001a0b641748181014a026c156813b004a02540bf81a9046a017c3b680690112011402a80bb284e070a022c30b060a13fc03c949d0bee01143c4408986160344182824f064a02fc050804503d20a9a034c0a5046a124c006405f803e00341748181014a026c156813b0cee017c034813103de2c9a034c181014a026c156813b003e19dc00682e9004a05fc0d481f303861c644288055011205aa02ac2d9014a025404d805500d20444920405f8302017a050c6bd092501a629e83a280ab12a41d1401f801a0ba40c080a501360ab409d817f046a01a400f837300aa028405390430eae4202053c2e9014e1024055811f12010286156813b05d20dcc02a80a10925030e83780b1846e4202053d0bf03724212050c11f02860c9435e401f80d2025404d87eb005606040ca800d05b20294156813b004a05fc0d48235060a18f405384930d6a02840688143017e007c54b82311d25007e0a180d108a6020400f8263021d007e0c680d70162151c24d8101003e29fa05fc0f10642043a053c069001a029411a8493001a0ba40c080a501360ab409d8025012a05fc0d481f3046a1ad405080d1014e02ac23789fd03ae02b614b89fe81573a8c3ab8ebe814f09d454b40698136060405280688143197411781cd0646057c175829d117a311a039c235092501a6156805f827601a202ac1fd05461e44172400d8302029404d82ad02760154006805f00d32c7413a8b1480ab017c0c080a501360ab40f982351406015403e8141140604ec012812300e619dc8b18069208101ce0278013023e03440504055830204ec052802503e608d402a903d00d3283413a8a5705ae298a02fc23500d201cc02f8a0a8143048c0ee907d080e3aa2039c0690302029404d82ad0276003402f8b1a80d3029404d8181055a04ec034830504fe07cc57c86b721ad01a60398068813f0c1418184a1065a07cc0c08ce3007235cc20b4073814a013c20082df0c86002c02a907280d30c1413f800d013e283a02fc0a5060a037c176817f1ac9015604f800d014a08c4502400d814a1004005809f0136013c22d805503fa01b47d381b51ffa096c118805f043a3fac11f87c72c62580c08480ab015a0de43fc87fd014e08f40a588ab064e01a477e8f3b02fe00347bc406989ae0e0c3a1874f0eaa19dc85c90b706820b84920405f813e100422d80d108de3a5a02ac0a5012a0154200800b08b6017c94a803280bf0294200800b08b6015404a907103e24a548464055814a116c200800b004a013c02f810900aa00cc0dc917b26b641d48398fd920f21a5481e86bf169d017e052845b0802002c04f805f1f4e01a4039917b006601d60f8908c80e710040dc8055215a3f8478a80d1033e08747614069a0ea41cc838803322f64d6c034907921fa1d2c144405f814a116c200800b03ee1afc132824b01ce300c1188ffc806708dc0dc9062806300c4874810a8063075400482048027004c2f5803900621a2c9d7403180e6004c012804f0062348c9e2820f22f900c611a8073002600c449e804f060a0dc40e9803301a2032c86683ae8067013c00985eb00e608d41b8805f039e050401c8437263647a40c18dfb12ce280c16480330eaa050c13c8eb480e722bc009403180620604ada40318b7e00da009c0a12b6a028403a87eb0072013c1828013006217a447d9611026e01e40b680c28063013c009830509f202e43d8816d0f02129c2a0853f0a5a13fc0b3817f029a497c0d48235014201d43f5803909ae271407480730c2e31cc20e863b0cf200c40ff92e9017e282c0eb8b89142a288450b82d726bd02fe0ba80bf1c56402c07e8eee817f02fc71681b1204102fe05f8b5f08ce2e0205fc333017e4352018c28103f20a4c186825f01ee03ec01880e108ce2ea408a8c868063110c01840fb9c5a3fc47e588b7204103de7f78e2b1f9222dc80a40319d8e3bbc77b8e0300621402074c34d2aea07fc149830d086631cc1af812481c307e4149830d04be05d43a782831d9e3ba470593711e2501ce0e780b309a217b4132932b048203dc0de81a300e5030e052816701860fb2009c141014201d43f58039060a038407485e911f601e40bf81670186004a074c141014200e418284ff09f205fc253870d05464cac00940e182821fac02783050c1e01e413e817f02ce0fb406184f924be150405c84a704ba1ab40df89950c75030e18284ef0f220a8c99783af1dc9028603a830502f613fc2f4807880eb1fac0278305004a05a46b3836b06da13fc296853d0a7e150403a818107da16fc0ae80e90f6205b43c087c304d207fc6778219246d01d60b49600807300e40a080750142038418e80c3060a17ac1ec80252c2203ba070c0750072050405085bf065a) (q (ReplayFast.packedGroup 6 0x214405d80b719ae0bd411d4011860a128418181a7065a3b1495485c90676222c008823b05ea0bdc060833d068a04b2045c019046a0344031808b0026038c95484a10076009418280cb032a01fa065c4a101c6004c954833b001e004418292a104e2065467884c48117004c07192a9094200ec012830512ca01fc9508cf1018101fe954833b002258442c885f50bd20ffc2628ce7046e33b2031c00d0942004c0718ec506c204e4104401981c6004c005c38f0b0e0e4400780bb01c6004c079800b0435004e0718019001a0afc0094019801a038c00986b90115004e00c803b01c601fc006806322f24c6c0f9801310ad01fe006808280330c0c25084cb0076038c0128305003203bc366954480330c0c25084cb027600ec0718025060a039400c800d0eda032c2a3817b00fe08aa072c13b06de05f410540198276051c01d83030942132c2c980e3004a0c1494e80bb0196020c00c816722c20bf442891dd1bbe490201dc0df01c600ec00686250ed2064410d403b801a060c06f80e32ade1894954803a81c7189c0068291073a020a070c277128a11e2019c1f30112038406f8047006605e4880876a806700cc04480e107160aba070c235038205fc0068235013f0564113407d89461b341b04033846a011c005936d25623b141c981f3199e046c2c386ff013e0844113818102fe1dac06f807d1f4e00cc56f912f01c60dd434a908d09be3e4206ac5d50c064534032403380665c1a065c0cb03ce03346df40cb99a606e466440a983a2288200ec01d048a02a200ec01d014e02a412c908e818708fc42181d6815300740538e550466397a053c01d014e0ba412290a2814f0ba4738401d803a029c09180cd1cbd029e174801d019a39c200ec0cb003a030c05380d501c245ec7f382c31b2608d412c90ab082602a481780e52692034c2708f9681cb178c6c984d7060a151c2768f970566019440391eb10e6494c3938f53255242f2070c0d5019600740618d930bd65b8c8bc931b001e4ebc16a8413016a0cb491882ff0071035600e907d0bd64c6c7c296e309ae45ec7ed80cb0586030c6c980d505fa073c3a180b5248240bc11086c921061d7c84240b5860a02d41fc861f037d035606a80a68197007406180a71b26026c83e80cb01ab096483940cb846a124c35c908481373b2c182809b055a004400780bb04e2161c1c784c506a9030e6f58dc10b7e24f2053c01d1c9639a42df85eb014e1a2c1c940a7858617ac2df8cd51b265b8c8bc91e9060a003c704839505aa104c72f82ed057246ac2228e6c803b364c0f38e4b19aa08d40ee8e5f003a39bc9548e0f01820b0c20980a922f640bc71180a709ae0c142a384ed1ef6384a060c5c912460e4c008800f1d9609c41bb401d83ba397c66a8d93003a40bc05fd2cd015202de2fa937d013602ec00782ac81530b0c2098212803b077472f823519aa364c364801d0586104c8bd8e23014e135c182854709da028470940a781a64d242708e12803b1d4466a8d931d8a38746f984af003a383c7658305013502863a28078813706644004091a3520b2c069408f81be02160428259048a425a042ce5b0466399a040c30305864cca03cc6c9044101c6038903080eb45ec94e820280e340ac34a90348097161c30f81ce80930b2c8b5403b85763ffc0668e2e805b0ba4027808100f21acc1748085005a02cc03a807d007642441228e6080770ba40408079005a021403186b3039e174492281331d8a1e146fa8075139a095c024402d81020ba4042806323de00b4b2984af26a23b1403c85bb00e21acc3a1875f046a01f47d381830352102c154803b21260914731403b80964d1c01d86c901a9021604080790b7601c435982d305c20ba431e80011bca0214178875f0cda166431880570a8e08d403e89cd030a05f4095891a810b020403c85bb00e21acc174807500fa27340bf818481030ba404080850113003494d408580de020a040c2e9009e5b8a03cc2e900564db410d40758d6608340e740718d662682037c06f035a45e2037c06b1d9600042508305060603fc2a38171072606ec007807080d703cc1c7800b0722161c34580928013018c0068063139a01ac00489a102fe0232035c2c300c6020431281fb00ea02cc359806f01a601e412681a900d60994042407580c602040fd862505860bb418d8301060a1a9c035807500f2099412680858246095c1908f0c81030b0c21b84350d6614dc176407980c601d47fd817f0466137c7c04075858601d4176831b0a6e197c1b38113235101d635996ef139901be0068063852a06f2030c1f3044d017e40e8aca808b36f4505403f80c6024201ec1bf0c7e0392019c04b043d00ae01581dd006500ae015823302464192015c07520e1007e0dc909e801b05fc0c080a5001a1004022802b003e0ba401e84ff00c21d0c03481fd03f61d6cb86810d00be16d40428f57007e07243ff8849096e0dfa034c0c303e23d2c1e2909e80c30dec06181f11e96427c15b83c4807b00ac00f82e90302135c457806e8057029404a809b02fe00ac9ad80bb066e08a2015c09501360294015800d08460c142d082530a8a0ba420982c302fe06040d481f3046a0dbc0bc91010f1201843b582a3007a05ac0c58c1d2212458a015c095008a00340528025013605fc0c081f3046a0204182804f00d2) (ReplayFast.packedGroup 6 0x4161917b2dc63f7426b80b52482422c03282b3100e20248f587d702aa054c4ef8003067e049c0434057a4824622026c30506b5012e7e785c90a8e131416e40479cca1374728404386560a7cb498d3c808318f49c486e300ae151a01ec4e1014100ee052803d08a6010411a81f3000a00341138043006608cc12b81dd201a0b3c6f1817f11e20b3401d404388a6077a01ec04700820604025803d07be08d40f9817f001a089c26a817f0302011c020804b007a0f7c0f98235001a089c657804302ee403426f8f6a8097011c11a81f307ca0f6c0bf800d013d011e020823503e6003411380472536012c80684df02fe3daa025c00d253608dc1749016808f07cc11a800d044e010480c823720160b3c0bf902109c20262020c23503e6010405284d724c200140bf808d0096268415240439ff6137c7b24041801a089a01ecffd20323fc40bb8f2c8077296c1308c62803735f400d93f080630d4c4fa402b8bd6073a011c0050925007e00280728023020c037809280175b8c0f0400986c60c6c00485eb2dc64c6c05a4005802200143118291014a007c0038082800b00ac01181a903e62a4400580050e365682015c02303e62c0a011c011052200ac011830b03d60294313801f010608b41028dcd018a21e4018402b8022002c002802b00761c6c66f954128020364567936315e900ee01d8315167900ee015800b22120012015c00b035229b408b8a9e8017002c0f98017846a089a002c235000a004431381f3002e037c3b48719280227fa00bc02b002e2832015c0110c4e0a440528083070206a450189f5000a1554008833f141a339445281d7246a27ea014c1a913e900160028a0e804307cc4ff401f80220a440528a4c800b07cc002801f0336027200fc215002f14245024011802208d400580170d6a0244008801705fa007c35a8ec5264a002cb71824d0185007e00b800b00225b8c35c8020802f002c00882fd002e4a6c76582be802f08d400580610436004400b82e90302095c03440178436005c005801105fa011c76283930b9212f411a82e902fe06043a48d27015e0a8c187828515c1005e00580df002e1da49be821a802f037c00882fd0ed6005c02393a88033006400f906e803307c4058401780164a6c06f8743030201a2008c00b0022037c00b8033003200ac16787688033189400840178022037c00580172dc6021200bc01101be002c049937d0ed100460f980170022002cb71929b000d00460058235044e00ec008809302fe00a40ee81848023005c01d8093008e002c25e8395003200ec04980950022002c39d812105f2198c32780170832011c1c582c30b42000401e81f72bd2051c139807d037e17bc3618041054205fc60c404185a6131201ec03b001600f4a9292670bee080201ec0190076024c04a801100161cec09082f90cc604640c0807c8033005c01d8093008e00640058235044e00441c9828d04ae050a01dc611002e0044005803d26563b14137803b043a37340a380252cb500ee0088017007a3b140d481f9007608d4005804129da0c4c05981d719ea4f1489c80f11bf60274113403d802200f401d80418d66021201ec0cf056900ee00b800b046a089c0bc817f030200940464019802200e401d81fd03f6006201dc1e304660774757403980723ab41228e00807309641198dfe8033005c0058235044e00440ff820102f205fc0c08349004a08cc1a340178016056c00b401380f64652008c0190082002c11a8011007600ac04081a9009a565c92280d3002605fc01c80d107263b142c585c90c165494489928f030a010c057403980320044009803b00560204922804d046a06a4acb841b012a00ac1c585a1030206ac11a800b01a606a401c8257064200f436282d31f9d00e60d5823506c2128c01c803d950a00f2026c2350016004401d802b0102491406980190082004c88083952656162c2c3873702fe06040c280af1a4e0a8c021c1c3061e0a14145403b8032010401d93af0022005a01dc019002608d401d96031bca06041b480b90946010a01dc0190026002c026803b03020092026c011085e005a01dc01902fe004411a800b06060234069403984ae0c82012c07d120d006600880348027004404780330c4a00aa008c00b002208d47ae40118016004411a8cd710890046331800b25565b8c35f400b860a038c01d801300160bf418982ff001a00e49958011009a4ebc1ca821b0b0e01d2008c0110026038c00582fd00760c1418982ff00724cac027823e8023004c071800b05fa00ec182831305fe00e4995800d0586013c00892911a7a0064007802522f20822012c0e300160bf4027803b00260c14006831305fe00e4008932b019e075a00cc025060a0e5464f81d909f9004611a804d2d6e4ebc1ca92ff0435002e00980e300160064071802500d600440f9807f00020384031407f80d607cc0718001002208d40eb8a03035200944fa8063015a27f2031c0e3046a01ac00880d109420064009803b004a0c14031807f01de02aa035c03b00d5006601d823500322832035c2ff05d200e200cc0e30026006404582e900d5022e0718001002600ec0128305060601b404d836f065607644f68344803300ec11a80190022050c04540118606128400980e31d8a00ec0128235060a069c008836106aa05ec2c384fb240e))) (q (q (ReplayFast.packedGroup 6 0x82a00cc0191dc101ae11a8076809700640254009846a0022034c01904fd005691e801480cf00641a8406580da0052013c0270029018e00c924280c30064262405f84a2005202dc0191349015e00c943880ab006427e405381b60052002c0050d0d014607c8014809b00145784049800a2c02020c01905d900a6011803d0092007c17482d9001a082c0c894932c0200a44b38b6280530054002801929260e842758191044a031c0368da50082015c01480708093007c1749144807b18a400f402b9c6e405c1e9903880470094015800500462a741b28014804700c401182e90092007c01e803f800a09b201ec0a5181200f401f40498062008c1748005009e0534ae290e310660d0cb468b3a8047006400a827f004500fe00280151a962cea018c005153900ae0028b38804b07cc0028b0103e62a44010d0fb002b07cc11a89ff046a0054506834f035200940188005046a00ac17880490c7a008450188c7141500c6015832700c100ae0d48005046a282c0108a03069e00c2014c0050c6a1a1a00ac1a9000a08d4505802114060054a0281d6802b001411a834f004a282c0108a03137e283c3b680152c5a27ea00ac23513ea00a42d48014805308d44fa8005046a282c4fc93f711a61f3441089fb00520134133805c805300a4002823500420d3c0688051064658c466b8a0b0662005413995d9236e168c91091a70326051c4fc8a0511b6040c0158509029a1c1c37a8227273200fc6834015846a27f416b801509c501460028235005200840688a0b13f601444fe8821047227e2028c235005231ec4fd4029846a00a2026c005046a282c4fe89f905ae0ea2015c235141d003e007821a804306a40028235009a00841a780250056282c02995d68057001400c82350042282c015835b0bb6014433581d68057001411a80210056282caeb88d30f9a233c44e867b0382015451081b70d3a18f4ae1930080ab00ac02a8005046a00840158a0b00b6293c2ed8f3703ad016e11a834f04ae089c30289fa80ab08d4010834f01ba001411a8a0b2bae234c3e688d121ba01542ed81971a9a075c06b819314b5014600c82c305f60e048668097027e0da2027c01906b6000a015c0190586091c08d86fb00560bc413f82f50ca61dac20a80510bd20572026c04d00c6001411a8a0b0042575c46588d311761f3450289fb2026092450783431419013611a81a913ea06a402f8063000a08d43f58a0b00b643845c4820f01ae053402682e9009e443c8c8925880c70084030c005046a04f4505405f846a06a44fa823500c206a45028235140e018caa0823500be27f2031c005003208d4010834f141602744fd95d70632232c4e98a0e80c308d450382551409017e653805a804308d4010404d809a000a02dc2350179015611a80a880a7234c3e682352d1a283a01fc03f12d1014617893aa803713ac00d404587b206ba01fc2cb06f900f6165895280570bc496f4025867e08d41998a16803307cc11a8005060200640128305044e2a7c4fa8a91153a1c6c9eb84672256234c3ab96ce804b0064002830115222a7486b831114da05845464019846a006419f800506020094022819721ba234402f4025a1f608d40e58019846a0c14113801913fe5504012883311b2075c11c89fc804b08d400c80050896282a00cd0fb000a2c0401182d30031008e19f936f21c620ccb4680051675006600c8235060a089c24e833f030e00149b7923d03ae1fdc65985291635006611a8305000a089c59280db247a337c0eb834b1671005611a812e801f0ba40bf800280170294001c003001e002c04480188017000c457800303f6003c11a8003001a018400a8005026e1d6c08681fd0015005600782db09ba0b12007c23500063dd4007818100660034030929b09be0054162802502f1005684b81dd213d003e001854505b2003406982d10302008c209929b001e0c5c0fb84af00023dd412b84df03da375c7a58fdf00960154853400f80060034011929b0826151416c80d305a206040008f75001e07ec26f800b1bae012c853400f8002137c6eb8fc11e96012c00a816a80173dd412a825709be07b47ef88251f81000e0178003001604d400780a3000202fa007ccdb03ce37b2005c003014608d47ba802b09c2018418284ff240e0c5c694819d014e002c880800f22f64a5401e8e6b1c4a11cc2d3874b01a900f60f38fc31d7e3fa42d982230209002e01584e10e92002a015ce7703ce431a005d17b0016079c7f480792189002e7358e75007a3892001c0030732078411a8f7509be01841b781488007001411a8f750006002c0f0805100a63d2c7e0803f03e6089c162802b026d00fe7ba837b09fe00ae3ad8015214d002e001800f232d000e02d8003019a002c18284d703c24c5c7068005005600047ba80630eb6481c11592cb114239dc7218743007e178c14091f102ca3842031c0cd001600140f0802b09ae336c3a185eb046a00047ba8067096e0e0c43390fd092645ec16180b51c4a49040328e7680b7001411a85bf25621084184805b00560dec09b82c501a5016e7ba9017256216fc18493af0842104c99285fd000a114c11a8001262e3c9cb71830501de128416a81db2e1a1cc40c48d0b1aee22641558a0b0cf235fc50a4003800a08d4249800503c200ac98b8f0b1eea393c02d85eb1b8a) (ReplayFast.packedGroup 4 0x94011800f000600043ae8007069e005c00581850c525b8a005c00f000205fc31480130069001e314827a800b0004314800300021d740078025069e008c13d8005001a05fc9308185002d00160128023001e000c000875d0ebe00b400e803704f601a41a78ec50b7e03cc09c8fa72d660c746678d5d002e0114571804700720c54321805121ce2d9a000c003001e00941a78023000e0004002801104f600340bf81810066005c1588de3059e002c0dc8058800b0014006803325360ac2002c2e1043603fc041800500321d9c00d92710986060a00cc53d255203b40254005810603fc13d801900b6018c1fc806b03ca0e6c02893070be20012003c00f014a0fc400383f2801740f47c090711e823f6427091f720f21d6483b4003801e007c00180290056002c1f9402b803e18a4001402980060104014861d08c60c22014c0410586019c23196bb0ed5007e007817f005e007c31480410586019c53384f70ed1007e02082c300ce00bc00f8a670ed217d493d401f8c5200ba007c01f05d20bec027817f001e4c6c15e400f85d2003c9388768803f007c014803b07ca0f5c17482d900ca00aca498b6305ce4cbc26080568077007c01483e507c60f5c174802300ca3694015807129262d8c10391f5265e17dc3718060805300f4014803b0192)) (q (ReplayFast.packedGroup 2 0x233c409800100060ccc1ab82e306b20b5c124805d14da2a34547894100be2a2a003c3331066436c3ca40058cf600c4001c0210002014c0c781f3009200540eb803f2a9a08e402640018352008c0108a9f001e000c000875d000a001c07a800b0c52002498d8042801703d427f8055066e43341ec8148800f) (ReplayFast.packedGroup 1 0x6a40f980031522000c00080070666001401880270e9a0d62003c003066620cc86d93a10061001600181f31522001400383330f2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42409 : (runProg 6 (evenMask 217) (s42409,get4 s42409 0) p42409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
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
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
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
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h44 h63 h64 h76 h78 h80 h84 h88 h92 h103 h108 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s42409 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R (R Z7647 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R Z4758 u14 14) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1924,Z5567,Z1924,Z1924⟩,⟨Z2649,Z6723,Z2649,Z2649⟩⟩,⟨⟨Z141,Z3761,(R Z7758 u64 64),Z141⟩,⟨Z1307,Z4887,Z1307,Z1307⟩,⟨Z2070,Z5741,Z2070,Z2070⟩,⟨(R u63 (R u39 Z2807 39) 63),(R (R Z6920 u24 24) u88 88),(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4124 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1493 93),(R (R Z5144 u14 14) u78 78),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2240 u108 108),Z6148,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2987,(R Z7126 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4407,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1749,Z5264,Z1749,Z1749⟩,⟨(R u49 Z2494 49),(R (R Z6454 u24 24) u88 88),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3197,Z7354,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R (R Z7665 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z1102,Z4781,Z1102,Z1102⟩,⟨Z1962,Z5605,Z1962,Z1962⟩,⟨(R u84 Z2670 84),Z6809,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u76 Z185 76),Z3843,Z7788,(R u76 Z185 76)⟩,⟨(R Z1356 u92 92),(R (R Z5071 u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2110 109),Z5803,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6984 u92 92),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4154 u14 14) u78 78),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1530 93),(R (R Z5172 u14 14) u78 78),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6240,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨(R u63 Z3011 63),(R (R Z7176 u24 24) u88 88),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R u80 Z759 80),Z4492,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1800,Z5301,Z1800,Z1800⟩,⟨(R u113 Z2519 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3303,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7694 u92 92),(R u65 Z62 65)⟩,⟨(R Z1145 u88 88),Z4824,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1983 39),Z5650,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2747,(R Z6837 u92 92),Z2747,Z2747⟩⟩,⟨⟨Z283,Z3877,(R Z7839 u64 64),Z283⟩,⟨Z1403,(R (R Z5105 u14 14) u78 78),Z1403,Z1403⟩,⟨Z2170,Z5976,Z2170,Z2170⟩,⟨(R Z2890 u88 88),(R Z7030 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨Z495,(R (R Z4179 u14 14) u78 78),Z495,Z495⟩,⟨(R u93 Z1580 93),Z5210,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2324 109),Z6286,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3051 u127 127),Z7249,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z883,Z4576,Z883,Z883⟩,⟨Z1828,Z5454,Z1828,Z1828⟩,⟨(R u113 Z2552 113),Z6552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3322,(R Z7538 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,(R (R Z7732 u64 64) u92 92),(R u1 Z99 1)⟩,⟨(R Z1195 u88 88),Z4850,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2037 39),Z5700,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨Z2775,Z6859,Z2775,Z2775⟩⟩,⟨⟨(R u39 Z320 39),Z3992,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1469 29),(R (R Z5124 u14 14) u78 78),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u44 Z2199 44),Z6038,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2959,Z7098,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z544 76),Z4316,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R (R Z1654 u88 88) u92 92),Z5231,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3099 u108 108),Z7324,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z959 u20 20),Z4694,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1854,Z5521,Z1854,Z1854⟩,⟨(R u49 Z2589 49),Z6616,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3413,Z7606,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3505,(R (R (R Z7651 u24 24) u64 64) u88 88),(R u1 Z10 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R Z4763 u14 14) u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1943,Z5574,Z1943,Z1943⟩,⟨(R Z2653 u20 20),Z6743,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R Z163 u12 12),Z3765,(R Z7767 u64 64),(R Z163 u12 12)⟩,⟨Z1325,(R (R Z5058 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2074,Z5750,Z2074,Z2074⟩,⟨(R Z2835 u127 127),(R (R Z6947 u24 24) u88 88),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z380,(R (R Z4134 u14 14) u78 78),Z380,Z380⟩,⟨(R u93 Z1497 93),(R (R Z5150 u14 14) u78 78),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u44 Z2245 44),Z6158,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z2991,Z7131,Z2991,Z2991⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4429,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1753,Z5274,Z1753,Z1753⟩,⟨(R u113 Z2507 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3205,Z7362,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3586,(R (R Z7676 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z1119 u24 24),Z4806,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1966,Z5612,Z1966,Z1966⟩,⟨(R u84 Z2674 84),(R (R Z6819 u24 24) u88 88),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R u65 Z221 65),Z3850,(R Z7796 u64 64),(R u65 Z221 65)⟩,⟨Z1360,(R (R Z5091 u14 14) u78 78),Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z5811,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2868,Z6995,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4163 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1552 u78 78),(R (R Z5176 u14 14) u78 78),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6248 u24 24) u88 88),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3028,(R (R (R Z7227 u24 24) u88 88) u92 92),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4500,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1814 u103 103),Z5307,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),(R Z6500 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3307,(R (R Z7506 u24 24) u88 88),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7700 u92 92),(R u65 Z66 65)⟩,⟨Z1161,Z4829,Z1161,Z1161⟩,⟨(R (R u39 Z1998 39) u47 47),Z5659,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨Z2754,Z6842,Z2754,Z2754⟩⟩,⟨⟨Z292,Z3881,(R Z7852 u64 64),Z292⟩,⟨(R Z1408 u92 92),(R (R Z5110 u14 14) u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2182,Z5990,Z2182,Z2182⟩,⟨(R u49 Z2895 49),(R Z7042 u92 92),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z505,(R (R Z4184 u14 14) u78 78),Z505,Z505⟩,⟨(R u93 Z1591 93),Z5217,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,(R (R Z6354 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3056,Z7259,Z3056,Z3056⟩⟩,⟨⟨(R Z907 u20 20),Z4600,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u44 Z1832 44),Z5460,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2556 113),Z6570,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3335,(R (R Z7569 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,Z7737,(R u1 Z104 1)⟩,⟨(R Z1199 u88 88),Z4856,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5712,Z2041,Z2041⟩,⟨Z2779,Z6869,Z2779,Z2779⟩⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,⟨(R u29 Z1475 29),(R (R Z5129 u14 14) u78 78),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2209,Z6070,Z2209,Z2209⟩,⟨Z2968,Z7105,Z2968,Z2968⟩⟩,⟨⟨(R u76 Z548 76),Z4336,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5240,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2421 109),Z6412,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3103 u92 92) u108 108),(R (R Z7335 u24 24) u88 88),(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z969 84),Z4702,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1863,Z5529,Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z6628 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3424,(R Z7622 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3536,(R (R Z7656 u24 24) u88 88),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4770,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1950,Z5581,Z1950,Z1950⟩,⟨(R u84 Z2661 84),(R Z6763 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3797,Z7772,(R (R Z167 u12 12) u20 20)⟩,⟨Z1341,(R (R Z5062 u14 14) u78 78),Z1341,Z1341⟩,⟨(R Z2078 u103 103),Z5758,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z6971 u24 24) u88 88) u92 92),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z386,(R (R Z4142 u14 14) u78 78),Z386,Z386⟩,⟨(R u29 Z1501 29),(R (R Z5154 u14 14) u78 78),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u44 Z2253 44),Z6182,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z2995,Z7141,Z2995,Z2995⟩⟩,⟨⟨(R Z745 u16 16),Z4454,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1760,Z5280,Z1760,Z1760⟩,⟨(R u113 Z2511 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3209,Z7371,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R (R Z7681 u24 24) u64 64) u88 88),(R u1 Z37 1)⟩,⟨Z1131,Z4813,Z1131,Z1131⟩,⟨Z1970,Z5620,Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3857,Z7806,(R u65 Z233 65)⟩,⟨Z1374,(R (R Z5096 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u44 Z2139 44),Z5853,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2874,Z7007,Z2874,Z2874⟩⟩,⟨⟨Z459,(R (R Z4168 u14 14) u78 78),Z459,Z459⟩,⟨(R u29 Z1556 29),(R (R Z5181 u14 14) u78 78),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2316 109),Z6256,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3035,(R (R Z7233 u24 24) u88 88),Z3035,Z3035⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4526,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨(R u49 Z2528 49),(R Z6526 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3312 u127 127),(R (R Z7510 u24 24) u88 88),(R Z3312 u127 127),(R Z3312 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3649,(R Z7709 u92 92),(R u65 Z70 65)⟩,⟨(R Z1172 u24 24),Z4836,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R u39 Z2003 39) u47 47),Z5667,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨Z2764,Z6848,Z2764,Z2764⟩⟩,⟨⟨(R Z297 u78 78),Z3885,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1412,(R (R Z5115 u14 14) u78 78),Z1412,Z1412⟩,⟨(R Z2186 u108 108),Z5998,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2928 113),(R (R Z7056 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4216,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5222,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u45 Z2334 45),Z6368,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u44 Z3066 44),(R Z7271 u64 64),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u84 Z922 84),Z4652,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u44 Z1836 44),Z5475,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2575,Z6586,Z2575,Z2575⟩,⟨Z3351,(R (R Z7576 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,Z7742,(R u65 Z118 65)⟩,⟨(R u29 Z1267 29),Z4864,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2046,Z5721,Z2046,Z2046⟩,⟨Z2783,(R Z6877 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R Z350 u103 103),Z4030,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1485 93),(R (R Z5134 u14 14) u78 78),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2232,(R Z6098 u64 64),Z2232,Z2232⟩,⟨Z2976,(R (R Z7110 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z555,Z4360,Z555,Z555⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5249,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u80 Z2470 80),Z6436,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7340 u24 24) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z979,Z4716,Z979,Z979⟩,⟨(R Z1869 u108 108),Z5537,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3463,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R (R Z7661 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z4774,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1956,Z5598,Z1956,Z1956⟩,⟨Z2665,Z6796,Z2665,Z2665⟩⟩,⟨⟨(R u84 Z179 84),Z3823,Z7783,(R u84 Z179 84)⟩,⟨Z1351,(R (R Z5067 u14 14) u78 78),Z1351,Z1351⟩,⟨Z2082,Z5779,Z2082,Z2082⟩,⟨Z2846,(R (R Z6976 u24 24) u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z397 80),(R (R Z4148 u14 14) u78 78),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1507 29),(R (R Z5160 u14 14) u78 78),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u44 Z2263 44),Z6196,(R u44 Z2263 44),(R u44 Z2263 44)⟩,⟨Z2999,(R Z7151 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z750 u47 47),Z4470,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1765,Z5294,Z1765,Z1765⟩,⟨(R u113 Z2515 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7386,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,(R (R (R Z7687 u24 24) u64 64) u88 88),(R u1 Z42 1)⟩,⟨Z1141,Z4817,Z1141,Z1141⟩,⟨Z1974,Z5638,Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R Z6829 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z263,Z3873,(R Z7816 u64 64),Z263⟩,⟨Z1383,(R (R Z5100 u14 14) u78 78),Z1383,Z1383⟩,⟨(R u44 Z2151 44),Z5864,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2883,Z7013,Z2883,Z2883⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4174 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z5187 u14 14) u78 78),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2320 109),Z6262,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3047 u127 127),(R (R (R Z7237 u24 24) u64 64) u88 88),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4539,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u44 Z1823 44),Z5443,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3316,Z7526,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3677,(R Z7721 u92 92),(R u1 Z89 1)⟩,⟨Z1191,Z4844,Z1191,Z1191⟩,⟨(R u39 Z2033 39),Z5693,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2771,Z6854,Z2771,Z2771⟩⟩,⟨⟨Z308,(R (R Z3980 u14 14) u78 78),Z308,Z308⟩,⟨Z1426,(R (R Z5120 u14 14) u78 78),Z1426,Z1426⟩,⟨(R u44 Z2191 44),Z6024,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2942,(R (R Z7083 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z539 76),Z4240,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5226,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2357 109),Z6396,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3079,(R (R Z7308 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z927,Z4676,Z927,Z927⟩,⟨Z1847,Z5499,Z1847,Z1847⟩,⟨(R u49 Z2579 49),(R Z6600 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3359,Z7589,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3741,Z7746,(R u65 Z128 65)⟩,⟨(R u93 Z1292 93),Z4872,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2050,Z5735,Z2050,Z2050⟩,⟨Z2787,(R (R Z6889 u24 24) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z354,Z4042,Z354,Z354⟩,⟨(R u93 Z1489 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2236 u108 108),(R (R Z6122 u24 24) u88 88),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2983,(R (R (R Z7117 u24 24) u64 64) u88 88),Z2983,Z2983⟩⟩,⟨⟨Z564,Z4384,Z564,Z564⟩,⟨Z1734,Z5258,Z1734,Z1734⟩,⟨(R u80 Z2481 80),(R Z6448 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7345 u92 92),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4754 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u109 Z1905 109),Z5545,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2617 113),(R Z6712 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3498,(R (R Z7648 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z4759 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1931,Z5568,Z1931,Z1931⟩,⟨(R Z2650 u20 20),(R (R Z6736 u24 24) u88 88),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z148,Z3762,Z7760,Z148⟩,⟨Z1321,Z4895,Z1321,Z1321⟩,⟨Z2071,Z5743,Z2071,Z2071⟩,⟨Z2817,Z6923,Z2817,Z2817⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4130 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1494 93),(R (R Z5145 u14 14) u78 78),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2241,Z6152,Z2241,Z2241⟩,⟨Z2988,(R (R Z7127 u64 64) u92 92),Z2988,Z2988⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4416,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1750,Z5265,Z1750,Z1750⟩,⟨(R u49 Z2496 49),(R (R Z6456 u24 24) u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3198,Z7356,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,(R (R (R Z7666 u24 24) u64 64) u88 88),(R u65 Z29 65)⟩,⟨Z1114,Z4782,Z1114,Z1114⟩,⟨Z1963,Z5606,Z1963,Z1963⟩,⟨Z2671,Z6813,Z2671,Z2671⟩⟩,⟨⟨(R u84 Z186 84),Z3845,(R Z7790 u64 64),(R u84 Z186 84)⟩,⟨(R Z1357 u92 92),(R (R Z5088 u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2115 109),Z5807,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4155 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1531 93),(R (R Z5173 u14 14) u78 78),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6242,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨(R u63 Z3012 63),(R (R Z7203 u24 24) u88 88),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨Z776,Z4494,Z776,Z776⟩,⟨Z1811,Z5303,Z1811,Z1811⟩,⟨(R u113 Z2521 113),(R (R (R Z6490 u24 24) u64 64) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3304,(R (R Z7502 u24 24) u88 88),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7696 u64 64) u92 92),(R u65 Z63 65)⟩,⟨Z1146,Z4826,Z1146,Z1146⟩,⟨(R u39 Z1984 39),Z5653,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2748,(R (R Z6838 u64 64) u92 92),Z2748,Z2748⟩⟩,⟨⟨Z285,Z3878,Z7840,Z285⟩,⟨Z1404,(R (R Z5106 u14 14) u78 78),Z1404,Z1404⟩,⟨Z2171,(R (R Z5982 u24 24) u88 88),Z2171,Z2171⟩,⟨(R Z2891 u88 88),(R Z7035 u64 64),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4180 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1581 93),Z5213,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2325 109),Z6288,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3052,Z7251,Z3052,Z3052⟩⟩,⟨⟨Z901,Z4578,Z901,Z901⟩,⟨(R u44 Z1829 44),Z5455,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2553 113),Z6564,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R Z7556 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3699,Z7733,(R u1 Z100 1)⟩,⟨(R Z1196 u88 88),Z4852,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2038 39),Z5702,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2776,Z6860,Z2776,Z2776⟩⟩,⟨⟨Z329,Z3998,Z329,Z329⟩,⟨(R u29 Z1470 29),(R (R Z5125 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2203,Z6046,Z2203,Z2203⟩,⟨Z2961,Z7099,Z2961,Z2961⟩⟩,⟨⟨(R u76 Z545 76),Z4318,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5232,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2381 u78 78),(R Z6406 u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R Z3100 u92 92),(R (R (R Z7332 u24 24) u88 88) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R Z960 u20 20),Z4696,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1856,Z5522,Z1856,Z1856⟩,⟨(R u49 Z2590 49),Z6618,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3417,Z7610,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,(R (R Z7652 u24 24) u88 88),(R u1 Z11 1)⟩,⟨Z1042,(R (R Z4764 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1946,Z5577,Z1946,Z1946⟩,⟨(R Z2654 u20 20),Z6746,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R Z164 u20 20),Z3774,(R Z7768 u64 64),(R Z164 u20 20)⟩,⟨Z1327,(R (R Z5059 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2075,Z5754,Z2075,Z2075⟩,⟨(R Z2836 u103 103),(R Z6958 u64 64),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4135 u14 14) u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1498 93),(R (R Z5151 u14 14) u78 78),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u44 Z2247 44),(R Z6166 u64 64),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z2992,(R Z7136 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4430,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1755,Z5275,Z1755,Z1755⟩,⟨(R u113 Z2508 113),(R (R Z6462 u24 24) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3206,Z7364,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3589,(R (R (R Z7677 u24 24) u64 64) u88 88),(R u65 Z34 65)⟩,⟨(R Z1121 u24 24),Z4809,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1967,Z5613,Z1967,Z1967⟩,⟨Z2675,(R (R Z6820 u24 24) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z226 65),Z3854,Z7803,(R u65 Z226 65)⟩,⟨Z1368,(R (R Z5092 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u109 Z2128 109),Z5841,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2869,(R Z7000 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4164 u14 14) u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1553,(R (R Z5178 u14 14) u78 78),Z1553,Z1553⟩,⟨(R u109 Z2313 109),(R Z6250 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3029,(R (R Z7229 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u80 Z813 80),Z4504,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1815,Z5308,Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R Z6502 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3308,(R (R Z7507 u24 24) u88 88),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7703 u92 92),(R u65 Z67 65)⟩,⟨Z1167,Z4831,Z1167,Z1167⟩,⟨(R (R u39 Z1999 39) u47 47),Z5660,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨Z2757,Z6843,Z2757,Z2757⟩⟩,⟨⟨(R Z294 u78 78),Z3882,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1409 u92 92),(R (R Z5111 u14 14) u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2183 u108 108),Z5992,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u49 Z2907 49),Z7044,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z510 u78 78),Z4194,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2330 45),(R (R Z6356 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u44 Z3060 44),(R Z7264 u64 64),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨(R u44 Z1833 44),Z5461,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2557 113),Z6572,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,(R (R Z7570 u24 24) u88 88),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,Z7738,(R u65 Z115 65)⟩,⟨Z1200,Z4857,Z1200,Z1200⟩,⟨Z2042,Z5714,Z2042,Z2042⟩,⟨Z2780,(R Z6873 u64 64),Z2780,Z2780⟩⟩,⟨⟨Z347,Z4012,Z347,Z347⟩,⟨(R u29 Z1477 29),(R (R Z5131 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2229,Z6072,Z2229,Z2229⟩,⟨Z2970,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2970,Z2970⟩⟩,⟨⟨Z550,Z4344,Z550,Z550⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5242,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6414,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨(R (R Z3104 u92 92) u108 108),(R (R Z7337 u24 24) u88 88),(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z970 84),Z4704,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1865 u108 108),Z5532,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2604 113),Z6656,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3427,(R Z7631 u64 64),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R (R Z7657 u24 24) u88 88),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4771,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1951,Z5588,Z1951,Z1951⟩,⟨Z2662,Z6774,Z2662,Z2662⟩⟩,⟨⟨(R u76 Z172 76),Z3799,Z7773,(R u76 Z172 76)⟩,⟨Z1342,(R (R Z5063 u14 14) u78 78),Z1342,Z1342⟩,⟨(R Z2079 u103 103),Z5772,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2840,(R (R Z6972 u24 24) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4143 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1502 29),(R (R Z5155 u14 14) u78 78),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u44 Z2254 44),(R (R Z6186 u24 24) u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z2996,Z7143,Z2996,Z2996⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4455,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1761,Z5281,Z1761,Z1761⟩,⟨(R u113 Z2512 113),(R (R Z6474 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7375,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R (R Z7683 u24 24) u88 88),(R u1 Z38 1)⟩,⟨Z1138,Z4814,Z1138,Z1138⟩,⟨Z1971,Z5623,Z1971,Z1971⟩,⟨(R u113 Z2714 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,(R Z7807 u64 64),(R u65 Z239 65)⟩,⟨Z1380,(R (R Z5097 u14 14) u78 78),Z1380,Z1380⟩,⟨(R u44 Z2140 44),Z5854,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2877,Z7010,Z2877,Z2877⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4170 u14 14) u78 78),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R Z5183 u14 14) u78 78),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2317 109),Z6257,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3041,(R (R Z7234 u24 24) u88 88),Z3041,Z3041⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4528,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u44 Z1820 44),Z5433,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2529 49),(R Z6528 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3313 u127 127),(R (R (R Z7511 u24 24) u64 64) u88 88),(R Z3313 u127 127),(R Z3313 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3671,(R Z7710 u92 92),(R u65 Z71 65)⟩,⟨(R Z1173 u24 24),Z4838,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2030,Z5669,Z2030,Z2030⟩,⟨Z2768,Z6850,Z2768,Z2768⟩⟩,⟨⟨(R Z298 u78 78),Z3886,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1414,(R (R Z5116 u14 14) u78 78),Z1414,Z1414⟩,⟨Z2187,Z6006,Z2187,Z2187⟩,⟨(R u113 Z2933 113),Z7059,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z535 u12 12),Z4220,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5223,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u45 Z2335 45),Z6384,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3067,Z7278,Z3067,Z3067⟩⟩,⟨⟨(R u84 Z923 84),Z4656,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,Z5476,Z1837,Z1837⟩,⟨(R u49 Z2576 49),Z6592,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3352,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3735,Z7743,(R u65 Z125 65)⟩,⟨(R u93 Z1281 93),Z4865,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2047,Z5723,Z2047,Z2047⟩,⟨Z2784,(R Z6880 u64 64),Z2784,Z2784⟩⟩,⟨⟨(R Z351 u103 103),Z4034,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1486 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2233,(R Z6100 u64 64),Z2233,Z2233⟩,⟨Z2978,(R (R Z7112 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z556,Z4362,Z556,Z556⟩,⟨Z1712,Z5251,Z1712,Z1712⟩,⟨(R u80 Z2471 80),Z6442,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3158,(R (R Z7341 u24 24) u88 88),Z3158,Z3158⟩⟩,⟨⟨Z980,Z4724,Z980,Z980⟩,⟨(R Z1870 u108 108),Z5538,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2614 113),(R Z6688 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3464,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7662 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z1091,Z4775,Z1091,Z1091⟩,⟨Z1957,Z5599,Z1957,Z1957⟩,⟨(R u84 Z2667 84),Z6797,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3826,Z7784,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1353,(R (R Z5068 u14 14) u78 78),Z1353,Z1353⟩,⟨Z2083,Z5799,Z2083,Z2083⟩,⟨Z2852,(R (R Z6977 u24 24) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4150 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u29 Z1509 29),(R (R Z5161 u14 14) u78 78),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6200,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u63 Z3005 63),(R Z7169 u64 64),(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u80 Z755 80),Z4474,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u39 Z1770 39),Z5295,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2516 113),(R (R Z6482 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z7395,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R Z7688 u92 92),(R u1 Z43 1)⟩,⟨(R Z1142 u88 88),Z4819,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1975,Z5643,Z1975,Z1975⟩,⟨Z2731,(R Z6830 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z272 u14 14),Z3874,(R Z7817 u64 64),(R Z272 u14 14)⟩,⟨Z1386,(R (R Z5102 u14 14) u78 78),Z1386,Z1386⟩,⟨(R u44 Z2152 44),Z5866,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2887,(R Z7015 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4175 u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1567 29),(R (R Z5188 u14 14) u78 78),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2321 109),Z6276,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3048 u127 127),(R Z7240 u92 92),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,Z5447,Z1825,Z1825⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R Z7530 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3680,(R (R Z7722 u64 64) u92 92),(R u1 Z90 1)⟩,⟨Z1192,Z4846,Z1192,Z1192⟩,⟨(R u39 Z2034 39),Z5694,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨Z2772,(R Z6855 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R u39 Z309 39),Z3982,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R (R Z1437 u12 12) u20 20),(R (R Z5121 u14 14) u78 78),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u44 Z2192 44),(R Z6026 u64 64),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2946,(R (R Z7095 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z541 76),Z4244,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5228,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2358 109),(R Z6398 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3080,Z7311,Z3080,Z3080⟩⟩,⟨⟨Z928,Z4680,Z928,Z928⟩,⟨Z1848,Z5500,Z1848,Z1848⟩,⟨(R u49 Z2586 49),Z6606,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3375,Z7592,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R Z7747 u64 64),(R u65 Z129 65)⟩,⟨(R u93 Z1293 93),Z4873,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,Z5736,Z2067,Z2067⟩,⟨(R u63 (R u39 Z2795 39) 63),(R Z6890 u92 92),(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z357,Z4044,Z357,Z357⟩,⟨(R u93 Z1490 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2237 u108 108),(R (R Z6124 u24 24) u88 88),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2984,(R Z7119 u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4388,(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1735,Z5261,Z1735,Z1735⟩,⟨(R Z2482 u108 108),(R (R (R Z6449 u24 24) u88 88) u92 92),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7351 u92 92),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4755 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u109 Z1906 109),Z5546,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2626,(R (R Z6719 u24 24) u88 88),Z2626,Z2626⟩,⟨Z3489,(R (R Z7643 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R (R Z7649 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R (R u84 Z1039 84) u92 92),(R (R Z4761 u14 14) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1937,Z5569,Z1937,Z1937⟩,⟨(R Z2651 u20 20),(R Z6737 u92 92),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z154,Z3763,(R Z7762 u64 64),Z154⟩,⟨Z1322,Z4898,Z1322,Z1322⟩,⟨Z2072,Z5744,Z2072,Z2072⟩,⟨Z2820,Z6924,Z2820,Z2820⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4131 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1495 93),(R (R Z5146 u14 14) u78 78),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u44 Z2243 44),Z6154,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z2989,Z7128,Z2989,Z2989⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1751,Z5266,Z1751,Z1751⟩,⟨(R u49 Z2505 49),(R (R Z6457 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3199,Z7357,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3582,(R (R Z7673 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R Z1117 u24 24),Z4799,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1964,Z5610,Z1964,Z1964⟩,⟨(R u84 Z2672 84),(R Z6817 u64 64),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3847,Z7794,(R u84 (R u76 Z187 76) 84)⟩,⟨Z1358,(R (R Z5089 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z5808,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6992,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4156 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1533 93),(R (R Z5174 u14 14) u78 78),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),Z6244,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 Z3018 63),(R (R Z7215 u24 24) u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4498,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R Z1812 u103 103),Z5304,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2522,Z2522⟩,⟨Z3305,(R (R Z7503 u24 24) u88 88),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7697 u92 92),(R u65 Z64 65)⟩,⟨(R Z1147 u88 88),Z4827,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1987 39),Z5657,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2749,Z6839,Z2749,Z2749⟩⟩,⟨⟨Z286,Z3879,(R Z7841 u64 64),Z286⟩,⟨Z1406,(R (R Z5108 u14 14) u78 78),Z1406,Z1406⟩,⟨Z2179,(R (R Z5984 u24 24) u88 88),Z2179,Z2179⟩,⟨(R Z2892 u88 88),Z7040,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4182 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u93 Z1582 93),Z5215,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2326 109),(R Z6292 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R Z7256 u64 64),Z3054,Z3054⟩⟩,⟨⟨(R Z904 u20 20),Z4582,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1830,Z5458,Z1830,Z1830⟩,⟨(R u113 Z2554 113),(R Z6566 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3710,Z7735,(R u1 Z102 1)⟩,⟨(R Z1197 u88 88),Z4854,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2039 39),Z5710,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2777,Z6861,Z2777,Z2777⟩⟩,⟨⟨Z332,Z4002,Z332,Z332⟩,⟨(R u29 Z1473 29),(R (R Z5127 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2204,(R (R Z6054 u24 24) u88 88),Z2204,Z2204⟩,⟨Z2962,Z7101,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z546 76),Z4332,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5233,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),(R Z6408 u92 92),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3101 u92 92) u108 108),(R (R Z7333 u24 24) u88 88),(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z967 84),Z4698,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1857,Z5526,Z1857,Z1857⟩,⟨(R u49 Z2591 49),Z6622,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3418,(R Z7611 u64 64),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3528,(R (R Z7654 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R Z4765 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1947,Z5578,Z1947,Z1947⟩,⟨Z2659,(R Z6747 u64 64),Z2659,Z2659⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3793,Z7770,(R (R Z165 u12 12) u20 20)⟩,⟨Z1329,(R (R Z5060 u14 14) u78 78),Z1329,Z1329⟩,⟨Z2076,Z5756,Z2076,Z2076⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z6959 u24 24) u88 88),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z383,(R (R Z4136 u14 14) u78 78),Z383,Z383⟩,⟨(R u93 Z1499 93),(R (R Z5152 u14 14) u78 78),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u44 Z2248 44),(R Z6168 u64 64),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z2993,Z7137,Z2993,Z2993⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4442,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1756,Z5278,Z1756,Z1756⟩,⟨(R u113 Z2509 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3207,Z7367,Z3207,Z3207⟩⟩⟩,⟨⟨⟨Z35,Z3591,(R (R Z7678 u24 24) u88 88),Z35⟩,⟨Z1127,Z4810,Z1127,Z1127⟩,⟨Z1968,Z5614,Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3855,Z7804,(R u65 Z227 65)⟩,⟨Z1369,(R (R Z5093 u14 14) u78 78),Z1369,Z1369⟩,⟨Z2133,Z5844,Z2133,Z2133⟩,⟨Z2871,Z7001,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4166 u14 14) u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1554 29),(R (R Z5179 u14 14) u78 78),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2314 109),(R Z6252 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3033,(R (R Z7230 u24 24) u88 88),Z3033,Z3033⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4506,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R Z1817 u103 103),Z5310,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R Z6516 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3310,(R (R Z7508 u24 24) u88 88),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R (R Z7704 u64 64) u92 92),(R u65 Z68 65)⟩,⟨(R Z1169 u24 24),Z4834,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R u39 Z2001 39) u47 47),Z5661,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨Z2762,Z6845,Z2762,Z2762⟩⟩,⟨⟨(R Z295 u78 78),Z3883,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1410 u92 92),(R (R Z5112 u14 14) u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R Z2184 u108 108),Z5994,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u113 Z2921 113),Z7045,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z512,Z4202,Z512,Z512⟩,⟨(R Z1604 u127 127),Z5219,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u45 Z2331 45),(R Z6360 u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3061,Z7266,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z920 84),Z4608,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1834,Z5467,Z1834,Z1834⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R (R Z7572 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3730,Z7739,(R u65 Z116 65)⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨Z2044,Z5718,Z2044,Z2044⟩,⟨Z2781,Z6874,Z2781,Z2781⟩⟩,⟨⟨(R Z348 u103 103),Z4016,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5132 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2230,Z6078,Z2230,Z2230⟩,⟨Z2973,(R (R Z7108 u24 24) u88 88),Z2973,Z2973⟩⟩,⟨⟨Z551,Z4348,Z551,Z551⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5244,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2435,Z6416,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7338 u24 24) u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z971 84),Z4711,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1866 u108 108),Z5535,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2605 113),(R Z6670 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3460,(R (R (R Z7633 u24 24) u88 88) u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,(R (R Z7658 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4772,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1953,Z5592,Z1953,Z1953⟩,⟨(R u84 Z2663 84),(R Z6778 u64 64),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3800,Z7774,(R u84 (R u76 Z175 76) 84)⟩,⟨Z1343,(R (R Z5064 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2080 u103 103),Z5776,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2841,(R (R Z6973 u24 24) u88 88),Z2841,Z2841⟩⟩,⟨⟨Z392,(R (R Z4146 u14 14) u78 78),Z392,Z392⟩,⟨(R u29 Z1504 29),(R (R Z5158 u14 14) u78 78),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u44 Z2256 44),(R (R Z6188 u24 24) u88 88),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z2997,Z7146,Z2997,Z2997⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4458,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1762,Z5282,Z1762,Z1762⟩,⟨(R u113 Z2513 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7376 u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R (R (R Z7684 u24 24) u64 64) u88 88),(R u1 Z39 1)⟩,⟨Z1139,Z4815,Z1139,Z1139⟩,⟨Z1972,Z5633,Z1972,Z1972⟩,⟨(R u113 Z2719 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z244,Z3866,(R Z7814 u64 64),Z244⟩,⟨Z1381,(R (R Z5098 u14 14) u78 78),Z1381,Z1381⟩,⟨(R u44 Z2147 44),Z5855,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2878,Z7011,Z2878,Z2878⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4171 u14 14) u78 78),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1564 29),(R (R Z5184 u14 14) u78 78),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2318 109),Z6258,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,(R (R Z7235 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4534,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,Z5438,Z1821,Z1821⟩,⟨(R u49 Z2530 49),(R (R Z6532 u64 64) u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3314 u127 127),(R (R Z7521 u64 64) u92 92),(R Z3314 u127 127),(R Z3314 u127 127)⟩⟩⟩,⟨⟨⟨Z87,Z3672,(R (R Z7711 u64 64) u92 92),Z87⟩,⟨Z1186,Z4839,Z1186,Z1186⟩,⟨(R u39 Z2031 39),Z5673,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2769,Z6851,Z2769,Z2769⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z3978 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1417,(R (R Z5117 u14 14) u78 78),Z1417,Z1417⟩,⟨(R Z2188 u108 108),Z6012,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2934 113),Z7060,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4232,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5224,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2337 45),Z6388,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u44 Z3068 44),(R Z7282 u64 64),(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u84 Z924 84),Z4660,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u44 Z1838 44),Z5489,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u49 Z2577 49),Z6596,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3355,(R Z7580 u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3738,Z7744,(R u65 Z126 65)⟩,⟨(R u93 Z1286 93),Z4866,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2048,Z5733,Z2048,Z2048⟩,⟨Z2785,(R Z6882 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z352 u103 103),Z4036,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1487 93),(R (R Z5136 u14 14) u78 78),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2234,Z6118,Z2234,Z2234⟩,⟨Z2979,(R (R Z7113 u24 24) u88 88),Z2979,Z2979⟩⟩,⟨⟨Z557,Z4364,Z557,Z557⟩,⟨Z1723,Z5252,Z1723,Z1723⟩,⟨(R u80 Z2476 80),Z6444,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3179 u61 61) u64 64),(R (R (R Z7342 u24 24) u64 64) u88 88),(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z988,(R (R Z4751 u14 14) u78 78),Z988,Z988⟩,⟨Z1871,Z5539,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6700 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3465,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7663 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1960,Z5601,Z1960,Z1960⟩,⟨Z2668,Z6801,Z2668,Z2668⟩⟩,⟨⟨(R u76 Z182 76),Z3829,Z7785,(R u76 Z182 76)⟩,⟨(R Z1354 u92 92),(R (R Z5069 u14 14) u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2084 45),Z5800,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2861 u64 64),(R (R Z6978 u24 24) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z406,(R (R Z4151 u14 14) u78 78),Z406,Z406⟩,⟨(R u93 Z1527 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u44 (R Z2265 u12 12) 44),Z6224,(R u44 (R Z2265 u12 12) 44),(R u44 (R Z2265 u12 12) 44)⟩,⟨(R u63 Z3006 63),Z7170,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R u80 Z757 80),Z4476,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1789,Z5296,Z1789,Z1789⟩,⟨(R u113 Z2517 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3301,(R (R Z7489 u24 24) u88 88),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7689 u92 92),(R u1 Z44 1)⟩,⟨(R Z1143 u88 88),Z4822,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1976,Z5644,Z1976,Z1976⟩,⟨Z2734,(R Z6831 u92 92),Z2734,Z2734⟩⟩,⟨⟨Z276,Z3875,Z7834,Z276⟩,⟨Z1400,(R (R Z5103 u14 14) u78 78),Z1400,Z1400⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨(R Z2888 u88 88),Z7024,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4176 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5190 u14 14) u78 78),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2322 109),Z6278,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3049,(R Z7246 u92 92),Z3049,Z3049⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4564,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u44 Z1826 44),Z5449,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2550 113),Z6540,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,Z7534,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3682,(R Z7730 u92 92),(R u1 Z91 1)⟩,⟨Z1193,Z4847,Z1193,Z1193⟩,⟨(R u39 Z2035 39),Z5695,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2773,Z6857,Z2773,Z2773⟩⟩,⟨⟨(R u39 Z310 39),Z3984,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R (R Z1438 u12 12) u20 20),(R (R Z5122 u14 14) u78 78),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u44 Z2197 44),(R Z6028 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2950,(R Z7096 u92 92),Z2950,Z2950⟩⟩,⟨⟨(R u76 Z542 76),Z4248,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u80 Z1642 80),Z5229,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2360 109),(R Z6400 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3083,Z7318,Z3083,Z3083⟩⟩,⟨⟨Z934,Z4684,Z934,Z934⟩,⟨Z1850,Z5501,Z1850,Z1850⟩,⟨(R u49 Z2587 49),Z6612,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3392,(R Z7596 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,Z7754,(R u65 Z130 65)⟩,⟨(R u93 Z1299 93),Z4874,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2068,Z5739,Z2068,Z2068⟩,⟨(R u63 Z2796 63),Z6891,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z360,(R (R Z4122 u14 14) u78 78),Z360,Z360⟩,⟨(R u93 Z1491 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R Z2238 u108 108),(R Z6128 u92 92),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2985,(R Z7120 u92 92),Z2985,Z2985⟩⟩,⟨⟨(R u76 Z593 76),Z4402,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1736,Z5262,Z1736,Z1736⟩,⟨(R u49 Z2490 49),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3195,(R (R Z7352 u64 64) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4756 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u109 Z1917 109),Z5547,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2628,(R Z6720 u92 92),Z2628,Z2628⟩,⟨Z3493,(R (R Z7644 u24 24) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3503,(R (R Z7650 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R Z4762 u14 14) u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1940,Z5570,Z1940,Z1940⟩,⟨(R Z2652 u20 20),Z6740,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3764,(R Z7765 u64 64),(R (R Z162 u12 12) u20 20)⟩,⟨Z1323,Z4901,Z1323,Z1323⟩,⟨Z2073,Z5747,Z2073,Z2073⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6931 u64 64),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4132 u14 14) u78 78),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1496 93),(R (R Z5148 u14 14) u78 78),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u44 Z2244 44),Z6156,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z2990,Z7129,Z2990,Z2990⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4426,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1752,Z5270,Z1752,Z1752⟩,⟨(R u113 Z2506 113),(R (R Z6458 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3202,(R Z7361 u64 64),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3585,(R (R Z7674 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R Z1118 u24 24),Z4801,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1965,Z5611,Z1965,Z1965⟩,⟨(R u84 Z2673 84),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z194,Z3848,(R Z7795 u64 64),Z194⟩,⟨(R Z1359 u92 92),(R (R Z5090 u14 14) u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2121 109),Z5809,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,Z6993,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4162 u14 14) u78 78),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1535 93),(R (R Z5175 u14 14) u78 78),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2301 45),(R (R Z6246 u24 24) u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3023,Z7219,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4499,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R Z1813 u103 103),Z5305,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6496 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3306,(R (R Z7504 u24 24) u88 88),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,(R Z7699 u92 92),(R u65 Z65 65)⟩,⟨Z1148,Z4828,Z1148,Z1148⟩,⟨(R u39 Z1996 39),Z5658,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2750,Z6840,Z2750,Z2750⟩⟩,⟨⟨Z289,Z3880,(R Z7842 u64 64),Z289⟩,⟨(R Z1407 u92 92),(R (R Z5109 u14 14) u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2180,(R Z5988 u92 92),Z2180,Z2180⟩,⟨Z2893,(R (R Z7041 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4183 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u93 Z1590 93),Z5216,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),Z6350,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u44 Z3055 44),Z7257,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R Z906 u20 20),Z4584,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1831,Z5459,Z1831,Z1831⟩,⟨(R u113 Z2555 113),(R Z6568 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3328,(R (R Z7568 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3725,Z7736,(R u1 Z103 1)⟩,⟨(R Z1198 u88 88),Z4855,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u39 Z2040 39),Z5711,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨Z2778,(R Z6862 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z340,Z4004,Z340,Z340⟩,⟨(R u29 Z1474 29),(R (R Z5128 u14 14) u78 78),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2205,Z6066,Z2205,Z2205⟩,⟨Z2965,Z7103,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z547 76),Z4334,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5238,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2412 109),Z6410,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R (R Z3102 u92 92) u108 108),(R (R Z7334 u24 24) u88 88),(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u84 Z968 84),Z4700,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1860,Z5527,Z1860,Z1860⟩,⟨(R u113 Z2602 113),(R Z6626 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3422,Z7618,Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3531,(R (R Z7655 u24 24) u88 88),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R (R Z4766 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1948,Z5579,Z1948,Z1948⟩,⟨Z2660,Z6759,Z2660,Z2660⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3794,Z7771,(R (R Z166 u12 12) u20 20)⟩,⟨Z1330,(R (R Z5061 u14 14) u78 78),Z1330,Z1330⟩,⟨(R Z2077 u103 103),Z5757,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨(R (R Z2838 u103 103) u127 127),(R Z6970 u64 64),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4138 u14 14) u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1500,(R (R Z5153 u14 14) u78 78),Z1500,Z1500⟩,⟨(R u44 Z2250 44),Z6180,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z2994,Z7139,Z2994,Z2994⟩⟩,⟨⟨Z724,Z4450,Z724,Z724⟩,⟨Z1759,Z5279,Z1759,Z1759⟩,⟨(R u113 Z2510 113),(R (R Z6470 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3208,(R Z7369 u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R (R Z7680 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1128,Z4811,Z1128,Z1128⟩,⟨Z1969,Z5615,Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3856,Z7805,(R u65 Z232 65)⟩,⟨Z1370,(R (R Z5095 u14 14) u78 78),Z1370,Z1370⟩,⟨Z2136,Z5845,Z2136,Z2136⟩,⟨Z2872,Z7003,Z2872,Z2872⟩⟩,⟨⟨Z455,(R (R Z4167 u14 14) u78 78),Z455,Z455⟩,⟨(R u29 Z1555 29),(R (R Z5180 u14 14) u78 78),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2315 109),Z6254,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3034,(R (R Z7232 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4514,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1818,Z5421,Z1818,Z1818⟩,⟨(R u49 Z2527 49),(R Z6524 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3311 u127 127),(R (R Z7509 u24 24) u88 88),(R Z3311 u127 127),(R Z3311 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3647,(R Z7706 u92 92),(R u65 Z69 65)⟩,⟨(R Z1170 u24 24),Z4835,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R (R u39 Z2002 39) u47 47),Z5666,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨Z2763,(R Z6847 u64 64),Z2763,Z2763⟩⟩,⟨⟨Z296,Z3884,Z296,Z296⟩,⟨(R Z1411 u92 92),(R (R Z5113 u14 14) u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R Z2185 u108 108),Z5996,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u113 Z2927 113),Z7051,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z531,Z4208,Z531,Z531⟩,⟨Z1606,Z5220,Z1606,Z1606⟩,⟨(R u45 Z2332 45),Z6366,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u44 Z3062 44),Z7269,(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨(R u84 Z921 84),Z4616,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u44 Z1835 44),Z5468,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2574,Z6584,Z2574,Z2574⟩,⟨Z3341,(R (R Z7574 u24 24) u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3732,(R Z7740 u64 64),(R u65 Z117 65)⟩,⟨(R u29 Z1255 29),Z4861,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z5719,Z2045,Z2045⟩,⟨Z2782,Z6875,Z2782,Z2782⟩⟩,⟨⟨(R Z349 u103 103),Z4028,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1484 93),(R (R Z5133 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2231,Z6096,Z2231,Z2231⟩,⟨Z2975,(R (R Z7109 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨Z554,Z4356,Z554,Z554⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5245,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6418,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7339 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z972 84),Z4712,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1868 u108 108),Z5536,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3462,(R (R (R Z7634 u24 24) u88 88) u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R (R (R Z7659 u24 24) u64 64) u88 88),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4773,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1954,Z5593,Z1954,Z1954⟩,⟨(R u84 Z2664 84),(R (R Z6794 u24 24) u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u76 Z176 76),Z3813,(R Z7775 u64 64),(R u76 Z176 76)⟩,⟨Z1350,(R (R Z5066 u14 14) u78 78),Z1350,Z1350⟩,⟨(R Z2081 u103 103),Z5777,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨Z2843,(R (R Z6974 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4147 u14 14) u78 78),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1505 29),(R (R Z5159 u14 14) u78 78),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u44 Z2259 44),(R Z6192 u92 92),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z2998,Z7148,Z2998,Z2998⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4462,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1763,Z5283,Z1763,Z1763⟩,⟨(R u113 Z2514 113),(R (R Z6478 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7383,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R (R (R Z7686 u24 24) u64 64) u88 88),(R u1 Z41 1)⟩,⟨Z1140,Z4816,Z1140,Z1140⟩,⟨Z1973,Z5635,Z1973,Z1973⟩,⟨(R u113 Z2720 113),(R (R (R Z6828 u24 24) u64 64) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z247,Z3868,Z7815,Z247⟩,⟨Z1382,(R (R Z5099 u14 14) u78 78),Z1382,Z1382⟩,⟨(R u44 Z2150 44),Z5863,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2880,Z7012,Z2880,Z2880⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4172 u14 14) u78 78),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1565 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2319 109),Z6260,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3046 u127 127),(R (R Z7236 u24 24) u88 88),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4536,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,Z5441,Z1822,Z1822⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3315 u127 127),Z7522,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩⟩,⟨⟨⟨Z88,Z3675,(R Z7720 u92 92),Z88⟩,⟨Z1187,Z4842,Z1187,Z1187⟩,⟨(R u39 Z2032 39),Z5690,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2770,Z6853,Z2770,Z2770⟩⟩,⟨⟨Z300,(R (R Z3979 u14 14) u78 78),Z300,Z300⟩,⟨Z1420,(R (R Z5118 u14 14) u78 78),Z1420,Z1420⟩,⟨Z2189,Z6020,Z2189,Z2189⟩,⟨(R u113 Z2939 113),Z7066,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4236,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5225,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u109 Z2356 109),Z6392,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u44 Z3072 44),(R Z7291 u64 64),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨Z926,Z4668,Z926,Z926⟩,⟨Z1845,Z5494,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R Z6598 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3357,Z7588,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3739,Z7745,(R u65 Z127 65)⟩,⟨(R u93 Z1287 93),Z4869,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2049,Z5734,Z2049,Z2049⟩,⟨Z2786,(R Z6883 u64 64),Z2786,Z2786⟩⟩,⟨⟨Z353,Z4038,Z353,Z353⟩,⟨(R u93 Z1488 93),(R (R Z5138 u14 14) u78 78),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6120,Z2235,Z2235⟩,⟨Z2982,(R (R Z7116 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨Z558,Z4370,Z558,Z558⟩,⟨Z1725,Z5255,Z1725,Z1725⟩,⟨(R u80 Z2477 80),(R Z6446 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7344 u92 92),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4753 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5542,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2616 113),(R Z6708 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3467,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7664 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1101,Z4780,Z1101,Z1101⟩,⟨Z1961,Z5603,Z1961,Z1961⟩,⟨(R u84 Z2669 84),(R Z6805 u64 64),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3830,(R Z7786 u64 64),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z1355 u92 92),(R (R Z5070 u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2107,Z5802,Z2107,Z2107⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R (R Z6981 u24 24) u64 64) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4152 u14 14) u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1528 93),(R (R Z5163 u14 14) u78 78),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6228,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3009,(R Z7171 u64 64),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z758 80),Z4488,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1799,Z5299,Z1799,Z1799⟩,⟨(R u113 Z2518 113),(R (R Z6486 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3302,(R Z7500 u64 64),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7692 u92 92),(R u1 Z45 1)⟩,⟨(R Z1144 u88 88),Z4823,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1981 39),Z5645,(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨Z2743,(R Z6834 u92 92),Z2743,Z2743⟩⟩,⟨⟨Z277,Z3876,(R Z7836 u64 64),Z277⟩,⟨Z1401,(R (R Z5104 u14 14) u78 78),Z1401,Z1401⟩,⟨Z2161,Z5958,Z2161,Z2161⟩,⟨(R Z2889 u88 88),(R Z7026 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4178 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5208,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2323 109),Z6284,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3050 u127 127),Z7248,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4568,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u44 Z1827 44),Z5451,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2551 113),Z6546,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3320,Z7537,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3684,(R (R Z7731 u64 64) u92 92),(R u1 Z92 1)⟩,⟨Z1194,Z4849,Z1194,Z1194⟩,⟨(R u39 Z2036 39),Z5699,(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2774,Z6858,Z2774,Z2774⟩⟩,⟨⟨(R u39 Z318 39),Z3990,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1468 29),(R (R Z5123 u14 14) u78 78),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u44 Z2198 44),Z6030,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2958,Z7097,Z2958,Z2958⟩⟩,⟨⟨(R u76 Z543 76),Z4314,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u80 Z1648 80),Z5230,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u109 Z2361 109),(R (R Z6402 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3089,(R (R Z7320 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z936,Z4688,Z936,Z936⟩,⟨Z1851,Z5516,Z1851,Z1851⟩,⟨(R u49 Z2588 49),Z6614,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3395,(R Z7604 u64 64),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z139,Z3759,Z7756,Z139⟩,⟨Z1304,Z4886,Z1304,Z1304⟩,⟨Z2069,Z5740,Z2069,Z2069⟩,⟨(R u39 Z2797 39),Z6895,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z366,(R (R Z4123 u14 14) u78 78),Z366,Z366⟩,⟨(R u93 Z1492 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2239 u108 108),Z6138,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2986,(R Z7125 u92 92),Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4404,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1737,Z5263,Z1737,Z1737⟩,⟨(R u49 Z2492 49),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3196,Z7353,Z3196,Z3196⟩⟩,⟨⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R Z4757 u14 14) u78 78),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨(R Z1920 u103 103),Z5555,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2645,Z6722,Z2645,Z2645⟩,⟨Z3495,(R (R Z7646 u24 24) u88 88),Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42409 ok42409)
