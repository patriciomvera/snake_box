import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s35386 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 118760544862278) (lf 57349)) (node (lf 15637815461) (lf 1135017068199903304) (lf 15637815461) (lf 15637815461)) (node (lf 1630279) (lf 9298023799943902789678) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 138001998348358) (lf 7852564517) (lf 7852564517))) (node (node (lf 80396297311661228071944203) (lf 3375457) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 96218744414351) (lf 11543363628) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 9298122895628379537484) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484269) (lf 1071984265065775208) (lf 16980484269) (lf 16980484269))) (node (node (lf 99516339626117) (lf 12886237248) (lf 99516339626117) (lf 99516339626117)) (node (lf 30239992635415) (lf 138552693194836) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104422856248573974) (lf 1130534357749841932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 134705544077493) (lf 8781442889593360089100) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12819095695) (lf 783720896249823267) (lf 12819095695) (lf 12819095695)) (node (lf 4094074909) (lf 7527091324072197799966) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 747687708499165220) (lf 14832738461) (lf 14832738461)) (node (lf 17114833121) (lf 972874287541518372) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 936857579513495620) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 116553870327875) (lf 3154468875) (lf 3154468875)) (node (lf 1035945575395639430) (lf 9298023803242437673012) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449927719) (lf 114359611818052) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552835723) (lf 3244397) (lf 112711552835723) (lf 112711552835723)) (node (lf 167130062790702) (lf 139649654702126) (lf 167130062790702) (lf 167130062790702)) (node (lf 1712209) (lf 747682759421771784) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 630578719186059272) (lf 17114718383) (lf 17114718383))) (node (node (lf 30238650327059) (lf 14362001443) (lf 30238650327059) (lf 30238650327059)) (node (lf 100617327796375) (lf 7084333436405832597532) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 1130512367651176462) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69826975162455) (lf 6125057700878335901710) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 417827) (lf 1144021519279570988) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 6641611587432091074604) (lf 4362592311) (lf 4362592311)) (node (lf 17114587351) (lf 1071946881670430756) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 9076734923155465437220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3162439) (lf 1108015258624950340) (lf 11074183301)) (node (lf 26941055082509) (lf 94568469331996) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125705) (lf 9298059833138968330294) (lf 119310502125705) (lf 119310502125705)) (node (lf 1621353597059760200) (lf 1130517868967493702) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961593105863866925062) (lf 3375485) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12148170899) (lf 117659958689846) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 1062934733338279944) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1941681) (lf 118756383162376) (lf 1941681) (lf 1941681))) (node (node (lf 7896026205551422750854) (lf 878297595318222876) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897460) (lf 9371765730346996776988) (lf 105565532897460) (lf 105565532897460)) (node (lf 1810643) (lf 747682760227078164) (lf 1810643) (lf 1810643)) (node (lf 7986913385) (lf 9002947934765865107470) (lf 7986913385) (lf 7986913385))) (node (node (lf 99517413499013) (lf 918841538447507508) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 7527091331768779194412) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 1044926383417786406) (lf 15101272273) (lf 15101272273)) (node (lf 3293455) (lf 9076861025044543668262) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3342673) (lf 9076861048134287851600) (lf 10134610055)) (node (lf 8707709976289488437388) (lf 100066161770526) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1144019866924728384) (lf 1679437) (lf 1679437)) (node (lf 68726792478797) (lf 1130531063778312272) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 10469531676) (lf 14161207443) (lf 14161207443)) (node (lf 134702322573461) (lf 123158724870216) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470319253) (lf 792718755963994124) (lf 134704470319253) (lf 134704470319253)) (node (lf 8389566579) (lf 9076842994153359736840) (lf 8389566579) (lf 8389566579))) (node (node (lf 10478164998020038606868) (lf 878297595452440606) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 7084324430306089467934) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 738675561106538518) (lf 6510321741) (lf 6510321741)) (node (lf 14020088513050675216444) (lf 936830091722784788) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 100617059360903) (lf 1135007172595253302) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 9371864818334892130348) (lf 12953526449) (lf 12953526449)) (node (lf 1892547) (lf 936845489918836784) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 8781587024572645507120) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1044949475108126800) (lf 1204357)) (node (lf 12416589961) (lf 1144024269602144328) (lf 12416589961) (lf 12416589961)) (node (lf 56630687948871) (lf 918829986730311726) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 127555698122856) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 131403384938639) (lf 138550008840236) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028331806791) (lf 1144052852273938510) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 1130538761970434152) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 810733704834072708) (lf 13422362691) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65425170161703) (lf 139652339056726) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610110881943) (lf 698139315632504846) (lf 122610110881943) (lf 122610110881943)) (node (lf 1103514964915290292) (lf 1062950676525318156) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 12953313437) (lf 810742495423397932) (lf 12953313437) (lf 12953313437)) (node (lf 8389107741) (lf 9371810767442782191646) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 101166076878884) (lf 6510338127) (lf 6510338127)) (node (lf 17114603713) (lf 936838887815807012) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1071965570347876420) (lf 2483101701)) (node (lf 15772000427) (lf 138551552344142) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 9298077846437966217268) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 16846094404) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552966797) (lf 3309935) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 112162266251316) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395977) (lf 101165472743432) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 972859992011096072) (lf 16040960233) (lf 16040960233))) (node (node (lf 100615985488019) (lf 15033172003) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 9371729701549977747484) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709622509769) (lf 138003205963790) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 118759604994062) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 918829992434565166) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 7527055302971760164908) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1130538757407031332) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 1108004266595762212) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3342663) (lf 9076734941847163109446) (lf 1543577607)) (node (lf 59926403915789) (lf 105563585773596) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044949476249747592) (lf 9371864823832450269238) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908965) (lf 1130531063107223622) (lf 1908965) (lf 1908965))) (node (node (lf 86871016292486) (lf 3506557) (lf 86871016292486) (lf 86871016292486)) (node (lf 16308920467) (lf 109964048269376) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1098963530357309448) (lf 16309215443) (lf 16309215443)) (node (lf 1071986469257216176) (lf 7674737322161552801800) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 18790662152) (lf 864780749122306076) (lf 18790662152) (lf 18790662152)) (node (lf 1007677) (lf 9371810766343270563868) (lf 1007677) (lf 1007677)) (node (lf 1827027) (lf 101165472841748) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 1108004265119367182) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 954870335466537012) (lf 1368103) (lf 1368103)) (node (lf 9371810785588483047582) (lf 7527136367765052981292) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 876645) (lf 1071947981182058534) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 1044936280431722544) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355901063) (lf 3424597) (lf 1108016364713328750) (lf 13355901063)) (node (lf 26941189316623) (lf 10603839518) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 9372081002112122585152) (lf 44535388872717) (lf 44535388872717)) (node (lf 13429788191944845590604) (lf 1130534362313244752) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 3556941843) (lf 13087522846) (lf 3556941843) (lf 3556941843)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 990910679573217428) (lf 137998105083916) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8389566565) (lf 6493920523659648335884) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861589) (lf 878301993499017246) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 7895981169550786134046) (lf 1466539) (lf 1466539)) (node (lf 8389369941) (lf 792718756635082774) (lf 8389369941) (lf 8389369941)) (node (lf 16980549853) (lf 7674584207470803320854) (lf 16980549853) (lf 16980549853))) (node (node (lf 11879637157) (lf 1135012670153392192) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 9371900847131911159852) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1044931880975925296) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 1062968271127281712) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204359) (lf 3391797) (lf 127557845844072) (lf 1204359)) (node (lf 1044936280432230564) (lf 954875284275494988) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 98531217821735768159698950) (lf 954858784151945262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1099008067021611172) (lf 130854233006190) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1155085) (lf 3228003) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 105564793733166) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 43435743043599) (lf 130852286586990) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438291535) (lf 1108015258624950299) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 954862087519248516) (lf 13691805772) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11437512784544503578646) (lf 6641539521041959993372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 747682759824424974) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896983) (lf 972891878117212172) (lf 7986896983) (lf 7986896983))) (node (node (lf 12886196380) (lf 900827139401121836) (lf 12886196380) (lf 12886196380)) (node (lf 12685058221) (lf 9298077834343338311710) (lf 12685058221) (lf 12685058221)) (node (lf 8523604055) (lf 1130512369127571492) (lf 8523604055) (lf 8523604055)) (node (lf 1843393) (lf 7674737337554715590692) (lf 1843393) (lf 1843393)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 1062963868517138500) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 1008922877850550356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 138004547862596) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707914) (lf 3375481) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12953460909) (lf 123157382692916) (lf 12953460909) (lf 12953460909)) (node (lf 123709085556937) (lf 891797947497889800) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040927441) (lf 7674638242969750470664) (lf 16040927441) (lf 16040927441))) (node (node (lf 118208171532423) (lf 16912769148) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651925142) (lf 7527082315773431414812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123159866671304) (lf 1130533258372415502) (lf 123159866671304) (lf 123159866671304)) (node (lf 140204310192311) (lf 1071934784022282254) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10773348927598900822020) (lf 954870335063883822) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 9371729710346070769708) (lf 8523341871) (lf 8523341871)) (node (lf 1585320401457348688) (lf 91269867536422) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3227913) (lf 9002803832771928522790) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3457357) (lf 9076861042636729712710) (lf 2617368583)) (node (lf 95119232770189) (lf 116558702215196) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9371846814931498893376) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1130534361642156102) (lf 16040960235) (lf 16040960235))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 64324987412517) (lf 117660629778496) (lf 64324987412517) (lf 64324987412517)) (node (lf 46734814781461) (lf 698136016963354636) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986896979) (lf 8781541966586139164680) (lf 7986896979) (lf 7986896979))) (node (node (lf 253979) (lf 954870333855924252) (lf 253979) (lf 253979)) (node (lf 1007679) (lf 9298077833243826683932) (lf 1007679) (lf 1007679)) (node (lf 1728715) (lf 1130512368053829652) (lf 1728715) (lf 1728715)) (node (lf 1007723) (lf 6493992585651732906004) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912193109418018) (lf 1135014320561684532) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223028284) (lf 9298023798844391161900) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1107976778201088038) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440925) (lf 118759067516976) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188989884648439812) (lf 3424599) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 61026049810447) (lf 138549069316126) (lf 61026049810447) (lf 61026049810447)) (node (lf 100344827939109294114947084) (lf 8265105225299742343240) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726093) (lf 127557845606504) (lf 15906726093) (lf 15906726093))) (node (node (lf 3557007381) (lf 13087653934) (lf 3557007381) (lf 3557007381)) (node (lf 134702322458773) (lf 139651667968076) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269854716052) (lf 1130517865075179532) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 68727329300533) (lf 9002677717688710758412) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1302559) (lf 918821190502998046) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 783713201815928862) (lf 2056363) (lf 2056363)) (node (lf 8389369885) (lf 1130512368188047382) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529118) (lf 1098979474215436310) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12416589991) (lf 918844280247222307) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 7527091332868290822190) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1071953478740197424) (lf 7315726437) (lf 7315726437)) (node (lf 3227943) (lf 8781695110963702595632) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 1108013064030961768) (lf 1335435)) (node (lf 1044936280432214152) (lf 1135019269370642508) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1035945575462789314) (lf 9372080992216517935150) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 108856349327387) (lf 7047274567) (lf 7047274567))) (node (node (lf 9887652997285959254020) (lf 3178857) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416622125) (lf 116559910174766) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028197523471) (lf 698140414741495816) (lf 61028197523471) (lf 61028197523471)) (node (lf 17114718443) (lf 1099009161364930670) (lf 17114718443) (lf 17114718443))) (node (node (lf 3691241495) (lf 1597518) (lf 3691241495) (lf 3691241495)) (node (lf 105015777091751) (lf 7379472334386467536924) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 138001058480142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 1098997065730392076) (lf 8523800631) (lf 8523800631))) (node (node (lf 15033958556) (lf 107213927071788) (lf 15033958556) (lf 15033958556)) (node (lf 16980091053) (lf 1144001175227056158) (lf 16980091053) (lf 16980091053)) (node (lf 8523603999) (lf 138003206144036) (lf 8523603999) (lf 8523603999)) (node (lf 3195139) (lf 8560226089090658467876) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 127557845188676) (lf 10000343173)) (node (lf 24741897609229) (lf 1135030262339436640) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311039013063) (lf 9371810780636921724982) (lf 119311039013063) (lf 119311039013063)) (node (lf 16577781927) (lf 138005084799044) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750411) (lf 3506553) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466419) (lf 109963377180726) (lf 1466419) (lf 1466419)) (node (lf 123159329734856) (lf 118757658787848) (lf 123159329734856) (lf 123159329734856)) (node (lf 1941737) (lf 118759604944904) (lf 1941737) (lf 1941737))) (node (node (lf 963857191810515078) (lf 17046683715) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719541) (lf 7527091322972686172188) (lf 106115288719541) (lf 106115288719541)) (node (lf 761883) (lf 1130537656418992142) (lf 761883) (lf 761883)) (node (lf 1144050111280234678) (lf 9076689875064563744782) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 15369347237) (lf 819754099167117364) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 9297969755648862617644) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 936839992360697894) (lf 1843423) (lf 1843423)) (node (lf 3195149) (lf 9076689888258703278118) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3539279) (lf 1108004269548552272) (lf 9597689991)) (node (lf 8707709976289488486564) (lf 139648446742556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 9298077853035035983936) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 118761215713360) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422740499) (lf 3539327) (lf 3422740499) (lf 3422740499)) (node (lf 11363716799950764670996) (lf 112163608428616) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 12544200348022960848916) (lf 738675560435449868) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880275) (lf 8707800026287440527368) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269899) (lf 1144000075715338268) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 9298113862040845713436) (lf 1548467) (lf 1548467)) (node (lf 1663131) (lf 1130531059751780372) (lf 1663131) (lf 1663131)) (node (lf 2056427) (lf 9002803822876323872788) (lf 2056427) (lf 2056427))) (node (node (lf 11745419399) (lf 954863187500105782) (lf 11745419399) (lf 11745419399)) (node (lf 12953575601) (lf 9298059827641410191404) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 96767425675312) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 972886382974910512) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3391835) (lf 1138699) (lf 1138699)) (node (lf 91277957943850287122169870) (lf 100067101294636) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1135019264605536332) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980484325) (lf 130856380489838) (lf 16980484325) (lf 16980484325))) (node (node (lf 46732801187861) (lf 13087703092) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 16912449614) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672326) (lf 1130531059214909452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 134706483601589) (lf 7674584201973245181964) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399822) (lf 1134996726899245086) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7527082316872943042590) (lf 4362575917) (lf 4362575917)) (node (lf 14832804045) (lf 1130531059885998102) (lf 14832804045) (lf 14832804045)) (node (lf 115457101795695841518534718) (lf 9076861016248450646038) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637880999) (lf 109964249645128) (lf 15637880999) (lf 15637880999)) (node (lf 97926090784102505085681668) (lf 9297978763947629002798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852630117) (lf 1107982275759226928) (lf 7852630117) (lf 7852630117)) (node (lf 3375405) (lf 114361557975108) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506479) (lf 1098987173078532166) (lf 77978150488493595035746308)) (node (lf 12416491657) (lf 1135017070347386952) (lf 12416491657) (lf 12416491657)) (node (lf 47834058006599) (lf 9371810776238875213870) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 114361558589520) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 116559775957036) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464460) (lf 9371909871923351961676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906480301) (lf 1130534363923857512) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525670533) (lf 12885450816) (lf 117108525670533) (lf 117108525670533)) (node (lf 65424633258023) (lf 139652204838996) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441748167) (lf 1130537656284774412) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135041812513980628) (lf 101164465553420) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14966579343) (lf 783720904101576748) (lf 14966579343) (lf 14966579343)) (node (lf 8389107765) (lf 819741998834958366) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 1130494776941264932) (lf 16980353181) (lf 16980353181)) (node (lf 17114833089) (lf 936849888569327652) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1089541) (lf 3473723) (lf 118760543928388) (lf 1089541)) (node (lf 7181033515) (lf 116561319460942) (lf 7181033515) (lf 7181033515)) (node (lf 1646665) (lf 7527172400960118521908) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 138002668585028) (lf 7986798663) (lf 7986798663))) (node (node (lf 95118293049477) (lf 3309933) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062790700) (lf 100067638165556) (lf 167130062790700) (lf 167130062790700)) (node (lf 44535523156041) (lf 1130494775062216712) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203773485231) (lf 972854494452875272) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47832446984211) (lf 14362632278) (lf 47832446984211) (lf 47832446984211)) (node (lf 135801968418983) (lf 7527055294175667142684) (lf 135801968418983) (lf 135801968418983)) (node (lf 9076798001593970114710) (lf 936833944174329870) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975031351) (lf 7674584203072756809742) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1351843) (lf 810743601377476654) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 6715398563727063498796) (lf 4362592303) (lf 4362592303)) (node (lf 14967038111) (lf 1130534359360454692) (lf 14967038111) (lf 14967038111)) (node (lf 3416479) (lf 1044953871812460580) (lf 3416479) (lf 3416479)))) (node (node (node (lf 738671712145571973) (lf 3211591) (lf 972891882009526342) (lf 738671712145571973)) (node (lf 59926672416805) (lf 95667980976156) (lf 59926672416805) (lf 59926672416805)) (node (lf 119311039013001) (lf 9371846809433940754486) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257865) (lf 118760544624710) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911371) (lf 3391869) (lf 96217938911371) (lf 96217938911371)) (node (lf 16308936883) (lf 123157516910646) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 1130533257969762312) (lf 14430150867) (lf 14430150867)) (node (lf 1908945) (lf 1044909887320522760) (lf 1908945) (lf 1908945))) (node (node (lf 1543675913) (lf 810737553593761820) (lf 1543675913) (lf 1543675913)) (node (lf 516157) (lf 7527136358968959959068) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 1130494775867523092) (lf 1810635) (lf 1810635)) (node (lf 25233899636) (lf 9076734911060837531662) (lf 25233899636) (lf 25233899636))) (node (node (lf 125906229502117) (lf 98966985883700) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 819749695416352812) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 1130531060959739942) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 101166881472560) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3195219) (lf 1099005866923688040) (lf 11208351879)) (node (lf 1433647) (lf 105563719991326) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 9298113881832055013440) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 1062963871671484496) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 138551887888456) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510599237781) (lf 1130500272888872972) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852679221) (lf 9076861008551869251592) (lf 7852679221) (lf 7852679221))) (node (node (lf 10478164998020038606860) (lf 810737553727979550) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 7527046288075924013086) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 1130493676490096662) (lf 8389402717) (lf 8389402717)) (node (lf 14020088513050138345532) (lf 972891878654083092) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 127005875364007) (lf 1144014371850010678) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581241) (lf 1135001672419491884) (lf 1581241) (lf 1581241)) (node (lf 1892515) (lf 1130517867491098672) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 9002947953457562779696) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1062963873617641552) (lf 1335429)) (node (lf 15637881009) (lf 112155421147203) (lf 15637881009) (lf 15637881009)) (node (lf 47834057990151) (lf 7822338317239982850094) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 138004280049768) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624270987) (lf 3539297) (lf 13624270987) (lf 13624270987)) (node (lf 7010555477762724118670) (lf 139649520484396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523106831) (lf 85221547401228) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1071986464089030764) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 13423370312) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 65424633159703) (lf 138553498501216) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 698140415144149006) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041811574325428) (lf 891789696731480076) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15100797085) (lf 819749701120606252) (lf 15100797085) (lf 15100797085)) (node (lf 12953559221) (lf 7822320294045380313118) (lf 12953559221) (lf 12953559221)) (node (lf 8523620447) (lf 90170355908644) (lf 8523620447) (lf 8523620447)) (node (lf 2072801) (lf 118758262210596) (lf 2072801) (lf 2072801)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 1107994367903711300) (lf 4630585349)) (node (lf 11745452171) (lf 139646433083459) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874311) (lf 9371864822732938641460) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 127553751547972) (lf 16577798375) (lf 16577798375))) (node (node (lf 774704907278172292) (lf 3482023) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953460911) (lf 12080234548) (lf 12953460911) (lf 12953460911)) (node (lf 1513254010252525640) (lf 138001058430984) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1958125) (lf 7305649318299359805448) (lf 1958125) (lf 1958125))) (node (node (lf 118208171532435) (lf 15033720928) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968320663) (lf 6715425576528734748700) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622493385) (lf 1044920335231418382) (lf 123709622493385) (lf 123709622493385)) (node (lf 135805995245751) (lf 891790796243107854) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 918841538044854318) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 783720898397323308) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457348688) (lf 792724804284579878) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3383707) (lf 9003056033251550101540) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 1044953874094161990) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 109961632350236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1044953874296258696) (lf 954863182198456374) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908937) (lf 1062958374113345606) (lf 1908937) (lf 1908937))) (node (node (lf 95667109314694) (lf 3539325) (lf 95667109314694) (lf 95667109314694)) (node (lf 8929043885775664726162) (lf 112163071557696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 1130537656016338952) (lf 14430134419) (lf 14430134419)) (node (lf 1990771) (lf 972886380290555912) (lf 1990771) (lf 1990771))) (node (node (lf 18790645768) (lf 864776894858919964) (lf 18790645768) (lf 18790645768)) (node (lf 516147) (lf 7527172387765978988572) (lf 516147) (lf 516147)) (node (lf 1827019) (lf 138001058529300) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 8781695092272004923406) (lf 1024123) (lf 1024123))) (node (node (lf 30239724199943) (lf 963869287243235380) (lf 30239724199943) (lf 30239724199943)) (node (lf 1581121) (lf 864785691690139692) (lf 1581121) (lf 1581121)) (node (lf 827427) (lf 1130534359494672422) (lf 827427) (lf 827427)) (node (lf 3522841) (lf 1062950678941237296) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 9076861061328427384936) (lf 13356032135)) (node (lf 61026184060967) (lf 116558836432926) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928820162573) (lf 7822338331533634011208) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429788191944845590572) (lf 1130537660848177232) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004465171) (lf 11544059948) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702591025317) (lf 117661435084876) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 891797947766325260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389566549) (lf 828743704692031500) (lf 8389566549) (lf 8389566549))) (node (node (lf 12684861581) (lf 864780749256523806) (lf 12684861581) (lf 12684861581)) (node (lf 1466523) (lf 9297933719155262193694) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 138001058545686) (lf 6241820701) (lf 6241820701)) (node (lf 16980549821) (lf 972867689532129302) (lf 16980549821) (lf 16980549821))) (node (node (lf 12416508069) (lf 1135012667535679552) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 9298122878036193493036) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1130531061630828592) (lf 1990819) (lf 1990819)) (node (lf 3326245) (lf 1071975470382039088) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1335431) (lf 3424565) (lf 134154915610740) (lf 1335431)) (node (lf 1044931881714614408) (lf 963882483530252364) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 127008023060679) (lf 1135002771931119662) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 138004682702958) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888523) (lf 3260771) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959783715618958) (lf 109962840309806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 61028197556239) (lf 698134917183275016) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438291503) (lf 1108015261108060268) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 639011) (lf 1237015) (lf 1237015)) (node (lf 11437512780695877238806) (lf 711654508266242076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 1130494775464869902) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986896951) (lf 9076734909961325903884) (lf 7986896951) (lf 7986896951))) (node (node (lf 15033680028) (lf 918828892922937388) (lf 15033680028) (lf 15033680028)) (node (lf 12685058205) (lf 9371864810638310735902) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 936838892849070116) (lf 6376054815) (lf 6376054815)) (node (lf 139654889996480) (lf 972886382169604132) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 1071971067906097220) (lf 4630683653)) (node (lf 1417261) (lf 1135023665269669972) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 864791189248278582) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 130852286480452) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450157) (lf 138550545711156) (lf 1450157) (lf 1450157)) (node (lf 14027432137) (lf 1130512367248523272) (lf 14027432137) (lf 14027432137)) (node (lf 16040927409) (lf 101164197117960) (lf 16040927409) (lf 16040927409))) (node (node (lf 118209782210711) (lf 16912449603) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076626847213796245654) (lf 9297969746852769595420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 1071941932995690510) (lf 778333) (lf 778333)) (node (lf 135805189939383) (lf 1098956382189158414) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88255274414894044026257412) (lf 1135002774548742190) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 6715425585324827770924) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 137999849914406) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293449) (lf 1098979475289178150) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3359055) (lf 1044953874765250640) (lf 4764852231)) (node (lf 103915460010125) (lf 117658213859356) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302231115) (lf 918839882334961728) (lf 5302231115) (lf 5302231115)) (node (lf 15906726091) (lf 1130537660177088582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (node (lf 64324987297813) (lf 123158187999296) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995510293) (lf 1130481581190922252) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577896691) (lf 9076689871766028861448) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286299) (lf 963856087936163868) (lf 1286299) (lf 1286299)) (node (lf 417835) (lf 9371864809538799108124) (lf 417835) (lf 417835)) (node (lf 2056403) (lf 936833944576983060) (lf 2056403) (lf 2056403)) (node (lf 2072827) (lf 7674584206371291693076) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794593103878) (lf 1144013272338382900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702576) (lf 9371810775139363586092) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1892581) (lf 1130538757541249062) (lf 1892581) (lf 1892581)) (node (lf 3473693) (lf 1071953475719954480) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13490004103) (lf 3490135) (lf 13490004103) (lf 13490004103)) (node (lf 34637770711055) (lf 139648580960286) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082829) (lf 9371909869724328706120) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726061) (lf 138004280311912) (lf 15906726061) (lf 15906726061))) (node (node (lf 5704491029) (lf 12080021539) (lf 5704491029) (lf 5704491029)) (node (lf 6936804533563976614036) (lf 14227767374) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 118757658820620) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 9076464693983683182604) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551816850382935736334) (lf 918841536971112478) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9224227824150015983770) (lf 9297942726354516951070) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305045) (lf 936833944711200790) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529086) (lf 1107986673470193686) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11879637129) (lf 918844280247222339) (lf 11879637129) (lf 11879637129)) (node (lf 1663171) (lf 819750794927980590) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1130534360165761072) (lf 7852597349) (lf 7852597349)) (node (lf 3260711) (lf 9003056039848619868208) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1597579) (lf 3506487) (lf 1108015263054217324) (lf 1597579)) (node (lf 1400875) (lf 1144026466477916236) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 9297978767246163886132) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047274535) (lf 108862053597252) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369129474381430828) (lf 117659421818926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100948774286038799349235726) (lf 1130485978969063432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943791) (lf 1130537662861443182) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 14228414548) (lf 5838725143) (lf 5838725143)) (node (lf 101717107859607) (lf 7527046286976412385308) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 85221681168398) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 1108004264985149452) (lf 7986798679) (lf 7986798679))) (node (node (lf 303139) (lf 954870334929666092) (lf 303139) (lf 303139)) (node (lf 16980091037) (lf 9371900839435329765406) (lf 16980091037) (lf 16980091037)) (node (lf 15101321431) (lf 1044925283906158628) (lf 15101321431) (lf 15101321431)) (node (lf 3219847) (lf 8707800041680603316260) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 134154915053636) (lf 11074084997)) (node (lf 59926403964965) (lf 1144037461594194016) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107132035271) (lf 7822320307239519846454) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 135250333057092) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863536651) (lf 3539321) (lf 43433863536651) (lf 43433863536651)) (node (lf 3691421747) (lf 112162400469046) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 138003205914632) (lf 1728595) (lf 1728595)) (node (lf 15906709713) (lf 1107986672530669576) (lf 15906709713) (lf 15906709713))) (node (node (lf 963870386419851410) (lf 17047249022) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639157) (lf 819740899323330588) (lf 12416639157) (lf 12416639157)) (node (lf 778323) (lf 1107970730014720014) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 972891878251429902) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12148056197) (lf 864790095440904244) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 9371756731943835041836) (lf 17114341567) (lf 17114341567)) (node (lf 15101305049) (lf 1130517866820010022) (lf 15101305049) (lf 15101305049)) (node (lf 3244301) (lf 972891879862042662) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 8707908152260916215888) (lf 10134560903)) (node (lf 8707655931444491223180) (lf 94568603549726) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 15772246187) (lf 118761215451216) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 112163272884259) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 13422411848) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 1130493675819008012) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577880243) (lf 9076734907762302648328) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286173) (lf 1144021518205829148) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 9371909845535072895004) (lf 1548459) (lf 1548459)) (node (lf 9224371956932425629850) (lf 1071941933398343700) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2072701) (lf 936849887495585812) (lf 2072701) (lf 2072701))) (node (node (lf 15503581351) (lf 954870335600754742) (lf 15503581351) (lf 15503581351)) (node (lf 1581247) (lf 9371846803936382615596) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 138000521003056) (lf 1876131) (lf 1876131)) (node (lf 3408159) (lf 8560181059691454447664) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1006739467) (lf 3440987) (lf 1006739467) (lf 1006739467)) (node (lf 97318524510351) (lf 105564659515436) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062970472298815690) (lf 1144026463994495052) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906676941) (lf 138004682965102) (lf 15906676941) (lf 15906676941))) (node (node (lf 99516339626131) (lf 12215148598) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 17046683726) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12617996332616565440534) (lf 1062934733606715404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 972867688861040652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671546511) (lf 1134993975838007326) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 810734799580200990) (lf 4362575901) (lf 4362575901)) (node (lf 16980353237) (lf 1062934734277804054) (lf 16980353237) (lf 16980353237)) (node (lf 17114783983) (lf 7674593222366639472676) (lf 17114783983) (lf 17114783983))) (node (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 97926681079912863791333380) (lf 9371765740242601426990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 12349300804) (lf 7315693637) (lf 7315693637)) (node (lf 3391789) (lf 14497022020) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 1106053) (lf 3178801) (lf 1107994372333289542) (lf 1106053)) (node (lf 15637880997) (lf 1144024267454660680) (lf 15637880997) (lf 15637880997)) (node (lf 56630687899719) (lf 7527172397661583638574) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906709733) (lf 138002669437008) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3440993) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 117659287601196) (lf 131403384971407) (lf 131403384971407)) (node (lf 1062970472298815628) (lf 9372081008709192351820) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127590605) (lf 1099005862830047336) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 65424633258007) (lf 123159664394326) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311441748119) (lf 1107970729880502284) (lf 119311441748119) (lf 119311441748119)) (node (lf 1135041812513980596) (lf 936849886958714892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14966841503) (lf 878297596391964716) (lf 14966841503) (lf 14966841503)) (node (lf 4094009373) (lf 7527136360068471586846) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 792723704772952100) (lf 1826911) (lf 1826911)) (node (lf 2089185) (lf 1062950678135930916) (lf 2089185) (lf 2089185)))) (node (node (node (lf 872488965) (lf 3522875) (lf 1044943972181000260) (lf 872488965)) (node (lf 11745468587) (lf 117660831105102) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453701) (lf 7822338320538517733428) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798631) (lf 14496071707) (lf 7986798631) (lf 7986798631))) (node (node (lf 112710479093893) (lf 3244399) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 105565196386356) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 792718755695558664) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773452463) (lf 9076428662987640897544) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832447049751) (lf 14362001475) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968418967) (lf 7822203199355556839452) (lf 135801968418967) (lf 135801968418967)) (node (lf 123709622509781) (lf 1130517865209397262) (lf 123709622509781) (lf 123709622509781)) (node (lf 113039213249465437307715638) (lf 972868788506902542) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1368227) (lf 900815593925050414) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 17114587295) (lf 1098968479434702884) (lf 17114587295) (lf 17114587295)) (node (lf 3449251) (lf 1062968270321975332) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3227975) (lf 8560226107782356140102) (lf 1105927)) (node (lf 59926672416781) (lf 98966515908636) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044953874766045382) (lf 7896125297933001785398) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1908967) (lf 138003206422598) (lf 1908967) (lf 1908967))) (node (node (lf 96217938911367) (lf 3416479) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282388627) (lf 138550679928886) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1071941932593037320) (lf 16309199059) (lf 16309199059)) (node (lf 1908913) (lf 1062924286098440200) (lf 1908913) (lf 1908913))) (node (node (lf 153933104447496) (lf 810733699330375708) (lf 153933104447496) (lf 153933104447496)) (node (lf 499763) (lf 7822284264148849655836) (lf 499763) (lf 499763)) (node (lf 2056413) (lf 792718756500865044) (lf 2056413) (lf 2056413)) (node (lf 25233899624) (lf 1071975468100337678) (lf 25233899624) (lf 25233899624))) (node (node (lf 125906229436549) (lf 954862087988478004) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 7822239236948668891180) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 1062940781927301158) (lf 1843409) (lf 1843409)) (node (lf 3277079) (lf 891813893100847152) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 1108013066178445416) (lf 13355835527)) (node (lf 26941189349415) (lf 109961766567966) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 9371900858127027437632) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792429613) (lf 1130533262801600592) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1220629) (lf 10940039198) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 139651399532616) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771093) (lf 101165472776204) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329415221) (lf 8781289767206029213708) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663780156267462668) (lf 878300893987373086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 774706002561171486) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 747682760361295894) (lf 6510321693) (lf 6510321693)) (node (lf 114852565098911132447113276) (lf 1098997066267262996) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005338427527) (lf 1144021519950659638) (lf 127005338427527) (lf 127005338427527)) (node (lf 1581233) (lf 1144008871808450604) (lf 1581233) (lf 1581233)) (node (lf 1990891) (lf 118759068229680) (lf 1990891) (lf 1990891)) (node (lf 3195173) (lf 9076734929752535203888) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1597573) (lf 3277107) (lf 1098992670636671056) (lf 1597573)) (node (lf 15637880969) (lf 112163272900684) (lf 15637880969) (lf 15637880969)) (node (lf 98531217785703672605851654) (lf 9298077843139431333934) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 129754721378412) (lf 15906676901) (lf 15906676901))) (node (node (lf 13624500363) (lf 3162467) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959783715651750) (lf 98967723868206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 61028331806735) (lf 90170356359204) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438324303) (lf 1130534364192292972) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 954862087519248530) (lf 13691543628) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11437260579116744491030) (lf 139653010145376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 738675560569667598) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023543) (lf 118756651597836) (lf 2023543) (lf 2023543))) (node (node (lf 15101075615) (lf 878307491996762156) (lf 15101075615) (lf 15101075615)) (node (lf 12953559213) (lf 918821190637289502) (lf 12953559213) (lf 12953559213)) (node (lf 6510338079) (lf 137999715696676) (lf 6510338079) (lf 6510338079)) (node (lf 2072769) (lf 1044925280483311652) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 118761215098948) (lf 1409392645)) (node (lf 15772016811) (lf 139651063988302) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 9372080995515052818484) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 138004279394372) (lf 15638257863) (lf 15638257863))) (node (node (lf 918820095354028164) (lf 3211639) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1450159) (lf 116560312827956) (lf 1450159) (lf 1450159)) (node (lf 1513262256791076940) (lf 85221278515208) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 16040960209) (lf 7674584199774221926408) (lf 16040960209) (lf 16040960209))) (node (node (lf 118209782145171) (lf 15033172035) (lf 118209782145171) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123159866687700) (lf 1130531059349127182) (lf 123159866687700) (lf 123159866687700)) (node (lf 140204310323415) (lf 936826793187901454) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10773132750418740527108) (lf 107214061289518) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523341879) (lf 7822203208151649861676) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1130500274633703462) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3178761) (lf 9076861023945032040484) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3293515) (lf 1108004268877463622) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 112160655638556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8560262142083443769480) (lf 9372080996614564446262) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449976939) (lf 1130533262130511942) (lf 7449976939) (lf 7449976939))) (node (node (lf 95668115988618) (lf 3359103) (lf 95668115988618) (lf 95668115988618)) (node (lf 1482805) (lf 12885540928) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1107970729612066824) (lf 16309182611) (lf 16309182611)) (node (lf 7986913395) (lf 8560181037701221892104) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269787) (lf 918841536836894748) (lf 1269787) (lf 1269787)) (node (lf 516139) (lf 7822338307344378200092) (lf 516139) (lf 516139)) (node (lf 2056415) (lf 85222083821588) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 9003056021156922195982) (lf 1040507) (lf 1040507))) (node (node (lf 56628540203047) (lf 1008905283517022260) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702576) (lf 7822284272944942678060) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 876647) (lf 1098969578946330662) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 891809487940780080) (lf 3375389) (lf 3375389)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 9076870070726705397868) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 117658348077086) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551661581) (lf 1135017065582280776) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429720636300764741676) (lf 1107999867945271376) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025301) (lf 123158993305676) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098997070630109332) (lf 1130512367516958732) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8389566517) (lf 972858892767887372) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832345229) (lf 900809546275553310) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 9371720695450234617886) (lf 2056371) (lf 2056371)) (node (lf 8389369933) (lf 85222218039318) (lf 8389369933) (lf 8389369933)) (node (lf 9335178535360133824700) (lf 972874286601994262) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11208532105) (lf 1144019869408149568) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 9372080991117006307372) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1062946279485440048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162407) (lf 1098997068146311216) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 135254427238518) (lf 1597575)) (node (lf 1044936279761125512) (lf 1008918477656555596) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 118210990497927) (lf 1144009971320078382) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449944167) (lf 138005085356148) (lf 7449944167) (lf 7449944167))) (node (node (lf 42334217674763) (lf 3309923) (lf 42334217674763) (lf 42334217674763)) (node (lf 8781505959233624260750) (lf 112161863598126) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61029271330887) (lf 698136016694919176) (lf 61029271330887) (lf 61029271330887)) (node (lf 69826438094895) (lf 1108015258960576620) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 2080563219) (lf 1335374) (lf 2080563219) (lf 2080563219)) (node (lf 11437512784544503480342) (lf 6420241642551826022428) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653068487) (lf 792718756098211854) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 1044953870201847820) (lf 8523800679) (lf 8523800679))) (node (node (lf 123158188507292) (lf 918841537910636588) (lf 123158188507292) (lf 123158188507292)) (node (lf 16980091061) (lf 963857187447881758) (lf 16980091061) (lf 16980091061)) (node (lf 8523604047) (lf 1130517866685792292) (lf 8523604047) (lf 8523604047)) (node (lf 3162371) (lf 8560181053094384680996) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 1098992666072973380) (lf 4630814725)) (node (lf 26941055131685) (lf 1135023667417153620) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259970569) (lf 7896071254737473241142) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 138004682096708) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828892453707908) (lf 3424633) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12953460909) (lf 139650057355316) (lf 12953460909) (lf 12953460909)) (node (lf 15101206733) (lf 936833943771676680) (lf 15101206733) (lf 15101206733)) (node (lf 1958097) (lf 891813890416492552) (lf 1958097) (lf 1958097))) (node (node (lf 118209782145159) (lf 16913031292) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651826838) (lf 9371756723147742019612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761939) (lf 1130534357884059662) (lf 761939) (lf 761939)) (node (lf 1144050111280365782) (lf 7674737325460087685134) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 12148121765) (lf 1135014320159031342) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 7379508371979579588652) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 891803996086911014) (lf 193520556802128) (lf 193520556802128)) (node (lf 3326217) (lf 891803990382641190) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3408207) (lf 1071975472529522768) (lf 2617434119)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214667) (lf 7822338327135587500096) (lf 5302214667) (lf 5302214667)) (node (lf 15906726059) (lf 1130538759688732742) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422724115) (lf 3473791) (lf 3422724115) (lf 3422724115)) (node (lf 11363716799950764785700) (lf 138551351017536) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 64327135043605) (lf 698139315498287116) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662547) (lf 972891877848776712) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302683) (lf 1134992876326379548) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 1134992876326469660) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1728667) (lf 118757658886164) (lf 1728667) (lf 1728667)) (node (lf 2089211) (lf 972867689397911572) (lf 2089211) (lf 2089211))) (node (node (lf 10847144912192639614982) (lf 864791194952532022) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223028272) (lf 7527172396562072010796) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925349) (lf 101166882185264) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 1098975073886830640) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13490004101) (lf 3539287) (lf 13490004101) (lf 13490004101)) (node (lf 61026049777679) (lf 95669054717996) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 9372081006510169096264) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639757) (lf 129756868862060) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5704687637) (lf 12080930868) (lf 5704687637) (lf 5704687637)) (node (lf 9002857885867424759972) (lf 14362001486) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426781003799) (lf 138003205947404) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664576213) (lf 972859992279531532) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960965571011592206) (lf 107212987547678) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548349) (lf 9371729702649489375262) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 118757658902550) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 936831191234412566) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637815463) (lf 918844288233209928) (lf 15637815463) (lf 15637815463)) (node (lf 1728707) (lf 7822239238048180518958) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1098975076504469552) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 9076861030542101807152) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1099009163311087726) (lf 1335443)) (node (lf 3154485291) (lf 1144026468625399884) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 7527136372163099492404) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7986864231) (lf 138001997414468) (lf 7986864231) (lf 7986864231))) (node (node (lf 95118293049483) (lf 3309929) (lf 95118293049483) (lf 95118293049483)) (node (lf 167129056133164) (lf 123156980039726) (lf 167129056133164) (lf 167129056133164)) (node (lf 100949364644900102929465358) (lf 738675560167014408) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17114718439) (lf 1108016360619688046) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838659591) (lf 14227767363) (lf 5838659591) (lf 5838659591)) (node (lf 135802102669479) (lf 9371720694350722990108) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 137998239301646) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 9003056020057410568204) (lf 7986667575) (lf 7986667575))) (node (node (lf 319523) (lf 1135001675037114412) (lf 319523) (lf 319523)) (node (lf 9298023808193998979228) (lf 9298122870339612098590) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17114603743) (lf 1062939682415673380) (lf 17114603743) (lf 17114603743)) (node (lf 3293443) (lf 8781587017975575740452) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 1099005860212703300) (lf 10000375941)) (node (lf 59926403964941) (lf 1144052854756982908) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912455614601) (lf 7896107283534492270646) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 138005219033156) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3187075) (lf 43433863667727) (lf 43433863667727)) (node (lf 92487031301390908245950482) (lf 12214452278) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 1044920334828765192) (lf 5839167571) (lf 5839167571)) (node (lf 15906709681) (lf 891787497708224520) (lf 15906709681) (lf 15906709681))) (node (node (lf 963870385950048390) (lf 878296495806578716) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953526455) (lf 7896026204447548293148) (lf 12953526455) (lf 12953526455)) (node (lf 104576584825608356753915930) (lf 698140415546802196) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1144050110474928310) (lf 8560226076996030562318) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15369412773) (lf 918833290969448500) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 7084369473998944649260) (lf 12819292335) (lf 12819292335)) (node (lf 1843421) (lf 118758397141030) (lf 1843421) (lf 1843421)) (node (lf 3162383) (lf 9076734924254977064998) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 9003056057440805912656) (lf 11208302727)) (node (lf 8707709976289488486540) (lf 95668115193886) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772246155) (lf 954868679756595264) (lf 15772246155) (lf 15772246155)) (node (lf 9224444023324234301610) (lf 138003206504528) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 10469269532) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 116561655005256) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308434414017740820) (lf 747682759690207244) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9224480056519836713138) (lf 1044953869933412360) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478020865789331144716) (lf 774708756708950046) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548443) (lf 9372080982320913285148) (lf 1548443) (lf 1548443)) (node (lf 1810525) (lf 1098963531162615828) (lf 1810525) (lf 1810525)) (node (lf 14020088513050675347548) (lf 118759605043220) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282290311) (lf 963877534855512118) (lf 12282290311) (lf 12282290311)) (node (lf 1581245) (lf 7822338316140471222316) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 891809493645049904) (lf 1925351) (lf 1925351)) (node (lf 3440927) (lf 972891880533131312) (lf 3440927) (lf 3440927)))) (node (node (node (lf 5033271307) (lf 3473755) (lf 5033271307) (lf 5033271307)) (node (lf 97318524477583) (lf 109962706092076) (lf 97318524477583) (lf 97318524477583)) (node (lf 990906280989769868) (lf 9298113888429124780108) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906676909) (lf 1062977065811017832) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670547) (lf 12214362166) (lf 117108525670547) (lf 117108525670547)) (node (lf 9002857885867424645268) (lf 117661971955796) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856248672278) (lf 1130533258238197772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 828759097855049740) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12819095703) (lf 1135014319085289502) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 9297969747952281223198) (lf 8389140541) (lf 8389140541)) (node (lf 14832803997) (lf 1071941933532561430) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 828759099465662500) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 12416589989) (lf 963880284506996808) (lf 12416589989) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 7527136368864564609070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 16845832260) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 129754720993348) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 1138821) (lf 3211569) (lf 118761215950928) (lf 1138821)) (node (lf 15637717129) (lf 1144024264971190339) (lf 15637717129) (lf 15637717129)) (node (lf 47833655336967) (lf 900815588220796974) (lf 47833655336967) (lf 47833655336967)) (node (lf 16443580645) (lf 16846094520) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 131404458746023) (lf 123156845821996) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523139655) (lf 1144030862041055310) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104127393965) (lf 1108013062084804712) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117110136283269) (lf 13423108168) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307581975) (lf 138552827412566) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881991) (lf 1130538755796418572) (lf 122610110881991) (lf 122610110881991)) (node (lf 1135041812513849524) (lf 118759604977676) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 864777995108745246) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1130500274499485732) (lf 6510338135) (lf 6510338135)) (node (lf 2089153) (lf 891802890871013412) (lf 2089153) (lf 2089153)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 1062958370958917700) (lf 1409359877)) (node (lf 11611234443) (lf 123158389325902) (lf 11611234443) (lf 11611234443)) (node (lf 57729259987013) (lf 7896125296833490157620) (lf 57729259987013) (lf 57729259987013)) (node (lf 6912794663) (lf 14496784452) (lf 6912794663) (lf 6912794663))) (node (node (lf 112711552835717) (lf 3285391) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 109963242962996) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 1130500272620437512) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144045712696983726) (lf 9076437670186895654920) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 84023517546408279781031942) (lf 14362894422) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 9297942725255005323292) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441764553) (lf 118757658837006) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310421719) (lf 972874286065123342) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 900827139535339566) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 7379481350381815316524) (lf 8523358271) (lf 8523358271)) (node (lf 1144037465621446814) (lf 1107975678689460260) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3514795) (lf 1098997067341004836) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3293511) (lf 8707800060372300988486) (lf 1006706695)) (node (lf 33538124849165) (lf 100066027552796) (lf 33538124849165) (lf 33538124849165)) (node (lf 972891882211819656) (lf 9298077847537477845046) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308953267) (lf 139650191573046) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1130534357481406472) (lf 14295916691) (lf 14295916691)) (node (lf 1712305) (lf 1071931485487398920) (lf 1712305) (lf 1712305))) (node (node (lf 18790662164) (lf 819740898585133084) (lf 18790662164) (lf 18790662164)) (node (lf 499739) (lf 9298023790048298139676) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 792714906532446228) (lf 1810587) (lf 1810587)) (node (lf 25233883240) (lf 1098997065864609806) (lf 25233883240) (lf 25233883240))) (node (node (lf 8412526040113556504708) (lf 954862082686738484) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9297978762848117375020) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1130533259983028262) (lf 843877) (lf 843877)) (node (lf 3408153) (lf 118759605272624) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208417415) (lf 3391829) (lf 1108015265201700972) (lf 11208417415)) (node (lf 34637904994343) (lf 112160789856286) (lf 34637904994343) (lf 34637904994343)) (node (lf 59928820162629) (lf 9371909865326282195008) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 1071971070926241872) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1946329107) (lf 10603749406) (lf 1946329107) (lf 1946329107)) (node (lf 134702859493557) (lf 13690847308) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098999269854716114) (lf 85221546950668) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 64329148440629) (lf 9002650696090946486284) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10537312397) (lf 819744752982736926) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 7822194193255813709854) (lf 2056383) (lf 2056383)) (node (lf 6241820749) (lf 1130494776001740822) (lf 6241820749) (lf 6241820749)) (node (lf 16980549869) (lf 9076861015148939018260) (lf 16980549869) (lf 16980549869))) (node (node (lf 8486322024707295297670) (lf 918839882200670272) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 9298113870836938735660) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 138003206242352) (lf 1925315) (lf 1925315)) (node (lf 3227941) (lf 1044953872617766960) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138823) (lf 3326259) (lf 1107999869891428432) (lf 1138823)) (node (lf 828759099600830600) (lf 954875276826345539) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821732469624815622) (lf 9371864819434403758126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547813) (lf 138004548485228) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3195235) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 100067235512366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197556295) (lf 129752774959212) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324271) (lf 1130537662727225452) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087049461892) (lf 13690830915) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578662) (lf 139654889193596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 1130493675953225742) (lf 135804250415255) (lf 135804250415255)) (node (lf 8523800691) (lf 8560181039900245147660) (lf 8523800691) (lf 8523800691))) (node (node (lf 15101075613) (lf 900814488306475052) (lf 15101075613) (lf 15101075613)) (node (lf 12953559197) (lf 7822338308443889827870) (lf 12953559197) (lf 12953559197)) (node (lf 6376054863) (lf 891802896575283236) (lf 6376054863) (lf 6376054863)) (node (lf 16980385985) (lf 1107975676206022692) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1044949469739221060) (lf 2483134469)) (node (lf 15771984011) (lf 1008922875703066708) (lf 15771984011) (lf 15771984011)) (node (lf 57729259986953) (lf 7379562420672666271798) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 129752774836292) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828891447050372) (lf 3252619) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953460911) (lf 117659824472116) (lf 12953460911) (lf 12953460911)) (node (lf 1513262256791060552) (lf 137997836648456) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 1958121) (lf 7305703361494888349704) (lf 1958121) (lf 1958121))) (node (node (lf 100615985488007) (lf 15033983072) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123159866687688) (lf 1062934733740933134) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204310323383) (lf 1044913185855406094) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10773348923200854310916) (lf 954858784151855150) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228243487) (lf 9297942734051098345516) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818524) (lf 138001058676774) (lf 193520556818524) (lf 193520556818524)) (node (lf 3211529) (lf 972874287675736102) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3391821) (lf 9076843028238220197958) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 10469621788) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1044953874766045320) (lf 8265042170506912530496) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 7449960523) (lf 1071965573368102982) (lf 7449960523) (lf 7449960523))) (node (node (lf 95668115988614) (lf 3383707) (lf 95668115988614) (lf 95668115988614)) (node (lf 29140480991253) (lf 116561118134336) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 1130538755527983112) (lf 1744981) (lf 1744981)) (node (lf 7852679219) (lf 8707754990291166740488) (lf 7852679219) (lf 7852679219))) (node (node (lf 237595) (lf 954852741669879836) (lf 237595) (lf 237595)) (node (lf 516123) (lf 7896125283639350624284) (lf 516123) (lf 516123)) (node (lf 1826971) (lf 891797948303196180) (lf 1826971) (lf 1826971)) (node (lf 1007731) (lf 9076861011850404134926) (lf 1007731) (lf 1007731))) (node (node (lf 10846928735012479320070) (lf 1135006073083625524) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702576) (lf 7896071249239915102252) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 1130537658029604902) (lf 843843) (lf 843843)) (node (lf 3391773) (lf 936845484885573680) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3408215) (lf 9076897092324469669996) (lf 1122313)) (node (lf 25841409253391) (lf 123155906297886) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344827939109294114947140) (lf 9298113886230101524552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484331) (lf 1130538760359821392) (lf 16980484331) (lf 16980484331))) (node (node (lf 1946329093) (lf 11678277678) (lf 1946329093) (lf 1946329093)) (node (lf 103915996881045) (lf 138552156323916) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269653364884) (lf 936833944040112140) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 8559955859918876213260) (lf 7852433461) (lf 7852433461))) (node (node (lf 8117414155484147122316) (lf 918823944785068062) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 7527055295275178770462) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 891797948437413910) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 118759605059606) (lf 2089087) (lf 2089087))) (node (node (lf 15637733541) (lf 1144019866924638272) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 7084369475098456277038) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1130533260654116912) (lf 1876069) (lf 1876069)) (node (lf 3211559) (lf 1108004267401068592) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 1099005864776204392) (lf 1204363)) (node (lf 1044936280432230536) (lf 1008918479804039244) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 127008023044231) (lf 9371900848231422787630) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 138005219573878) (lf 7986815079) (lf 7986815079))) (node (node (lf 42334217805837) (lf 3342691) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 11677581358) (lf 1450033) (lf 1450033)) (node (lf 52232104501263) (lf 698139315229851656) (lf 52232104501263) (lf 52232104501263)) (node (lf 13503516619794991923246) (lf 1130538762238869612) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2080563207) (lf 639043) (lf 2080563207) (lf 2080563207)) (node (lf 101717107957927) (lf 6641602571436743295004) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 1130500273023090702) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 1062968268711362572) (lf 8523800663) (lf 8523800663))) (node (node (lf 15033958558) (lf 94568939372588) (lf 15033958558) (lf 15033958558)) (node (lf 12684992669) (lf 1134993975838097438) (lf 12684992669) (lf 12684992669)) (node (lf 6375989279) (lf 118758262923300) (lf 6375989279) (lf 6375989279)) (node (lf 3187075) (lf 972891879727824932) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 1107999865461932100) (lf 9463472261)) (node (lf 59926672416811) (lf 1144030864524427348) (lf 59926672416811) (lf 59926672416811)) (node (lf 57729796874249) (lf 9298023804341949300790) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 134150821412932) (lf 16577781959) (lf 16577781959))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 1581233) (lf 105565330604086) (lf 1581233) (lf 1581233)) (node (lf 15101206729) (lf 1130517864806744072) (lf 15101206729) (lf 15101206729)) (node (lf 1958065) (lf 936849886690279432) (lf 1958065) (lf 1958065))) (node (node (lf 819742003734659206) (lf 17046986878) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 7084369465202851627036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007709) (lf 1098963530759962638) (lf 1007709) (lf 1007709)) (node (lf 1144050111280365750) (lf 8560181040999756775438) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 11611185285) (lf 1144009973803499566) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 7527082324569524437036) (lf 12953575599) (lf 12953575599)) (node (lf 15101321425) (lf 1130512369261789222) (lf 15101321425) (lf 15101321425)) (node (lf 3457291) (lf 936839987327434790) (lf 3457291) (lf 3457291)))) (node (node (node (lf 4765048839) (lf 3457359) (lf 1098997070293794896) (lf 4765048839)) (node (lf 6936768500368374268044) (lf 138548935098396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291179273090748661770) (lf 7896125303430559924288) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 118761215098907) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570207763) (lf 3506559) (lf 5570207763) (lf 5570207763)) (node (lf 11363716799950764785684) (lf 139650862661696) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12544308438262509879364) (lf 698140415009931276) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16443662515) (lf 8560226073697495678984) (lf 16443662515) (lf 16443662515))) (node (node (lf 1269907) (lf 1135014318951071772) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 1144000075715428380) (lf 1564861) (lf 1564861)) (node (lf 2056395) (lf 1044920335634071572) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 972874286467776532) (lf 2056435) (lf 2056435))) (node (node (lf 12282355879) (lf 900827140072210486) (lf 12282355879) (lf 12282355879)) (node (lf 175926223011888) (lf 900814488709169196) (lf 175926223011888) (lf 175926223011888)) (node (lf 1990885) (lf 138001058758704) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 7674737344151785357360) (lf 3522845) (lf 3522845)))) (node (node (node (lf 109960357789828) (lf 3359067) (lf 109960357789828) (lf 109960357789828)) (node (lf 91277957943850287122169894) (lf 98967589650476) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130306155323533) (lf 954875276826361932) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 138004548747372) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 29139004465157) (lf 12080144436) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424759956) (lf 15033172046) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426780905495) (lf 1044920335097200652) (lf 65426780905495) (lf 65426780905495)) (node (lf 139104664576181) (lf 828752500785184780) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10551960982613777399830) (lf 954870333990141982) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 15101304989) (lf 1044920335768289302) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544365527102) (lf 972891878788300822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416508041) (lf 109962102161480) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 7896026214343152943150) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 1130537658700693552) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 108863999754308) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1108019661100728436) (lf 1597587)) (node (lf 7181017131) (lf 116559171977294) (lf 7181017131) (lf 7181017131)) (node (lf 8486466154191170060422) (lf 7822284277342989189172) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927751) (lf 114354578554907) (lf 7449927751) (lf 7449927751))) (node (node (lf 112710479093899) (lf 3342697) (lf 112710479093899) (lf 112710479093899)) (node (lf 1369129474381430828) (lf 138550143057966) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 100949364644899552838074382) (lf 1130493675550572552) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1130538762373087342) (lf 16040911023) (lf 16040911023))) (node (node (lf 5838921751) (lf 14228676692) (lf 5838921751) (lf 5838921751)) (node (lf 135802102669463) (lf 6715398554930970476572) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 891797947900542990) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 65428660084791) (lf 9076861010750892507148) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 352291) (lf 1135014320024813612) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 9372080983420424912926) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1130533259848810532) (lf 15101321375) (lf 15101321375)) (node (lf 3326211) (lf 9002947946860493013028) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 1108013059601662020) (lf 11074117765)) (node (lf 33538393350181) (lf 1144052856904466556) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668906183) (lf 8265042165009354391606) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908841) (lf 936857584546742342) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879698046982) (lf 3219847) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 12282405043) (lf 116560447045686) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 1130531058946473992) (lf 5839151123) (lf 5839151123)) (node (lf 1941713) (lf 936823494653018120) (lf 1941713) (lf 1941713))) (node (node (lf 963870386419851398) (lf 783715955829489692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953526453) (lf 9297978754052024352796) (lf 12953526453) (lf 12953526453)) (node (lf 1827037) (lf 738675560972320788) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 8781587005880947834894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15369281669) (lf 918833285130903604) (lf 15369281669) (lf 15369281669)) (node (lf 12819292319) (lf 7379517379178834346028) (lf 12819292319) (lf 12819292319)) (node (lf 15101272273) (lf 138003206160422) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 1071975469710950438) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 9076843033735778336848) (lf 13355786375)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1053954476615417994) (lf 1135012667535769664) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 1044949473161969744) (lf 1941613) (lf 1941613))) (node (node (lf 12013723795) (lf 10940022812) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 117661166649416) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262509764628) (lf 1130494775330652172) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2007157) (lf 1108004264716713992) (lf 2007157) (lf 2007157))) (node (node (lf 10478164980977407000588) (lf 878296495940796446) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056381) (lf 6641602572536254922782) (lf 2056381) (lf 2056381)) (node (lf 6510321749) (lf 1107970730417373204) (lf 6510321749) (lf 6510321749)) (node (lf 14020088513050675347516) (lf 1098979474081218580) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15503646887) (lf 1008906383028650038) (lf 15503646887) (lf 15503646887)) (node (lf 12953526449) (lf 9298077842039919706156) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 1130512369932877872) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 8560226095687728234544) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033287691) (lf 3318163) (lf 5033287691) (lf 5033287691)) (node (lf 131403519221903) (lf 112161729380396) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 9371900864724097204300) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16980484301) (lf 1130533264412213352) (lf 16980484301) (lf 16980484301))) (node (node (lf 117110136283283) (lf 13087719478) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 123159530176596) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 1071941932861472780) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664330421) (lf 972874285930905612) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14966579351) (lf 1144021518340046878) (lf 14966579351) (lf 14966579351)) (node (lf 4094074925) (lf 7084369466302363254814) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 1130537656955863062) (lf 16980353229) (lf 16980353229)) (node (lf 2089213) (lf 7674638258362913259556) (lf 2089213) (lf 2089213))) (node (node (lf 11879620745) (lf 1008916278633300040) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115943859833552900) (lf 864786791201767470) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 108864000450630) (lf 7852564549) (lf 7852564549)) (node (lf 3359023) (lf 936857586492899398) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p35386 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x189c0ce83eb0f5e1ed43d988bf104e21fc359888f10921fd47ce91f30c9a1b2c2e851f98fea074c13591f78d5e3e728fac26903a547ce1f5819d0c4e075420782ff09e61cea8f8c26301a147be42391e103a547b62e1852ca3d7143c8f4c5c30a5d479e0b38198a3cb435c42151e3800a004427282ed021d478643f87f4a3bf152c23d51dd8bca1a9a282c5090a0a156a8edd1671131152613581d28a431794381451f8a3e152429051d980d643ea8ebc4c30a39475618591c4a3a70f7c0c851d18052009477c46238c4613dc20751cf90fe1eca19ac63700be107a199c33306c20cd28e6c037235947160ce91c4a3971fc43dfc8af0f7d4726286841ea38f00240028136a38b186c02a81d488330fc420c51c380ca107217ec1bb020e0be617e835905f12ee62858418827f0df41bb8379177104ee09f8011027547061d2858d22951c2e06d81088e0f1c2c2eb87068ffb22ac3fe51bf8dda1bbc63151bd843a09e28ddc083015546e63698704a36f04a406f82fb0681079e1df83c303cd46d61de832ca11309e43a69088a367209c44f41af833600bc12481aea363041417b51af8106031a8d6c083015d46ae3aa87530f251cf636987088e731ce42ef873ca35306948d3c63903cd451e1db9146a34b032c113808304bd20961aa88351049206645b8818a34718c43bd8736a343020c056519f82b2054c056519d898a1b728cdc083019146660d38227004145fe026917ea32f004c2f651958c4e464e1f5840ca3230fac02b840ea31f0afc1b9518d834a18d42f6518b819e1eb28bdc42d22f546261348a96a30f461c55986eb1559461e37686ef16011f9603887e5230b22fc3d74809915e20228c1c64103a646060678898900b22f4402517ba2e245ec038517f87d610348bec071108245ee45e87aca26f004489b5179886e10ac6595177844a0a2a8bac48b15b545ce26b88c710d322dc43446d98bda1d5c36c855aa2e30fac0ce87ed1082075438e840ea2df0d5441488cf1039230e1d183ce8f47230c3d188830b5d22d646387430f4b1e9445a516d86fa1d7a8b5c5630eb945a61f483faa2cf22f442051658a8e156423e47a18f4220fa8b1c19b035d1d7e3a5875ea2c3016c03b46d58eae1b528afc3e90bea10c41fd515d8f761f9a36ac6d50ab5456e1128089018d02d606d810a816302c400380b4a297452c2d751598af211f28abc151075604640bb515582a20ebc05e8178a25f0e8c89751538df61bd42f651518e9a1c5c3b8514f870e199c3b1514d8b62452e1e99149910e22244185147844a0a9c14851458abe16aa8a1c59302a2046c0ba879b89fa044686787dc821b043400481108f33000c3cd8798a283195c22f442180d2108289fc5b10eee44f646688808f9322dc3e451358b82143489a442187e2145c31b8420a27717dc0d7511387e2444a89cc17b027244de00b80c8a26b10e42975133858e0dca898c2bf065d44ae0bd912b018d44be1be83d2a25b1434210512b802e04e2894c5c3032d44260a99108a24f036c09e477d8eaa1df2892c4c30ab5448e69a8d330ab5448688e889a907b21fc41e511f82f604dc00b80c6a23b22fc3f2511b82f6033288cc6d30e75445e1668340a22b18b488251138a1a10e420f511181ba0dca887c04105e2043a46ac17b11a91fae3d087ea811f0564047510da18e0ff2885c08b019144262ad835f02dd441e1f8841aa20b0fc420e51038c66440631d828ca1f70fc487d50f3836e00823ecd0f30fb143fe34582908ebb1d2c3ae48d58192005c09b485791aa215a87ec75503ce18d431c877ca1f718ec20e50f9834a079a87bc0db026d43d60ad8198a1e7233c44050f1820603f401050ef844a0a42876c57909d143ae1f88420a1d343442d850e787e218ec21050e5834a18ec0f350d58d064352871c575096211f2870c4c309dd437e41d87bb915e1eea429c8cf10a5228645788a0a1bb1b4c38150db8aea11f286cc6bf0d821ae47ef50d7917e20e2436c8cf10d94356259847ea1a71f3c44147fb918a1fea868d083110521ce4448872a19f1e94438481b90e6222440d50cd907a21fc3f450cb8afe120a864c38d215d431e41c88bf113543160aa81590191430e37683830ec1430640988b7118d42fe112828ca17b174c39b50bb87ae232285cc0910cbe42ba85bc6310e6d42d646688c0a1570e0485550b3866e0da414a50b1834e06a41b950af844a0972856c75307321a1c3b648338e9620ca855c74b0ae21bb43b050a9a1220f42853c82b0f9f23143e750a5a1220f3a851c1b521430e4412b509f86fa0de45ec4811918a204284ec3f307ea156a239c4730ab5426e25e84daa13301a420e5097857e4256112839106e5424e0a7857102c14246841882aa11f12ec2ad508d95b602f453247ab8f5621b427e508b85760c42419c5710ec1033e45e87ec819b033400780ce8f531ea4419488d8e9a16543bb47978f2e22342e85089a1121dda46ac8ab11a9422646a8801915620023ffc8cf0ffd421e06d8020a10b130c2755083918a230a840c059019141fe414907d919e1f6283dc8d70fbf22243ef48cd919e233283cc09104b941de1c882588fab0f4c3d3c8cd119e20a21ebc7a70fa90f561eb834307a941d60a7856506f60582839c1510b1a0e940bb45b588b211ea2d9c5b50a6616ca838c3a107a9) (ReplayFast.packedGroup 6 0xca47c886191d5a07dc287831f1ef61ce420691fc89a33e4419484d10fef109c7c444d19ed245847bd88711f220ca430c83eb09a2209c3fb91ff023e103c423887f113a44e28b0d1611f05425e1de9096a2fb0b34087516183ee3ab289cc329225b18643205119904e1fda7cfc77b0e713e6601c9160913f116c2404317862e0dca438c3290bea3e22420c05900ed20e600380ca89a718c47cc44d18652186444f8640881b0674135918287fb460432043fb80660fac44d8899117e22f441c884107f60ff4207840d09a613442c784530a7a21c427e4f9d80b644e27cdd1db0c813d4e22791049d5b3ab419484e3086a3e2277cc50d23d12ee631b8bb890cf220c40ec8c510cd1e8685383cc89c7138c7cb45cb8c720c7488c450587ca0662271c3291d5a172c282850b1f4214347b48f8309c63dfc3a08f9f03e23dec8ea87ef117e20e40a18f5309ca0bb4383810d0ece059c7c48f9b1df247441f485f508da0fea2e5c4e31efe3ab47c185cb009645f22e5c5050b963da40348f8309c63dfc7568329225a3e8430b87411f3e07c47bd819d103a3d4c8d380270c663e742e191390a5a3c8c26782751f12074c1f485f50fee1e841fe51a78b963da4282806921d544b628285cb1ed201a47c184e31efe18dc90e831f2232449c09e83e1068246dc2e183930331439e1f483fc8b97439c7bd8ead02863d4c194861b0b9647b2873d0e71f0507560ce81d48a0b3ab47c8804d1f060ca430c83eb0a0a13cc207884710fe1fd42718f7f225a0f840f88f7b033a074c2e1819702f63c8c13a86b71f3945f60f88f7aa25b3da47568f91009a3e0c194861907d61414279840f108e21fc44e87f509c63dfc8738f7b033a075417f81431ea60f7c1a082ed1f3e44362f98640a1cf138c0f88f7ea1330674918827523dd3e663bd87349b2b019c0d2832b234d15260ce854890f713e429e887190e222dc43d4d938c3647d240ec4e523d91c7e03290ea8a1317d430a864089c7138c7cb4505865218fc22491e889c70a5c194863f042620747b4806709c60fc431d912c89c70a5c194863f043220747b482131d5a3e44224804d065210bc30c83eb0636019c0d28f9909e6103c42088bd0f5a42647a980db0a1201346ca8d9309c6141484e871f004647440438020a1330134194842f004e01c27cccadf15721c748f58fa0903b0a5c194863f04263ab4024881d00d618ec88284231f1217d4421850b1f42185c32087b38056227443f87b300e1210e03590e68b970ca426785cb1f1219041f4802b221920767568049065218fc22491e923f20ca47c8861907d610bc279917d081d1c7e194861907d610bc8f484f3081e210c45f88390e3e2072447c7b52366190220ed1b30f690ca67cc922d0c5a0fc41948423111e1074756488f9f3248b431683f10652108c84c888f24660c2c91e8fa08a2b1454908523b8fee174441388968b7701a42dd52358c5a478e1f8923e911f223c7cb5099a1323da2447d233033a012c91e8fa10c4a07543f788bf111e3e649168f83247601a47b481431ea6478c7cf8f890d9a17fc1f49234a47b48f47cb524387e201a428b841ea47b3e64916862d07e248f419452339f3248b431683f10652108c9198f7aa48315f42ad441d80be107291fc423083948f62118bb8a47748b41948423222a3e62919c06b083944fe2c5913ea45b3e64919922d1d5948e60ad92378796064291ac5d10d5e1ae491a52339f220ca42148f888f7b22f43de48a5915e2292912c2450bf611b433651fb900a0a728fbc19d244947ce9178f52903b170c29847ed919e20741aa43299f320ca43f68f8300ca3c8c02f8ead00d63dec02280151f2e47cc21f862d23f61ecc43f87f523ea18945dc8fa08fdb3e647c1820d1f320ca47c891f71ef6189c7568f83246647cc0308f23008a47d43f688bd0f5a47ea91acf9d0c9a3e6a8fac19d23e948ce7568f6923f247dc7c88f7b008a01c431383eb0f6a1ecc413887f10921fd4207811f23fd1c7e2e5871ea463187c24c9192a45f00e403b44f189ca14c2276c4ed0a8213c2194c3291d5a3e64916c20d1f0548ae8c9922981821efc42252278aa2152c28c522583a60a84402c8050fd9488e1ad828aa44300dc03b45cb89ca172c7c4521f867e064290ec50f063e04ea336c64d0cd9486e0b380aca393059c0c845bb8c5a0fc48e444e38b76138c29851c9887e472290cc17b0191485e2f085e3004148561f5830b0c4647fc8f0d1e1108d484e0bd919aa42314442ad520984c6032a35ec167007a02b2359c1d70e710ca67cc83290d65172e2ff8f9e865348242e5432386460ca41b945cb9f22013490885cb0b8e47e403887b310fe1fd48fb86bd1ef548467cd85fb1f11483e45f888f0ba1483604180ca8d7b1af40e9520787d200ac1fe46bd8d521af49038f9ca4170bfc09e46b39f321ae47cc86b3241348047cb520784d63dfa902c22d06e546168c28838a4070674312830b03a9480631683f1087e1072359cf9b1f321acc7c851ff833a189c0ea51fd8ef63e72359c6b31ef647de0fc8f828e3f133c1fe8f888d6701348fc80710d663e84313819d07d61ebc3da87b3117e209c43f888f10921fd420781d50e3e174432691f68d67013435991fb80e247e60158f888d67189c0ce87b30d6621fc8fc8f7ea3e7082c7bf46b38c56)) (q (ReplayFast.packedGroup 6 0x418482091fd249622647e080cf00ae22fc0e98f4f04c6483203cd01b20ce3e1c7fa8f1f1f2e3de4101820d03ee3eb48358fc1048200bc30d805510f21f8c06791f51e9e016492c8423088201e48285259a03607dc7e08f871fea3e5c7bc8055041a41ac30d82031f5a3c7c017824110f21f8c06791f51e9e01640e9826324af20e403b51fd885619027cbcf1f2036419c7c38ff5040608340fb8fad20d63f042fb82410c36494c3f187e7223a033c404889b1b263d3c8fe90610c820a74211842b04d64144836850d1f2d47f6833844323fa44d482852558b8214ba7cdcf9b2325493e9219168a49b0144927524b88623e5478f83291132459c926924b2325494e017824122c547f602b805b1f0e3fd403b8007004600ec01b8fad1e3e09048b191fd0fc549462fa9040a49f01ec3e1524b80a6492a926c6190916492e7a7920903da3eb2924c391215d491e41f87eb0361491602b86270a91490e86b9228a47f3f040fc901aa47b00ec03b52338c06458c86690e6a46321e4916d11d2453226c320521d95be046c532521583623eb2908c05f2229482e00b810ea41300d42fb86411136435c88e916922c6118411991cca2fb09fc9064f878412406a40bc03521ce06c4267917c890b186c7c342cf8f5e1eb488e80cf0362458c0e981d506fe0b3c10e83a90f6e205c188447f88fe150c24251ff819e47fc7c48017241501e63138057033a0fac067916723fe3e2420780790246000a424c62700ae09ac2448848a3ff189c02b91fd819e48240e951f98d061b228a8c2890c6a43e27b5d1511ed53e567ca88cea3e70efc19850c3899a1b6c071485d859a0432255c03108d212aa42dc5af1042220a255c4ab10ba216c86b9167218547be0298f9104da48a28f6c2bf05e547ae11685eca3c316a40cb50df8bf601ec01882450136437c8b451db89ce043a8e8c46722bd472e1e08372a38716a40c951b78f4e1dda8d9c63321d5469e2b984e8917f014445f519d8ae6156a7c3cf871b2546562f88640a30715d423d518181fe038a467c031119d45ee2ff90e6a2e3047c20748bd8bea1032430c357066d12b625680c08f8709a445e44ad895a1f0c4305161908e104608d8410a2ab017c03b515189ee3ea28a7c2c101c545062e39168a27713a42a8847ca273217c41d512b80be441a894c915094e24aa88fc5a5030d444e22d808ea1fb363c6c8855aa1670ef485950e586d20cda863c46922d1430e8b485c723253e5686383289f0f460419448c5918a3e542188f86a15b20a41e84d9380a2364a84cc61b03a53e36319841e91ab47847c444d38da6134a467c46922bd231621584251f1921264248f68917f3e843138269109122f606091cb03a52126424911903a522de17f813a915f18ec20f48ab8c4a45ea438c03d10e1103630d840c914f187c84c489780c2447a44ac0612255224e03088d49123069487e4889808e364a443c04b23e921fe02b92148c470fac311487d8e82404243cc19b227521de3a5914e90d716448a84161829e05820b9c15102e505e60a881788ecb1d2c3b241b3833606ca0d6c19b035906c60cd81b082c7053c0b14165829e05920aec14f02b9057e0a7815e87f30fa41fc43ff87d20ffa0bbc15102ed05d60a88174839f06740e7440f87d6103a0e9c19d03a507460ce81d08ee71d343b947798e9a1de23bac74d0ee91dc63a68770906b1d2c86147618e961d82208c3eb08211d8e3a587628eef1d343bb47e1906a1f823ebc8350fad1f2e41a87ca90cb22244434827911221aa15ec82705791e7e413879e8f87209c3e147b5904e1ed2407c87f101d1e7643f879c908f21fc42347c190fe1f02040c8ab010121464558850902722dc4094821918a20823dbc8c50f6d213e462884e9047233c4114815919e205240fc8a7103d1e56453879488af22bc22b485f915e217a260c8bf09811ee645f87b8800722f400145d1912e1742431c8950ba1213644985d0909722442e8453d90fa14f2411c8770a79208643c853c8983218c260481f90ca130222bc84b08ad203e426845686ab20841aa480d90460d523dbc81f06a90af640782bc8f2b203415e40818f6e0202001c79500051e763ce80028f3f1e7c0014fa18c4e015c24591929f2f18cc20c4f9180a648c27c4c05723fd3e0e1f891c283cf06940f34f7b8eae46720d7c5fd035d3da602b91949e470fcc8a04f218b2e455277cc0692225038e0ab80e28dbb1d5c36e4231834e08c222fc3f308bd05be0a9816e838f068c0e3465d8eb2197220fc3f1083d0b2e0d482ca830f05540c3476d8ea61db2419c38910653ab631b92428fe701ac87247c58afe42b2268c05300ae3c82130c36906c60cba093c2611f22134402b8f7b00a63c8c756812700b61f1446a813303ae03323e2cead04c23e4426880531e463e74093441b89861462130cead024e3e5c2208ef8824f049c7c1425b84b60d6c13041279d5a07dc7b48f7b1f06049c7cb43298bea1902093cead00aa134402f832908820cd47d0830b238a1fcc45387c5083647cc069812702e20f8c894441b9d5a110402f83f109e6106a7bfc05f220921c60b38109002e02aa3fbc63322090cd622083f10a160cd2268c3291f221fdc7cb8f8309a23dfc1048eac89a321c41948f910c3213447d091611ef645c445e88990c8113464388f8309a2) (q (ReplayFast.packedGroup 6 0x79c05d8ff50c6601948f19283048f41ac03c8ee3005221e411c82470bee06c40f380bb016e1a2c7488e950c360ff4400c61b009642640ea82bb075209e4400880c8ff317dc320450380ca1fda1efc4d522f502ee80d827300f23b8c7a78047208200ac03887ad019e140c7e087f923ea07547fa82ff20ce41ac2fa80bb07be0d0205dd01b04e601e47718f4f008e410401580710f5e447405d82cd05d24852833c5031f8201e47718f4f008e09cc820802b00e21eb406787f923ea3da69308ff48ff3406c13980791dc63d3c0239041005601c43d7911d21ae02ec2818fc10b8e186c873906b099e08147d681b1059a04341058ff524a6059c78f427380f23b8c820843520d610cc83086b103cd09be2fb80290c36011c3d787ad223a033c43c81b1111242640ea82bb06fe09bc13987ed0ff2093a05dd01b1ece02ec833481ba22e06c206bd1e51ed102ee03c8ee302863d3c92a906b00f23b8c01380470a063f0492880710f5a033c84c819d0c36075413980bb20a2079c3198f7900d2035628690ea8177009c02380710f5a459c3d783eb22fe103c24b80bb0f32034c06b80d50622206c27e525180f23b8c0f38437085e418482886331df2494292ac0791dc6009c2818fc11e9e011c0f3925520a2189c1058ff523ea1fd48e78071085a1ac48304817a082180c40b506f86e63a5e36b82ca8a0701e47718f4f008e140c94247698bee494a281c1e700f23b8c8208435005617d403887af239e435c88e889d21ce45a419484610c32414435a90610a06233c78f4503a08217d431f850324363eb2281c1e70d6a01ac26780791dc6410401586351d2e3a4c0d882cd0dde41bc3838769250e113c87585031e47021c791528780d6079c31a9104a50b079c357906aa4fb20ac1e8506d90120a72283c619085e00a424ac5f724e90fee32c823083cf41b40f3906b07f63c7c28384951f5a49fc7fa927d25073f04940c1f1203549fe2fb8615245a494a93ec0791dc6012c03c8ee320da079c83583fb1e3e141c24a8fad0bee49da93cc025008e01c224ad2791ef201e4771906d24363f04025850707f63c7c92c8f4f092a1eb406781e720d64264131911a892b49e47bc80791dc6125402580471f823d3c80d831b1125125628380791dc60fec24a52798a0e01e477183fb1e3e00940248071203649e47d680791dc641b402487ad019e07f40f58ff50a923f0293dc02500e149de0129276a4f3079c83585f700f23b8c024850707f63c7c012906d24ef185493ac88f00e1141e0f3906b00f249d477145038a0e140c2ad43fb83ce41ac03c8ee307f649d621a9040a42711848b443fb83ce41ac1fd8fad0bee41b430a9213111e49d2909c0791dc6011402480471ef2484c7a752759f2e49ce03c80711dc50fee7cb80791dc60fec9398f4e87f749d47b383fb20a201948cd925f80f23b8c0a1925ea4eb01e4771803f07f641441f881a324ea3d3c03280830042036c7bc80491f2e01c43d680cf03ce41ac06582632132490a93acf9700f23b8c939c04720da079c835861500e2473c44e926f8652410292dc2752131490e7e0921b83d6406a247c2e902110fee03c8ee3009a41b40f3906b0c2a3a4474a848f007a41047b385f507f5123e03c8ee320da079c8358615091e3d3c24c8f9722fd3e6e2fa853c9f2f01e49388ee2891f01e47719271091e4102428c61509123e6a247d06d03ce41ac30a85f52486020c0f3906b0bea45a4230921b1ece079c83585f500f23b8c026906d0c2a3a4474a83fb82860fec32041e780f23b8c0f390511f2e123c820449580e2009478f448fa0da079c828861f00f23b8c02692611fea3a4474a802b22fe01c4247849509121ebc3d690d7223a033c8b38549081e3f040f78fad0c06494c29ed0e722d2159c25e847110a214f20f3c0791dc6079c3e1c04b247d079e92d87c30876418403c8ee324de079c938c02b208149be03c8ee3086641020f3d2611fea41b43e1843b20c201941f880791dc601c43d787ad0f62435c06788090a923f040d2926f1e3e020c01e81e70042036c7bc526fa082499c0f78fac83cf044c83692611fea15247e081a50f86019431683f1010600f493790f900420b140fc833103ce03422a4c6210a9149be01e92611fea1f0c131829d0466492e0b391ba8f8749847fa906d00f23b8c7a7901b0f86033c93681f91f811f0e80d927100f23b8c9308ff5008e41b43d687e300e2492c78f807b24de3d9c92a90510c3e12640fc87c31f8149be9258f1f084601e477190410866418483385c10a62139483785ff24a649ba925d271040a3eb4820924b20a249547b386030362458c166823310e149c603c8ee3005249be1028faca4db1884443526b80d24452934c60322d110ee316843aa4b318840129258a4cf180c863526588b21972931c2bf06614986105901aa4bf05ec7bc525d82f601848cd525ba4aa3d9a92cc27500e2462c0e9443b88763e0a92ac0791dc6050c7bc85bb20cd49460a18f78a49701e47718f97885241027c3c119157901e683380791f0e414402f844124413e1e80d8f870c323e5a7c3d01b1f0e3e5e106906a9f0f3e1c21390409f0f419c7c38ff524a23e5c02e8fc100b23d3c6c980cf113247f483084430fea211c022840f09e649527cbc079006e01dc928807920ce3e1c7fa84230886) (ReplayFast.packedGroup 6 0xdbc0a6815306ca109c2fa92fd107a211c8739169119e464c207856708ca12f42c7882110aa127405b82690516250404b8984a5fb015c313815902aa1fd46c991f183a647c469752fb82ae05640d2802125f633ec97e8d9d03d6383297ec24111d94bee2a3855909060fc497c82430bfa265497d8ce719d600d497e8cf70c32109c91852fd8a8e15642418243132a4bec0fc8ce4a5f711b423586b51c414be697c824511d94be69788cd8a5ef33fc67d85f106ba0dbc12e8ce102ae0d940ac8cdd051a09ac97a824319b2068c0108ce707e233ac02b842708194bd60ab8159130a260c01052f384863362978c1eb19c94bbe8628cd0a5db046c0ba52eb812e058a974c6710cf617b2973c3f507e2146a972c60b09cd4b8e2b192e1a1521d8a96fc81910594b763ac86570ab54b6e2b28fc0a5b312cc22752d7825604c401045b5896619fc2bf84c30a4e4afc27385b522a54b5628f8523098614c2969c4c30a4e13a2968c2f105254b3e1158290a59b0fcc23d44718ac211c2965c6790cde17b2964c6f70dfa17b2963c58b060e44f42d752c58b0e162c63352c38bbe174c38452c1889e111c31690ea860f0eb418352bf8c86104c22252bd814a05ba95dc5510a96147295cc1790fb31f642d75045855a4ae276bd02f1dae10a48224eb5884a10cc75a52b983ae0a3a95bc5d30bba1a2436452b58ca6117a959cf230ab54abe1bc8299255d4ac603285228527183c0e3428f85260d8c14748778ac243a443b52af843a093a956c67f08f54aae0eb8332a553098414652158eea205c90a52a78f4e1dd2637c6ed0dde31ba952c56310694a8e26580e2a52b4a5446352a1876616643bb51ff81ca47fa94fc31b00ce43da06ec6db01b943fe38b88b51065200e3a188170ee91d9605b90fe84f309e43ef880282cb1d9485d8164a53b075c14642d585760b5294dc60f0c1a1db2183c58b060d1d96333856d0ec94a662b68876846b0d4c11a82d4a52f0d2c16b447188a611c294ac86909b5218e0f091b48f3b1e7443152938cfa19cc2f65291874e49462c89250a51f0e9c3ba528d91963a42945c3830de61d82944c26709f94a1e0da82f2a50b0afc17b50a5a14a1d82941c1dd06594a062cc845484e715a43a182730ec149ce1e790910ec549c6229846e9ef30e0c7bc8760a4df23343bb5261898e038a92fc7a9117549568418760a4a31c5c3ba5243871215c432f8762a47f06d417a521b8986146a90ac6ef0e852cbe41a8b2ea3ff1b7c17b4c3d8e3230f28bdc4530939430607282f8a0d7018c010506185da1c1a828c3b30eea410683d8178a03718dc20c4ff58d2a1dda7e0c0f102c13e5e08f85009ef3430416b4f6991a23d9e84188349e9f0bec1b482589e3f0d8c12c4ee38ad21bac3b04e958b2a1152748c6eb106521ce3a188178f4a234a406c3b705211f0e20185008f631c8c3ba4487823e0c4222ac3ad060f1c643ba430185a21fb2167c1c9051909ce3d288c684cf21cc46b426588be156a123c7cf0f8d08fe272870683cf044c38683308247075c14540bb80d2441a040c60324a501e60f380bb048e47fc281905100f2189c91f4079859e09cc7a78f9703ce02ec8ff850320a21f0c12380b700f23b8c7488e9504ca3de48bd8ff51f5a406c0fc8fc100e2066c1f587af0f5a4474067916722c63e248c9840f047e08d41838301024620343cc8455010109961238f6904ce1ebc88e90d704ca3d9c06d82cf04e63d3c7cb87c300f23b8c7d68f1f007a205a167d0411e9d099e1398f9720d5099690a81e7017647fc2819051048e406c0fc8fc10c4e082c7fa82731e9e066c7cb83eb0f8602dc03c8ee31d223a54358906100e245fc8fb87af0f5a1ec4243826504ce033c4048f890546090411f82cf01a60c043cc808110190b3e0f380bb23fe140c8288247203607e47e0862704e61f0c7cb80791dc601c47a78e911d2a0b3c820c603208148560f380bb23fe140c8288247203607e47e0862704163fd41398f4f1f2e1f0c03c8ee3079601c43d787ad223a033c7c481d305fe0a6488b81ac9e9f3d3c123508780c2421a8ffc64b048d41ae3e192729f5b1f949294f4f9f5a081480d47c3848e01e43e18ee2848f01e477182471f5a3d3c02592429e9f406c7a7905103ce18cc05d806523c601e4771906b113a473c9389272a0d741ac1238fad03d63f0430d8f4f20a241ac0f38633017601948f1926e81bb03741654f4f80f23b8c93880791dc641ac217861924e61eb406791671e9e103a8f2c06322a13d3e27982471f5a47948ff8f79243602ec7e08f8905fe04ec8938f4ea3ff047c80d8f8903d63f028f2c0bb00c601847e08f79023e3e22123c0bb00f206ac123806322f6084a400c5f700521ebc3d6911d019e21e40d8909906fe0874400517b8d6e079a7a7d25f1ecd091e03c8ee320d63d3c828842f0c32013405d917b1e3e45f48f28fc1048e1f8c06791671f12103c279811f23fe3de28f2c0791dc60134217917d25023fd28bec0290fca1da28bdc079035602ec8bd81e69e9f06ac05d81e700f201947a78f1f22f7020c8be82130512032a7a7d06b03ce18cc05d806523c601e4771802903563d3c14b87690432084c3f49151239e0c6c03880491ef13d3e0f38633017601948f180791dc600a47fa8f4f0fd2473c80d81f11f82419e02580709e9f)))) (q (q (ReplayFast.packedGroup 6 0x33846f6846d0bf61194011835d06de09746c281b30086375421d810705da2f743b6930b1be91fde88a8ddc887711b42fd8153021a133c1ff883f0fd606ba0d9cd8502a62c6c01180391a8a03c40a981b30fd220f498783fe817311941ae836f04ba15642a380b919f6120c717843b198200ec97987f712ba2f5c73184431ce92f5e2348a7e92bb25745eb8e939f5a39d25ebce4b1cc610942458bd68fef02e41ae836f04ba1194717843b198200ec97985470ab2120c67d8e930fee10f453f84691cc53a4e05c84650876330401d8d9d25e638bc67d8e8b01021f9c40492f712bb4314697443ba18a02e42328e2f004633ec21d8e7d086a17d4697804724f21ebc3d691cf1cea435c0679167113a233c8738d931cc6133c6e285091d1625742df8d051c96103c279852c9a0b10e43fb495d8c2e18647498e4b0a1610e4457443b9c5e10ec6ce888f840a383221dc0810fd2473c4478e7d0876392c026842900e1223e04087e9239e10d493c807124fe34bc0258e8b25f60a246e2443b81021fa441e91cf246a49e49338d2f0876398a05cc46506ba0dbc12e80b9111e257498485550a8e00e42748559090634141228e2708da2f746aa8153261f03cc58d530992ba223c65c512d80f6026a4aec35d06de097423280b9111e34142ac8547090625747d6c15302aa3eb24aec24512ba29fa7d6c5c1032534160118c930076339c9798cd91a0a33dc1068ce49a0b17ec43c87e9223a20f444d91d119de33cc22187f719d6109c896488f817211944478fad19d64c2467b8633004634143199105087233ca682cce7086a17c467791d121ae226c320861721d633cc2858d049f5b223c05c84650046431466892ef19ee3eb421686b119dd3eb601192ef19ee013403887af0f5a44740678fad03de337431391f49f5b33642fe92f322c63362447c0b908ca008c1ae836f04ba4c247d6888f25de4c368628d2aa5df01342f8842f0c3249d2447c88f1c5610a486f488f8be210bc30c888f24f13eb60118fad048a4bba97cc31b1bfd4bbe2ac854709064be470d4fad8ab2151c31991050846120c7d690c5048a4be468d4fad808e437c7158fad04d242648c592789f5b011c7158db10be23eb49778d8aa603347c9808db4a6171bac5ef53098d5e02e2983c15301e22c6a8c2d169230a01c2982c4d517b94c0e0ac815526030a2406850df88da437a451c8a3107a45a297fd11d100d4be62368a7e81730dbc1b280b91bf743141484d619ada37ec5d4c31b238d211e0ab8155028636246b0831b026d0a6e2c692b881730d741b7825d08ca211c05c92f3175233642fe802302a605548b187e710124bec668826d246e0a6a5d4c5470ab21194241835d06de097442380b925e605640aa8ba9035e1f9c4508809244a4bdc0638d1aa5ef09b414e4ba982b205546c5846d175209b40638d0c81734bcc6d085fd19fe06bc3f387e90f7620f405c499381a2448a05cccff004615640a9854702aa120c719846d17522c6c5b1916907fe02e4662803901e6356a05cc5590a9e151c2aa8429086610d404d8e4f1cce3a0405c843b2245211e232835d06de09742ac81530a8e010424188471c6633fc6ad846d048a2c6c0dd80f1176d211e2a38559090611941ae836f04ba010401d80230376211c1228993195a4bbc6d892f184d618840258805853a20140e952ef83d637ea4c9c24502a611b42fd922517522c6c5db88a304d620f48b483ff01f2350464b81ef086a355a423c64d008200ec6498cd5108e4bc466e484782b2055413586210096074c3f888a50d2e33cc0688cd109321234675814319de44d466b446586ba0dbc12e815706ca05642328847034606ac977802107e2264c97f824525f233fc6738ceb19ba4bdc146826b19ee081c3258c930852269a97fc3f10a8e1564241836f02a60d9467d8e8b1c5e392c97f828d1b8a09ac4d5809712814bfe30f803103da07bc6608e7d08524bd6026841d80e21074194499386ba0dbc12e884702b2055c0d188ed0041211e232835d06de09740ab836502b2264c9808847051a069401092f311d9211e979815902aa4bd44238e8b04da031c6974847a5ea05640aa80d102ae056497e81a5108e0082979d2ff25e633ea980c5590a8e120a97fc241048a367297ed2fd04da09a46e452fd8ab2153c2a385551a2209ac89152fb82b20554068499386ba0dbc12e85590a8e37b44c98ce088cb0d741b7825d0ab2151c2328ded19c24bbc4c9c4831b0a09244c9846d1bb14bbe6708ded0ab2055c2a38159034600842418dd908da24422b3cdb104d2346a232c4650ab2055c2a381590ace090c1228cd90346008424183f119d61ad44ae8cef141a122c97751f1a31601c22b3c35d06de097497d84650a8e156424190c50acd265e1d283d09327055c0ac8993132a00824aec95d08d6119c673495d99de11b4710456786de055c1b2815902aa0a2c97a88470042265c4ae85671325211e0aa8999132a257c2b3c0bd1a3611b4668446582ae056467d84650042068c6ce824106ba0dbc12e88ea88cb0d741b7825d25f6371467d868b02b205541f88e2f1c9600c4313805708ca3674120860322c6159c3f144659b8a0fc472580570c4e38bc018815902aa119473e8207198210a403887ad0acf033c8fa91f088cb37141f88e4b00ae189c7178031191e) (ReplayFast.packedGroup 6 0x1e6407683f8980b33dc65e8e5f1c8e22bc026842d004a01c43d787b9225a4c32457c4691c55034e021885f01a206cc65e80d31c5605640ab83f1034a00840118cf71cbe1fdc6cd81eb1c111fde21988ae81a7034c91a80b901a61aa43fb8ca101a2034c021836f06ca0a34662826b196a324c2ac854708fa32b4234864b18091fde02180d301721fdc66e804b1bea4c3c03887ad019e15243548cfe9bf701c48c585489beb1fdc0688cef0866339a3fbc0d3246a010c06880d301721aa401287f7009601c43d680cf0a92480473c47f78fee05640ab83f1034600840208d41028635942dd8dbc8fef00943fb8db91b623604457c081219a499a3fbc025009601c43d787ad223a033c2a48da1010238ca069c0d110be010c67b8cbd1cbe3704715804b004a11a421980710f5e1eb486b80cf22d2171c44381d3115e34aa068c85f00864be43fb8cf71d0232f401280d101a643ec6e0804b0a921fbc3fa911d239e01c42118df51a5637ec90b80411c5602046cd50fb87e2055c0ac81a50c7600840208e2b1b3602043f491cf261a37ee8f1927881a7010c42f87f7197a034497c8dfb1bea33dc6958e811aae38ac06990fb1b81034e1f4807b008e00940ce85490fde39c43cc913501a635da6fdc4391ce1034642f87f725f20dbc1b28e471bf6034298cc15702a601042475317975235da068c85f0fee32f497c8e8119ee010c0ac81551c5610a48f780d11a554c562148e2aa62733746e48db523de3442988c28d25f54c3e012802b19cd4c2e0a9815503254c1630f917ea2bb457404d52f98d5a02e266cc029004a336297ac04125a1454606788871a5532a61028ca89bf332c42138cac90bf217c6fc9101a20232d42188caca20310d421b8e209bf31afc05c4df586de0d940ac815501a244047c14dd58a123e4468d4d979cf214247134d6f808e01246938ef91a1535566b792f9026d353e067888899af389c6828e1a915f098c97d485f8086217c05c88af19ae00946aa8d4f1b2e1864283917f024e122c8628d0c9b2f18fc2ac854f0a8e155487e917d24fe012c02380491c9e36d468f8d6f22a20c6c10c4d899c36141c6c54d4f804a18fc2ac854708fa11246a78e1b1c4218648bf848b1be9353e0128d4f1c7e186497a4d4f8346055c0a9815908d23e544fa8b4b0c3200840dd8041184603c46a74d5590be02e402188af19ae18fc2ac815702a6151c2aa815907e2362472c8dd51b2e068c0108e2708fa113c020846909d235545a580f318d537568be927f0096011c73c8dbd2606349a6c4c0b90086217c66b815302aa37546fc85c3032a0f8c6c44df9915e02e442f8cd70d560fc40ab8159034600840208df925ef353409c81431ad948662f286889bf30fc46fc889b21ae48644678143027235ca6fcc5090652184c30b8df91d3948660ab8159034600840208d53119e35326eac2410ed245f43f380470092202414e826302724bec6854cd799e6375490c8cd90052335c8e7889d19ce14243558cfe99af01c40248cd6a43337541f8815702b2068c010804119aa050c66bc13919ad37566758619009a339c20ec02b083922be42f80b90d5a22bc7d68dd48a0f01342834dd599e639e472180250c2a013403891cf1baa389a457c0b90d5a010c42f815702b20fc44578cf31cf2185493f8d970346008471380410652355444e91cf24f2050c69392191ae922be05c86ad218a10e4021836f06ba0d941b5829115264bf431d90f9115e3be4285833103d60cf412b8ac9053229f242fc0b90d7e32b4649815302aa32d446784691076217c65484af0b524c128f7c07b093247ba6fcc50b21d5172e28585ca9beb431468d4dd5913a0ca24aec651231905062e28192808706cc6f48de5008637642188fad1bc104e60ab81550a1a04e2021c1b31bd24bdc42e80231bca33842ac81530a8e010c01d80391f5a37646c28d451bc211f44678469107e1fac0d880f100ea2d2a021c1b31bd24bdc42e895d00463794652814100e2010c6ea485d8bea3762021c7af223a435c011930b1bf24c3c6ec8043008235141ef8df50da60bac38440438046054c6c2885d00854c3e86b8023099e439c6ec530ba39e227430b86408283055c0aa804d009601246ee8dab1ad214340a0831b1ba9257697b80231bca06cc6f48ce1017205542f785d30c1a182c6ec930b194a010c21a930f099e439c41f87b51baa01c4025804912b94c3e6f48ca5086a36140a9930f0fd2217642e81b0a61f473c41e92671bc201c402680491bba3be46b4530b9bea36146ec835d0a8e0dac2aa80391a8a13bc17d84d505a62ab297bcde525ee3eb46f2530982ae054c08552f7836605640ab92f70042068c0d2815302aa0844983c5c3260b0f8c0ca52f79bc206cc6f48ce107e237646ee88cf21ae226c30c843106514bce2348910a42f055c0ac9216a53f1774344495d9ad24a7c6d547f78d7602e2232c7eb0ba110ee024807083671ae405cc0b91bb202e46708ded08ca17ec23681b3049236146f2803b194a008c21d9169106e033c0208d45007632940ab8155028635a46ea91c7027207ac17f850d1b563e246ee443b884610d421487f71bd106ce2a38559090602e46708ded08da11941ae836f04ba06cc0208dd5087635141759307176d10ee6a285470aaa37d427793048367151c2ac84830172)) (q (ReplayFast.packedGroup 6 0x33ec250836f06ba1ef40fa47e5806e02b23dec15302aa474c70645bb82a60554983427d8c0600d43f2916283eb09642ac81530a8e11ec0584121817233ec01f84a10a8e156423d919e817302440908d2f04fa07d405c8dc484fb1ef42dd8cc083eb07d413e888f1cf909f63de8cc1004a012c03887af21ae233c71741f58f7a33040128121191e05346ce81f51cfa10dc2fb827d1b8a012c93b807122fa200213ec1211a5e024405cc15902aa018c05c827d018d07d66ce8e2f0f7a330401284330fee499c6f6883f03ea1ed48338dc48f7b04844228d2e8d6318842e7c4311f29048625085590a8e0244240815702b2048466085cf091a122c7458e4b07e218cc02f91051c5e11a403a890d0041173e25085590a8e02442408e2f08d22b9a090c4a10ab2151c048848106de0d740a981210b9e010c12e806b0d62392a2e7ce0d03e2048609085bb886638ba090c07b008e37140908d7b004a49e43d680bf04d237b40128e0d041639f40fe84951b3904866e28025008e16ec93c87af0f5a435c2e780cf03aa0bfc09045cf8b8e431c71745bb885a10dc7258e7d0b7639d2090c7ad22ce055c0aa8fa11c9601a409b40bf833a1ef406781d3039e02fc2e781210005125621b861b09291ac624586b0935316640bc498180ca4bea422c059218920be2b883890ec5202e7908805a0fe0f423e0c4351c4d1efe695842b1a3d1ee62b887628f331ff441746b1949e2a0404b8ae68823046c6ba429d82a605540c841af8b324a0483d915681330a746548043013232540318411008a33046498065196232843138c9d035e1f8c06789a888230a746498ca5082209046548c9c88230a740218099192a018c6508ca5008a0a7c3548cc4853f09ac8fd8548853b010c04c8c9519260a7413180c0853b32540318ca5197a085c64a8063194201140328cb10c4e074c3f88809053a33043f7911d0ed23274306800502a6055414f8233243e071a14fcc9500c6328402280651962189c40240c182aa033204ccca500860264658806b194209a41b280b706de0a2c649835d01820974660824514e903060608ca500860264658806b194209a41b280b706de0a2c35486bb198a32d42468a968183010c04c8cb1194a01ac6508269008a054c0aa8cbd0c36030214ec2450539030691b91f68133010c0aa879900ce32640ee80c1194a02641368cc51926100414f409999723eb404c429f995a1ab43588cc1197a37e486f409980861e6404c81e100ce32640aa80c1996a122c7c38a6881332f5c65c85c100861e640338c99192601ec022815302aa06541e5809901821efc422829f198a187c2088b70853f010c0228c9300f603043e0880b053e329204cccb90b8205540a981950796010c20083eb192601ec652804506de0d7424c8cc50f72325c356829f04ba33044038245130202623dcc005261213942678cad199200c42ff87b91076202414fc6ad053e091466047b9995a439c6fc89aa8f3332e405b8ca506de0d94650828b04d2335204cc7b9005a1e640738099048a1ab46604cd582a605540c985c117af32d45a5c48b152d26ae3588cbc891f055c0a9802719b2123c66a49a982aa074c13180cc836706dc03b4141806a180c6fa808081a7423454940438086054c0aa814081a3389c73884271c85010e06880d3008607dc70140438ab2151c06880d3034a11f4021836f02ae0d740a9836b02b226a40fd81f703da095c5a583f1004200e403a82f313562f5c21881b31a9a29040788a7697af38ac5eb8d9a96972d2c7158d9b1c8e11a401882410c06458c2128df5a19a45a25a5c5590a9e151c2aa89f11696233c7ca883f0c321fac3b490fc9697386c6c586190ed217dc91649f1885610c470d49a981a2034c0fb8ce48acf1da4268d06d0fcd12ae70d84891c6506ce2558ce681a7431406940ed8ab2153c2a3855519d6090487e40d38366034c02180b9169603b497e86a909a2260c3b487e9107a233c2b349839a5609a46e044d19b0209a468640ed96960d941b7828b06ba06cc12b815301da260c49f809722ca26a2076c0d306ca0dbc14584d101a215640ab854702b211f407689f100412d2e1b2836f0516134406980d1008633ac66e8cd104d20fc40ab815913e223bc01049f18ab2151c23e8a95152e128c03a8a9289a3034c021836f06ca431414584d119ba3344245918889a30d941b790c5051615641ae81b304ae034c0218547169611f44f884d117af09045eb44d19b0213446868627091601ec134922a980b122c6864b4b884a27c66c58d1b1b6209042458269175526ae56c8a4b012e29f242fc36f06ca4c42255c2411b1506ce06980d1008602e42ac836f02ae0d942a38159034600ec23e802101da431414581b310be4bf435489ab1b8234446d8842b0916014c25549ab8c4e09a468d84251f2a34aa42fc9ab135a11a42458d1a83673374668848b04d226b2076c3f119d64bcc70d40d3a18a36e467780d100860dbc0ab835d06ca05641458d2304d223c447780210076095c093824114e90346021885f01a2034c0d980ec932715641b7854f06ca151c2aa815902aa0a344c948afa18a448a076c55902ae054c2a3815919ee32f472f8e47004a10b41f5804d115e30141208d9b034611f42248e2b169627c44fa8093004201046ab80ed07f31ebc03840eda1ae) (q (ReplayFast.packedGroup 6 0x22740d8864105a6185c30a8e371c7616ec719432b800a00fc01e85c902aa20fc86b87b5113601c419480470092185c6858d3b0656471a2e4c5c90f5e01c402380491a1604e469345c98bea439c88e85c9113a473c03880471a1a103c68445c9a23a17d487384cf01720ca430b85c91a7e357c0d882cd0dde3574305873c8b930ca430b8509223a17d487383f101720f7c2078da11b4e36942ddc6510da6182c8c6453d804a05341fc8005007e00f46c28dd910ba35142718d15008e01c43d790d7223a103c87344e382aa466a24ac3f9000a0534040849500e2012c0248d65027236f224ac02507f200fc01e800b029a02048e7889d09c614f402584948a7b473c44e87af21ae0fc405c8db117ae3504328863307be0ca46e686170c16374436985ec89c7362c6c084ab8bea123e30d864087f3053404083f1004a02e40ab815903ea0fe423084ab09c601c43d787ad21ae033c247915f1b1636c40d188890042019468d44e382ae0564022804b0042068c6c044ab81020fc40fa806f0356084a1fcd19f0049053604083f1004a01bc05c80bf804600ac014802703ea362c6a6860d04aa071c17482168103009405c815302b2020405f8023005614f205fc06f0172054c0ac83f9029a02b442280ab095608cc12a883f017e138a255c461192603020a6c3f9029a1ebc03880450955053604880b90ab2054c2a785470aaa056486b911d0b76457c23080b30466095443c814d21f916ee05c815302b214f66c4849784aa02aa1fcc005007e14f424b846107f2435c6498d888a7b00fc00280910ab2153c2a3855504660fe486b911d10f243f40a68d8a87f30fe4255c15902aa013402580472601125e0a980b0881f03d40d8414d8bea0fa40a6804d0c3201c48bf87ad239e459c44e840f092e1d3c3a88c8d03361e5a247c46108ee37848af8dd8817f1fac43c4081804a055c0aa8081017e123c7278e1b0a1222748e78071008a01246aa448f81220534026861922fe01c43d787ad239e435c8b3889d081e123c6488e33092f163c30c85f523fa45a4229853c891f02e42448509091e00fc6c4448fa33e030623b8e20817f02e40a981590002008c01580271c66386c6c48d4d04aa4b440598e3708ee17cc4288e2081030dbc1b2828d0102012c05f8ddd1be2229c0608d1484df001486240bf8102012c1b78365051a0094048814d017e32442478005004600fc0388da104de264a247c0b9108a02fc72785590a9e151c2aa81551cce22fc0669122817f186c02580b902a605641358549081a0a7c3f887f50b9217d411988a5239e1a5c0388023016611dc2558e208103009403780b902a605646da8dc9009a141c6c0860d04aa00fc10b81c701660bac23b8dcd1b7217cc42840258086011405f808100c6223c66a848f19ba009403891cf113a2f5a247c0430102018c44780bf19aa123c987861b0086011403887ad239e033c44e9099092e09ac1948dd8892f39e42dd8e10891f010c0228de919ee370474080251bf50486067916722e23e22040c0bf010204847238ddd008601144478ceb1a3e393c6609259262607ac6ff4121810202fc0218045000a30142178619116e123c012807122fe1eb48e79167113a125c0908dd51a65048602280671a16188c69d86190172183400a868b0ca204848c68c8f23f9125e02180670172122c24c81211ae61ab46be41218c32011420784f30c46125c6458e671cda04847014c8b81721ab471944978c320ca2247c619085e05346458cd1091e1ebc3d690d722ce464c2078491092e122c9878f9b19cd123e2478ce4916f10bc0218045017222dc0128ce119a2337445388bf19fe1ab467748b780de010c0368619085e01140aa80710f5a033c8b3840f09e632a445b8d10995310bc30c8043008a01c43d69167081e13cc067806f00da05546548dab116f22dc7c44ca98c3210bc8bf848b0172364c98986ad1b71324e2fa9168980b02e46f48d2b19ee32a48f786ab1d01020605f8043008a336466a80710f5e44740408e471bba03b443c8d8e8103010c0228cd9017e335403887ad22ce020430c917f180a141c6494c0580de02e43568507180a138a040c043008a336405f8cd500e21ebc88e8de91b3633dc0408e2a99ab32a47238cc1886a386a654c42f2629324e6868f911b4102fe021806f00d602fc10948018c4215240e982751a2902fe021806500d601a4022800500de02e410b80bf0d5a20046f88dd91b5634546f48ce1086a4962400c801192634cc6958d11117a346a649c48f0f5a473c067889d17ae22249368e8097af37046e485091b61200640084351ada4c640a18d4c817f01bc021806b042e0d94032836f051601a45eb80bf00de4404400cd772632050c6ab40bf80ca01a40358045017e33dc6bb8d2b1b82260c40040bf800a0114035806900ca02fc0aa888f25fa29745498a97082a2a6c649811b1a15324e247848d0f5a353c6e440bf9a4635cc6778db9091e009403d8269017d323e2f986d31a6d123e0389279091d2f5e02180651a2a37a46708de1086e49e43d790d7119e37624d5d0d10ec5223e35580b8910f1cc419b484588ee467a400c02524f201ec05fc0bf0f591fde8f88886817302e47498e628f7b0dbc1ae815302b202b4058803f04b107d60ab8159034a01ac0104121863a3e7a05cc1210172) (ReplayFast.packedGroup 6 0x5da206c5af227a1dd2091c3bd02450ff629a8533074e1c5c944877486cb0da41ac81b504b10cae1468291010641aa18ac37d1dc50c4e2b8816284fb0f1c88f426f8c1625720fac31506960c4a076c04b2131034e02d912681a3055c0ac827c8183142c39c409980ae2142040c3fd03a500960128081013232e205cce431c4e109472c40998172172c04c840d0085026603980811bca020404c804306ca01741b780590516034c060805f0a9e155402d851b02aa034490e8d6504d2342a069c05f0a9e155402d851b02aa2a6c2088a5c81830264021805f0a9e1554040805b0a3602e435480c1040e034a060c36500ba0dbc02c828b00be37746d580c10929034e021805f00b20d9402e836f05164bf429e8a9315362a5c20180ec8133172c20680b881030204069805f08821ab2040c0d307e2009405c8153013202042118439087e32d465e8cad0bea09bc0fa8023007a00fc64b8c9d0b923324305832b113614243208cc50c2e19448c686d319990cae86b911d22be125c2308233016109be656843f197a32942118ca10c3612141948c9511320194067826f0c66260487582630a1a074c02a8c9884df019442f408184de009405c80d3010232f47d6910081030264040840c84df009404c80d3017209bc65e832b010232547d68cb5194a0fc41b7836503ea328414582690d5233142468c0684df009404c8cad01a618fc13785f5000a103c44d85090c82331430b8f8d0a163332137c02501320fc405c81f504dd034e7d680d3004a11dc31180991bf232b42fa8cb10c3216ec65a91fd113622648b384e3081f447486b85f5004600f401f90e7192e103c64e44e3804a026405c84e3008a464c2458c9500c609be137821289c7151c24584e31929034e23b80d30d59151e0ab815913ee27e401040d39f5a188c23b836f06ca055402e80590516151c71f8d1f13e2034a2a3c4770c463eb439e805d00b2153c2ac80b90a8e15543a78d231a2210ac42486ab22451d3e23b86231f5a0d9402e836f00b20a2c0aa80d3084e10ac710473d80b237746f08d15085645d2311cfad0b76391c0128cbd1bd211dc1b783651cbe1ab402e80590c461efc145898316951ab691080428c47017402c8dc1117e34aa2e5c005006e010a2e4c3df05a6491a23bc4230b76009405c84770b9232946588cbd1942015c2e586ad195a22f466245cb8b9216ec22445c98b9201cc02145c98b9202e223bc0b908ee017402185c9806e103223bc4230b76009405c8153013232c465e8619089211dc2068cad016200fc1948233193a226c88e84968b771ae405c453d86de0d7453a820704ad125e01a860322c512566ee80571be2055402c805b1a2a20046b4849904ea1fd48b08b70881b054c0ac80ab07f31a0c056402581721ae4012432b80ca138a137c15302b2125a0a6c063233504e600a91968183187c3138dc8817f122498240b381ea03cc5224081800a4452012c06f004a0204059842f086a44043e08e1b092a001401e92f68167020401280b91c5610cc72f88451ce210a47238005007a355c0a181391aed02060408de91c5600ac0608dc10166391c05f8627009601c413791510f5902fe04080c11b82012c0128e2b005601bc05c80bf00e2366c3d7860d04aa071c86b821705d20bac6ab83df1d0902ce04080c11b82012c0128de91c5600ac05c815302b205340028065017e34ac0388d9b0f5e1eb412a90d7019e02cc8fa8461228105361f88081004a055c0ac814d1b3609f60d1803f0041053601280c1010237040258e2b005601c43d7911d21ae180c05f90e7036200f407a8d5681830204012815501820fc40fa814d1c12012498b414d8102009471580c107e207d401f8d9b0c0600f46ab806b005601c43d790d7223a172487340c18172054c0ac8e470182366c12a803f015503060268e2b017e00f46ab8603009a00ac05c815500e21ebc3d68e0921ae44748b390e707be06c42678e85059a182c38486d31d0e188c98b40bf9c56180c015815302b201c413e87af0466435c90980b28103009403780b901020fc405f814d0102009419583f90182100466b8e2087f30094040832b07e20fe40fa803d0b750fe6012814d065603046d890c5009601c46ec92fd0819030605c80c1000a467a195c14d0102009405c83f9065600140228065108a378439e8db886570fe40a680b906561ab46dc804b0a7a172c862873d9a4647c444445cb8d5a02e229ec0b90d5a3782195c3f90bea0534012806f0656378424a803f0425125642280b88657431497e832b008e01c4206c7ad239e033c44e909917ad0cae688832b009610321fcc02501020fc40fa803f007a17d40a680b90e7a0fe46a985090d5a356a1fcc081004a17d40a683f90f5e435c88e90e700d60fc40fa803f0bea17221fcc3f103ea00f401f85f50e7a18ec0358071008e0fe4981850906550fe60238d6f1a450cae2ac854f0a8e1554457414d810200940a683f9000a00f401f84950a7a0cac98185bb0bea1cf428483291b42356c30b8e9d1c220c748d482630b9620ec41f88090fd60a840d883cb222d172e28483df1d32172c6cb473d800a055444d889d21ae44748e790e700e201242e48d3d175235222e4c40f108d16ee0aa8d4d02863582195c03f007a0fc405c832b1b16353468d85f7008e01c43d791cf223a))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac84050c58d1602dc14750998f921f72849c527098643b2431c12f10c542362ca91b6838b071417c50739ae61dda7bec1a7034a0a3277ecfcb1efa092477e5041a5420ecc2cc9040829b0a440a6828ca0db01648cd506b83b60a3a828c7592409405e26185271feb15e42734e09919a38243a683ab02a241f446689a9060a02dc3f6821b05213f06097812900413eb63d79016860b0eb42cc8651060a05da670c75719c13e862bc912487f702241fd4f9f998201da6a6c581072635326a7c3c70266353a243c71d090d099e13384f89a37132c2ad41018726040468d4f9b86f20f4a7cbc6ff1a4d260e0e489829f2b1f747c6c7c9028d3e2636f80e52135285650a8a170041079e2cc83b320fa23340f34f8785e6183c17b4f4f8fda0af615e85d09b730efc6dc4c05857e30124c0c1051a4e0be416189809d930e1c7714e9d8f92051274cc2110432017487c4e9384620dca745c57f0cfe1db2743c8d70fbe103a742c3cb033107361d383d2839707340e5879c849708741254e818b46061a73ed091106536ae15f8daa9cf3119c3df4e7581e63772738c5a30266061a736c6370e6d399e31c87369cc7044c0a34e5f8b4a427272cc53b103a136a6f6c6291bd9393e85383d08823164c2084e4b844a0a9412c4247848e052a71dc56b1c7533260bf812f02523322723c6430d91390e3e4814a9c7f15ac1bd8e3b81e60582719c05900ba0a2a717c36905be0962715c7190e853846079909a9c1b0e440e08db09b9b0e440e08dcc9adf1c340898d6e9c131a2c9504e038712424a6b6c3b30b3235b49504dff884e3b226dec3b31b7937ee15f832c9983016c6604df982ce2ee26cbc3891b2d37560488dd49abb0e242b88d5c87f30fe412b4df580b604da6f8c6450bd937b6315877c9bd30da412b49f18afa27c26f2c3730aae023a6f0c62b0e6d37761c490930fae4a32063c007018d37661d8925085bb0b741b943d791920f5c2e54dd587ae0c4a6e8c391038204041794dcd806e095a6dec225051642fc05b868b1b7a26a26e4c1e30519371610c821100ba46a26e0c03905f136f683d92a09b7304bc9414db587864252453c67d114d36c605182569b5704cc1984da782320c426d2c0a91af532c62be8cb09b4316648ab4d9d8ada11ac3b14d9b87420f426cbd0931066363e0728cfe912316941e388909b170da417d4d8986fa1d826c2c7310ef936062ca87749afb076c14647798e1a1a2c3bc4d7b836a0acc12d4d778d06096a6abd2af06f21fec6ab4d1b83760bca352c3c50d4a0a3431c8cb49123224468d8cb49aeb16547fa4d73992a23626b7c6511adb41ec0bb41e78ca2079c0bb4d698a8215442414d658352342a6b0c3a721511d9695087651351357e2368ff89abb1d8c85d83129ab71d6411483729a1302a46844d5790560f4a6aad0830ec5354e0ab82c121291ff62b883890ffa0582686c0c51a19353e398833084e71bac1394d4d82024af26a4c06301951ff685d88328fa74abc3fe87d29a8b150c0b74d41896647e269fc25f0d82095a0b6c16d01524aca69ec70305ed34ee07d8101004134de2cb91569a6715e423d4d2f874a20142074d2b8dbe349e1c991b082f341fc0bc4d2387220da416e82569a3f04140cc48919b2a2244031827c9a3747944488067030d345608f814699df0da41ad836f19dd34461b4835b05e9343606180209a170b040104b4b8af22d2c27342799e420ebc13c4d098b0205ba67fc6df05f532963978ca499f70764062828e99ef12ec27e4cf38e3a3e5a118c45908b608c214ac22b052933be85891eb06e533ae41590830629339e1d090a9062933960da821299c30b0c1b94cdd87e2111266cc5d70ba61cea45ec8bd05f5335e2be816e99ab22843f34cd186e642c411485ec999b20148ab4cc9a13a4662662c0170279330602c827c997b113c222805f21d532e6044823085b70b6c1b94cb58b4a0f1c3be4cb1820a05ba654c6a50bd9329639485ec994307bc12d4c9d8452499264cc1670905325e1d090a8992b1ea41e84c919066039436f84ec991f1a84646c64b19170ab43644c07872e02a412e4c05877e0dca5ebc2b3036a0d941794bb9872206d41598f4e9753232c3d483d49697154423d49f187220414054816e932706f410c49838d1609da4c0c1bd0bd922f61b4825e916f0afc8f948af836a0862453c3910552070c452c22504b1223e34d869f0bd922263a6913e813310ac04c485f8c36465242ec37d25c521462af84da846b0dfc11a484988562142242c4310909138e15484e288e3129423848478b264bb2422c59920a120fe1c08fc0903f0e4491f480f8096496a400c03524651fc602891f48fd70fbc40f44c187de130215ec1a105791e560d0879488af0fb422b47c187da203a3a8c3850ea119462cc86508b770eb42dd431387120c4a3dfc03524d11ed62b4928a87bf00cc1ef47b187e22ee23d7d0150e82404a3cdc3b320fa23342cc865102ee1c34089851c8ea315bc975474f8aca1cf61c085af21a64b6a356c1dd00b2084a354c10302dd19461d987748c470e242b887cf210605848ff88328b9715a4079838902c117260eb91b48b7716443d845478b1616ba29ec4e30bda1d5c161909489c7076c34f90be892b046483944778b0e15942d7443f99ea33cc2ad44118f3605da207c5930236) (ReplayFast.packedGroup 6 0x161c2d752958f6a1bcc94a53558762103207bc33d01ed4c8e1bd93549aeb0ec46ba52db87024b6a8ffc2c923fd0d761b780250cbe0d7412e432b9efa0caa455c057115548561d3921497df0eb45f7530f86f64e3a8fec15723f921761d0885c92c30ec44b0526f8b1649bc2d7441f8a1a107a7dfc3a707460e845fd4fafa6b24c8c76ecec108623b72792cfaf1e4a3d141358f269f5f3efc9878faea7330e1c3b053978ac615944ab5395870a058a9c9c35706614e466b09298a6ab0e149aa4d5586fa35525dec75117794e3e7278162a71b2334183538b92a21bac4ab4eb19f9e3ac42148fd6a7131f3c2e553878b1616345395385a1764a629c1c3a5081d41e6311831306d241e29c0d29914f5107e034841ea6ff003c00280aaa6fb18ec2f6537ba6b24d6e760935b1db94de61ca876ca4df49bc44053778b164a3a9bac58b074e45329b9d14907a94d760d1935ca6e3160c3b6536f874e22229b6c5630aca295a9aac38917a132c61c98cb0a303131c8c04f7b8aca158452642c385863dea9a8d36b26a24d529b5cae5258e2ae29b4c435205930160aa8c04a6cf1a04896536582160be29b1c9110952242a9b0c62311054d7e1bd8162a6b34d6481c842920954d760d38258a6b7109c7655359885e10d481153578ac2157c62a41cd86fa07329aacaf109522b929a9c5610abe2ba2980d30114b54d46254934fa58e2aea9a6c64521f1148630585210d114d2e303860905e94d262af92c6a6334c6456553478ac6157c63153458f4e4a3a9a1d0d10ec1209e4138830a6832a2c550829915ad4cfe2b285610abe2d3259ec719167938be1c88e2ea67b1584963533b872a4b243b6440d8b16103290cc5d724314ce61c98d6505ee0bd40d18d3aa66f160423d533582a61e4c8d585830ab54cce6ca8518a64f068c993529f91de0a644755181858246023ecc5d3253d05d62c687d902e94cc638082f4a65f158c2b2856116a13dee37c8f7aa65b158c2b08aee85e313a417884e6a6574b943444cd1872233425acc5630aca157c5ac4d5f9abe402a994c31518154c9e0d2820ea64b1f3c3a85323a086414c2178ed4a6430d841ab82faa63f00e417d42e38b1a1f640bb4179874a05e216dc2e305b5472e3aa82bf23954c760bd80e2a60b4c14531531b8b520662030c06100c637ea98cca95053229fa98bc5630ac22e4298ac37906fa2672989c5630ac231625f3c4bd17cd4c461c981531a1742c468583729f7f09b41348fbea61f09d47f5530d8bbe174c38150a586fa4292984c31506fa42a2983d08325314c1652d829914b94c0e77f82491f01257e4b9895f253225f2980d29914e131f62b185610abe31f295cc58d074a4ae2369c2f70da634f67c38d3ca5fb21942d952fb86f20df454452f98b0e13e2662c00f19894bde1d387d524a144068808834a58705549618186a43f12ec29147b987121f3c84183130f72024490f52f389861e6a934c6df24d14bb60ef82169003109c4004da78756369a975c60f0e09031e02c80c700ed4b8e30681c6a5870c941b94db1836e36c2192c32525854b4601b91a0a363001c8d852c381be426636d82ca902f205c3a24d09872e34220b9c145213205ca354c57d072e028c35452b38b46475a45dc3bd11754abe1bb82d6a5530f2c0cb52a78082095a91dc19d24760742946c37d0ec54a2e8e386d322fd4a0e264855a8db318dc36c52818e1a1d0a84dc0f52135369e3ee88191b4d49e610e837f0f6d49de3418c069b4f0aec6d3526d8bbe4772934c0e505ad3a1e1d98e8724a1482e003920aa4cf028c0b74d6f877a075c1d985990b9235bc197424d8ff61edc168824ca4b714e43b1525985760e846cd92df061d491e1cc8372a47f06e412d5235837208426f8c6491be148ce045845ea45b005c00880caa45715e4277521f8cbe096a90ec6d70e09485e01e8108a23f0ecc88f5213858e0cba902c2a503ae0ef46de5201854a075c1de90bea0e70e9c83951ff899a1b728fec75705920dca8fdc017001202b23b2d07d119a1d928fcc6f30ad203d47bc51f786ee47928face4f107d47ce0d181a5042147c60db80a704b547be0658186a3d7465441451e5874e0f428f1c82923a72334928479f84221e7c10b51c78da61cda6c2c3c11b0946de31685eca36300140654e71877e39c28cfc6d325861cda8cbc1d72165462e1de81d705560cf48c587df11ae1944950870d0d164aa28c5c33d05560ecc2cc89a902ee02dc089918982460da42e44f8d9f1a1f421fdc28507f503de15580f68f3f00ec1494261a316462207bc1d704c24aac0bd812281d703ac07b879ea32b41f44d448bba0fa23340f383690ec91f2e3e588bb0e89464e259847ea3171f5c46590aaa31315c441f50b9871215c43e7908321711d961d98764a2ff174c38250b9862642e43b1517d8c0e1c128bac03f007a0bca8b8c379049932a63518ca8a2cb1c64439424f86f2093a8b0d19b00ca0164224515f800a042a8a8c2f700820bd28a0c01b001a02aa89fc599076605da896c3950dfe15ec3b649a9876626a2893c10721d944962bc84830aa213ba3dfc4230f7d447e1e8907f1b41445e2f08631052a0082880c53509f91d7e115809f222508ee11d875ea1831b7c86050fb8c161a2286fc3a120e21c642ca92a6a19b0e9c2ca83d10f4e1152863c28d051e)) (q (ReplayFast.packedGroup 6 0x38f42df80c1067a1e4a02ac04b039e034c0fe8055084610d42178ddb0a92387436c8e3481db39a472085031a49015606987570ea6145c02580d303fa073c31385491b26186c0ea82ff01da098c3d6873f1d3634e402a8e53112e04846bf473f81a607f40e7862700961eb444e91cf0a92186c0ea82ff0e82203c39f47ad8be6123a39fc7570eaa38f485b8e348c4f186c0258ddb0c4a37dc3d9910c8c4b1d5c3a985168c430194065451785d64baa0e7c73f0c42034c1028001197e370c02581fd1bd61d641b883670eaa38b401581cf051634b435386130fed073e0698205000232fc39f86211b86012c28b81cf0fea473c93d925d19f1073e02581cf1d1218940ea82ff1125145e39f862101a608140008cbf1b86012c6bc851719f249ec3d680cf039e480c74441cf8eb21d5c3aa8631216e1a9c17f81ce8a2f034c1028517000232fc1f186271af1073e13181ce8e7f18840698205000232fc6e1804b03fa1cfc6f5480f8056419a28bc62101a608140008cbf1b86012c0fe8deb0a2e1cfe74185490fea473c038802b1c59145e06981fd040a000473086211b861cfc28b80650c66140c875844f0a521ec61f191aa8a2f08140008e49101e145c3d8480f840a000431887b19d12392465f8e611c5a00ac455473f9b8637ac3ac837106ce1d541458d2d0d4e22fc3198e488c43034c1028001197e370c0fe8deb06e20d9c2118e2d26da10cc7308e730db20a34741826b1b8618841f483670eaa0db489a87b11af20cdc744830b17f62fcc387868d247617ec35f8e7e8db31d641b883670eaa18cc281828b0d4d189e0a18e731ab217048f345178eae1d5439a873709e60bfc28b46098e32275a28bc8d523210806287873483a70fc436c40d39bfa36bc0698e0103a6382c2fa8001195610a4313802b03ff012c93a41d3800232ac0698e010852068c10086090c8a375c6d7875906e21d5c1b385ed0d5e0a34709826b0c96269a069c7590eae068c1f880d31c1618248db40d39b5e07fc0008cab0a2e385c312836d06ce0cbc1f884350e7e18cc70983290096226406781d3101e098c069473f8eb21d5c0d185ed037a277228bc7570eaa145c31b873483ff00043ab83670eaa0db419681ff040232ac6d78e0b1ad6186c44a8e1713ca37f419481211c0218dc39f850b1c0d048630d804b024222624f2c4351bf922560008cab1ad607fc1008e0b112a1d0470a92f50286352a4eec7570ea61d049758e14912b0acc0ff462988da45a2255c42f086a38720ffc36d06ce0cb4000854d0aa6085c19a84ab0c5218b42918e1706e20d9c146836d065a375c6d78d6b1c02384c18584f703fd12ae0d1836d06ce0cb400082170c120cd43ac87570bda085c2a6855307e2148c1b68367065a192c25589dd112a333c72a84291c7922563aa8895061635aa4eecca31b6e10a46d9489593ca1c5c4ee44ab8a9a154c1f8852306da0d9c196875513ae27f450487231c2d0cd63ab87551bc1015e71484311cb9014e27287028003014c000820300ae38042138dfc83ff09ac5fb41d183a210ac2188e1c83a339042138e2280af000402f8423247901563ac8755278100060008053840e080c7054001a77e033c10181ff0eb21d546eb800100ae186c6b5805523aa074c2a48e131c2e098c9de400183da080c255889b21ae0004309861b00a64ee2000c1ff04064efc6eb80cf0002015c6c981d303aa098c17f820301a7225c68c405783da080c6d7405386da0d9c0f6820300a60cbc1f8803b0eb21d5c2a28553034617b46d9860f037a373c1ef8d4301a6036c28691da80a70cd46df400183da07fc10193bf1bae033c3ab87552786000431b83350a2e1cfc17f8dbf1b26074413188951a5100069e181ed03fe080c9df8dd7019e1d643aa800100ae4f140298d1304d64ef47284d1383a20bfc44b405386e21d5c1b3875504c60a340e8863105fe1cfc2878e44800307b4101800103fe12ac44d90d706e20d9c9e3828d1b66324c6d98db700a6344c02d8757034605ec8cd80c919be006c447846d0c1a371a9e3cdb700a6446c68953c59b26015c69053c3a7860db41b381ed04060cbc44953c383da07fc10193bf1bae033c6d78d931a314f0631986a6a77f226410181ed040e12ac70553bd8c621a9a255cdaf095637f29ddc3291bf94ee630c861b1b6d4db67248e2d085232fa2f9c5f50be638e2134c05104d2020277dc2431df54bfe121849725fe0a8a040c61b01013e360798f8d1c7548961d3856326d946463139190914711b401888a324493d6e1698f5aa76f1dd446893b58f9e380a9d9d0b5251d4ec62b984e6a75b15442a184e6a757166c90d515f8022457a1d5c11907560b8a9cfc57702dd42162b98525210922f61c881b5117947ae8f583d4a6db0df42a3912d992a222a26bc8b51b11118e375856d0e9612f42c391451102220c40e908309ae1d843ae834708c6208a7bdd36d1ef619fc2b293ab14924eb452c939f0abe29449b6912d148a4ebe1bb93a2a7534ea41e853ad8efe4db29d5c78d26d94ea697e8830a74f0f2c98d53a58c5a10629d1c5b3274345248f2539fa6da3dec33f85650abe294446f88e326da3dec299912d148a293c2538a4b0b6a294c3bf878d14b2292438b8377268b4d148f246758cea4992342c6850df61db29cec3b324a14e6e1bb83d0a71f) (q (ReplayFast.packedGroup 6 0x1f604d84a107ae16cc44187cf210601f21ebc003084612e20d0c015001a01da0cfc19f03421eda04dc4a1125e10242d9402d85524922001c003005a026c3e5402d8b8616f4006815b0036242c36c80ad0e3612742058911005a11b41eb882e893b026c48f440b87e60fd421f85b71e210f9e1f884b70c96111204dc90b013614ac39f409b800624ba018c38b057e0ce431140038e3616cc0188003005a220c3e790830f6201f67018313106620bc07280910dbe197c892891e806300b4018888300671f3c841831308da20ba018c71b0b65000e38d85b311b600b438d890b07ce2204441885310da1f3c84187b11c060c4c419882f142200cc01885ff0fea20dc41d852711421eec3708a1301ce161c5068003013601ec03e866d093910269c48882805b1c6c44a892f13ae024445f871b0eb617641f985e913ba00b450691590e061f1c511402d8e36225449788bf012227741f8902112160e242b883e70b1216c444187cf2106380c419882f1dc620d4072802d0dbe17e4370865f08fe236c50889c10fea149c50980e70812102c45e89950126198c3ce49dd8e36225449785b3012e02442b888830f9e420c7018833105e20d407286df0cbe23b445e88f8917f22fc38d8895125e275e18988d58f9e220c2d948bf8e36225449786bf12160e242b880910966244436389190b1216c44408883119a1f3c8418e0310663b8c07286df123e13b42938927117e21dc47648bfa10615c441a88f902b649244788dd912761e1c0cc48958b8a388c71087f68f8f1bac81a46d989621b6238dc90b1cea247c3e3871b0a5624ba3e5ce7514611c6e3e385710e36129440788830f96149c73a8a228e371f1c2b888bf110639d444a40038126198c0018797023a102c38d8500917f12843e783130122420c41788978cbe11fc48848958b5e1f2c2c4852714451f2e44a85ae8f8f1f1c2f4875b0bb21cfc38184a10db2247c48886eb0fde38e471b87f68f8f12841f884450f96225c45987c70c7e111c0378e75146222fc072814a917f13b4455c6df0e8d1b662ba86d8912f12843e790830fea203c189882f0122197c23f8a11142e1ec47148e270fef16e42de909c8f9712843e587f711061f3c84187f5101e0c4c41780910cbe11fc2e58a108f9712841f884450c7e111c1fa8585112a4b9c28c81130e1a01bc3e58148912b16242c38a24901f0e243e790831b3a0c4a3fbc5710b5d1fd63e790831922380a3f7c46908ce35723d9d0bb105d1ec63e790831c061354419473f87ea15cc39f84e90f5b1b7c07287fc8e7f0fd49d846d987e64b3423e865f0cd302446ae46298966337206bc48901ad180601b844e86333fbc27b8f6c862f0c6418b4047808e10dc038414188d20502018c5fb00610a7e122829e89a3180412084d124a5035e21280d71cf1189e01a90e68c4b104c28c4619871242a441745f38b861ec22e6c48b091234d20ffc61b03fd171e2468d208b831d0473781fd1cb912ae31a86a6887711a45064031806218a21efc7570eaa18e418e8736863f38f403c846d1a0d0ba6174842d0852388a174ccb7084a32ba0e7c4ab1966109c65740d5a2f232dc2178e4080ab38a472284251cb9000602a8001084647642e64001839e01540f58e0100aa18ec06a8001063e07ac1ef8e05087601540f782e8887701ac6b580490f6614247098d051c0d0f7e7028ef91c0d035602a81eb1bf900060e7805503d6068c000860f0875000618f805503d607bc00081a307be17042e6841d0bde03542f986411136435c2e38dfc8be738b46bc802b08ce01248c240d580d618ec06a84a10c7601ac7a945cd839e01540f58e008b8f00ac8e845c180aa07ac2e0860d1c1d17060e7805503d6068c21dce01083b1d643ab83f126f90f7e18f81cf00aa07ac0f481ef00021d643ab81a30c260f7c20e8e491cfe0fc430685ec883b01540f781e903d6073c18f86130002068c1ef87590eae1854707860d0bda0fc43558e5087bf155c25085450cbe11ec30987590eae37f423383df132617b41f8844913e90f7e2ab84a10a8a197c23d85c70b9a00ac2339169107622843348e150dd61bb42a287550aa630ac6128c230e2a139c29380d31c2d0c7e02a81eb000232aa0e7c05503d60004655805503de073c174c1eb1c15073e2178619009a01540f5841d1bf9048628780d38eae1d5431c873480ab000406981cf00aa328c6d9843505d24ee4194889b21ae01540e78001194636cc21a80d30c4a373c2a484cf113a473c09042e99b7e18946e781fd0e82374a0fec7570eaa1702090c02b07be350c02082e9021e036c21d8d6681831d5c3aa8e6c80ab048444c80cf0002034c0fe8055194e073c3128ccb0e82333c65d80c105fe0c7c8e28c9a81831d5c3aa80c1216e32cc9228cc68243000402a8caf000201540e7861b0242332c65d87570eaa1d046678329084e32cc2e0c6370a161cd2090c62501a501560698625039e01540678899024210bc3d6412180aa033c44c81cf0242186c7148435065115262fa8435240d0486069862500aa033c44c81cf0be6048424784370a2f10d4711412181a6189402a80cf11321fd48e787ef21ae012c0e787590ea6048421184391c3a49ec42f802b192633b472684610c1a095434441218be6048421a9207099e170429841218ea61d5470e8e390e82) (ReplayFast.packedGroup 6 0x25f62c589698ac60e1c4b2c7a30ec510ee00183f10ea6007c49785e70bb2003400d8689015e057c7268e8d1c62399467e84890875057e006801b015e00043a9895b12ca049c711815f19e12596252891092c3000409382431bc5256e5148a0d0cce26624a6c3711429250621584371d79171e00183f11ca2171c7204889a16a4a6241bc35f06e21f1e00082568f670e9c987400380060f9e497801f8b860f9a001c7c700061a2c50c8c231222256c48240038b524c2c6118a190b161f1c092868b0d6e1aac3c68bf7111216c41a183b307620eb44408883119a420c001801f031225fc3d9897d12d220d484b8964803f2fdc2d4800d003602b48648837003e1d8c4a686671279000e2c58961136a062400189408f672fdc3d94961a54225843bb47b38f6616c2611c7c7143928fe087816e80a7014c1794a3583120322511d0091ff2109c7ff4a19824a24ea4cfc5891459256e2b0936e91d30eb444448d591aa4b6a41bcbf7143228fc4ab899f0b16288a3e3c3f30f8e1ad435593368f8f20dc35a87c6906f23a4092868b07e6256c2c586b5146a159444485b10686220c3e7816302c2024423e8579106d28d635a812512b6162c474868b07e6255c2b188890b620d0c44190830ec21d8c32f8d33271528962fa8035249d23a61f984a10f8e23a499b898d926a000c47148e9931a1a0c32f84a10f8e049449d893511d2234484185630ec60e1c47648e98d164a84474498d89421f1c32f8683144a238c0c48a35126a158c4c68762946b28944718189024a2304466893b0d16162c3bb83a7120926361be83871319289625087c70b52007c49a4a23992216aa50bc0ab090528560008258839f073c9b64a13870a09140b1495b947e000c4ad497f97ee06244bb87b30b62257e2c5858d12fd1ece4408883119a420c4af92a10f6628fa4bbc00106e20d7c153825890ff41648218fbb10fe3dda4bac2a707fd25ce1bb8d9a92a3158c1d548ff8b524aa2478c42f1d7d091e71d80f3048d20ee08d82e2824b1dfc092856312690496611883b02a6160450b8755144e16844ba8a230036005406488e9074a249c95c82e3017a049447888ff0d42411241dca231846054c5fb8951143225dc4b98a170afa284418a88c910ca20ea4bbca230b1a25dc2be8a110f460c524bbc37d02a61d5484e85a11a5e284a4baca23145225d451283a512ee4e3a4a8cbf712a1276e2118a1492a3254448c499b8b5e25de1be912c92a3308c4a88153142e288c49a8589094a16c4441908307ea0df418a8d89106a1b7c4cd897712ca274608284ee9337162464985b092a3308c2be84a50b12288c0a985b11106222c40890830f52266c4e889511b11274651a89d113630ddc07a86ef252e0f424cdc9b1126a0c5494c899a93631d5449a837d062a366c4ed909707a20e8c4d84c93874a44b2648d3251105309625285b098474e9c5114bfb9ece220a5fbc5630ac22862518d0e91069289e0a985812139288e3c38904943b24442528918942f1d5472f47c78afe1f1a50ac5310171052e0a587c9105a0f424fed38302363e523e5c3f30d061f2a4fac6ed06fa20d47bc88cb0696325213cc21d017a09e2452c681114927061d389c093cb0e6c0b749dd86fa34ba46dc38b11b5275e1ca82f68af70fd437f857b09dd272637590a493830ddc8f191e493431d4c0a9858321392656853816092a31bac37689c891b70afc19c82f6917f0df46cd48bd857e0ce41da832c912f129443b489591aa1d4241dc5af0b12283241bc00301e628d23fbca35000625423fac3a708191fbe47489191e4223c23e5c5810152120a38dd13d0b550f9e1f3871a8f8f0fcc95647bb854e43223d9ca1d253226823d8c0011b3e39fc7468cfd24fe37ba39fc5c508891c6e05c890a86330c647ec46d98b36146a1ffc3b722ed0f5e23083fe82bf09240af40b987ae02e22ffc2411e2d057e236899481730fc40af93590d8602e22fcc189026d12a643384d882bf02e4361815e85d316842ad415f87e24d6a05cc3f101723b0476584251da902e61f880b9085a10cc81140b987e240b403ec429208500ce07983f31c76057c1c2809121aa267a001c003003e170c1f880330fee171405c403387e2171402a401f80060fc400f803308661fbc212843107ae3b3435786c50d723b447578ecf0bf601f475580350486458c66a866c80fb0fc42198431084a3b341028eb48067007c03e8033125d0a7e21a8dfe806716cc44187cf210600cc189882f0122225a00fc07d0006108c1f8801f2042068475f804d085e40bc35786c50d7240cc7e79031125e16cc44187cf0626024414f82451f6e3284476401f8006108c1f882e9003e409421b81a11d79007e1f882e92046386c70e807d000615c400f86af1d7a1b1435c90290bf2024418987cf110624bc25384a88bf30fc48138fcd1e1611fc235824525e226546508fb485d3000c215842d08460ba40d08ec285d3000c03e85f9085a15c435786b9003e0ba46568ec7091217fc04883130f9e220c51384a9884612a42d78585213a28342bc85308bff3b1423f8ea108d6283200fc4230d720054910847f003e28342548a26803f007c00a800d0036128c2538a148bf310b41eb8ec080fb01f449745b7872206d46c590a2893b1ecc701440b857e0e4494343d78846068204dd3850ea1)))) (q (q (ReplayFast.packedGroup 6 0x10dc01481ff0a0e1f2c6d9405786e20a5c1af800100ae095c6c685f7006e1aac71a81f71b6602648aa8e1c80af03b46578057052e0dc41b386ab03ee38d46d9828d04d62e9a076c0011b1a10dc01488790d56447471a889b0c2a1fe203cc297041600041b8855706be15143a9875504b211ec03c8e231b1a38b4718819b0bfa090c0fe8bd917b62f544c7866108d633a40768213195e0f7c0148e3d10f2185c387846481db07dc07641fd9c5a015e2f9805681db47346d982691a3901e610580790a8a155c23d800106e20a5c1af825908da03b430b861b03fa19b42338bd5048636a41ef8d828cdb39bc1ef8dba83fb10c40e8805703fa39ba236c20b065317cc73940ed8bf615142ab847b00020dc414b835f04b20ca42138431086a049c4b08cb7006a21e43f187e7019e2284076846d19e2473469287f103ee36ea076c29712c219b40fb80ed0fe236ea194c0010652049c2338ad8865317ec01a8243246101e600087531cca367c73f80350c0610c43f780790652226c86b911d0c4e06c426782cd0e0d01e630b861b00f20f7c6e347ef800639fc00087590eae184474787ef0c26186c2f681a51b8d1fbe0008d9f0c0600d4194889b21ae447431386ef0361082e0fc820a8f97476470e479d848a336a105c6af0be6083435c820b1cf600046cc8dbf19761e7473b420b8416379a3cec24325e1035e6d68de31bde37cc06b8dda8e6b1d5c3aa862b0e691bce01a90d7223a189c37981b08e372f6c38c8bbe8d77017c91042018eae0d9c3aa836d065e0cb4315820080a700043ab835f0ea60db4303805322f918a6261852509cd187e001825d04b2020c87941658712025c0b2460986d20d6c17945678482159a2f4c8c5024d179e001860d12b9034600180d1008517866ba907b1e4117660cd8603006a1e721fac37b1b350f9e38b928e867b0afc0f3400380060f9a092c5a90f25000e001890507ea16a400188e3024a24ec912893513420cf449385a3032d0cf69128935074e1c5c4e0840d11f2157c19e891e8b4f15942a3857ba292006a1fac5a9000643d219ec1050af5007e869854680370dec8f24015876a0cf2006c3b7054e42fa001c78d131a1e341fa801f125e049400687cb0312257c2d3888120fa00340018015003603248a387ee8b4f28742d843f5801a007c4978bf70f964e5a019c71b060d003600688e3003e24bc1fa85650066220c3e792db11f223b41c281611c7603942bd891e8067007c49780330b0b12842d943f5801a26321f9d2fd11910cf619c9262801b1e3400f892f001a00cc25089db0b66220c841833d096623b449a838725323b8c508433d9322280c76489fa81731bac9cc400d867a1e340a980b90afa4274006801b015e0624658801f125e00cc09285d90bd20fd425c85a70a4e1c14273433d8066128400f892f0f1a16cc441908311da0cf449a43f1820a1c1219ec57d07e60fd42b1838727321d8c36f865f193213ba0e7c563273106861f283e30431057e89e91448067073c0af801f125e0fcc0d0847d08fe45642ae85810afe197c09283f10fee16bc44187cf21060cf401989568343007c497815f0f1a0fcc006801b01564cdc32f80b9144e16140d045cd870a38ea1f8c58b133d0cf63b1882f070e24f20e7c1cf1216007c497812502be1e3400683f3003602ac23e847f0af2197c49d893511c6246448f858b105e129c8689144839f057c05c8a270b0a0fcc99b865f0f1a007c49781a191da25a449a415f803e24bc0d093630b9a073c81883f1208e057c0d085e10bd2179c106833d1db21e1c39b84291412182403c45e78b9a402c0e7c6b902bf179c2ec815f0b9a06841f890472062073c82d45cd8f1a24422e3c64b0891068615b864b03410c5e14083168343000c2f385d90d92057e3c686888173179c2ec8753034202e43448e77003e24bc2e3815f0173000c00f892f0b8e068405c83670a8a0fcc23d861f0eaa28243a989f91406158c32f8991070e1d8c46088cd1aea269c15783710b9a0a4230fc64b0c51171e0d080b91216171c36181a10ea6179c2ec86290d121aec488897e8b8f1b0c0d080b90ea61afc36385c70c3e242c3148911922224d433388ec887700046cc41cf884e242a0d0c1cf002a006c4ad843b0d860f8c4c2844303412616000821892ff38c41f88e4d0006005400d8e7f084e1ec44adc2af01951aee006801b015d073e3a981cf0bce1764344843b00020f2c2e386c70c3e256c35d84991a1e347497f8d168d7700040018e351b464bfc6f9461f80060dc41b382911d1a34c46f7849904da26b22e3c3f10c3d073e1f8843b039e171c30fce4d0d8e0fc40008d911a42000c728837106ce0a446ef824304da26120e7c43b039e0fd400183f30a9a1514891861f1a3a11840008d0f0d8634b42138a24839f0fcc1f8843b0a8a00542e384830d7612cc4fc86c32442073a35dc3f30a8a171c241843b0006126471a80150966242c2149221198d171e1f8843b0d7612cc0d081cf121510ee2a287530eaa007c497800307e20fcc21d847b0cbe171c7348e4112fe349424c8a2d145226642c58563070e26ac2d5497f887617362a283f308fa005400d85cc8b8f15141f9843b08fa005400d897f0b8e173651a91408b8f000c2e685c692ff1d4c2a283f3087611ec32f8755003e24bc5168a291332) (ReplayFast.packedGroup 6 0x410a8029006a015431f800104220164025835f0a8a48bc05fc0bf244205ba02ac0cf006a18fc01480010432017406780d501da00a401a804b0aae15341b385450aa6015491085c3245e442403b8193000e47ba02ac19b024201748ec805501af05ec063405580aa375c70980012776226c06b911d1b221da49108cec81af000444d8899223a459c7c88d0f0ed2488466940cf819e012a06ac03523b2035c0f986c701a9035e01a804b0aae15140a0805d01ae16fc35f9221090612e20cdc7590eaa12aa0a0c029006a18fc4c240ed805200d4025863f0002033c10c80350096476406780ed01ae01742e192210a62000c1b8835f0002095c02e81a50eb2155c3ab85450eaa154c91781db03ae17b439b847d09de182c024871b063e2f52076c05d06e2155c3ab854d06ce15143aa85530b7e1ad41489221245e14bc0ed81d722121cdc0c9817b0a45035e8ec81d0819f170c1f291aa817f170c28240818ad24a5202ac6170c2a3a7a023c5450ea6154c2748706806b00d43628035008e0152038c003264e37c202ac0290c92000c00087590eae4c9c2f6862f041d012600080491b0e338c1248dee808f00d40fd804680a72e441c38b62808f1abc05f85c500e200a4029808106da0d9c1978735025a04cc756862b00b60dc40238755051a446c067805512da28144d285e113ed033e00183710aae023c1af800104ae00a43ac87570a9a15143a9836d0aa600842f680390c0a4d2c88480550876033c0248bb517b2098458c40bf800601c4014805301020db41b3832f1d5a18ac386875906e21d5c35786c3051a015405f86490bd9033e06b8dde817f1d4c3aa89ff140a28044d2856326a9020602d854d0aa60cd49358519027a002403b405380b600041af85450ea61d541b685530b86014c3c9853105ea13bc01c81fb01b61c2c10085f880e300a42a6836706da154c02591e903f60cb419a92110a45012e0148e06808f0d9c1b6803703f601dc02f805b065a381c2a691e90b860cd496a40359c1600a601483e30b8a46aa014c001008e11b401485f70be207f46c3402981da00d405f846d009601c417f80010102123c44d8899223a459c1f180cf005236a2067c0010eaa030439c84f323223644014c029103502062368035017e01c430d92290282033c236803500e2186c0ce8081241d050605f804b0eaa1c6450340cf8e26012a04cd16f079d02060238035041602fc025807106060c2404080010e921d4c3aa871918ea084c1f08c5106fa0f3c414882b210602641598bda8133087c331925b0fd9012e076846d017e011c01a80990002033c6d18dcb0c36012c0a040cf81da11b405f8047000218540f8804b03aa066c0678d871132217c0fec6c11b3d07c601a8070833718540a0c1d5019e22643fc40ed810211b405f8047006a00046538cb71946327c30d87f91136435c3608cc31cf232ba040c46d017e011c01a809901da08240008dad1b0e37cc68b85f704ea014404040ed841201640008dad1bc6361c30d87f900ee226c01b90d71bb6233c67140bf8416011c0768deb0be602fa076c04701da08240a08437086232ba0a0c517196d03b66f184311bb502fe7398209197610dc72e4035808e00d404cc6b70be6379a01ac20b008e07c401a404da60e20aa01acdeb1bc637cc01a8ddf0002361c2fb81f71092013465340359be637ac30a8de30132069420e81f7194e376c0008d870ff2226c88e90d70bee1d4c01a924f08ce37bc2a481b10c16133c6378df6813302648ec820901aa398465f842d1c9102668ec8deb1bc610ac6ef40798ae24c3a038c5f31b7d015e3ac87550c6a0a243534049800201243ce8d9e8093090c1208cfc808f082c194807900021d643a98047024e388c01a86030d5639a430a804900ae1424512889b08c2435c88e86890c4e06c430584cf18de39aa02bc001024e1aac73480491c46074421a8cb700be015c3b4922119e1015e00081270c0600d43ac87570ea61fa441e85c11cd6182c3818689099e0f5a024c001024e388c01a829706e20d7c119825710f2447444d850903a210d435d8cb6808f01e402b80470d5610c40248071006e07dc03b8dcb00b2121469a4049809200042f98d988093185421885f5052e1d641b883670ea6050451287f908c2226c44c911d092e08cc344860b0092482414880991a7209b45494099806a44740d890d70c4e066c1f487530eaa1bcc3738c7518da1a343cb40498bea00d488e81b121ae189c3778d02808f01e402b84310bea011c3558049005607fc0388615017e173c67691d919bd01c60008da302823402024c049198d011e03c80570862011c02486ab198d01260008c9f006a17d43ac87530c2a1424512889b08c2435c88e8627092e06c411986890c161bbc6654047841601e402b8099086200042ab854d0a8a154c01580470d56368c28480bf113a43f48e7863b00e210ec024841f1ac5011e10580990006141c01581a5086217d435580ed0a12226c44e90d7223a473c31381b1008e01c407a804923b234846b88d51010600f484340eda3b2394204cc2970002084a02bc0011b1a17dc02b824119d202646d980ed195e10dc01481fe81db36cc0008d8d0bee00dc076826910823472076c03722aa074204cc09903ee32ba04cc0011b1a141c3e54057800236342fb8057195e)) (q (ReplayFast.packedGroup 6 0x2122180ce3f146d08e64d490c52541010e11c883d07ba010c480830106760b9c47d846d11be06440cc8849120a24dc498801b0dfe20ac313891a88db20f4180833b11f623ac1ee890104721b7c2368931117e20a4415907d21064e64299856322ae230c472446d87ba240441e8301067623ec1d0823905ce23ac1bc80430e3622641e68829119a11b44618849091f0c1c49b446d91f6004c00e819711ca04dc44d430187ba08e441e83010bb617ac38283410e360f041de83bf126e23bc47285e112290c0611c883d07ba010c2ed81a70bd606a40c8870506821d4c1df876b06e508e641e83dd0016007400c88c5091e055423688c31216229449580ab11be23d4078834102120efc11c83a7126e1fa44244239829e23ac00581a7003a068c11c929f0e92245434586a1126e423400d4239879a3ba47a88d471eb220a411c83009217123c23688c3118a20f419d83dd033223ec482878b1261241645f8829119a1e1448a8e95126d230e0c5892a88db123c0aa883d08da242c19d83951092241446188fb126e4d2448d490b907a0f741a0846d0b52123c1ee83bf0e360662451c88311161f3c3d483d10746228c4d14887877e06940d48133110d11b6462848f02aa20f41ee81a5035224144988563244a24dc42483c707260d0447a883508da23243868865066e4e3c0998922920b0f7498d448f891e2392471c6a10519123e46283dd11c6123c482890b032d24662c689118ac616ba485c8a5121634bc491490b8afa18a2482c00b003a043c48288f512361bbc07a85c31ec924161ee8196891f238c46283a5107a06a40d1833b07260bec46180e5120a242c4888119091e28bc4a88a32891f0e949848a390b1a123a488c9d926122782485c90b1316277c4ec83790b1a324c20e490b8efe06bc51d8a370abe0eaa482c3a511f6246c08c9309091e24c42cc88f98f0224da476c0e52109238e1ee8190918b0f7448048c38352068c08282fa914b0ddc1bc898691474b6c49f489da29616244e1489b8232170c7b64899a53e0f0c3c58196911f1d0c92f83d490ff0e4c9cf485f8ac64292424c755078e42c23f4c78107391f2e3e587e9138920f699391f30016004c32580769037160c4f243dd87b60f72402c6ed12c51fe637689bc8e6b12cc23d43dd87ba00a41f187348fef1c644f043dd87ba069c0d4804306e51fc637686eb13891fbe7c28fcb04823c22021c00b002600640a980ab00850fe61c6800b034e068c00c82b507f24d723f4c0f1129d051603781448fc70e9c3cbc7970f691f2e07980f512851ec67b58f928f3b0e048fa479791961ea49cd47698552229239ac64b23e51c6e0a98753073642c22eec5dd07a91c4e4c386ed133905e60bc83d48a930ef4112829102a60e5c1b982c5058e152404e80a300411bce350877c80fb40b443f807d1da90dae0eb913084172c3438c8ac2807b082c1c5836b007a4a1a105c20b076e1c4c37983b704160e2c858803d04aa0be4305867304291c4e1b290948de7089485146e794d21294533454d957a129455d403d844a082c1c583b7007a348c1ae8372807b089401e81b520ed00f61db820b044a00f46a986e684170e2c1b687530eae000417a820b129a182c381838b06da000417983b706e2082c12b917501fe1bca105c79107160db400082f305ea0dc42ab87570a8a0edc2a6816701aa02c4148828b04161ad423d454d87160db400082f305ea1d5c3a9854d0072041c381934b043115361db838b06da0004179802908460bd43ab854d0ea61c4c07d80ff01b6064c38181870bde4d2c305821105121c6a389c3b707160db400082f506e21d5c3a987350e0632c40c987130e930a447be826a8e6b0edc1c5836d00020bcc17a83710aae176c9a58701021606244c28e330042023c10882890052108c1b6800105e60bd43ab87530326041438185ef2696182c38dc6c90f62264c2218de719ea38a44518e7a8e2700043ac8757019e1abc10846f380020dc44a682570dcf1aac10f4675801e0014056466d900a05da330c687180d18d63a585691041189e3e78e3e8c3708b433a41e583ca0a5c14745fda6e616ca2fcd07f1e4117d614c88c28be7181c86e45f18b0e10722f6c4cb025614722f3c72d0e4e01522eed1490b5d173e1d392510f4e006a2e0c37d24e516d61cd858302064af226dc86709b51526112828b215e179c12b453d86f6265400d451781ca4ed2284c3a70a0b0ddc2b891f4891f0e94242cf9502ed11f61bd8e4f1c7511b637684d688cb18ac36d80548877116c065441f80ca441a20ec55f0b5d106e052847c87c30df467343df8b36106a1ebc653010e117a001c00326710cd60018cd08657000c99d43298006359218fc0031a150c2600193108607000c69d427580063f02137c003195109b6001898084d7000c6864269800633ba124c0031949087e001832a842b000c29e420b800609ba100c003252507fe001888e83fb000c96b41f380064b2a0f8c0030b69074600192e88337000c9644141800643c2090c0032331033e001918c817f000c8a94055800617b2010c0030041012e88285dd08bd00d62b1858b081a16bc1a193428053015402580350c7e00a4000835f0a9a0d9c2a280cf042a08442e183e5032e061c02d8f99017d03b62b1858b12c9035601e924a819f00d431f80550052) (q (ReplayFast.packedGroup 6 0x4c0c280430016069c0d481a3003241dc1c890a30cbe1a0c180833b0bf20bec36f80ad03161e142ed83d5113a20a441588cd210645b445245db867e25ac2ed89ec8bf3061402181a3034e41dc34190a300321af2180c1a7030a010c85180190d7a0c02009c185008608cc00945eb876242222f1c5f9225d172e04b87d30ea1123e03d87ca830b0ab42e582b51202178c3aa85cb030a0a5c2f58153072e0f74858839f12620df41e9882920fa123a2f5c5cb056a061440245e3926e172c15a85e31201097e054868304bd178e0c28297126223bc8978829119a35d448a45cb87ca172c0c282971262240447288ef225e20a483e85ea8b97172c1f289008b97172c0c2892b031600722e5c18512620a5c0c285cb262a1b042b185a911d623bc48a83a30b1217048a686672252241c48645cba62a002c00c80ab02d60f742e583d31052233447789151aea24da247c8c311c90f661be8ceb07a5097e0d381a3072e097a0c2c71b07b2240414b83d5105241f4466848f030a23942f183bd118723bc2f5cf211229178e38d83d9052e24041ea8829119a123c0c288e5125641f447d8da111f10616495839f0bc617ac46183bf02fa06141e388df126e1cdc1bd847d25ee246c49189438986149428e448f8b52065c1df83c7091e23ea38dc2b70e361e2c0cc4907a326241a49fc1b91c95205e38b881724a10c9e10b803b04210c86193832106e524f616292a292770aa485748b58ac61bb445a8834926b0e6c9b8492f8012001409e49279eba050c75c491f82e223fa482c37724b11f5e14c87d68e6b15e439a441b8b02106a2b7c3771a5d05962b7816487cf162c1f348f582aa36d214fc431053d11960d4846487bf14941ef45ed8b4617b2379c3c50de518a62b986288d0b15fc34248e38c0e46e2134c36304d10f5e23a83d68cef0d7c4a6424d8cee32720e5c37f049906760ce81ca842b229c10a48c58c72445a451c36f199105b60a9816c8faf0e8c6ab42db80020b6a134c37104d11bc60b891e087ff129c2d943bb858e1b721cec22524ed0b9689685ae80f30e64378401391d6069c0d4829700260e349ae865f004a01e41ed889a80f30e3414b935d00f20e7414b865f004a0b940c7892b0cbe24c447a8937070603b21cec079052e069c0d1838d04ae02a400c86bd07c60c02172c1a703521d541dd837280f324c414b81a703460e3412b809126ba197c6ae88de8027004c47581a703460a5c1ce935d04b641dc1cc839701220b9403c89e907fe252203cc2e501221f5c1d188df00f224c23ebc8df13660ffe2b883130fae232c41a439d802623ac48083ff073e197c340868312620e74486489b8ea6491a1ffc65f0d021a0c4868297004a069c0d483ff06e60e5c40243ff8eaa172c498839d86fa15b49704013873a23ac0d381a3052e004c0ad889b07f227a41ff87d7119620bc32f907704c226ea1ffc571034e068c189883f012242844dd401391d606940d3801303460a5c451838d07fe095c8cd818907f1228e1ce88eb034a069c0098019052e25241cb935d0d560a3c14683c301910e761ce88ea9137068c372439d83461b941ce815b0796201600e8198873b06940d3829711be0e5c9ae839d0d560a321cec2971136237c1cb935d034e068c12b80a9073a197c1de83c3113a20141be8a3d035e278244ec97912de259c45f856d1aaa20aa44dc8df0e360ef41e283c311f624dc0d788e491330f141b94887874e1862402c1a5132e1fc44158a1b147a420c3fbc56d25191fc644c89968f9700bc8ae91628bb70cec2ed47698ade4c3a389c2bb255d1bc6340935c873b06940d3839c8dcb0e643b440f98ad603e429e45db835e27522e5c3a7074626da28bc5630b810b9617289ba873b0f14471432f8de21b942e843018352068c1c882f285cf158c41d42e5803a27344e788df0aca0dec17289b907421c4c44e42e591be00744e689cf05ca0dec1e581a3244a274c44383dd13960e7423b888311460a943dc42e5803a273446f89cf05ca20141d2856506f61c4c8e042e58aca0dec3b588c9119621943d4938f1b36272c4dc82e51232258a172c8870036274a00ec5c30fe2237c1728931003a06940d481a3118a247c1738357065e1cc449b42e783462314173878513c50b9e1bd83a11b36145c313401d92621fc446f85db001600742f5892685cb1fc446f85db001600742f582e50e0a042484287cb05cd0b96172923685cf24bc23e8a3285cb237c3f883010b960e9c00d847d1056420c3fb890505ca0b9c842889a8fef1c343fb8a3302664aca180c8df0fe224c418083a70b971e1449b430186f60f44313882b0dbe1f3c70180e5210a172c1bd83d110561f3c41488cd0f0a287c1808595251d24be1d283a7074225e451e888713c123b636f88ec924f1c1408490850f951c4e2b8829706f6068c1e886270c324c3c41582450f721c4a452ca3d0fee19423f8c785114909fe65a827f04f91f2e3f887cb0ff90dae19d836a8a2f1b7c415851705f1247e0d481a312170bd43d682f2918b0e9c1bd8571118924161d3837b0352068c2b886271b1e14f2462c627218214f2452c8df126e173c491489b92623a4448d4899905241f4466823890930df464b8760907b43449c747978f2e0d2c8fc47e98b1a455a3b5c5631b11189e73e83d088db1c743a143dd82aa) (ReplayFast.packedGroup 6 0x21d4072890302220794254891d122e129c05f890883cb07942ae85b311161ea41d388ee83cb16cc0728883103a0fa41d3888b0f524e6c4e3858b110223343bb868b10a6160c1f583ed144210e424d8d75016e26bc33f861b040207941ea43e987d20fbc2af84d88873222c3d4888110a623341d3858b07d60fb4510939b093635d44e380b7135e1d7c0ff4111874e03942c5874d02220fa41f783eb07da21ec47d85610b5622044418823109e11bc32f89351c4a386470f84e5087214c247dc4a90b66283c445855d0f524e6c4df487b874e03942c5887b0952283c2ae89bf06ee4e6c8398829105a41f446687c926ee051c38681131416123425389a913e625c429392b290f7158443d487591c20d34413890310ea23ec2b0890e91f70d34413887b8b1621ea43ac9030b1621d443d855f123921d6088839b032e168c40d80a5013e06147458d0912061dbc261855d0dea1bec99a8459003a21d441488cd26ee0c1c3868523082e006407182c511f921d61d383d127360de44c444a987d20fbc2af84a908391576261857d0dfe27421a6c111069a24b226ec3770dde13741e8434d9202157c48e89010ac2243c47d84c311c224042ae834d1266241c1cd875302a616d434289390b42156c22d8459001621d448ac5a109860f1c0c28cb5030e4acc486c5230a4e140a480c8e1069a24cc48089078f0624e2480c901120513ae29384ea9203239c43d48fb84ce249244bc589112d20161d082e4869b209c1a688270ac623b4481837d100a239e2c4891691bf0f1c3988daa90df0fbc1f681510b1a216a42bc4cb025603ec8a747e190ae127a1a6c58d069913ee0888198869b05441f683ef0e96158c41088831221099e413834d0226047c27d894711be252c13389550ac6161c1f783eb0b5e20f4440894510da21bc00a426784ce1e0c4ac42678fc2099a46fc4fb02223a1227dc827069a13ec46f8902907b158c41e883491bf239c2b1893311be1dfc49c48e78b0e21ee2d7888b0f520fbc1f6887b10b60d3c1a383d090f70d441a483d090eb04440cb480587de0fb4172834f06a2216a27dc11b11d90d364138805069a0fac1f7858709f6433c44285af0ac621d443d83eb07de161c27d90cf110a16bc2b188fb11ce0e6c2c383eb07de13ec86788850b5e158443688b10312279c4f78e8b0dbe1c5c3a148fb90f61e0c4814875904e0fac1f7858709f6433c44285af0ac623ec413858707d60fbc27d90cf110a16bc1fe8938900b13cc43a894b100a161c1f583ef09f6433c44289110efe255243ac3eb07de161c27d90cf110a16bc3f0c563120d0d361f583ef0b0e13ec43a87e102a205dc1a8834d0ac62402483c78d12a9240689f893911f71dfc49948f98d424802476c18911cd21ee4bd818913d521be38692f8904f04444964267904e0d3c13348278e9a0fbc1f583ed0b221c5c43d41658dd60592088c11110dd0d361f783eb069920164ac88df12a5137641384dc8f37420c3e78e0311da20ca088c8050222062c47087850f1624e449983a704ce2274492411191ce04443cd88058f1620123cdc5250f0a24e42cd84c30f361e2c41488c3126523de2cd894282230444492489d8ae22272477d39b11ed23ae31b8f82900b247440289328ff3175422f41118b261fe4088938291bf0e9c1334669868a121a133c3ef07d6164438b826724a10c0618086df16964eb432f866922b122761d3837d0a7a23b4313486f9206063444e434d869a21bc27d489d913a239a452c6df0ec6197c5a5489d8f1624cc452889d11bd2396082908491bf1e444528903074a0df433685b902a2237c1f683ef0c6a170c08d88c3105224e449292f31239237e41588c2918b0e9433648c386fa265a452c8a50b2e245a452c789120616742e1837d074a34bc984866d124a2474089811923ae1cc447e489d8b2e1664515480587d20fbc375856922e60c523fcc3ef07d6046c27d47d38b46486a26fc38b231d137626e853509bd1f2e0b392a7021d1e8615981b90c92086238dc1a9030d187e57784a515f102166588105057e0e4c19d810105e6000460280850c3e07f48c0461f857e0cec0808db9003117e619d928481330e9c3a6821d06f202622f3c22506b20b1412c893b007e00622edc1d70fe115262be804309dd13e615f89d687f337e46bd43dd856606d46e2434d87da0fbc410432b8a6a14cc38b84f88607393c0ae43018af21ff441980e51192375489d40818f6a0204464853b10ca107213cc2a5024508de2b18f69060d058e1a6823d046e1e840b142758d061eea137c2c5043d09b61f1803c84d708ac047425f8c16194c00e400b8016179a124c00b0a910856005861e8403002c19541ff80160c0a0e9c00b03a507f6005827483e7002c46241f1801609ba0e8c00b04d906a6005826a834f002c12441a5801608520d1c00b0401066e00581fe830b002c0fe4141801607ca05fc00b03e101e600581d080ab002c0cd404380160502010c00b017d007600580548033002c01040138d2a09e2005c185008606940d1800b071a4d741f186b90421002e009800b0331004e0c28043072e4d7400580130d7247cc1f1819707ba1e4a009c18500f2010a005c185008601e40c280430016063c1fc400b9202002c0c28043003a0e5c12f935d0cbe24c40098ba9251a45b42b687f88017)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1da62c488048d230e8c3ce4661914a1d8230cd0b9110503ae19c80ea8bb7158c5fd89188b97158c36744fb891a401a133c69504cd10860d185e6865f199c2e5404f9b4e455a00dc01b0f0a013a00dcb090036165457a42df872206d415f890a809f006c582858915e9006e00d82df0f162c1200dc04f14da0b7c58288ed160e0b7c582832f15a213ec2108a8505be2c1457a85090bb6006c5578a9b10560e4447d45db87121982210c2df160a108427dc785161110860888af50ae20e9c1c4814f0e9624842848381003620a431386190a7a41cc37486e10cc6058c07386911e9d0cbe0278a6d05be13ea09ec0df02790b7e19785db07361084568877f16121f543408af505be157c2b08afd15d627c40548aaf12760ddc54d86618d2a41ca16fcaf50bb60cbc0278a6d0efe2c243ea8681126a108456881550ed22a6c1e186e5044a0aa444d866105be2bac5578c25229247da3eac32f0bb610845688a8506f20e6c57a87a315361f542af856115fa2bac342867f1d161bd40cd93a30c361284253802115be190c64547d5865e10845688a85074e0de4197842105ca2b423d1c3a706f235d414c87d48bb72c1c2ed8ad106fa158c197857b15fa16bc1be804f14da220c44590830f5220d46cd8aaf010a2b023b4c3a70de31a5493746cf8f4620d22edc421065d15ee77190d108391086027818914d90cbe197877f08422c2209ec067027910861978f7b14a61e34568857b0b5d0cbe21086cf150a2c1c7bd8a530f0e2b4457a85db15d630942528883065e1f3c8418a9b062620bc85580910cbe00b455745db960e3dec2ed8a528d9f2c1c529809b15d63dec2edc5af11061f3c8418e03062620cc4178e9101ca024436f865f224a2bf2210caf516122c1c52985a90f26209c4408883119a1f3c8418e951c0620cc8558ac101ca1b7c210432f8746294c1c48f7b225a16c2182c4a50d2a4dba10fc38b057e0ce49b0404f843e2c143c2804e843f087c3784239a1a2309210fc787009f2c240278a9b0bc22bd20e6c3b30e9a054483e88cd060a1fb2075c38b057e188c43d404f9612013c07581cd155e087c542837f052e1e3456885db15821fc40e487191209087e0e68aaf0f161e345828ad123ee4814414938d158107360e68a850b321e3456883790cda0cbc56041cd8ea6087c0a98297044a425c3308ac10f164d9c5829353258d03ae584804f160e03ac5428239070e087c14b8599039a2b441c087f103ae2b020e6caaf031e2c142b181cc8473166411c8ad107022b04336c2bf067635ba11cc791160a158c43a40eb960e2c24027866d155e0e0c10f829701d62b4411c822507660ef43b290ac81d703ac470466d8b3223bc5688381240a2b021c0c37d065f11543d38d9a8473447c560421f843e2c1c52986cf15a20dec14b878b160a15942ed92c71581087e52986cf15a20dec14b821f150a089411c90b906ae006c3b2882884730ecc93e421f94a615c43678ad106f60a5c1d9874d02a2036483e88cd0472075c5608d61060a20bc0b187ec81b315c43e688c1142620ba027cb090b320ecc06c8aaf009e2b441bb83d3105241f4466913f13521dd43bb8113016e1c343458719232e2b02027c78d009e238406c8b07043e2c2215ec0fd21d9087e2b18aaf039b20d484188e681d70abc2b183b70b3208941ce876515d622046128af4809f03645578b090b320ecc4908a53070223f458281cd15a20f4c414907d119a44fc4d487750eee013c30e82bd02220e041e9882b0f9e15c485285c10626380c326807b01d60cba0e6c8fd0f222c1206ccb090b320ecc06c815307261da45828577039a2c1c3a981af15820ef415f909720a20dcc542821b0456063c56883d506f220a441591eb20e619b446687fb016e1a2c08987750e1a42cc0f181e1040201540ff865f05f606ac8b841cd8b320ecc0c78ad1039a0df488f882910562b0483e88cd21060ef415f913f0eea1ddc089870d0d160cdc0f0930915fa32c48c0846f15d64a64542822505521aa410f4769961205c42d481970d9f06bc8c58ac081b32c2452988fd160a036415ec78b160d03663b48a85059a248406c879115a103660888571070a16641d9874d02a23e6c2e090a510521994331816320fa23343f6913f0eea1ddc06c83050d9e187415e487587664b1c171840d10ea2b0247ec171238523ee3c582a921722c1a477c2a7007a0ce447747698722089415281b52146392c048865f1aba2c1c3438aeb0ed209b4568476987661da2477c1af158123b60c58a5291cf2abc1308a531056220c8fb891915a223860c78b0490f71f6c4688651227e21d638681130029209e2b8854689f70634582433d876a0ce419e442191b62aba1f7c63708410fb60058914822304441f6815b09f50fb643a8933104e04442b283ef07da1d2c0a788e710b521d63c18939104e162c088856507de0fb43a6814f10b51086875842100ca09f2437c22b03f9181e19c803c8c0b45440fe45eb996a130c2d2827d121a1472275c7310de513661d293088953168c0c28186893708a4113826488df027c05280188873181c302893487d715f4098834d80864b4a133c21d0bd50446470834d104e04442b1874d10de23b413343e98afa130c2754267a44a240a0f2c78d032d0446133892502221e34499411192660d34413858b11c2) (ReplayFast.packedGroup 6 0x4cc1a0918720251c261cb895102dd140e28f8cb50a0609f220bc65724650d362d081530eaa130c2be855b0d5205f4045817b122a1f4c3968065069a44120bec265078e0e5c13e84a90df605f4113841719691b461cb84c302a624e4916808b02f6148c84c8d5b08bd1ab63418da48c1f04d409680188a8f06d4159907689830e5c26086e502da1ab426481b90039130612d825d03d6439224ac3971205070612e825b044e070c0e0801d030a048425484c92561105e35b825c866b46fc61086eb183d0996339867d0016057e3558cb481d3057c56b812504ca105c57889230aba2ad41bb856101d24e1c539826f874a0b92074c55d156a1b7c26184cf0b061d4c0a984f30b46156c2288afb06ee15842c48c2505ca220c442834b069e0d441d088110f4a0b5c41087430e8e03a436884c10c2e22b43924265824a057c581841715e2158456b875302a62bec2c48c251102222c83e87a904ca29cc1d28f2127362a8455a9097092a2b1a132c15f082e04942d18afb0b122bc42b08c2511161ea4441881115ae09944d88ab484cb2bc457d84a515ae17f414b84530b1215842c1875302a61a041608aa107460b941a48347036a35ec42d9077013a12ec114826482bf04940af855d066a105c137858b0a8e15845548ae714ce47dc1bb93af105241cc24691948a8f0e9c2a3926f0e12222c34587a9129e183c34a9201129109be0af8397024a248c2ae83350b16105c4aa856115522b9c1bb93af20e6129c34a8ad9152a149c137892492ab057c092855d0d52130c19a83a7082e151c3fa888b0d021ea44aa8719129e183c1828e710266252406180c503520aa402185e701c525569cd8aa8929f47dc55547098e321fd20afc5a9032e105c9a9854711161ea444088cd024a057c38489548c1f47dc551415f866a105c092875310ae4d4c3fa870d072e054c963815f1ce20efc0999097180a25348d880630241057e2c58abb157e2af40af82c1151d0cd620b81250ea6160c19a85a912461b7c0cb84c3159615842c581530b46156c2d792c7110a2adc3d28e7102661d0c045870d2566148c293806500950cd619a84171596158409292c7156e183c4a743358b52065c20b8acb0ac2049442b875302a6248c37b86fd258e2adc73883bf02660cd4931894d05da018c372881a92bf29c454f85e115f108e655d8abf15462af411c87b492bb0e5c0a983731ab60894353495ba7362aca4accacf15aa1ed455249578b122bea1a6c5a300ca15f449c80c3069925564a78949074e35d49cd8aaa92a729ac531831514e1254637d8196929f162c5678acb159a057c54849458c962512040cb03156a03d45878b0301022ad24a6c2bf066d252e3fa9355152110ee21d8018929347dc54646878ac6157c58044178b521a1c20b812482731ccc3958138928f043c29387d28d0f02a409286871af50cd615f8733066925161598ce4926f1ccc31e42dd80020b72478ced7053e23c48104839874e0ec45f7471b82620614090808e8df7027449b46d7898613a2363c541099628fa310c3c30e350c9607a808082fb0e5c0a9812b026205f40bd8185064a048404e8de484df027405181850b061d4c2d1839702a6130c95987d30df61bd4310816d0c6e007439b83c3044a0aa41378d5a8c431d4c2d184c325661f4c37a855b0c6e1cdc0108e7108ba1882008c011245a20e2272d2dd049910ee0909112882f342405481970d0e1f1420b801109ca1b5c21d86c7232614c221dd19f1ce210ec86546c78b4635a428e44e59a12065c20b87c50d0e02a4095910f04b61b1c23f44178f8a1d4c68485810b46054c26186a909ca156c22d8459030a010c01084170fa5250e26185a30a461c3420649398afa130c1cb815300ca032c045855b0eae000401491a50826068a49bc0a303091fe611282a50ff124ae2d180c3125606a2499c039103520e641c810e92630b14196492d802e24ae26582648ff30e5c6d84709844a0f0c2d181530ea6160c491860f11363a5c164801709961c243fc855a920f0c1c61946e5813a241a307c39702a608941de85d90d021b9449a860f0e112496340893a92471a0449a4921844a0aa412b491d8abe15845c7423794be08dc530491b946229c248bd165060d057e252815f1ae9243e032801880230044002810e921b1bbc3a3490b83c242ca484c1d7066d04f609e828a89bb03d426e46d78f8a1b94307822502aa0f0c44d84e30dae066c126801c920f028c00c42bd898e0af2428c6ef01ea2142482c5650ac22d3a480c33b036a0afc4808c049207055419d81b5057e472c480c6091b72374411380fb003123f637780f5255d0c3e6338719186906760ce830e91cf163447348fb8f9e41e2477cb3d16b523b6159923491cf16245ca48e1896214ac5a548a78ad24a322ecc7572265044608885d8833b04440ce484b8222212a2e8c1110ba12136088884c8e93075c2e481231f3a085a016c3c302aa1a0c1c882250552229c0168ce10cee029c0cd8d530e9122962228637197921ee34180a92325072e841874b251a45b429c81ca873b0aa41ce4875858a06a2352c22505520f0c0aa87550b4a1bcc35086a506e642fc36d83230e75209e1d4908a85830aa41128397078605544538ce11c1a066c148874901f6354c1608553263920164578ce5067622423eac0a91aed)) (q (ReplayFast.packedGroup 6 0x1ac22486bf06420fa211cc68704722b12035c7f300d618ec286889106620b1c00e499f81d20f6c1f1878d056a085c22084430c7a1b240d1865f131645ac562469da4de4a841d88a5c86cb03a41dc89610f1a0ad41c685a907c6062434e86b90c9614c44cf8d7b0d320d948ba810a8d3b06241f1878d056a0e342d489a10a62269c0da88af0d3a268c986810b23da3a624d3c70704ca04348c38f5e934b4d5401a8a9e934306241f183b902aa1e3415a838d1342267c0da88af00ba268c03b810b02421a7434c8ce1261a068a4d1c0390c1237324d0c3e3031208440da899f8e0e099408691871ec926763c380e893334b1c55048fba48623ea4cac3b1151d264e3f993329323297454781af1541263e37281672545263603b805b25a922466ad82c51121262e39592128d8f1b1c28f49898b1245ea4c3d15b235e095a4c2cf6102863dd2318d0b70c6247724c0c33f115d20061da85d888433f7c7e788011fad03460f0842101a20dca4bfc0a7076e08941c6930b12ce064c43a837284930a9c4ba81e1049125ee1f181891ce204cc1fc81a3115b078c4564979844a076449f86e523fa033a12ac9790fca09540d04979876e08941c68921036e06a48fe84e300390fe61538225071a0fe23dec65f0f79108616381e3084125c60f0897485d31d54174496f8a7e477a4a2c5a11b0924de5c983ab1891249604592b48baf175c85e48ad8e660cca393c0650fe6445410b470b8a3e146c32286c789921cda285c10d218513a635c864507d325bc12e4251898611941288076865b104c49b42b18f1a39c426183db05620e341f481930afa1aa403b81dd1bf60cb4393833306d204e490e867309de059c12e43e99ce204d47cc8cd70325011e31b91c6801f1e34158838d001e01cc32580470a7e152c2d1819309d222b43938211036a0fa40b386c687d305bc1f486e5243a4a8a274c07309d1011e3c384c3008e251428e921b0afa142a023c2b10986003c32583dd00ea4c2c1ed838d12e2064c492812b044e1c2c02384ec87bb06d41ee82110fe61462023c04720dd25c6039857d031213a687b92d2801f1e3426183db056225c403b800f00b6017402f8251124a1c9c28f853f09d2139c08291b892e3130c35481b7006e064c12d86b903651b1e021854f844e023a285c637238e139a232c03909d1094602d805f243501b609a825112d20774199850b00d9094601487a104a2077c8ec921b0a3e153c39586c7064509463d08dfb0666085c1078965065a46e435c825108ca4eb432e4135826a25a2002c2b1000a06dc0d0934d041d25be1b4822906621cac00e43bb89920eea4b6d0830f9e0c4c597443b86660cc40f6843a92d739c40c982b1071a143409a812d089225a403a812121461f2c6a2880492cf029c4b349699ce2064c3728167127b04b449e4967814202a449243bb8e560eea4b2c6af042d0856090821492c7147c26491a287f31eec1fc825892c3005c004922d0951112e2258fec92b349ac28c495580c6016410b4951836e08424a7c001034125261f180e8928b064c1ed8e809273055c888492583260f6c2544903836a344485148ed832605ec95948ad8fe646a428f41b38b46061c09888ad042e06cc10848ad8b4636548ec85189133016492b48918452006422e880580321b9404747ad8ac615846064321825a048419047278c9223b2392c6bf257e068a38dcd7515ad1026204841c8df70a3c0f786c88da30e841d18a8e8d8f08a400e469d836a01d49b2469987222f5a2f9caf1094a2bea2bfc7011fe91536261851900d2475a2a1cc87060e312a287c3a107462fca281c0f318fd13ae2bf820089cb405c3d690928983292c2538a4e89732a9c2538aaa892b1684275444b9eae13547e8443b86d234fa1fcc03f23410d360ab8d1a81d303a498d430b8876028400c4265816629440788aac838716342c48a6883831d54112889882fb0e949cd40e98b52065c2d480e90386054c3aa85a1098615f42ad8397078e09940be89f11a3e32c404e845f1ab613bc1598e2e82fb03a40e185a903821cc42d083c704ca054c3aa84c30afa156c354817d069a0d042938f9f061613943d0800a86170e5c368841709720894154828d0d9207bc12c41c18b42054c3aa84c30afa156c35481c1122a022c0be41c38b52065c074850f0616070422585a90a621c9c24a82c11122099413e877f072e0fe438181c3234a33044a243f981d20fe4185444b81d2143c18581c10e4e0b04132827d0efe0e5c2d4877b0d5a0fe438185f3038646946608065089612e415986c887f309941fc41c18582215c13283c70b420e5c65a87090d3a1a6435781c10dca3304402430b81d21dfc2878707230e140c185870d0e62142c1a090030e861dec45988b9203a420c43289590ed616cc2448af886171dfc383826504fa0f1c2d08755072e1bcc65a8709245a004434e86990d6a1abc684830b09820ccc198806306d20852185c341112240347d98f71203e0c2c2a645038efe1c1c36387310a86140a363c3412025150e13e85a1072e1bcc28f851d0bda46c420a86e50d8d143e07485a9032e0e5c09586fb0262099428782b30a851c2635b8cb48a87097412d80410241143e13281330df604ac3bf87090a86224c38d8d7b0e4a14c4287850d196a1adc35a86af04b600ec22447258e0e) (q (ReplayFast.packedGroup 6 0xc162b08589060a309444587a906622a2a12ac37905324dd2008c011263502e603080b918a6317c2d9888321064a640748bca81730184989858904aa2ff462c85b11102220c46690831aea316c07482b1179202e462a42558b12018498983dd184a220446680050e3609521eec06107b90ac609c82b087bb4c4c2c485ad1102214c15883238b463614738868b064501862d4931b01d2160c3a985a302aa0184261855d0ab60ac41df81331ce225848d8808b235a032c22f881b00ca19bc4a3921b09e224d2030d31b01d20ac41df8e71236246b440d806112c2043a030c3bf07361d4c60280891972032c337806105da24d2008c39b0b46055400282b11b0a04e473891b107f646b48e5801110350b6e16d8b4886cb03cc60f433186f217d2191c0b713110b6e59b80338b1600ca158c0050646097436882b106621dfc2f98365094a0b6a1b2cabd267a2b9a198d32d25f60cc430f42b185620972198d14b0b8216241364323864617f498c856104ea16246128881111623343d483310efe4d046ba800f26ed0cc6198829910ee2a7a198ca89117e29e2191cacb159a29ec55b85610b1221dc9638ad50efe2b5a16dd0df157509566008bff174a09545fe42b1a632129413aca9705322a02136cae70cce2a0212ecacb094a2b3212ac58910ed08de0ff881a8083071c020803f1035083e01b8932829b06fc308413f827e0b9209ac211247a085a068c22501a1001607480050b5204d41ce82750d0625dc4bf80e9000a0a9c13685a901d2001409a820f054e0e34112868304b225dc13a80a7073a1e343c383b70662095412e814d05960a246de823684bb130c0aa81a906e60b2449c92eb245509567bd8265258e461c56287fd148d083e4b38274826b03a43c68787000a0a9c10781350c0e095209ac2a7026a0edc1c682250bb225ea12ad3870646462c9968a5f0dce246a107c0e9000a0a9c13680e9000a083c05b878d0f0e0974061818907f21ae433e867304a9097699682cb064608dc1d9829a841f0a9c09a878d0f0e0edc112838d228e25d434d86ab0f76096410782db0079083e3458979265a0cc42c5820f0b6223a44418239958a42e4523420fa4de4d3c1d684a5157906ce29391d6827304cc39885ea826b00943de835c80db2a8453980bd15f5018e587805d8f722962007c719151d0016074805d0f1a0e342d48787000a003c066806d0a4e018c1da8339057e4c2c0c98d5b1962349c4b481350e02105409c851e80db003c066800501d21e1c02e878d056a0e342d483e300c60ed40c98cb1056201b2031c9910596158c126935503ba1c642f08abc801f03a402e82b5071a16a41dc818907c6018c02e800f0a4e03a415a80050b460f8c261825c801f03a41f1818907720ad41c685a9001e03a41c682b500ba1e343c3800503120f8c1ee8f7b047206cc0bd91b11286019488a8077130106ce07485a300ba06247bd838d056a1e343c3800507c60f7411c840d0e1a0ee42d481870262168c0da81b30a1a083c87c8645115e268c4c6420f86ca083a1eecf7b161e296457d85890b5e220c138d08311f5097632583dc800b0014074878d0f0e0c8c12e856312bd0976074878d0f0e0014191825d270e16bc4408883119a420c34e83db07660a6c1f485e104e20ecc0a8874d076a1e341f181e705721fb457c838315550fa654f92a515190f6e52f92a514e10c8e539830b961e176c55a425d800a03a43c3878d13220b2c2b1825c859729c4151cb0f035e2b1212ed3870b5e0934441935521061c6455192a51589093653981ad87562b1a002c5a901d20e3415a805d0772062400283e300c739c4099800f0a4e192c3e992b312aa25848d884130e56068c10a400f9ce204cc2d18155005222644b091b1001e476403192d502420c8a007c7a10666262c10b89650e6601c40d184e9049a19d410a400581d201743c687870b46062419882391ef6130c15a85a91292103438680050a4e192c476800f0a3900164a480e900ba1e343c38189066208e47bd82b5000a05ec4a187f30e4e01941b240058b5203a415a805d0772168c0c48949071a3dec3c68787066208e4206870d24de06cc01489610b1616bc4418155099e0f2c11981870262143412e90f90bbe174c32282cb0e0a0dcc0908023000a06dc910803904b61a0c35f9351024e10841518807223a06b424b88791eb640f212ec2b51ef61e1c1b28217000a1b0c185935107b609721b2d22100ee06dc4a886b904b50976014861d056a0e341e58233042e001435c812106e6097416580911ff2402c36585fb0c9a0d9442543db91ba235447943659142202433582a31d6225b20d9c5a3098623b42a68519222a06ca007c00f1326085a198cb0f156a0c861308a5884730eb44ca41dda58e2982035c695155501761b280e90f1a0ad41c685a907c6064c035805d0d7235ec0b3869880bb06d40c988af042201744c38081261a3a6415f896905e6428c11381fe810306d445789a304220174001809d120501ae1b280e90f1a1a1c4ce93870b5e22143d2918700d618fc3a3406b81d21e343438365133a4e1c2d78881119a020434e868b230e269438683070e0e16a40c9930b07b60f8c4419083056a0e347d685311a8203344cf823903ba25a4035843b088625aa035c1dd03be0f6c1f182b5071a1e840d08001036e) (ReplayFast.packedGroup 6 0x7e00f81e1094a00443bf8787092a1a6457c8abd10a209720dfc17b0736160c3aa83c302aa1cc44a2827f0d460a14144892b0bb2083c0f88439037d0fce3a882cba532295a0dfc1bf0425078600f80110efe12540f0800505960de49d483a1157a162432642cb800a4bec4508a7883c31e1c0f082330efe0fcc2f541e18f0e235200fc1e10be6007c0f0869906f2158445141e1803e00142b081e105962a2c563837911410b2e40383791145078631d80110596007c33785830ea600142d183c302aa158473881e1018621742d88afb0b12114c2fe82e5052e0d3c1a8885b03ae12ec455c2370ab521761bc837714ed2146333885c8cdf001497d85610cde16c62c593a10b6118ee9d3801e85b7055473881330173137c14088bc803f02e4165801f04b902e605c82cb03122b5c2b0863b059602e40c48033156d02e616d80050c7615843c680b885b718ec16d45fb948220fc53b42db800a17ec2c4858b05b517ee2b085b111061f3c2fd88770ea22cfc0198b5c8bf717ec2b08807806629e231dc2cb0c76062445788ab00220b2c0f085610b62220c40e85830ea6062473880c30b460f0c0aa82ad03ae08dc2ad84bb09862b3c4288aa4846f105c403845e83c30e6c73880c5018604cc2d183c302aa215c15f81e1046e07fc4a6862120a200fc399805505f523560028a7a915f16242c58c6091570624092463b8b5206643c682cb0b5206640088133000a17ec2b0858b0b62220c3e7863b000a29043e780050ac220fc53b82bf0672172216dc8ab17c902e605c82da91572d5c04d8c889147162c1d382e491430e849d44899855a1a7c83542cb859622562d48787032d17ae9c08ad4859717ac2d481970596220c841878d000a4c02448cb6b106a2d7a165c5a90596065a43cc3bd231d0b2e440907d0b1a455c3c68011055e220c8418881000a0b2c303885387c622ea2f5d3870bd5206e1148b6a900f08b41464805915624d23dec1d721ca048a3d6c00101a107863a9815307360ef415f8373045641440f181e100aa07fc2fc47a186f22fb2005c00b0de505060f181408bd715842d7426d867200f20e1c7cf0b9900460e18a950022070c2f58565265a29343c1818915e209b4533472783122e42382c58b258e15ec9528b81171e1c145bc471b870e162c2bd85af269e2ba44419083039e4a9436f8aa90e0b041446d46e78f1a2bba365c70d002b04cc00a421f95e229342c5934f04c216bc10f8aa88d3b0e1c2bd45eb8022070c2f5869c856f0adc19f82168d3b1e1c57845eb83860ec4937869515cd09b62f08ae68387070c008826d094a1e1c57d426d8d3a08cc0e184a50bd62be4136897c8d3b070c34cc4a5000a2a0233ac1892601070e2f5800503862a7c53a88770b122a5a337cb0f1516255c43b466b8b66220c3e7863a8c9b29e443b8ac48c771d4443b8a5685970b2c94c8a788c0f2c3c94c8a8a838717ac0088607031200143c385b31106420c44088cd20fa070c7908d75173e4a645b641c383862a0443b8af88c0f00443c380050b662204466863b0b66220c3e786068c7735d42fd46278b12162c5cc45d38ba6117a0e2c701020e071200fc4a50ac2062400285f3003e181e5278751150117ee52c8895151517d652c8097151517ae3c680108ba7196c1b945c186f20df45ef45ad96a248945a9451782422012177c39712010b7617782dc89bf0ed426f44f1800a006a13cc22504f10dae1de836a807b0a9c01e44e986f6189a24bc3711145069615681a487330e64340876c88770e8c1d383a516e910861d183a715410c8e0028a7e85630e94114c563133501862af83dc8023478411480610022001419182b1084231e49128c7a85630c8c21d8c0918f20e8c98482b118ed10ee0028589265a4bec21d82e488870df41bd8b5088770d0c1d183a1181a2fc42bd81391815108654a843b0be509d61d183a7181d08a613a8011094a0c8c0028a9715f208a454043dd86ee0b9213ac561002212941918005152e09d454083a306f2452c2c5877f0be50c8e12e8010860b35d4566425580421aac49a42298746110a074c2270452117a008c01123c102e62b285b31102220c46687cf0172316c9638c3081731d4405c830717a502e65de8b368023004405c8255060a03a46078c0d074e0c8a074c3a301d20c8c63c40e98b1203a41ee85b10ac62f7c3d18c8487bb220444588cd0f5235d41988be0860b095400880b9060a30343d68c090b1216c4441888b21061ea445f8bf102724ca2182c255002202e407483a3060a0c8e1be93a8860b0f745ef4255802202e4074832304aa0c145d58c151826162c43b43058ac21624612888b0f520c141be887723ca2ec2182cc19175e0e9c1bc93a884ab1584182825509d216c41fdc58b15f50956644825517c50c8e07480b900220fec54b85610b123094440888b10a61ea4191849710ee108224bcbaf17f20de46cd43fb81d202e400883fb092e16cc274c88321064a64540449787ba2f8a1fdd2fb07f5110e14c86670a2d108645f8ba287f70e8c2b08589225a3092008c011017203a41fd8a9508422b9c21dc7a314fd10861ee8be087f70fec54b80b900220fec55085610b12309444587a9074e10841bc83d0884303a453a43fb8ac203a400880b9060a0fec2c585b111161ea41988a8087f72f941eec2990bf9)))) (q (q (ReplayFast.packedGroup 6 0x157412a8bf88abb004400683db072e1a9406c85870da208a2277c0110ac2003406c83db0222092417783970d4a2a7c06c858707b60df42bd84ef010a2a62277c83d15190bbe2c385af11161ea4440881507460bbc1728229068a121c56242ef87461d5411482ef12b512fe1c88c0488c70e8c9cd43e9823e1c74413426d857e0cec7cb425d823e046c53040d981b2003400884bf00361dfc12e410381ca040c07e81470226188212ec5610b0e16bc44190830bd5092625f91e081b3003400880d9097e0f6c00d8ab70efe2b5412e85610b0e16bc44287a50f922204436811f08da1c742318d150dbe13f456780e5006312ec0184195867e00f206cc00d0eaa16a412482bf01b209b484b88f502a6065206cc249001a1d542b08011097e0f6c00d8a9101b20bbc53143db897e4c6a169d0830f9e365a124c00d0ac200441f482d3072e092435291e084931d54124801b016e161c2d78881110641f4841884703121e0c1ed44bf8f0e00321f4c00d00220b4c1f4801b154a20f43bf8ad487d300342b081890022006c2c385af1106420c3c183db01b20fa2169c00d0ac2004400d85870b5e220c3e78787149220fc5524255874219a46cd40d1845621e2018c57d09dd0036169800d002200c42b084bf00362b1c2c385af05ca22041a28815090d00c601882d3001a158400880d104aa0e4c2ae801b0b0e16bc440888320fa420c9c18a730c0e1d4c602822b04e1157606885610036161c2d7888b0f522a2c1988aa084ab004400682d3006203440a985610036161c2d788811106222c83e881121061ea49c1855d154229cc55a8607077a4e6c3a9858307aa0d2c1a78351052e075c57d845311fa216c58184bb04aa030c0c188aa84ab075c091828f113208b412a455d87460cc49cd8bba81a315841cb801b0b0e16bc440888320fa20749c180d114e6021458182bf067606d41798f89103d034600d85610b0e16bc440907d2706220c84181530aba0ef41128a73156a0ddc0688b0f11360b143fc81a904f1034606887628abb006c2b085870b5e222c3d48ab508424e6a25fc3a1158d12961c882250f8e23d2238c3cb02490fe64378c0486471e544264307836a2482068c65f01a10b4e00685610597004400d80958e2e1fd2006c00d012a2b5a138c2bf067604040fe85c8812b00c41388011001a006c9628561037e298c3a685af110223342dd8ab7012a02145679251097a0d3c42d84531599025655285610b5e22044668883210617ac44287a50f92213c53d871710d649441a787430e8a1b7c3718615126a197c33c86bf0082025456642b581a2176433e81a303363722068c2a9044a0efc1cb81531276096433b809d01a20dcc14580c50bcd09c601885610022003400d92c50e2e06fc53185af1296220c44282c121061e94552883515aa1d0c36f892280634c6c006c00d0062004400d85870ac216bc44190830f1a181a031c78d161d00c62b080110062006c3c68b0f107a2ad40c48062849b121c62640318ac2004452c801b08ee220c3e7875100622a2a031ca73049a03641368aa08063296423b88830f9e20fc55a82b50f1a06d4031400d801a1e3401842398ac216ac441908310ee20d453b41cd8e464a2208ec717116900c62b0858b0022006c2d78883210606fc33a8011003615840df801b0ac2162c2d78881119a16ec018818914c100c62b0858b0b5e06244419083110223341ed8dd904da2972006c78d001a162c2b085af1106420c018811d0596290208ec7cf101e1d445444031822215842c585af110223342dd800d0ac216bc44187cf0c9a19ac2fd8a4100622a22006c78d001a162c2b085af11061294527880f0c3d00363c681110b1615842d58881119a16ec44182b5071a003411c858b0ac216ac44088cd0b763764547400d871a470c0aa811d044a20040e6867d0346066c0f1800c839b0fe413c411d82220ad42c585610b56220c44088cd21060e3408e8339039a09c46ec8a42839b376454f411d9bb20fa2088c011003502563a6856108a61294238868d24e2208c0938095097e0b4c088811d028d06fe1d9883a82c71c5c9aa40d9875e20ea019c3a7003e0df46b081cd02c620ba00fc82901b23e6a008c1bf0efe06fc00f8033002200142f98af1060e0de43738bc10aba1a8c9634307a3ca20a44668307157506fe00f800500661704008932d0bf9004631d85a3006617cc00f80111ce204cc38281bf15e21c6c1bc83228e370e9c45191e5275220a446693770e1a2b9c9a984a703662b62382c011000a00cc00f84950b822bc499688a28dcf0de41bb8bb68d47157c5ee4699874a3332019c033003e2b2a337c387254a3b8c60e808518a918ee2d48033032d17f655d876915cd17ce019931a84df0dec2b2858d04dd16c62c482e488730de41bd8b1a843f16240f8c3a10451014e71d8ae88067014c01987870be5014e3c68053003e0c8c996821e83c3293441f8aa8806700cc0c480538f1a4cbc3c3801f03e100ce3c3801f15e2162c00f878d002216cc440907d0066158c98b91570872311a019d1c3003e162c2d9888120fa014c01991571575014e44190831102007c002878d00220abc0f0805308730abc42940539722014c9cc827f8dbe1c1210fc71b15dd07c610f86e6806700cc5c041e19106420c4408bdf16c64a9445d8339176d) (ReplayFast.packedGroup 6 0x15ec2ee822912222a643688883010a1f3c8418a4309f3284c13f41cd89f20734555855d0efe2ad22aec11b0f4629dc27887c50a071b7c17744f9839a2acc1be8563074616c455544118ac6159459941cd88220732238c58b12ad1046238877f072a10442af84ef0dfe3a2c08d441187460f2c208829926821bc454044ef95e62a0c252c7a3160510462ee858b082111c69d3811b08871a046d24439806e46ea0e6d3a7039a1066356811a839b4bec0e683a308720a6420c8a808873158c1e585a907a6217c4e488310dbe21949c7801b00220ff457984198b1208a20e6d2fb07460f2c2d48af91512162414c811b27520b94253868715c6347c0429093158a073400d441195f616242ee43fd8986347c91543db86fa1e820f8c58703e10e463768743116222cc436908322010b56397872900f211fa11dc2bb06fe20ac11d881105a908ee3a5882910561fb4841823a8397072c415435186b221821a7cedd1da90d2600e807125d90d1e0108e8a85630ac48824307876641f446689a9227e02dc08990450ef20ef43de40418736160c94d804085df1c5c4398dd885a70ae467f42cb9112494215ac2b508310ade1bc939080270a6400942b5883e0ac631991d9051d09d6089873111ed09be08988f684ab0e44183411b806a1dfc08d41cd8e3a047c2c390710bba20a429a87aa823700345778011003600340e6811b1576158c9c7888b0f5222fc56541cd806a1dfc15881cd04de09540428c7d0022006c9c7888321060034577831515d1095612a82748563046c0068aca84ff158c946409d858a027213ac00d0022006c577883d155109be08d91e084db0f043be8983066d09563bf803484930afc0da839105a5073698d811b8f0e00d204ac58b075a1c8c0e68535081900d60068af10022003404a80350236006c2af85a903120924296935707ce0e9c46988d7102e433c432863f065616cc200842b094211146354249812a046c0c4800d002200d400d824904aa0ff408f8aba84ab14d429981cd1861092604a811b001a004400d808504922704554411b812a046c01a8011001a006c137878d04aa09d41368e8707fa047c5c042759d0e27045bc426f9d0e247212ace871709078631f86b91009046e008800d006a158c6408c7d0a6a025408d8b9103c2095462c41cd8b76047c0e6425593820ff4614811f010a311a0f0c0350ac6003404a85350e4e046e008800d1902046c1d98717082100d60068af1012a00d4165800d00220784124c00d03122b2a0f0c01b037e1e345c2403588e200d209fc7a923ed00d6006803518b63214006813f185602540c48011001a320c9c788832106161c5c9893710760afc19c83430af61d846958c7e827f0044006883d190500d604a813f001a004400d938f037e220444188cd210616ec01a818918b230c43378dd917920b045fe4035970a2e449288717068609fc01a413f8022003400d81bf027e30740c48b78827f0034008801b037e04fc41e818918b104fe41e8b90812b0034008813f012a1594482932f267e2d4c1d381e126ce10e46b983e683c327045984095827e003400881e1169e02545a941e18022003409f824906f607849c7888311161f3c3d49075107e366c07285a71856140c62486ff067613e2124c5ad088609bc0f08587271e220c44587cf21061ea49af883f0b4e32145c98c2b251a366c62482bf01220b941ea8275052e09142528be083c3169c641413f801a04fc2b2932f0f1a2d0a09fc00d238604fc0f082398f1a2b2a0f0c1e115964e3c44088cd02aa0ee41c5823916a62d442dd87171bb200d459c8b230dbe1bac15f833911b62d3417a886322a203fc16e822b003108e69c788850f4a1f2444190830f9e220440a88cd04723214701883301ca1b7c46d8c49023e1c740a481f50e8a01bc0e4863f056d08e684187cf0b7649441a1816101ca2bbc41986df11b62aea0f0d38f11061f3c0f0413f801a00446418c57002200345a7858b258e1d3c2d78c45184e220c15f83390716188c3c68c80822307fc0b740a385520efc1cb8155044a0ad204ec0a3013a00c60fe8620801b00343bf803081b30cec6fd403187b603640068561002204440188379027e006c2c385af1106221444590830f4a1ea494c83311b360b941ea834f06a20a5c56285870b4a0f1c0a987550ac22a7c57c86a10de6075c22990450e1a20840618743097609c411b9241230d04fe2b0813f0b0e16bc440888320fa420c9c19300827f0de42b088e705ca0e945ca8897173900c608883db01b200342b080110492006c2c385af1102220c44588150f5204fc0188255178d00c684185870ac21d2c1be883d0af61dac45f8229178a1b7c5d98bc3069e04142298031104104fe54485610b0e16bc09f88850f4a16941be883d0af60ac435086f30e1a1d1431f8239010a2a0a11cc5610b0e16bc44587a907aa0a5c4419083251a197c36484a104710ac65d08085175904fe2b085870b5e220440a83a3027e08a41728669178d04fe2b085870b5e0e8c441822905ca04fc5f18349068e02142298be7104109262b082490b0e16bc440888320fa420c9c1889110362dac5b28343069e0d442bd876b08a62d9c36f8821020a00c2124cbeb16d2239c15841118492158408880d90b0e16bc44587a9110220541ed8397001a004435282ef09de)) (q (ReplayFast.packedGroup 6 0x46040d4810703760bf430487010df2066c6be801c824f0cf457c40d5802200542bc85e7059a07341c585a3078605540f980291f42116c22c84a9020e438438086f91132007200ac2cd039a00442f380050b460abc3c385a9067e068409380c502f6005406a8531063e4454385431f818a0c9a06ac2cd039a179c002818900221e345ac87870b520684093801501aa16242d7888321062204466817b018a030c2d182af0c960b6c03a8329035246ec26592a301ca0fec2f6870d08fe197c18f8561161d0fee5ac85af1106420c3e78881119a0014220847f0a46197c386831f161e10341a183ad02c22cfa18fcb590ec60d0c1c3877509c90b6e19f838b129e0c7a093c5a9059a07342f38011034200140c4878d16b21e1c1e18e7101aa16242d788830f9e049c25384df053602442f584a926d6192c16d807525b1049e2f382cd039a1e1c008838b0312001473880d50b120f0c7408131113216a40d0833f0f1a2d642d182af02aa049c29891051cae396c79d90430922126442d905509761abc28c81350e6e0a0c67041278f1a2d642c485af11061f3c1e18005055e098c32582db1fba414c26f829b0122159c2f58127037612a216dc3c31d021e34286864b16b216bc44187cf000a0f0c2248075095217ac048829b09bd068619f85a3055e1e1c1c583c309661b0c35a8531005233ec16d813523b2076c22b817b02564b3c406801906d206ec179922f03410a6e1899395151103563c68b5905360fec2d740158f1a0e2c15f8339002a04cc16d88ad0e561b4c2a2855700f2035424042e18a4e424c2ef854283e7130c1e18e81025604c42d181550a4e0b8480b85df0afe414437c801d03e61892193c3270b63476409a454381fe006218fc0c501860f0c0aa821704320a040dd831e864f168c28d851f0992132c73383270351115e363851a8537220c3e78881119a150c14d855f0b62173422b45eb8456444a2f3c2cd039a16a400d80110b8206622efc4c3224d17061e188571a9a06a43af84a88b634b1c59d44e597da139458e4561a58e2b12272c40917d1137e52b8a510d3a29020e6c1cd09c90a6e6438b570b9a2f920e6c29b03990cf62538ae2853701ac0f387870f1a137c2b183af0b1a0a6c2d78561067a01b22b0c3af053602f41d58abc85c3424c17090168abb499400e44e5839a079c03584e489f329ac9c3857a89cb1e343c38a710ac6189c2d78881119a29a46ba8a7289bf2be42f08b0e876b02f457c41e7951a01ac0f381cc867b0cf444041e78b52064c52e84df1232220483e81e709e21e1c743806d108d079e26f89191106420c440858d09ca0ed415f833903ce1e1c2b18bb1070e4e642bd86df1a4e305a272c4df0ac60eac54744df8f1a2a7a118c56309f224420e6d1e100d701ac3c381cc80d701ac0e68a8d006a1e3454f8231003606242b1938f1106420c3e78a431c0620cc07286df11b616c2118c78d077205542d18189153e158c002838b0ac2157427280291f4208c426f85b193322a3a2b0c5630ac22c545948387258e15ec0768b1f164a197c15f8579098616ac2ad87350051157654c855d1541073603581cd1521024e2ef917e80d701ac04981cd0f0e2a92035c0930b622ad47bd83b100d649ba2ddd39910662c5a2d8c093039a16b60c48aa48983084419392e288330fbc8d98cb487fb191c65e43ed8aa248aa1cac11f0e3a13f2187c1bd2661024e0498787012607342d48199061e10642c3877f15aa29ec08d8563070e4e3c2bd888111062b3c4369083010a04149cc8ab70dbe48ac38e811f19ed0c3e2d481990efe006c00884f1072a4d1c5668589061d0e566a685a50eaa055465883fd1f42027c380845907d90c3e2d7888321062b5453d8ec9159d073e38b830e82c71c745634093812607340b1878d15ae058c08d8395159e157c1d886f11599058e0e784c11492058c0028ad50ac60ec493786950ac6162c2d78881119a2f2c4838387010a15ec62e4163803602540b185630abe30dc0428c6289832b5c0e7c5ad0312046c2608005039d13062d8801a839f16ec6ba88d111ae420c43285b314ae29042608387039e3b8c36f901714a116ee5aa8563258e4d543658b3a8b630ec42d886951ef649ba2d8c3b10b624e3c2b18b548b63474c44045ad831229622d5c5571d25115e9638bc28127073404984570aca16ac1d886f08b571e3456b4457806a115c5878ad70b120e242b285af1102220c43687cf21060c4c70187630ec20244072865f0dbe464c46d8ae5158e0ea42d584f1080633ca2d5c38b07121d2c0a78a8b043a1edc15c833f0c45115e1d886950aca49ba049c035039a024c3c68acc81272bec23083b10b161d342b2814f24de4d542d7868f0d26220c3e790830b5613c44898af915020e2407684090626380c3b086650126039c366884d10961fac22b885a8b5715940b141c3803611dc44181c3160100360068c288abb162c2044395872a157227cc8830bba1f3c84184f88b4f157c17245618b1616245ab444382524602125c33b11bd09261bc8299049507360e68a8d039a09243bf8aa10ac2046c2d383791486110c53a45619542162c210839502360b942af8a990abb1bfc7454249839a2a7c2ae80050036161c1be856303e24e3c2bd8a8f11062a640428249148515760e68a9f14ea0df42b18a970b12) (q (ReplayFast.packedGroup 6 0x1614414882d10da1f243d2839502061d0c56286df0e521cbc1f680791a6504a62c3811b0b02054c2d48881110a21b43e487a502061d0c36f83ed0ab612ec26384fd022613b4310852f0966106a08ac89506120c1400d8a9f0b4a0ddc08d83a303ba4e6c9d485370a7220a441584a10ffe205409383e910f62b145448299043a49e415c811504da057c094812f05a311bc8c9411585321c3416a888f01220b4408a43098f0e2b52183d2df1b350c163c3931a80630b1401842fd80f212cc24042ab855623ba175c69514d10b8e1da8a9e85c30aa485f42db86b24e4a078c0f106c90b0e38b871d187103c607880f516890aae38b871d16810a8e2c3841d0abe1bbc433909a854320e460183a9187107761d181dc85031dec28e427ba736424495242718daa47fa0e7c76f039d09a62c787c2849315ac70841c3874a070a0e6c2cd039906761d4819c845b055449542198f960432100c1571259026614c809883e707cc98182451df507ce7d285ff1fd107c6156830683cb10d493a41dd8b0e0b920e8c64f0d2e1f0445441c595f60ffc57241c387660ebc60141ad8532178a08ec11d1511069655e84a7157106862fa8af0833f18dc38f41958a6e14e493c417f89de2b3a0bac30515210566134865c822b0cc43cc824881ef15642d540d588de05ba069c6eb168903460ac80d0802316943794003800616a40cb8011059a06540e640118022046a067c5a903c9008e2c480d3092a2e0a008c0d5019e00442b182cd039a008c2c685af1106420c07b82bf0672045469385c90dbe044c3b0834305c5045615783390ac616342d7888111761e1c441908315161e1c1c38ee3160503de008856300460b340e680f70f0e06b207bc56307560abc1db8a790ac616342d78881119a1944387888321060eac3a58387273203b4374866301ed008e0678d4d02a60b340e682af076e0e2c08a82bf067241440ba8cb1020a349c04f8f870df217241a480230c1e3e720bac1750006296a0bac7870022000c1c384f8822b1e1c08a800314e5045600885630006077207bc8cd20fa05441d98765227e4a84328821b022a18740cf83230fd9004607b80cf02fe0ce416681cd055e0afc6a683b7034232c4693809f06d6172437c870d0226183c008801b016e05d429a9142834303dc0bf858d0f1a0b340e681a1083a2c020d0c339055e1e1c3c6888111762c3a0bfc7870f1a0a8a07bc78d000629c206ac5a90006065a069c58711cd033e00191c2817308942a38673034902d61b4835b00a901c676f8ea909ee3b2a02ac03b263d00560dd8dc0802322641c9805505160a4434d80cf0e020742001c11b059a07341568003002a021415f801109e60b340e685a903320f8c2e4817b01a9005600182cd039a004427985a900e206646a68cb1002a06a492e918080e30f0c3c383e30e720b0c011817b230206a408381c50376066c304828d03b601e42ae402387162264011807900aa0a2c148869b019e1c040de861080ab0da4187826880470e2c357880d051e0da4116862f26960072001c2cd039a0f0c2d480b50186031400182af04f646ac0b0819880070b340e680b50186008c13882cd039a02d41e180c50186008c6a685a9031246ac184828102aa0e4c1949051038606a40bd81ff01c6133425d858103060044279852d005a000c02a87930de610643868cd90e7643746f682fb040601c42268faf15922ae40f88ae280e313cc2d4852d0b0e128425985b326f62204441888b10da420c3d484fd00e2427c6cd8c41062a30ea038c11f185d01563bf867f1d16080439c82eb0c8a18f43648213087a0ad2001cd4d065207fc1c980031a7a1d9c02a86450d9212cc09a4023816a05ec16681cd002213cc0aa85a903320f8c01182bf017246d406988b680470b340e680b50b5206641f1878d07160044279852d005a0f0c0aa802301ee05fc14081db19c201e4364926503f601c20bfc58709e62d642d78883059a0734146836909be188c0d040f7818a0f0c0aa869f0d5e0a141448ce1026a0ff40cd4023859a07341e18011016a03140bd85a903320e2c3c383e309e61ce41e5852d02aa098c25986bf0d861ad415a813505b60c6414081ed03b601dc67092650f62008c00e85ef03621f9c40482a0816b02d416681cd055a0b340e6801109e616a400ac3930786062400a827d0f263a2c37e86f703360a4444c8268802b06248d5875f1a9a16041c983c302aa05fc0fe801520a203dc0e1828f00ce07fc00c816f01c2156c1eb86c90df607e417941c38d421a7c35584eb0f2503de3af8d4d0b020e4c35a828f00ce07fc07b8018816b16a416681cd016a0abc0cc40b5859a07340168011078602d40c3853f0a96070c27985870b5206643c68b590b5e220c84187cf09be0a6c04884810cbe20bc0d041c3859a07341e180b5030e152c29f85a903320f8c1c5802d09661afc36186b5259e20341b48cfb038606ec50b41c3843248bc17940b58022161c27985a903321e341f182cd039a0e2c01683c301aa005449780b505ee1b7c5ac85af1106420c26f88330343070c54441619a9a0c2209ec3850aca058207bc16f01c211ca06ac2ab067e0e2c15f80f703ae048c147822b09a6181200ac3690279004600d80150022168c2f382cd039a0abc1e1815501aa030c06282e100523e8422c833f02f6) (ReplayFast.packedGroup 6 0xc018c0051569008601080cf0b160e9c1148021019e47dc41488cd0046001401a817502fe018c01883770b164a3c38683a707ce4ea400d81a5024d033e00280cf08e2172a067c00500622c3a031c0210062018c2c583a7043d018e002813e80830f0c0fe81e3216621d419b4031804200c48fb883110ca16cc2508005006a008c2c5882d0f4a0ddc839868b0cfe07846454031800a00d401083cb0b5200c402080bf032e033c0e24041800a00d41cd8e8b0dbe01040108063019e001458184710839033e002803500620e6c74586df004600841bb85811106222c40887a907a204bc1a58e71255e0314072812480c700145cd938701ea0452018c39b000a00d474586df00460e7433f8021079616a400d80cf0b6a1a1437a819b0c36018c0cb817f039a16140ee83d5105a1e9400280350046000c0e287430e6a464c0b1896f0aa200c20eec2970c8a1b220e6c02307860ddc441888b10221ea41e883d5025e0d2c14b81fd03c64abc147828d01ca06a41b49260819f0f2c06741a58b460fac0d9417f81861d7a0bac8ff004104fe5818325161d04be6cd8005158d018e1cd83468083247c010c12f00421e34020818914e10106010878d0046001401a839d15120dfc15783b700c61d340a883b300822b1415d87e902321f6c3ee8d6d0f6e2064345821b059e0c32020c06300820082097c26d00c504a6466907d0b0226a489f92a10ca202dc089868b0e1a1d7c4858043024b24f406a411da12649a480b4041a316008a010c021000a1d6c0924021800a0084092403190e200c40fe80e30c410086020839b000a00d474580230d0a1bd40cd861b00421b7c2da8063122e2adc1de81e323c22b3407b801b0e6639c409985a3018600c419b40f78e2e1d0c45888b9119a21b4432886b271e16cc244832a8083018c02080f7186e4d1c96340f780c6001401a839b1d161b7c48b8ab6808300142d48793000a00d41cd8e8b0dbe008c1ce80630b16000c06791e1159e006c20e8e710266168c44280c30f4a0102067c003000a04a409740999d0e298a031c063013206240028563270e1b3a04cc00515ad018e002806315ad01ae345920080831b7c020928103ae0ab41de83370062083c0f0821280c308941de85d903360aa411283bd0bb20b840f187ad03460962011c0610b1601ac01181dc80d7033c0c480610132033c035802304da2a7a04cc0610b1603dc01180cf00d6006c04c8377074e47dc4188865083a001401a8a9715324ea405f84a7152503de03080cf00d6270404cc023152101860028aa100470184067806b0046162c7bd85af1102220c46687cf1aea4b6c5274023839a008c03080cf00d63dec04c88d111b21f3c3d492db23ee292204cc3b11aea05d43ce8a4e804701842c580cf00d609ec08e84f1013216bc2b1802315aa1e8c5444099819e01ac030817f023a006c2d184f104f6001401a81550ea60e6c74580bf1f421b7c2d980991aea129c46c813f15910266067806b00c209ec2c585af0a7216cc0028035159a2a0448b809901ee069208ec27b000a00d49c785b30ac6079c56a812715f221ec3d1811c83cf001401a839b0a063a2a0bfc061019e01ac2c5800503ce13c413d841d02fd09ee440888b119a1ea46ba91f71599087e34383dc83cf0b3400282a3025d0186067806b00c2079c2b1800508e21cf452c41e7819e062403080cf00d6001456b83a304f504a607a812880c301840028062839b06240674061819e01ac0308f7b039901860308005006a033c0358b0f15ae118c418886503ce006c05f81c483cf033c035846310622194414881510560e8c1cd8005006a4e3c2d985370a722bec253867f15ca21ec39a83e915162b1c93c80f7877e03da0e6c00514b21a4456b4061800a033c0358471000a2b5c58183a300c1033e10f81cd000a2dd40678b7303ce09b62b182318b161b3a10fc1cd000a29cc1d880cf14e2158c175926e839b033c0e681e70bb62a7a0e6c0cf039a087c2f08af90bb62aaa10fc005061507760f3874f148504be5568b0313822b3a08dc00516ad008e2b18af8800b000c002889500d6008c00d8495025e09b4555821f1545008e136812f0ac64e3c44190830ed61b7c13f865f110a1f24440886d0b0e0df42bd81dd0236001444a806b0b4a1bcc3868755155a29dc01182311489077608d8005112a01ac3c381dc84db00143bf8ab283bb16a41ce8198832b0b9c559415f872e1b94857412f8f0e001455241298abe17c425e84da800b1dfc00240f7857203da08ac55f06ee107417288830696204495741038e1a09b2011c58102a6040c1f6855b0976131c27e81130c4202942414005800a0c942b1883d116a4a9438688c910ca16bc2c480230022006c08a827b0746143c09c8c10822b1e1c5664023800a158c95288c910ca16bc2c486ed0bb61e1c5c3827b10920e8c0118b70800b0b341828115112a0c240028011092a1c3456282bb074225cc414882d102a1e94188874302261b7c13e80c50186461c2618548800b00140948af90b122a2454f868705321772094c00502722b1415d83a112e620ac57c83770b120b945448195153d045600d82a31602225408d8305022a0044386801b0b4a0c243aa81290b661614093812f12e62b14394872f00f2323a097c11b0036161c3aa85a500221c3409485af0a6a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce40fb8edf209a07e483281eb0a0e3ea207fc1f903ee3eba077c0ef187a31ca077c7170e3a310a027c04f0005011e2d185270366405c02387d281cf178409f40038006064a01ec30b0279000e0cc816300060b54130818280071e1c07f838b02c6000c01e82bf067247b443182310f1a03440118e75037e110c0dd8018807b000c09e82e70e9a03fc1c58163029e078c18283ad08aa1d6c2b8838911a223643e790830ec220bc36f833f007a0bdc0ba82b9053608f44124003867e078409e830b11a6206446890830f9e23641d8874d0716058c0a782d50ae20e2470186230ec203bc07382b9057e1ba4370882503c6000c1108223033903fe1878787027a0b9c072838b077205540b1878d0046086c70187fd020e03fc3e686df119a11540f182bf05ea0b7418581e10456218c00c430f8f0e04f417380e502c60ce40f18003060a0eb49db42d388da0b4c243430b9aea04fa134c0652365093e2cc88c4813f07741be81e307420f3441687a51056420c3fd882910da20540cb930b03320bac1ec81bf0afa32c468f8091061605d494c81d11a9a027c18684c304d2006c32f848706a6093a186c5a50eaa48ac2ad86df0e021be422c846d003a006c396891484d315442618735003604bc08f871d04d204fa185c1dd03c60e841ec81bf1a3e0664658837d015207442b690a524e61b7c32f8bb8860b0b54011830503310bae0ee813d00060baa182c1dd060a1b7c3bf81e30742000c184c77f027a0b9c40143058efe04f42c181dd0732000c0ba837905d74d14173c595027d0b962ca9344811b02341b942d58f1a008a167c1fd12620062154c2a921dd0b1e1638f2f084a3cda163c43108563caa162d103220903de07b8efc858711a4467913903990a9e31692b68547292c56e847d15910a7e5248acf1cea2b5214cc299085e10ac76d4299a0be10b4770428185020a6482f8425207d0a662158427206d0a06824902b0862413a13fcff91ffe10a475b427d872e499a026c379009a0f4213dcffb200e10c4808427986823a620e5c3a3043a072c198426f8676102a129c25311e20a7c4a0426d9ffa402c2348f0884a723c41298433084a3b32129cec3085a4092124c36f093509162c9869883cb3b8c37588c710d209220a5c7172689045e26184cb021d03d63768228805703d437783a506ee16648fb9215090a20ac41684dd02961c5408b88110f4a00ac16c890d0c060792114c37d11862314114882a839f3a1c00d4165839e0b0c63340f381e60592121c6eb0ad2135a11dc1210ab507a606c81e923d908c61b6800105e5013e3c38189034a078c0c1813d0b32000c02742298a66495210fc6ed05dd086e01181bf1bba058a105c3591bd105de2cb81768007000c105420f800612b20f3c0031251078e0018ac283c3000c54e41dd80062b4a0e8c00315d9073600184ae838b000c61f41bf80062bfa0dbc00318e106960018a6e832b000c627418380062ac20bac003150d058e0018a54827f000c57b413d80062c32097c00315c104a61d985990f3623443ed865102ee1c341374127997a049620a844480c3060c8ce8198807f480435582a5007e096c0db83bd06ba08949008061033617641c684e3024223e4163895d04f2105c3c981910352167c26685bd0ab5018633e923e807f0a9413c8083007e054c1cb8125127e018201fd201007e094c13c8083054a075c3f286af042500fe13c8083054a08940928259007e02b2092c65f0cfa009403041218eae1d6400e411b85661a0c8f841159f923f0c2138fc481ef0a5c3f78243048a3bda03fc591074e1d340a78571003e026c83e88cd227e26a432892a10e4213d4411807f09260742076cfad0dbe21f43d79018819f0d3c0679053086640e2067c43726d102fe92e828e814f000c5698a8705322a72050c5a1050102561cb81210dca095a018c00300622c2a010c0031562008458540638e2e0ecc401403587060f3c8528539047500c64248ac28047000c58540218f6a2bfa002c71702c5000e0018004801b20ac1fa4005817e008c1c4875b0aca00c42c5800d014e00840028a77006a102455685af01da220c32f87cf21060a6c09e85bb0122039436f91248047018c053878d1565003603180cf01ee045401080a700c6008c3c6841109e200340df80950d062df40508c1a822b033c031878d014e001407b8c2c819f0084053806300461e3420884f1000a2cd401a81bf012a1a0c5888b2b014325dc05040bf814e008452240318062029e05f80cf014d03de01184f1054e0e3430c8476819f09842b280cf0b161cf2067c005161d029e0538563017e08c406740a7817e029a067c021000a2d7401085cb0b12046a053c02114ad02860aa83bd044a0e343dd8373014e028416281a912e2006205fc78d00c74c6c010c0bf00c6033c0108003244a2aca05fc005006a045403180cf074e008c1ce80210006217407b801b275202fc25c411580c6033c1d3858b0046001401a839d0042000c42e85a7155903de1cd8005006a3a2c36f80630042000c07b8aaa819f033c01080030b59033e0028021000616a49c38a5f032e000c0028021156a0ecc0118035073a29dc1db838f0f1a0abc55981950ac60e1c00d80cf155a045444085ae822b04a47048aa2819f00840018023000a00d41ce8a770f1a1a7455940638042) (ReplayFast.packedGroup 6 0x441c98753180a160c1df8035027a0b9c01381dd057e248c9bc81750caa0de49a280ff0e1a006c7388133077632e40a08336806b0084008833b004e065c00180110726008415f80351f0e47b41e08027010a353c0da852d0096010c2e481e9014e3f1a025c1bb0021010e00880210006054c1c991cb0eaa009c1fc81fd014e08bc7e381a70e1100d601a877f004500f60138196806b000c0088105037e039401083c1004e077418a8243118e1c343e48e6324c5009e0018787027a06240d280110042009c33681e0804f000c3c380e702790086010802303c6010c0ee83a106fa0f44414882d10da1f243d28035007a006c38e811f1a2a05243a2802725de140429d84fe807b010c01080230022012c0df80350006065c32f81dd03c60e841be83d1105a1e9441590830afa32c401e815309860ba4043804d03a2117c94c865b0a8e05d2026ccb10afa054c26182e9010e04146a6830c806b010c0ee81e307420084011837d0006004402581bf07a220ac841882910da32c4048928d0a6614d42b681d113e205d43eb81e10022000c1ca8035032d012e0108023008607741f081e280871e1c01ec13d0062000c0c481a5035e078a018c03102ea04f4010802303ba0df417381e3075a0044001809f032e029c9a2804d0e46074401ac5c1003500c609e8021004607741be82e703c61a640d288bf0022000c16081e11052233401e40218eb60c12008c04f000607740c18021002206fc06a879700460c143bf80a3027a07848fb87a70615004600180210d520e5c01a802301aa00c42b681d11a1203f40218755078e169402581e1044a06a496180108097008401a802301aa010c2d283c70eaa000c018856d03a23424072804f03ba02a40c186ed0d5215f41cb837702a60e8c231882910561ffc40890830e260b5c16c916d03c60d4c15c81ab0cbe0dcc12d8497052e040c44740438006008401a8023006215b40e88d0901fa013c0ee853301aa1aa40c18377027a0bac07f9073003604fc2d181330d2a18840f04031806a0354001857d0046060c376804f03ba362446587a9000600841cb815323ee27d40188463027a03940f085a502de02740e040358ea61d6c001857d0042013c0ee877f07320c1409e86df074e010400d813f006a0c243868042806b00843bf813d0b2a1d6c182804f03ba060c1bb803520e601ac0f0404389861aa42be81530b46028c1df81331ce2148c2ad89610116243a020c5910e2e200a010c04f03ba060c1bb80210036010c07f813c8043013c0ee8043027a00840c1800306ee054c088875b0ea6160c09784c301aa0b9c2d19073268a156c345870d060a04cc7388523036603140618f83009616d4020412f809e06fc0cb8183009e07741bb8043027a0e9c010811107a220ac408875b05ce0f0c9a2870d060a04cc47e82b91211044602780430f25035602781968087013c0cb8021078a05d402781dd0306000c1bb85a502220a5c3bf86a10de6008c67d870d0dda09cc0df857d0296006c26b812f0a6615b40f1839103a24a74089817f06d20d6c021926101a9052e0108175009e0774088877f0046060c2d286f30e1a12540f1812f87420aec376874b06ee1d0c26b88b30f4a14e4408823506a904462d28021009e07740c1877f0de6008c38686ed111d00860ba804f03c2029c09f8035009e07741988829119a35d4010813c806b013c0ee83a303060ddc40581a48043013c0ee8183066220ac84183a30efe008c0108111003604e40f186ed006904463bf80230306013c0ee81cb0cc61994198882d0f4a20a440a87ff0746079c10e86ed07d21d1c3a186170e1a1c442e88cb522321a2c13b91bd00a20752027c787027a013c0f0800301cf062407381a4809f1e1c09e804f000606248c581a480c7164c031410787260442014d001200e10b475c4013802600a4564407f826639c43e988eb256500ce1d6819280531e44097401fa3f6485a009c0130f0a04ba009cae5038a00a41d3812f002629f456d85950eea233400f8a4b036e00a453e8adb0f462a4c0e4909f020e2a9c336819c802707d438681c500520e9c3a6812f14fa2b6c532859500260544549814b149615c400f807f006641f4466801b157226a489f87770b3602dc24981130d1642cc41191d9243d052e0e28a650ede041c55381950295041e01481c50392427c09787e3020e2b720fac12f15b6062c0148a7d038a1e8c54985950e1a292c1c0850915720dac55341c583922b8a0cac4f30329053e19d82de805307240978ae306fa00a4284879714962b740db8107874e4e6c41488cd0b3215bc328814f118900a60e48ae306fa08cc1e58107038a29942cc8699157200a454985e115b507160e48ae3074e04bc1e581c51496227415141078392041a0e7c0ff003507263c5812e838b062c09741b7831629920ced11f1571065609783a706fa0f4441493090aee006c0ca8b8b020a149436b419582c62b720c9c7191c56200c45985331cb100a617f8a7d154e00a456441638b320ecc83e88cd227e1dd49ce814f82261c3447b801a80532ae4014909702a6292c11284bf2471052e0e78ae4820f006c38b8591268a0df457140ff8b22052a077c84301de07e40fb844d01fe0c6c0e481130f0a06dc0e283050f0e1c740ca81f506fa0c1a077c1f903ee113407f831b01de)) (q (ReplayFast.packedGroup 6 0xe9c00881bf14b602945449309118604fc54141bf802206fc3c58a88837f048453d83a70022009c00d837d26120f445418149105504a609f91f6824300440e08129150600440c7812082530044013801b037e00440e28011031e04a45204027839229ec00887891516009c7438a5a804f07240138a7a839300443c28a8b2522235c3ef81c92706296a0e4c0110316173c52041c58f122a2a0e0c78f151106fe0c68a5a8287050c77a41bb95de295c04b8a8880d7030c14a4035806a01aa0dbc575113d06ae1ab8f1e834f261475f40f1a05a3b5407890428087010c0204141a1064a640a041a58b8601020cec30118b5023632a808e806b02342ad403184da00c401a4199979a07945e7419786f60de45204195896214ac15e84450082017c03a846f0032456404585ea83270d5c911418981c237d20c1c5c5008105fe2b992d282eb020c0658003019105be4908357055100de01b803b0415056e0a58f8082ab1714008414b8b8600420a4c18b02831e6c520413f82c620a209ec59504cd04ce7b7900109ee4052098c37b060503ce0798a9e825f063c008412b8f220042079ca9914862a540798a74824339d4520411f87120e1c520411b8846190208ac4230399004e2518012822310cc00941058862004a081c42d002503f6215801281e310a400940ef884e004a073c4250025035621b80128097054c02540cf877e0b3a062c371049102d60ad80f0815310c416140a79f7e0a82052c78b0021028e3c08010813f16640f8409d811608da042d12b274a010203ec5730dad01ee1718a7080e3475c261895880d7174c2ad40698b8a00f2033c3bb0e561b5495d845b0c1d01562ba801080a315cc008404b87260b740b740478aaa154428a8513066d01164938f6e8083033c2278012806311ac6af40298aa2132c2a780188047100c009400b800a006a001c0270006167c2d280308007002c00186830052004c25983c3004601140c5937f00824b0421c8186808b00a400984b30006002c011804b0de61ae445240238016009c001847508f21a0c33d867f0052004c2598155004601e4090855b098a14b41e1818b26fe010487581870872171a011c5c30c861a7c0aa86c10f2646ac37980450ab618e4011828f006e06a4263852c8017009c001847508f219ec33f86710052004c25981550b46002c01692bf0a521e4a016c67b00a201e2001c029002612cc001802d1086011c0c482af00aa01944ba937e808f000c01688430052004c25983c3008e167c0338069030e031413482e10b8610e4960406987860104034889323660aa2033c18b008f000c0168045006100b6014801309660f0c03382ad0c961b24013802d073a16040bf80a50b8212a41a0816b0512062c3cf876d0f2500b600180290026019c259864b004e104c20a81990aea14a4300847b08b6006405581850bda00b4023850b0e6d012e025803080cf12cc6474055a366391c87540458b4a0fbc37940038052004c25982ad0c96323c364869f008a000c00885a30a5205ec22b40038b4600a4009864b09660f0c0c38131025611bc0018529088901460909282809b14a40084045855a00a400984b30c961b24008869f0c9612cc2e18cbc8083331449780aa805300442e18011005212d40c683c306821e2c2cf8785055a0104062842302f60114026911523b23e0c162863706d20d6c47b85ed261a06a40dd8055042501361e1851f08ae486c28d869f0c56076c98684cb051a3ebc05a81a8808b0104008817b096a00a43c280c50846441c00d8045041a07e439c807100fa001404e40458e72006c002828080530044026802900820314211922108fe1ae40224029809a0ab4020801100a2170c0144051818a108c88a85b0808b170c13d4041804e010421182ad056a006c23083c302aa098c00887850b3e12d40c58739000a061c662892f008a01dc0358085068202e40558067013e01ec20380511f71027e21191e901dd019e8248fe5053207e404f404580820f0c008859f030e24bc1568cc500361e140028739031612d421182b508c2098c022805b00ce0a2c11280ab010a01ec04f8fe480f702747698ea5091601ec107409fa0923ef47898403080a493204ec42d086640aa042cf391e8610b4753406b8082108c1e180110f0a167c25a8739000a061c8078ebb017610b48024041855a0104027c18b00210106042889907863a0409884230562044c23080030f0a12d404e8f9900ee488408d803b08fe19fc03c80410c120be414586f903f6027c08a804f0bd2288c120806b1e05027625a83c31d0204c421182b104fe3ad4759842d1fed02160428027068102161e18e810262108c15885c10006021404e81f90d5e0a3a04fca4115122a0c1c48f8c813b12d42e18fae810b0f0c74081310846170400184b5244207dc14786ab08fd01ae301842508623c3c7ed8241091d013e1638f2d1e6a109c79e4027831a009a026c4b50021012e0c4800280871ae423f4041934e0f7c9458628807b11347d78012806b09b478184671e09008e2248253002500861fb80128023009c0ee80210022000c01a813d074e00f404281bf00824c24011404180060084008803d077e009c0ee8035027a0e9c17382bf0726054c3a98c0500861b7c020880300361c3473881330112498c19b83171a91010e01e80210006) (q (ReplayFast.packedGroup 6 0x18a063c0c71e2107d602a848083e310ec98441e194d629c40f08a628363298c9d98952823706c4890811a83df065c07f41e987662b3457c837d2612265c579816382c620a20f3cb87171a2e5c1d3837d0ada4c241e88a6b1056420c41a8d8916f61b7c0e4418791961ea4461415382a6061a0f2c18902f9078e329868883a711a4029413582963d8a088d189277a46242558332820b3f9c0828fd0804f2b540138aa4812729745488a9f09b22a6201bc111026a1ae40aa814b008200dc3b386b90276052c8ec8f7f0d824c3404984c300fa0bc41768210826b1ae40aa814b2256010206bc2411f15031e78681051e2900de35c81550296010402f91d9247a052c0aa813b0d7204ac05286ab0d82010402f912b00ee48bc01b827d0fb23dfa01bc04103223dfc02f8135245e488431b82a7006e16dc7388340806f00dc91081d2806f035c0638077244200dc0c0922f026a0cdc2db834083a724841ab82e08317135481641118d72040e0aa80ef829603ba078c0f101dd004e009805281fb062c028825081e3039c10680fc81cf03c40818ec101ce3b2a081c0f102060444811415992c6074a00ec01d0336056208ac11522721efa0f0c3e114c1077682b9063020a40ea094d0071ff6044475c40fda002401c0738ffa81df03bc816902301fa40e2077c129208603bc829412981ce041482540118252004207cc0f90021076e4708010836f06dc0084141828200420ead3ab002106560ca801083a71b6400841d1a34e00420bfc17f002101f603e801082c7058c00841cda1b600420e5d183002107264728010838b1e6c00841c190fe00420dfc3df002106963148010833f4214008418fa73e00420c6d0e30021062e2cd801083131494008416d8a5600420a9c59f002105262588010827716f400841398b720042087c57700210376008860f01f1036e0e98270812f12247f84045812e292201cc7590ea643ea002c011007207640eb8005008a1e1473380db03b6471c3fc80dd0c52043a06ec0110072075c00280450f0a399c3ab85e50b360e742bb820081b700443ab85e50b360e741cb8577273e08043724045802200142cd839d007207640eb87f9072e062c02280bf273e1b94265851901b600440ed82a5034619dc0b691d9096e323206dc011072e4e7c372859b0aee17943ab8200817f00442cd90f701b9011600880050f1600e40ec87f9072e149409c870723fe1b94087939e800b00443c2803903ae0e5c0c580bf008a24840f5813b000901160088039017e062c0eb813b03b204bc1cb86e501b605241a080448293075c09d81db03da392c0d184cd0592472407140db80221e2c06d813983b60a940d18e4b03de24fc008819b0b7e1b2206dc4cd05921b7411f80e2817f00443c286b2808b47240224005800a006a01cc011029204bc1a08039031a0a941cb818b017e1ae406d40bf802205240a58039025e0d0402282a5072e4e7c4b280be826700442cd857702a61b6409c855a81bb045c28e40dba39242ba01cc14b054a004401c8149072e08940c580db01ba42bc725906d04060a2c1e2813300be46ca06ec6ab01b700443fc8039072e08940c5828f051a41b41b3939f04ae080c10385b900220164064920b1082442c2bb81530ab6138439f819f01d900e6008814901b60e5c112818b0aee054c2cd81890072045c28d851d00be03744c782a504ae42bc00086ab0ab6442c1474189854a00441cb939f031615dc8368d090b36052406d822502a60a3c1458f2306c20d9c1e2898f0ab6017c26490b70a3d036e0088397044a062c09d81891bea0a942cd80db226e4e7c147828b06ce05b2099c01b02761ce40994005800a09747b94183830600420c6c2a5042d05260528148830717140d2417d830600420a4c39d007d01a600885c300d2004209fc37d049d00f610987f3007904e6032910a8253022c04190e281f3132c36c40f5801a0fcc02940eba0824d02029c01100a62b2c075878915e103ae0a48a6701ea2bbc07581af157503ae0518aa900a62b2c0978a4d029203ac53340f58472014e0c680f5149a0524533837b0022265c414882b02c61f3c02940f5802203d457880f90f162bba07cc14914ce0e940089309118604fc57440f581462aa400883930aee054c0a48a67074a1d542ce813915760afc1e0878115de2774984801b15d2130c01a40a3831e2b2c0a48a67002203e452680a315d204a4578813915761e0457789dd01ea09d400d40a3831e2b2c0a48a67074a4c2457780a300562bc207cc14914ce063c56583a500221414577817d15d203e43c08af082fb00440a48a67031e2b2c1d2850515de05f4414816301462bc20c7c011031e2934130878f15dd05260a4818d81422bc20a4c0a500220634565818b149a2bbc2b883a706f6004429e847d09d2039457486df210a073a09cc0a315de0df409c8245003504e60518aef074200449848ae9023208a407a86df11ca2aa2090d15f245d018e12d800c804f1bb400880a115ae018c87f802714c502863c28010804f062c524400d824229ec013801b002206fc54587810382130c00885250f024bec544800d14b6230c414907d150234dc2cb8a79118a251408980a0801b00440c58139029229040068a7883834bec5448a831dc6232c3d483e10f2e265c53c8a770496296a0dfc12114f6) (ReplayFast.packedGroup 6 0x55401d807500e600dc41b802902020314851834100a6269c01881d10ce60804084403b8296004c325817c806f04e401f803b0026028409581911ce200dc03a804300e6017c0a58155041e464c0c686a721f2197c2a8845b0952061400c83610a3a038c8e380e5202e3c940284059814a04ac56a4051814a04ac0508051093a2fe460090cd18310146052812b03f500fe01b8013025606440398e710296029432580a1007e059c3ec921921f21cdc2f6823100b2023c2a8845d00a2016a02fc0a502564c8c08f8197168d016e0a580a51e4a03ca02cc13902560a740a5813b0026192c0aa836906c60d6c1b88153006a144c222403f802639c40a580a102aa18c42f68231007e023c117820f0d4d00fe0a580130142117491384130d4d00de0098075025606441e184a904564b3c14586ab03ee07b407b40238b9e2c3a010c0a103dd004e095814b007e064402f83bf002600842a88037004601a402c81d500ed008e02f8037002600fc0c8807f0046400410680e6806f004c01f819100fe0efc05d4021802600fc0c8807f077e02ec0aa803f03220efc0328059244200840e6803680b3016402d8152804300840aa8063040e03ba032c155027d017e050801302aa052c02f873901fa04fc00980a100be1ce431b91c70349017e09c80130296017c0df854d222a03f40be405f8142052c011800b209a44ac0aa93a51dbe416406a90648027028400980a5160200fc5288261155a15c456781551606088c3d98887157e024432f814f08fe092a010c3e5004200fc0c8402587ca0acc0f740218d8a040c35b814b01420084021901b083e02ec1df8025001641a42468f48804b055400590588043009407e8020804b010c15683e50566004c050800d15321294567402182aa06243628040802b04e40aa81cb0cbe0092009c01302aa052c078401380be0054322803f099e055402191151efe49ac009915f00a600840d3405f802a191401f8155222a3dfc02f847f26fe0acc095814b032201940d582050251017e35c80148077055422c867103e90056021803f099e060c0908015002604d4052803b0306133c0aa930d1efe03ba01dc0150086004c0aa80b2802b00fc2678183024205540b8847f0cfe1a0c0818f7f00be4c3403b803b03420054059c14b0316077200ac03f099e060c090817102aa11fc341810300be01dc01d8f7f0cfe4c340d0800d01660054104814b018e077408284d501ad06860aa800d02961b040638f5704823d5209ac155026905c60aa86bb01dd01160dd81a1044a011201fc0a5007d05360b8823480a30144995404d809a1c920a4c1490601024e1de8092808f154c023405580aa0bf2087c6490299037600b80dc80ff062403f404b821e012a11ec64b1a81083e02692be80d70f0c035407190f601c20eac05108c905b60b682bc83330acc3ea418780a24b920b3c1550d9101f60c4807c825f06240ea41018d06464a068c05109cd011e2a080468127075c1c980d906760afc06881010c1d00fe097804f007e0284042c08507660e9456b408594c60e9c539403f810a00fc0978093013f028456b4093810a00fc04980a1161d024e042803f00e2061c18a80a116050216038812f009e29c41078a62807f01c4097804f013e00ac0cc8092805706bc0158ab7010a00fc006402b835e059c5808ac5005619b45594167855a0df498487f103ae2afa04fc071025e013c0cc8093073a003415685990ede06bc04292fb0fe24d140eb823d26122b12042cad5159e2adc1c38ee3013e2302038c14b00e20554042815501e101c60aa80a501fa01f402081a502ce04e40c48cb111c601c2073c15501cd09466978a7284470df41118b0283e707cc587424fa0c20704383424b80a600345678b01056e2c0a124c1bb0342047c122c595268a0a7a032d26b222a01940a940bb8176107c0a942438062014a11fc4fb1e510126024800c803b154400e423d957e1c645814107821e041a0cecc69033a319211ccd7516dd08de5c9816318b505e653180bd817a2a420b1c59702f20f540368163046b02f404940f781ee0032119cc3902322e22118c07500e600620ccc5e10085055e08e834b2735036e0ab81a30cfa19cc06d402d83322f42012c0250059046e2fb811a8453123402140238036008c0214225874e4c22111d0cd008507a6008908083cf0f5484888a6828b013c599413f888e039a021c12b159a010c09580a5014204fc00d804f15f603fc2e7837d16a904fe00d813f18c23a1c5c3413f827e32244ee8b98827f3a1c07f837d172d010e021812b1599010e0528af901422bec1be83a707a220ac021804f027e0714527413f874e4c245794043814a04ac0f483a72612010c089837d07a220ac8418829119a04e40a580a50256055453581c523ae2c4c386928f0a6619840f3404386fa0e9c1e8882d0f9220ac0a580a50256055409f8a6b0986071458981e721da03940b38145008507be02281ef03410076264801c8443043c884421d85520a44967835b015f02bc0c741ada5f600340f481ad0126058c1e840fd831203f210dcb930cce2db210bcf4d1e823b9c0548f32841f4c24535420ba646091a0fecacf00a600340798b01065e29420fdcb27163e2c841f08b2483f315c42b68b5282873bb40a18ea283e74c24581404580a6011453d406383e6)))) (q (q (ReplayFast.packedGroup 6 0x52c09d80130c9600a400b800901ba0d342098371000203241468213009e1aac00a803125a20122014c13903ae0ef4001804d02560a740a5813b0026192c0aa8005003206a4041822b03220a34355869f003a057c0208445003e0004101855b0a2a144c955401f827204ac14e813b014a004c32586110422093c26180490ab500160a580130c96055403a8040800704e4095829d029604ec009864b02aa007c0148003077a075c091836906e2156c0238444800704e400f8899000a1aac014801d0d16000c027804d0276004c05085d7002a00d409b81b3005500d609c801302aa192c0a5804100ea04ec014801f1132005405080050d5600742eb8003009e013400b84cb069a14741af867721ee02ba015c0a50256028404281e1005601440f98232803b04e4095829d0276007411d4029829600d4026800500521aac791806302aa004c325814b0082080c0aa8242806b04e42ab8551003e001434d86ab000604ac14e814b02760294009864b0142055404983bd03ae048c0c98369045600d40ca87070776066c308810f0082080c3078110809b052c009864b02aa0492014c0130c96007c00181950ebe0e742a880050d561a2c027814b025605540148041232601d411891c9009a0ca4071811300a3029409580a1010a07846b681f315ad013600981550c96052c0208075014a04ac05083410e0e08440e385d701d900a6009864b032a1d7c2ab80a5050e0a0c0b0870705060a1c355814b0026192c0aa8041232607b4118816b0c2247f40cd4005803e000c0a580a50026192c0aa8167208a0a3c0ec804103ee00a41eb80050ebe06540838707230e085c80682292039001609c86530aae013c09d800504020142014c01f051e0554009864b0296000c0b3804103da07dc03a844503b22264027812b053a04ec0528015005247240b5807d043a0d841b382f30a2a00da014c13900260554325814b008201d48228899009e0294050826b02de08c4083921909961cdc05f8220800b02941eb81e304aa001200fc043027200a40aa80130c96052c020820f003e1a2c0b38003009e04ac14e813b014a01b403e804d002a148402d8f29040601c4032839305f617e41b6908f00d101c60a58f4680cb02948c3404d80da01f4014801302aa192c0a5804100ea083c00f868b02ce000c02780a507ae070438392e3009a01948c3807680db00a400981550c96052c0208075041e049c00f868b02ce000c027813b025647240368015009a116c08392e280db04e40958003009e4724014801302aa192c0a5804100ea007c3458167053a04ec03681a500e2482c08b92b50ab601cc6698d1d1a5a02a46924073814a055424691871cd501c609c80030026192c00f868b02ce00a403681a502d204ac02791c9029605541078127053a04ec05280fb03fe01c43068073011e0da41b183711a2200d419d84bb00d205340f040698256028403493052682165c2f081af00f6114c5f8407b814a04ac0509305268205444d485e1035e1f6c5fc863517e901de009864b02aa085a039c02902aa004c325814b041e049c00f868b02ce000c027806500a20cec79440718d12078c046406d814a4864290860b07e100a609c801302aa192c0a5804100ea083c093801f0d16059c001813b047a19cc0188201012a080c11f401f8076007c10180290026000c027814b014a04ac32580a100e201b42ca807325ea0694076814d0e1a06c2039c14b014a04ac03e814d260a3f1a038c14b1e51007e01480130076000c027814b014a04ac325803f0826013400f91c900fa01c40b3852100b63d12038c01f0052000c009803f082604ac02791c900fa0294050926d0d4e1754381805b00d203ac982406982963c9a02dc14b014a04ac0a68a6b260a112a00fc139000600ec009803f08260134014804f0276028400f86a70eb2195c32c834d011e08c200fc0a5025602840aa805b00da01ec0349305003e070c0d640699fa63f840e98f0080cb029403d9219029604ac2a881e304be061c0a68a6b260a1bac7f6405b8026192c0aa8f3f1e623d2c0548ee480a3052c05081370bae4aea026c139002601cc03a812b053a052c09d864b0142005422d84590d4e059c03c83d700ce041c13c403f8026052c3258155088900a609c8013007601cc03a8003009e04ac14e813b01420e5c014803f0332025407080df025a0f240188034807f04e401d80290226000c1cb801300e601d4037804f02560a740a5813b014a02840008203036a06e401f8551009a1c1c90e807103a200d4072839f00a201b47944051911a3a744694029802601cc03a8003029604ec0528029000206d40dc803f257646e4026c5510296004c068887b027204ec009864b01d2013400b8201256a195c0b3404d872e1b9410c818e807f04e41a68516805304e41cb801300e601d40a5813b0332025400b84cb01f203142098259256a036a00fc12b01424c149a080bd2081000e009812b0322055432580291ce204ec050820f003e000c00a847508b21a9c0b3401f8272004c325814b02aa00a4300812b053a04ec05880ad044e021c018855b099201342a380130c96052c0aa844500521804056808702560a7409d80b1006214540c88e71014a007c1a0807d006f1c1c076403180261d5c0268676805304e409581911ce2052c09d80a50026) (ReplayFast.packedGroup 6 0x2904016831302920082003c0030002006c0a580a50256004c0508ad715aa0ec404c82cb009e014c5248149053d000e000801b02560a740a580a5002602845488ad715aa0264013804f0786292414f80b90292003404d8052800304ac00082ad00062a44003804f0086000c00082ad05660a5c09580a1001a05e409e8ad6800f000c09580a10012001c56b400980060004156812b1521001e00082b3001a010c6ba88d12106001c0018001014a04ac94c8053000a0a7a003c0590007010c00180a501422c3c000829707aa20a44668003055a02946ba8a9e800704e41be8001055a0acc14b80a50256004c05083d51056420c00180430012064400381b30e1a003c172823702c6086c3fb400f80021b04026801302da0b42003c043052e0ab4052812b0142058c00340098002010c36082ad009a0554027800f000a0024738920d036e00a2007c04f00020a5c1ea882b21061f3c15980a501e9000e000829707aa20ac1be82b30142044c001804f02f639c40218009038a05040028b39219a2d4a004c0a102560ab405380a503e60a5c1ea837d10522334156800f05c9001636082b30296004c32581550e6a464c22d86010155000e000829707aa20a4466907d0d820ab409580130c9602840c8843b008605dc0018007000a42942b680090e6a05b40f2845b0461002615682b3014208e410d4007814207c453540058dbe000414b83d5105a1f240cf80e5028d000e095819100020a5c1ea882b2106004c8b681e70fee1b7c53581c9202e028c5bc4001800600044498139000e013c00284c30002000c0a58013025e06cc0608132800f04e400284c30002000c095829d002602840c8817b025e06cc20980c1238e1cdc03090170bca48ca002c001000601340a5813b0256004c0508043112600140ba8007007601bc0048413002a00448c981e9257608c432f8079009e1c3436d92a301ca006400f849d166e2d2406980331689007e052812b168e082c631401980be0b9400bc0a1014a2c0c1398b0e801304e4009803b00ea01bc0038003009a000400281751126010c05b814b014a04ac32580a102b203e422b851f02ce0064309930d0c721c3404480090982084400f8191009607041cf80e5002e010c052812b0b2a21140d8401f809e030c00f814b0256028400ed3411f8d002602180b7029604ac050834104060b3400e80cd009e007c9a080091dfd007e02f812b014a091200ec20302560d04037804300d6431c1cf932101ca005c6c08e4311a5005e052812b0142005c5358b9f26122e2200bc0a102e6046456340098026192c0b3815b005e046c7ed809721b1001e0028003009a00040ba8101002500160008003008604ac14e814b02760294009864b000a001c01480cd01060224027803f001200c48518515068200da004c0a10256029c0a580451dfe4d042ca800911a21dd4007cd75001d002605287cf210603d2003c139000600140008893009a052c09d812b0026192c0508155000e1aac34f869b051200742eb80410a3a01d42a984cb045a06448b0815f003e06f41498203002d001e0a580130c9605540208013007e104c325816704c6000c0028001014a028403a8007235a486429087370012005c101802b0296004c325815500723ec47f58eff1faa3f8c3588ff28073004c3258155007240f478e8fab20ba11a408a403982963c642b38fa68057098c0a5802b1fde052c009864b0e823f9a015c14b0026192c01587411e2a13447d1402b805600d4268805308d23e3a01ac14b1e3500ae0a5815520b1005e0a580130c9603b2004c0130296192c0fb80ec800f04e4095829d0276068c0189282800b004c3258417124a059a000c039000600140048029000e020c01581df006a005c026911b019a00fc02780010992144402380450346085412d81eb05b50116052812b014201140fe4047800a000c01480070072020c015803f0002144400b80cd009e042c88d814b028607dc45b82651dd5000609c8003000a00a400b8039000e0334027810b22360024041802b03be00d4095829d029604ec05280a10ab614741b6835f000220dc18e82f303fa09940228eea807304e40018005001200a400380830056077c01a812b053a04ec009864b0986156c01881a500ae00e40b34035827204ac14e814b0276004c03380548057000c00280cd0006001401480890106005c003800902560a740a5813b014a004c32580a102aa013c0bd818101b20424015855309861324383803504ca00fc28a833306a20104101825703fa01147798eef0e823bc201ac0130c9605540db80550d560cb2015c139009e000c0028029002e001c0c0817b01b204240218083001204ac14e814b0276029400980a10ab6146c28e8757106e104c386817f00aa092421f4029809a032a004c04d0116032a002c003009a00a40458009000a0062004c1390052155c2a8845103ae0ef400180b7009a052c052812b0026192c05081550012037449e812d0802104c072851d01b2010c885809d0e1a1cac027846100f204340b39193099e1a2c142809112720dd40158047093e14cc024814902ba067461687d10262204c01a4049814a04ac0508b4916ba27d459a40478256004c050885510b21f3c40887a902ba2d240ab8b34806b0d2c08e402b8b2a1f843b840298272075c1de8003009a)) (q (ReplayFast.packedGroup 4 0x22006c003000e0df4000801b01fe000c003837d0002006c0508d2f001a013c539400d801a028455a400d800e02841904007814a028458780070006000400d80a51382173c743814516f9001e0038001003602940068a571d0e013c538400d8006000400d80a501422d740278b9f13fa0e942078d2f01ca1f741a283db04de206412640098002073a003c0030002006c05280a10045000e052812b15aa001c000801b014a04ac00480030d5a009a001c0070566004c004823d0d16118400182630002052c052812b0c9602840aa800d036a003c1c4814f0f72029c0b2803d11a21dcc03782470339003e00380090d0604ac009800f0dbe076c069400f8002006c001812b01420bbc5a4400d8006000400d812b014200345a4821f16590036004814b014a04ac0098149066a02d43fe40098006000400d812b001a087c55280010036000c0068dd911a2002400382b3025606d43dc8a48801b04ac04f40098256028456b8007072e013c15980030002006c0958dd907623a1c10f88d111a62e145bb908310321e942b681b50012197c12c8d7b044e1af413782d316fd002602780070566000400d812b0026192c3b1875d068a1b7c243808106762dfa003c0030002006c0a580a50256004c050800717a62f446ec8e8711a22d843e7804f00be) (q (ReplayFast.packedGroup 3 0x4ac0c88005001200340a580a106760afc00e8013007601d46dc80010c96075c067822b0e910046004800d000e0284008814f14b10046001800d036a0014004800706fa028400883d100ba20aa008c12b053a02841cf80b9014d003e000801b025602c4010800d0002052c0508f0706761ce40058f1a800b002400680010036052c05082b30022001401280b11e0e0cec0074005855a000c0508421000600440028009014a02840f94011855a0a5c0048003000e0df4000801b0142013c21d83d3105241f42078a72801f028409582ad014e000439c82b3000e000c00d81f9004a02c498782ab00690026001800706fa) (ReplayFast.packedGroup 1 0x1402780090006001c1be8001003602841284005801200140508a58800b0014008800f0012000c003837d0002052c00980a10292002c00b40058022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35386 : (runProg 6 (evenMask 217) (s35386,get4 s35386 0) p35386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h28 h44 h60 h64 h72 h76 h80 h84 h98 h103 h120 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35386 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R (R Z7698 u28 28) u44 44),(R u1 Z3 1)⟩,⟨(R u84 Z1028 84),Z4582,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨(R u49 Z2531 49),(R Z6500 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z218,Z3758,Z218,Z218⟩,⟨Z1186,(R (R (R Z4805 u8 8) u72 72) u103 103),Z1186,Z1186⟩,⟨Z1974,Z5805,Z1974,Z1974⟩,⟨(R u120 Z2775 120),Z6658,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z502,(R (R Z4006 u8 8) u72 72),Z502,Z502⟩,⟨Z1374,(R (R Z4887 u8 8) u72 72),Z1374,Z1374⟩,⟨(R Z2214 u44 44),Z6088,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,Z6978,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z758 80),Z4313,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),Z5249,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6350,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 Z3293 128),(R Z7505 u44 44),(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7733 u98 98),(R u65 Z34 65)⟩,⟨(R u29 Z1056 29),(R Z4623 u103 103),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1817 u103 103),Z5606,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2588 49),(R Z6538 u98 98),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z283,Z3813,Z283,Z283⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R Z4825 u8 8) u72 72),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u120 Z2822 120),(R Z6721 u98 98),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z524,(R (R Z4025 u8 8) u72 72),Z524,Z524⟩,⟨Z1400,Z5104,Z1400,Z1400⟩,⟨Z2240,Z6136,Z2240,Z2240⟩,⟨Z3016,Z7082,Z3016,Z3016⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5418,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2420 109),Z6386,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,Z7544,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3642,(R Z7761 u98 98),(R u65 Z69 65)⟩,⟨Z1107,(R (R Z4753 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨(R (R Z2651 u20 20) u56 56),Z6572,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3873,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1286 93),(R (R Z4843 u8 8) u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,Z6010,Z2107,Z2107⟩,⟨(R u128 (R u120 Z2881 120) 128),(R (R Z6841 u44 44) u98 98),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,⟨(R (R Z1462 u76 76) u124 124),Z5137,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2314 109),Z6182,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u60 Z3054 60),Z7149,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z926,Z4436,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5445,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),Z6426,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3388,Z7625,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3696,Z7810,(R u65 Z125 65)⟩,⟨Z1147,(R (R Z4772 u8 8) u72 72),Z1147,Z1147⟩,⟨Z1924,(R Z5731 u103 103),Z1924,Z1924⟩,⟨Z2742,Z6608,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3979 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,(R (R Z4863 u8 8) u72 72),Z1343,Z1343⟩,⟨Z2172,Z6054,Z2172,Z2172⟩,⟨(R u60 Z2947 60),Z6872,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z694 u16 16),Z4200,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),Z5211,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z6238,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3181 u64 64),(R Z7249 u98 98),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z979,Z4506,Z979,Z979⟩,⟨(R u128 Z1650 128),Z5480,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2513 113),Z6462,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z7663,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R Z7706 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z1032 84),Z4588,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1782,(R Z5551 u103 103),Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z6510 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1193,(R (R Z4811 u8 8) u72 72),Z1193,Z1193⟩,⟨Z1983,(R Z5837 u103 103),Z1983,Z1983⟩,⟨Z2785,Z6668,Z2785,Z2785⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4011 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1378,(R (R Z4893 u8 8) u72 72),Z1378,Z1378⟩,⟨Z2222,Z6102,Z2222,Z2222⟩,⟨(R Z2996 u124 124),(R Z6987 u28 28),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4319,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1510 29),Z5267,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),(R Z6358 u28 28),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 Z3300 128),(R Z7523 u98 98),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7737 u98 98),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z4644 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1822,Z5623,Z1822,Z1822⟩,⟨(R u113 Z2602 113),(R (R Z6544 u44 44) u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z293,Z3824,Z293,Z293⟩,⟨(R u120 Z1231 120),(R (R Z4829 u8 8) u72 72),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2041,(R Z5986 u28 28),Z2041,Z2041⟩,⟨(R u120 Z2867 120),(R Z6772 u44 44),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z550,(R (R Z4029 u8 8) u72 72),Z550,Z550⟩,⟨Z1404,Z5114,Z1404,Z1404⟩,⟨Z2273,(R Z6144 u44 44),Z2273,Z2273⟩,⟨Z3038,(R (R Z7121 u28 28) u44 44),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4386,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5422,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2435,Z6396,Z2435,Z2435⟩,⟨Z3339,(R Z7550 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,Z7774,(R u1 Z90 1)⟩,⟨Z1114,(R (R Z4757 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z1867 u98 98),Z5679,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u120 (R u84 Z2667 84) 120),Z6580,(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3878,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z4849 u8 8) u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),Z6018,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z2889 120),Z6848,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4146,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1472 29),Z5147,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2318 109),(R Z6190 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,(R Z7156 u44 44),Z3105,Z3105⟩⟩,⟨⟨Z936,Z4444,Z936,Z936⟩,⟨Z1604,Z5455,Z1604,Z1604⟩,⟨(R u49 Z2491 49),Z6434,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3434,(R Z7637 u28 28),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3710,(R Z7828 u44 44),(R u65 Z129 65)⟩,⟨Z1154,(R (R (R Z4776 u8 8) u72 72) u103 103),Z1154,Z1154⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R Z2755 u56 56),Z6616,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u12 Z462 12),(R (R Z3984 u8 8) u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1347,(R (R Z4869 u8 8) u72 72),Z1347,Z1347⟩,⟨(R Z2184 u98 98),(R Z6064 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u60 Z2957 60),Z6905,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u80 Z709 80),Z4208,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),Z5216,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2335 45),Z6246,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3196 128),Z7312,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u84 Z1016 84),Z4546,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5493,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z6470,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3495,(R Z7668 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3564,(R (R Z7712 u28 28) u44 44),(R u65 Z25 65)⟩,⟨(R u84 Z1037 84),Z4596,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1791,(R Z5559 u103 103),Z1791,Z1791⟩,⟨(R Z2574 u98 98),(R Z6518 u28 28),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z247,Z3769,Z247,Z247⟩,⟨Z1198,(R (R Z4815 u8 8) u72 72),Z1198,Z1198⟩,⟨Z1990,Z5939,Z1990,Z1990⟩,⟨Z2804,Z6681,Z2804,Z2804⟩⟩,⟨⟨(R Z511 u76 76),(R (R Z4016 u8 8) u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R Z1383 u28 28),Z5060,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,Z6118,Z2229,Z2229⟩,⟨(R u60 Z3002 60),(R Z7009 u44 44),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4332,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5283,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2394 45),Z6368,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),Z7531,(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R Z7743 u98 98),(R u1 Z42 1)⟩,⟨Z1091,Z4656,Z1091,Z1091⟩,⟨Z1830,Z5654,Z1830,Z1830⟩,⟨(R u113 Z2612 113),(R Z6552 u98 98),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3858,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u84 Z1238 84),(R (R Z4833 u8 8) u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2067,Z5994,Z2067,Z2067⟩,⟨(R u120 Z2872 120),Z6821,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z556,(R (R Z4042 u8 8) u72 72),Z556,Z556⟩,⟨Z1409,Z5118,Z1409,Z1409⟩,⟨(R (R Z2294 u76 76) u124 124),Z6152,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3044,(R Z7133 u98 98),Z3044,Z3044⟩⟩,⟨⟨(R Z907 u20 20),Z4396,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),Z5430,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6410 u98 98),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3353,Z7575,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3675,Z7789,(R u1 Z100 1)⟩,⟨Z1127,(R (R Z4761 u8 8) u72 72),Z1127,Z1127⟩,⟨Z1871,Z5716,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6588,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3882,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1316,(R (R Z4853 u8 8) u72 72),Z1316,Z1316⟩,⟨Z2145,Z6030,Z2145,Z2145⟩,⟨(R u49 Z2907 49),Z6852,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4164,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1476 29),Z5163,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2322 109),Z6200,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7203,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z958 u20 20),Z4464,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5462,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2505 49),Z6442,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3454,(R (R Z7645 u44 44) u98 98),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3719,(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1164,(R (R Z4782 u8 8) u72 72),Z1164,Z1164⟩,⟨Z1948,Z5774,Z1948,Z1948⟩,⟨(R u120 Z2763 120),(R Z6630 u44 44),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z3996 u8 8) u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1353,(R (R Z4875 u8 8) u72 72),Z1353,Z1353⟩,⟨(R Z2188 u98 98),Z6072,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2964,Z6914,Z2964,Z2964⟩⟩,⟨⟨Z724,Z4219,Z724,Z724⟩,⟨(R u93 Z1497 93),(R Z5227 u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2339 45),Z6260,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3232 u64 64),(R Z7350 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1020 84),Z4553,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5523,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),Z6478,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3501,Z7674,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R Z7721 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z1041 84),Z4616,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1812 u103 103),Z5586,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),(R Z6533 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3793,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1203,(R (R Z4819 u8 8) u72 72),Z1203,Z1203⟩,⟨Z1996,Z5966,Z1996,Z1996⟩,⟨(R u120 Z2815 120),Z6690,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4020 u8 8) u72 72) u103 103),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1391,Z5092,Z1391,Z1391⟩,⟨Z2236,(R Z6128 u28 28),Z2236,Z2236⟩,⟨(R u60 Z3006 60),(R Z7019 u44 44),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4340 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5291 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2398 45),(R Z6376 u44 44),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3319,Z7540,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R (R Z7748 u44 44) u98 98),(R u65 Z63 65)⟩,⟨Z1101,Z4702,Z1101,Z1101⟩,⟨Z1849,Z5662,Z1849,Z1849⟩,⟨(R u113 Z2616 113),(R Z6560 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z314,Z3863,Z314,Z314⟩,⟨Z1254,(R (R Z4839 u8 8) u72 72),Z1254,Z1254⟩,⟨(R (R Z2078 u72 72) u103 103),(R Z6002 u44 44),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z6832 u28 28) u44 44),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4047 u8 8) u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1440,Z5129,Z1440,Z1440⟩,⟨(R u45 Z2301 45),Z6160,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3048 u124 124),Z7143,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u84 Z922 84),Z4422,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),Z5441,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6418,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3373,Z7603,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3688,(R Z7801 u44 44),(R u65 Z115 65)⟩,⟨Z1143,(R (R Z4767 u8 8) u72 72),Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z5723,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R Z6602 u44 44),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3886,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1333 u28 28),(R (R Z4859 u8 8) u72 72),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2158 u44 44),Z6046,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2933 113),Z6858,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4187,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5176,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2326 109),Z6212,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7235,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z968 84),Z4486,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1640 80),Z5471,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),(R Z6454 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3460,(R Z7653 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3735,Z194,Z194⟩,⟨Z1172,(R (R Z4801 u8 8) u72 72),Z1172,Z1172⟩,⟨Z1970,(R Z5794 u103 103),Z1970,Z1970⟩,⟨(R u120 Z2771 120),(R Z6638 u44 44),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z478,(R (R Z4000 u8 8) u72 72),Z478,Z478⟩,⟨Z1357,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1357,Z1357⟩,⟨(R Z2210 u44 44),Z6080,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2982,Z6951,Z2982,Z2982⟩⟩,⟨⟨(R Z748 u16 16),Z4246,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5238,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2360 109),Z6272,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3237,Z7390,Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4560 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1734,Z5530,Z1734,Z1734⟩,⟨(R u49 Z2527 49),Z6486,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3527,(R (R Z7689 u28 28) u98 98),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3542,(R Z7702 u28 28),(R u1 Z18 1)⟩,⟨(R u84 Z1029 84),Z4584,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1770,Z5541,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z6502 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1187,(R (R Z4806 u8 8) u72 72),Z1187,Z1187⟩,⟨(R Z1975 u98 98),Z5806,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u120 Z2776 120),Z6660,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z503,(R (R Z4007 u8 8) u72 72),Z503,Z503⟩,⟨Z1375,(R (R Z4888 u8 8) u72 72),Z1375,Z1375⟩,⟨Z2217,Z6092,Z2217,Z2217⟩,⟨(R Z2993 u124 124),(R (R Z6982 u28 28) u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4314,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),(R Z5250 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6352,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3294 128),(R Z7514 u28 28),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨Z35,Z3594,(R (R Z7734 u44 44) u98 98),Z35⟩,⟨(R u29 Z1057 29),(R Z4624 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1818,Z5608,Z1818,Z1818⟩,⟨(R u49 Z2589 49),(R Z6540 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z290,Z3816,Z290,Z290⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R Z4826 u8 8) u72 72),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨Z2031,Z5980,Z2031,Z2031⟩,⟨Z2828,(R Z6724 u44 44),Z2828,Z2828⟩⟩,⟨⟨Z528,(R (R Z4026 u8 8) u72 72),Z528,Z528⟩,⟨Z1401,Z5106,Z1401,Z1401⟩,⟨Z2241,Z6138,Z2241,Z2241⟩,⟨Z3018,Z7087,Z3018,Z3018⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4370,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5419,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2421 109),Z6388,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3331,(R Z7546 u44 44),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3644,(R Z7769 u44 44),(R Z87 u98 98)⟩,⟨Z1108,(R (R Z4754 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1862,Z5671,Z1862,Z1862⟩,⟨(R u120 Z2660 120),(R Z6574 u44 44),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z340,Z3874,Z340,Z340⟩,⟨(R u93 Z1287 93),(R (R Z4844 u8 8) u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),Z6012,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z6842 u98 98),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u12 Z567 12),Z4138,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1468 29),Z5139,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z6184,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),Z7150,(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z927,(R Z4438 u103 103),Z927,Z927⟩,⟨(R u93 Z1593 93),(R Z5446 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6428,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3390,(R (R Z7633 u28 28) u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3699,(R Z7820 u44 44),(R u65 Z126 65)⟩,⟨Z1148,(R (R Z4773 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1930,Z5736,Z1930,Z1930⟩,⟨Z2743,Z6610,Z2743,Z2743⟩⟩,⟨⟨Z455,(R (R Z3980 u8 8) u72 72),Z455,Z455⟩,⟨Z1344,(R (R Z4866 u8 8) u72 72),Z1344,Z1344⟩,⟨Z2175,Z6056,Z2175,Z2175⟩,⟨(R u60 Z2950 60),Z6876,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4202,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),Z5213,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z6240,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3182 u64 64),(R Z7265 u44 44),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z980,Z4510,Z980,Z980⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5486 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2514 113),Z6464,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z7664,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7707 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z1033 84),(R Z4591 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1783,Z5552,Z1783,Z1783⟩,⟨(R u113 Z2553 113),(R Z6512 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3764,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1195,(R (R Z4812 u8 8) u72 72),Z1195,Z1195⟩,⟨Z1984,Z5879,Z1984,Z1984⟩,⟨Z2787,Z6674,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4012 u8 8) u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1380,(R (R Z4896 u8 8) u72 72),Z1380,Z1380⟩,⟨Z2223,Z6106,Z2223,Z2223⟩,⟨(R Z2998 u124 124),(R Z6992 u98 98),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u80 Z807 80),Z4322,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1527 93),Z5270,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2385 45),(R Z6362 u98 98),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R (R Z7524 u44 44) u98 98),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7739 u98 98),(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z4647 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1824,Z5624,Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R Z6546 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u84 Z1232 84),(R (R (R Z4830 u8 8) u72 72) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5988 u28 28),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z6797,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z551,(R (R Z4030 u8 8) u72 72),Z551,Z551⟩,⟨Z1406,Z5115,Z1406,Z1406⟩,⟨Z2279,Z6146,Z2279,Z2279⟩,⟨Z3041,(R Z7128 u98 98),Z3041,Z3041⟩⟩,⟨⟨Z883,Z4388,Z883,Z883⟩,⟨(R u29 Z1565 29),(R Z5423 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6402,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3341,Z7554,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7776 u44 44),(R u1 Z91 1)⟩,⟨Z1116,(R (R Z4758 u8 8) u72 72),Z1116,Z1116⟩,⟨(R Z1868 u98 98),(R Z5680 u103 103),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u120 (R u84 Z2673 84) 120),Z6582,(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3879,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1304,(R (R Z4850 u8 8) u72 72),Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z6020,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2893,(R Z6849 u44 44),Z2893,Z2893⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4147,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1473 29),Z5148,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2319 109),(R Z6192 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7159,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z953,Z4446,Z953,Z953⟩,⟨Z1606,(R Z5456 u103 103),Z1606,Z1606⟩,⟨(R u49 Z2494 49),Z6436,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3439,(R Z7638 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,Z7835,(R u65 Z130 65)⟩,⟨Z1155,(R (R Z4777 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1940,Z5754,Z1940,Z1940⟩,⟨(R Z2756 u56 56),Z6620,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z465,(R (R Z3990 u8 8) u72 72),Z465,Z465⟩,⟨Z1348,(R (R Z4870 u8 8) u72 72),Z1348,Z1348⟩,⟨Z2185,Z6066,Z2185,Z2185⟩,⟨(R u60 Z2958 60),(R Z6906 u28 28),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4210,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1494 93),Z5220,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R Z6252 u28 28),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3197 128),(R Z7313 u44 44),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u84 Z1017 84),Z4547,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5497,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z6472,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3496,(R Z7669 u44 44),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3566,(R (R Z7715 u28 28) u44 44),(R u65 Z26 65)⟩,⟨(R u84 Z1038 84),Z4600,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1799,(R Z5564 u103 103),Z1799,Z1799⟩,⟨Z2575,(R Z6520 u28 28),Z2575,Z2575⟩⟩,⟨⟨Z255,Z3771,Z255,Z255⟩,⟨Z1199,(R (R Z4816 u8 8) u72 72),Z1199,Z1199⟩,⟨Z1993,Z5954,Z1993,Z1993⟩,⟨Z2805,Z6682,Z2805,Z2805⟩⟩,⟨⟨Z512,(R (R (R Z4017 u8 8) u72 72) u103 103),Z512,Z512⟩,⟨(R Z1384 u28 28),(R Z5065 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,Z6120,Z2230,Z2230⟩,⟨(R u60 Z3003 60),Z7014,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4334,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1532 93),Z5284,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2395 45),Z6370,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),(R Z7532 u44 44),(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7744 u98 98),(R u1 Z44 1)⟩,⟨Z1095,Z4666,Z1095,Z1095⟩,⟨Z1831,(R Z5655 u103 103),Z1831,Z1831⟩,⟨(R u113 Z2613 113),(R Z6554 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z298,Z3859,Z298,Z298⟩,⟨(R u120 (R u84 Z1240 84) 120),(R (R Z4836 u8 8) u72 72),(R u120 (R u84 Z1240 84) 120),(R u120 (R u84 Z1240 84) 120)⟩,⟨(R u120 Z2068 120),Z5996,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2873 120),(R (R Z6829 u28 28) u98 98),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z557,(R (R Z4043 u8 8) u72 72),Z557,Z557⟩,⟨Z1410,Z5125,Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z6154,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3045,(R Z7134 u98 98),Z3045,Z3045⟩⟩,⟨⟨Z908,Z4414,Z908,Z908⟩,⟨(R u29 Z1569 29),Z5431,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z6412 u98 98),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3357,(R Z7585 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3680,(R Z7797 u44 44),(R u1 Z101 1)⟩,⟨Z1138,(R (R Z4762 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u45 Z1873 45),(R Z5717 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2713 113),Z6592,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3883,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1327,(R (R Z4854 u8 8) u72 72),Z1327,Z1327⟩,⟨Z2154,Z6032,Z2154,Z2154⟩,⟨(R u113 Z2921 113),Z6854,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4167,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1477 29),Z5164,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),Z6202,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7207,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),Z4466,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5463,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3455,(R Z7648 u98 98),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3722,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1165,(R (R Z4783 u8 8) u72 72),Z1165,Z1165⟩,⟨Z1954,Z5778,Z1954,Z1954⟩,⟨(R u120 Z2764 120),(R Z6632 u44 44),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z3997 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1354,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1354,Z1354⟩,⟨Z2189,(R Z6074 u44 44),Z2189,Z2189⟩,⟨Z2965,Z6915,Z2965,Z2965⟩⟩,⟨⟨(R Z745 u16 16),Z4220,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1499 93),Z5233,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2356 109),Z6262,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3233 u64 64),(R Z7351 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4555,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5524 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3503,Z7675,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3578,(R Z7725 u28 28),(R u65 Z30 65)⟩,⟨Z1042,Z4618,Z1042,Z1042⟩,⟨(R Z1813 u103 103),Z5596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2579 49),(R Z6534 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1223 u20 20) u56 56),(R (R Z4820 u8 8) u72 72),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z1999,Z5968,Z1999,Z1999⟩,⟨(R u120 Z2817 120),Z6692,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4022 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1394,Z5093,Z1394,Z1394⟩,⟨Z2237,(R Z6130 u98 98),Z2237,Z2237⟩,⟨(R u60 Z3007 60),(R Z7020 u44 44),(R u60 Z3007 60),(R u60 Z3007 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4344,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1536 93),Z5297,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2409 109),Z6378,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3320,Z7541,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R (R Z7751 u44 44) u98 98),(R u65 Z64 65)⟩,⟨Z1102,Z4706,Z1102,Z1102⟩,⟨Z1850,Z5665,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R Z6562 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z316,Z3864,Z316,Z316⟩,⟨(R u29 Z1255 29),(R (R Z4840 u8 8) u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z6004 u44 44),Z2083,Z2083⟩,⟨(R u120 Z2878 120),(R Z6837 u28 28),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4048 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u84 Z1441 84),(R Z5130 u103 103),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2302 45),Z6162,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3049 u124 124),(R Z7145 u44 44),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u84 Z923 84),Z4426,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z5442,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u80 Z2474 80),Z6420,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3375,(R Z7605 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,Z7803,(R u65 Z116 65)⟩,⟨Z1144,(R (R Z4769 u8 8) u72 72),Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2726 113),(R Z6603 u44 44),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3938,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,(R (R (R Z4860 u8 8) u72 72) u103 103),Z1335,Z1335⟩,⟨(R Z2159 u44 44),Z6048,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2934 113),Z6861,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z671,Z4188,Z671,Z671⟩,⟨(R u93 Z1486 93),Z5182,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2328 109),Z6218,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3158,(R Z7240 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u84 Z969 84),Z4488,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5472,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2510 113),(R Z6456 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3462,Z7654,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3737,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1177,(R (R Z4802 u8 8) u72 72),Z1177,Z1177⟩,⟨(R Z1971 u98 98),(R Z5795 u103 103),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u120 Z2772 120),(R Z6640 u44 44),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z491,(R (R Z4002 u8 8) u72 72),Z491,Z491⟩,⟨Z1358,(R (R (R Z4882 u8 8) u72 72) u103 103),Z1358,Z1358⟩,⟨(R Z2211 u44 44),Z6082,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2989,(R Z6952 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z755 80),Z4247,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R Z5239 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2361 109),Z6274,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3242 128),Z7493,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u84 Z1025 84),Z4564,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨(R u49 Z2528 49),(R (R Z6494 u28 28) u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3528,(R (R (R Z7690 u28 28) u44 44) u98 98),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R Z7703 u28 28),(R u65 Z19 65)⟩,⟨(R u84 Z1030 84),Z4586,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1773,Z5542,Z1773,Z1773⟩,⟨(R u113 Z2549 113),(R Z6504 u28 28),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1190,(R (R Z4807 u8 8) u72 72),Z1190,Z1190⟩,⟨(R Z1976 u98 98),Z5816,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2777,Z6662,Z2777,Z2777⟩⟩,⟨⟨Z504,(R (R Z4008 u8 8) u72 72),Z504,Z504⟩,⟨Z1376,(R (R Z4889 u8 8) u72 72),Z1376,Z1376⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨(R Z2994 u124 124),(R Z6984 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 Z760 80),Z4316,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u29 Z1508 29),Z5259,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6354,Z2382,Z2382⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z7517 u28 28),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R Z7735 u98 98),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R Z4628 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1819,Z5618,Z1819,Z1819⟩,⟨(R u49 Z2590 49),(R (R Z6541 u44 44) u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z291,Z3821,Z291,Z291⟩,⟨(R u84 Z1228 84),(R (R Z4827 u8 8) u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z2032,Z5982,Z2032,Z2032⟩,⟨Z2831,Z6729,Z2831,Z2831⟩⟩,⟨⟨Z531,(R (R Z4027 u8 8) u72 72),Z531,Z531⟩,⟨Z1402,Z5108,Z1402,Z1402⟩,⟨Z2269,Z6140,Z2269,Z2269⟩,⟨Z3025,(R Z7100 u44 44),Z3025,Z3025⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4382,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5420,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2424 109),Z6390,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3333,(R Z7547 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3645,Z7770,Z88⟩,⟨Z1111,(R (R Z4755 u8 8) u72 72),Z1111,Z1111⟩,⟨(R Z1865 u98 98),Z5674,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z6576 u44 44),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨Z343,Z3875,Z343,Z343⟩,⟨(R u93 Z1292 93),(R (R Z4847 u8 8) u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),Z6014,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z6843 u98 98),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4139,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1469 29),Z5141,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2316 109),Z6186,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7154 u44 44),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z929,Z4442,Z929,Z929⟩,⟨(R u93 Z1594 93),Z5447,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6430,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3427,(R Z7634 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,(R Z7821 u44 44),(R u65 Z127 65)⟩,⟨Z1149,(R (R Z4774 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1931,Z5737,Z1931,Z1931⟩,⟨Z2752,Z6612,Z2752,Z2752⟩⟩,⟨⟨Z459,(R (R Z3982 u8 8) u72 72),Z459,Z459⟩,⟨Z1345,(R (R Z4867 u8 8) u72 72),Z1345,Z1345⟩,⟨Z2178,(R Z6058 u28 28),Z2178,Z2178⟩,⟨Z2953,Z6897,Z2953,Z2953⟩⟩,⟨⟨Z696,Z4204,Z696,Z696⟩,⟨(R u93 Z1491 93),(R Z5214 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z6242,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3183,(R Z7275 u44 44),Z3183,Z3183⟩⟩,⟨⟨Z981,Z4512,Z981,Z981⟩,⟨(R u128 (R u80 Z1652 80) 128),(R Z5487 u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2515 113),(R Z6466 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3489,Z7665,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3559,(R Z7709 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),(R Z4592 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1788,Z5557,Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R Z6514 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3765,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1196,(R (R Z4813 u8 8) u72 72),Z1196,Z1196⟩,⟨Z1987,Z5899,Z1987,Z1987⟩,⟨Z2801,Z6676,Z2801,Z2801⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4014 u8 8) u72 72),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R Z1381 u28 28),(R (R Z4897 u8 8) u72 72),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨Z2999,(R (R Z6994 u44 44) u98 98),Z2999,Z2999⟩⟩,⟨⟨(R u80 Z813 80),Z4328,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1528 93),(R Z5277 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2386 45),(R Z6364 u98 98),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7525 u98 98),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R Z7741 u44 44) u98 98),(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z4648 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1825,Z5652,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R Z6548 u98 98),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3852,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u120 (R u84 Z1234 84) 120),(R (R Z4831 u8 8) u72 72),(R u120 (R u84 Z1234 84) 120),(R u120 (R u84 Z1234 84) 120)⟩,⟨(R (R Z2054 u8 8) u56 56),(R Z5990 u98 98),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u120 Z2869 120),Z6798,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z554,(R (R Z4031 u8 8) u72 72),Z554,Z554⟩,⟨Z1407,Z5116,Z1407,Z1407⟩,⟨(R (R Z2291 u76 76) u124 124),Z6148,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3042,(R Z7129 u98 98),Z3042,Z3042⟩⟩,⟨⟨(R Z904 u20 20),(R Z4392 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1566 29),Z5424,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6404,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3351,Z7559,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3668,(R Z7780 u44 44),(R u1 Z92 1)⟩,⟨Z1117,(R (R Z4759 u8 8) u72 72),Z1117,Z1117⟩,⟨Z1869,Z5707,Z1869,Z1869⟩,⟨(R u49 Z2682 49),Z6584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3880,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1307,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6022,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u49 Z2895 49),Z6850,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨(R u29 Z1474 29),Z5158,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2320 109),(R Z6194 u98 98),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7160,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z954,Z4450,Z954,Z954⟩,⟨(R (R Z1627 u16 16) u28 28),Z5457,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2495 49),Z6438,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,(R Z7643 u98 98),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z7844,Z139⟩,⟨Z1158,(R (R Z4778 u8 8) u72 72),Z1158,Z1158⟩,⟨Z1943,(R Z5766 u103 103),Z1943,Z1943⟩,⟨(R Z2757 u56 56),Z6622,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z466,(R (R Z3992 u8 8) u72 72),Z466,Z466⟩,⟨Z1349,(R (R Z4871 u8 8) u72 72),Z1349,Z1349⟩,⟨(R Z2186 u98 98),Z6068,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R u60 Z2959 60),(R Z6910 u44 44),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4214,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z5221,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2337 45),(R Z6254 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3209,(R Z7336 u44 44),Z3209,Z3209⟩⟩,⟨⟨(R u84 Z1018 84),Z4550,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5508,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2521 113),Z6474,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3498,(R Z7670 u44 44),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R (R Z7716 u28 28) u44 44),(R u65 Z27 65)⟩,⟨(R u84 Z1039 84),Z4602,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1800,(R Z5565 u103 103),Z1800,Z1800⟩,⟨(R u49 Z2576 49),(R Z6524 u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z257,Z3773,Z257,Z257⟩,⟨Z1200,(R (R Z4817 u8 8) u72 72),Z1200,Z1200⟩,⟨Z1994,Z5958,Z1994,Z1994⟩,⟨Z2807,Z6683,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4018 u8 8) u72 72) u103 103),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R Z1385 u28 28),Z5088,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2232,Z6122,Z2232,Z2232⟩,⟨(R u60 Z3004 60),(R Z7016 u44 44),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4336,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1533 93),(R Z5286 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2396 45),Z6372,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3317,Z7533,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7745 u98 98),(R u1 Z45 1)⟩,⟨Z1096,Z4668,Z1096,Z1096⟩,⟨Z1834,Z5657,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6556 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3860,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u120 Z1242 120),(R (R Z4837 u8 8) u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u120 Z2070 120),Z5998,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6830 u28 28),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z558,(R (R Z4044 u8 8) u72 72),Z558,Z558⟩,⟨Z1411,Z5126,Z1411,Z1411⟩,⟨(R u45 Z2298 45),Z6156,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3046 u124 124),Z7137,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u84 Z920 84),Z4416,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z5433,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6414,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3359,(R Z7588 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3682,(R Z7799 u44 44),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z4763 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u45 Z1886 45),Z5718,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2714 113),Z6596,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3884,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1329 u28 28),(R (R Z4857 u8 8) u72 72),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2156,Z6034,Z2156,Z2156⟩,⟨(R u113 Z2927 113),(R Z6856 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4183,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5170 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2324 109),(R Z6206 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7208 u44 44),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),Z4470,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5464,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6450 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3456,(R Z7649 u98 98),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3724,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1167,(R (R Z4799 u8 8) u72 72),Z1167,Z1167⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨Z2768,(R Z6634 u44 44),Z2768,Z2768⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z3998 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1355,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1355,Z1355⟩,⟨Z2205,(R Z6076 u44 44),Z2205,Z2205⟩,⟨Z2978,(R Z6925 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R Z746 u16 16),(R Z4224 u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1500,Z5234,Z1500,Z1500⟩,⟨(R u109 Z2357 109),(R Z6266 u44 44),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),(R Z7354 u98 98),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4556,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5525,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),Z6482,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3505,Z7680,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R Z7727 u28 28),(R u65 Z31 65)⟩,⟨(R u29 Z1044 29),Z4620,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),Z5599,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2586 49),(R Z6536 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z281,Z3799,Z281,Z281⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z4821 u8 8) u72 72),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨Z2001,Z5974,Z2001,Z2001⟩,⟨(R u120 Z2818 120),Z6694,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u12 Z521 12),(R (R Z4023 u8 8) u72 72),(R u12 Z521 12),(R u12 Z521 12)⟩,⟨Z1395,Z5101,Z1395,Z1395⟩,⟨Z2238,(R Z6132 u98 98),Z2238,Z2238⟩,⟨(R u60 Z3009 60),Z7024,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4362,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,Z5301,Z1552,Z1552⟩,⟨(R u109 Z2411 109),Z6382,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3325,Z7542,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,(R Z7756 u98 98),(R u65 Z66 65)⟩,⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1851,Z5666,Z1851,Z1851⟩,⟨Z2626,(R Z6564 u98 98),Z2626,Z2626⟩⟩,⟨⟨Z320,Z3866,Z320,Z320⟩,⟨Z1278,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z6006,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 Z2879 120),(R Z6839 u98 98),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R Z562 u76 76),Z4132,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),Z5132,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2312 45),Z6170,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3050 u124 124),Z7146,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u84 Z924 84),Z4434,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z5443,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R Z6422 u44 44),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3382,Z7610,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,Z7805,(R u65 Z117 65)⟩,⟨Z1145,(R (R Z4770 u8 8) u72 72),Z1145,Z1145⟩,⟨(R u109 Z1917 109),(R Z5725 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2731,(R Z6604 u44 44),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z3977 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z4861 u8 8) u72 72),Z1341,Z1341⟩,⟨(R Z2160 u44 44),Z6050,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2942,(R Z6863 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R Z692 u16 16),Z4194,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1487 93),Z5192,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2329,Z6222,Z2329,Z2329⟩,⟨(R Z3179 u64 64),(R (R Z7241 u28 28) u44 44),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z970 84),Z4492,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5474,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2511 113),Z6458,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3463,(R Z7660 u44 44),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3738,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1180,(R (R Z4803 u8 8) u72 72),Z1180,Z1180⟩,⟨(R Z1972 u98 98),Z5800,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u120 Z2773 120),Z6654,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z492,(R (R Z4003 u8 8) u72 72),Z492,Z492⟩,⟨Z1359,(R (R Z4883 u8 8) u72 72),Z1359,Z1359⟩,⟨(R Z2212 u44 44),Z6084,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,(R Z6971 u28 28),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z756 80),Z4248,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5245,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2362 109),Z6278,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,(R Z7501 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z1026 84),Z4568,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1736,Z5533,Z1736,Z1736⟩,⟨(R u49 Z2529 49),(R (R Z6496 u28 28) u98 98),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,(R (R Z7692 u28 28) u98 98),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R (R Z7705 u28 28) u44 44),(R u65 Z20 65)⟩,⟨(R u84 Z1031 84),Z4587,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1774,(R Z5543 u103 103),Z1774,Z1774⟩,⟨(R u113 Z2550 113),(R (R Z6508 u28 28) u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1192,(R (R Z4808 u8 8) u72 72),Z1192,Z1192⟩,⟨Z1978,(R Z5822 u103 103),Z1978,Z1978⟩,⟨Z2780,Z6666,Z2780,Z2780⟩⟩,⟨⟨Z505,(R (R Z4010 u8 8) u72 72),Z505,Z505⟩,⟨Z1377,(R (R Z4892 u8 8) u72 72),Z1377,Z1377⟩,⟨Z2220,Z6096,Z2220,Z2220⟩,⟨(R Z2995 u124 124),(R (R Z6985 u28 28) u44 44),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z776,Z4318,Z776,Z776⟩,⟨(R u29 Z1509 29),(R Z5260 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6356,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7522 u98 98),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7736 u98 98),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z4632 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1821,Z5619,Z1821,Z1821⟩,⟨(R u49 Z2591 49),(R (R Z6542 u44 44) u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z292,Z3823,Z292,Z292⟩,⟨Z1229,(R (R Z4828 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2035,Z5984,Z2035,Z2035⟩,⟨(R Z2839 u103 103),Z6746,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z538,(R (R Z4028 u8 8) u72 72),Z538,Z538⟩,⟨Z1403,Z5113,Z1403,Z1403⟩,⟨Z2270,(R Z6142 u44 44),Z2270,Z2270⟩,⟨Z3037,(R Z7111 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4384,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5421,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2433 u103 103),Z6394,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3337,(R Z7549 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3649,Z7771,(R u1 Z89 1)⟩,⟨Z1112,(R (R Z4756 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z1866 u98 98),Z5678,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u120 Z2666 120),Z6578,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1293 93),(R (R Z4848 u8 8) u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),Z6016,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z6844 u98 98),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4143,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u29 Z1471 29),Z5146,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z6187,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z7155 u44 44),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨Z934,Z4443,Z934,Z934⟩,⟨(R u93 Z1595 93),Z5452,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),Z6432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3433,(R (R Z7636 u28 28) u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3708,(R Z7825 u44 44),(R u65 Z128 65)⟩,⟨Z1153,(R (R Z4775 u8 8) u72 72),Z1153,Z1153⟩,⟨Z1936,Z5742,Z1936,Z1936⟩,⟨Z2754,Z6614,Z2754,Z2754⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z3983 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1346,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1346,Z1346⟩,⟨(R Z2183 u98 98),(R Z6062 u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2956,Z6898,Z2956,Z2956⟩⟩,⟨⟨(R u80 Z708 80),Z4206,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),Z5215,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2334 45),Z6244,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3195 128),Z7285,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z988,Z4519,Z988,Z988⟩,⟨Z1659,Z5492,Z1659,Z1659⟩,⟨(R u113 Z2516 113),(R Z6468 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3491,(R Z7667 u44 44),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3561,(R Z7710 u28 28),(R u65 Z24 65)⟩,⟨(R u84 Z1036 84),Z4595,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1789,Z5558,Z1789,Z1789⟩,⟨(R u113 Z2557 113),(R Z6516 u28 28),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3767,Z244,Z244⟩,⟨Z1197,(R (R Z4814 u8 8) u72 72),Z1197,Z1197⟩,⟨Z1989,Z5935,Z1989,Z1989⟩,⟨Z2802,Z6680,Z2802,Z2802⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4015 u8 8) u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1382 u28 28),(R (R Z4903 u8 8) u72 72),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2225,Z6116,Z2225,Z2225⟩,⟨(R u60 Z3000 60),Z7003,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u80 Z819 80),Z4331,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1529 93),Z5278,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2393 45),Z6366,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 Z3306 128),(R Z7529 u98 98),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7742 u98 98),(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),Z4654,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1828,Z5653,Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R Z6550 u98 98),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u120 Z1236 120),(R (R Z4832 u8 8) u72 72),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5992 u98 98),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u128 (R u120 Z2871 120) 128),Z6820,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z555,(R (R Z4032 u8 8) u72 72),Z555,Z555⟩,⟨Z1408,Z5117,Z1408,Z1408⟩,⟨(R (R Z2293 u76 76) u124 124),Z6150,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3043,(R Z7131 u98 98),Z3043,Z3043⟩⟩,⟨⟨(R Z906 u20 20),Z4395,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1567 29),Z5429,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6408 u28 28),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3352,(R Z7571 u44 44),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3672,Z7785,(R u1 Z99 1)⟩,⟨Z1119,(R (R (R Z4760 u8 8) u72 72) u103 103),Z1119,Z1119⟩,⟨(R Z1870 u98 98),Z5712,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u49 Z2693 49),Z6586,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3881,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1315,(R (R Z4852 u8 8) u72 72),Z1315,Z1315⟩,⟨Z2136,Z6024,Z2136,Z2136⟩,⟨(R u49 Z2902 49),Z6851,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4162,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1475 29),Z5159,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2321 109),Z6198,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7165,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),Z4462,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5458,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2497 49),Z6440,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3452,(R Z7644 u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3718,Z7846,Z141⟩,⟨Z1160,(R (R Z4779 u8 8) u72 72),Z1160,Z1160⟩,⟨Z1945,Z5772,Z1945,Z1945⟩,⟨(R u120 Z2762 120),Z6624,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u12 Z470 12),(R (R Z3994 u8 8) u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1350,(R (R Z4874 u8 8) u72 72),Z1350,Z1350⟩,⟨(R Z2187 u98 98),Z6070,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u60 Z2962 60),Z6911,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z722,Z4218,Z722,Z722⟩,⟨(R u93 Z1496 93),Z5226,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),Z6258,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3211,(R (R Z7346 u28 28) u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u84 Z1019 84),Z4551,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5521,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2522,Z6476,Z2522,Z2522⟩,⟨Z3500,(R Z7671 u44 44),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R Z7720 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z1040 84),Z4604,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1811,Z5571,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R Z6528 u28 28),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z267,Z3774,Z267,Z267⟩,⟨Z1201,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1201,Z1201⟩,⟨Z1995,Z5962,Z1995,Z1995⟩,⟨(R Z2810 u56 56),Z6684,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u12 Z517 12),(R (R (R Z4019 u8 8) u72 72) u103 103),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1388,Z5089,Z1388,Z1388⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R u60 Z3005 60),(R Z7017 u44 44),(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4338 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),(R Z5290 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2397 45),(R Z6374 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3318,(R Z7539 u44 44),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7746 u98 98),(R u65 Z62 65)⟩,⟨Z1099,Z4670,Z1099,Z1099⟩,⟨Z1837,Z5661,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6558 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u120 (R u84 Z1245 84) 120),(R (R Z4838 u8 8) u72 72),(R u120 (R u84 Z1245 84) 120),(R u120 (R u84 Z1245 84) 120)⟩,⟨(R u120 Z2073 120),Z6000,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z6831 u28 28),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4046 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1412,Z5127,Z1412,Z1412⟩,⟨(R u45 Z2300 45),Z6158,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3047 u124 124),Z7139,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u84 Z921 84),Z4418,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z5434,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u128 Z2469 128),Z6416,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3366,(R Z7589 u98 98),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3684,(R Z7800 u44 44),(R u1 Z104 1)⟩,⟨Z1142,(R (R Z4766 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1894,Z5719,Z1894,Z1894⟩,⟨(R u113 Z2719 113),(R Z6601 u44 44),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1330 u28 28),(R (R Z4858 u8 8) u72 72),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2157 u44 44),Z6038,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u113 Z2928 113),Z6857,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4184,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5171 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2325 109),Z6210,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7231 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u84 Z967 84),Z4476,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5465 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6452 u28 28),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3458,Z7652,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3733,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1170,(R (R Z4800 u8 8) u72 72),Z1170,Z1170⟩,⟨Z1966,(R Z5789 u103 103),Z1966,Z1966⟩,⟨Z2770,(R Z6636 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z476,(R (R Z3999 u8 8) u72 72),Z476,Z476⟩,⟨Z1356,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1356,Z1356⟩,⟨Z2209,Z6078,Z2209,Z2209⟩,⟨Z2979,(R Z6948 u28 28),Z2979,Z2979⟩⟩,⟨⟨(R Z747 u16 16),Z4228,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2359 109),Z6270,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3235 u64 64),(R Z7370 u44 44),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4558 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1723,Z5526,Z1723,Z1723⟩,⟨(R u49 Z2526 49),Z6484,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3506,(R (R Z7688 u28 28) u98 98),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R Z7730 u28 28),(R u65 Z32 65)⟩,⟨(R u29 Z1051 29),(R Z4622 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1815,Z5601,Z1815,Z1815⟩,⟨(R u49 Z2587 49),(R Z6537 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z282,Z3800,Z282,Z282⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4824 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2003,Z5976,Z2003,Z2003⟩,⟨(R u120 Z2820 120),Z6696,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u12 Z522 12),(R (R Z4024 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1396,Z5103,Z1396,Z1396⟩,⟨Z2239,Z6134,Z2239,Z2239⟩,⟨Z3015,Z7029,Z3015,Z3015⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4364,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R u109 Z2412 109),Z6384,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3327,Z7543,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,(R Z7757 u98 98),(R u65 Z67 65)⟩,⟨Z1106,Z4732,Z1106,Z1106⟩,⟨Z1852,Z5667,Z1852,Z1852⟩,⟨Z2628,Z6570,Z2628,Z2628⟩⟩,⟨⟨(R Z321 u8 8),Z3868,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1281 93),(R (R Z4842 u8 8) u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2096 45),Z6008,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z6840 u98 98),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z563 u76 76),Z4134,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u84 Z1450 84),Z5136,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u109 Z2313 109),Z6178,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,Z7148,Z3051,Z3051⟩⟩,⟨⟨(R u84 Z925 84),Z4435,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1591 93),Z5444,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 Z2478 128),(R Z6424 u44 44),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3385,(R Z7614 u44 44),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7806,(R u65 Z118 65)⟩,⟨Z1146,(R (R Z4771 u8 8) u72 72),Z1146,Z1146⟩,⟨(R Z1920 u103 103),(R Z5730 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,Z6606,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3978 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,(R (R Z4862 u8 8) u72 72),Z1342,Z1342⟩,⟨(R Z2162 u44 44),Z6052,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2946,(R Z6867 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R Z693 u16 16),Z4196,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1488 93),Z5209,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2330 45),Z6226,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3180 u64 64),(R Z7245 u28 28),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z971 84),Z4494,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1649 80),Z5479,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6460,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,Z7661,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3756,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1184,(R (R Z4804 u8 8) u72 72),Z1184,Z1184⟩,⟨(R Z1973 u98 98),Z5801,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u120 Z2774 120),Z6656,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z495,(R (R Z4004 u8 8) u72 72),Z495,Z495⟩,⟨Z1360,(R (R Z4884 u8 8) u72 72),Z1360,Z1360⟩,⟨(R Z2213 u44 44),Z6086,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2991,(R Z6975 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R u80 Z757 80),Z4252,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),Z5247,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6284,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7504,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u84 Z1027 84),Z4570,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1737,(R Z5534 u103 103),Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z6498 u28 28),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3536,(R Z7697 u28 28),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35386 ok35386)
