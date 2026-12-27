import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s24864 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469531676) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 138552156323916) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769540) (lf 140754334040102) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590572) (lf 1153012775078117412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 2751537159) (lf 864777994370547742) (lf 2751537159) (lf 2751537159)) (node (lf 101716973625493) (lf 7379481348182792060968) (lf 101716973625493) (lf 101716973625493)) (node (lf 7718215763) (lf 81372987424776) (lf 7718215763) (lf 7718215763)) (node (lf 1135041812513980596) (lf 8707908152260916215888) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564851) (lf 1135012667535818816) (lf 1564851) (lf 1564851)) (node (lf 1827037) (lf 91268860657676) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 29140078370853) (lf 100066161770526) (lf 29140078370853) (lf 29140078370853)) (node (lf 1728707) (lf 1130493676355878932) (lf 1728707) (lf 1728707)) (node (lf 1892515) (lf 101166076067876) (lf 1892515) (lf 1892515)) (lf 3457357))) (node (node (node (lf 1335435) (lf 13691543628) (lf 1335435) (lf 1335435)) (node (lf 130303739076749) (lf 6641611578635998052380) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130533261996294212) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127393965) (lf 8560181054193896308774) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624270987) (lf 810740302842593320) (lf 13624270987) (lf 13624270987)) (node (lf 65425170161703) (lf 1134999473396285480) (lf 65425170161703) (lf 65425170161703)) (node (lf 1761367) (lf 135249057988616) (lf 1761367) (lf 1761367)) (lf 1112522164304265398)) (node (node (lf 10256777044239291965458) (lf 1008913531800387648) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8389107765) (lf 1130494775062216712) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1153035863212032012) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 88859811120685952352403462) (lf 117659019165736) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 118210990497927) (lf 1130512368188047382) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 17181229094) (lf 7852564517) (lf 7852564517)) (lf 3359067))) (node (node (node (lf 9463472261) (lf 734173611149213724) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959233624260750) (lf 1134992876326518812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 1130534362313244752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17248919785) (lf 8781587028970692018232) (lf 17248919785) (lf 17248919785))) (node (node (lf 918820095354028164) (lf 900827139401121836) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653869361651925142) (lf 7084360467899201519662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 7674674271766769500168) (lf 122610110881991) (lf 122610110881991)) (lf 1711436585663037532)) (node (node (lf 253979) (lf 963882476215304259) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 16845471756) (lf 4362592287) (lf 4362592287)) (node (lf 15101321431) (lf 17181032462) (lf 15101321431) (lf 15101321431)) (lf 3440941)) (node (node (lf 57728185999399) (lf 112161863598126) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745223) (lf 14496235547) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 17181474884) (lf 7449927719) (lf 7449927719)) (lf 3309923))) (node (node (node (lf 2617368583) (lf 85767544659996) (lf 2617368583) (lf 2617368583)) (node (lf 16308920467) (lf 7379508364282998194206) (lf 16308920467) (lf 16308920467)) (node (lf 1504262753647902734) (lf 1130534364192292972) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 16443662547) (lf 8781623064364780814404) (lf 16443662547) (lf 16443662547))) (node (node (lf 95668115988614) (lf 918829986596020270) (lf 95668115988614) (lf 95668115988614)) (node (lf 106115288719529) (lf 900818887158333492) (lf 106115288719529) (lf 106115288719529)) (node (lf 48934106603593) (lf 8560226073697495678984) (lf 48934106603593) (lf 48934106603593)) (lf 17249050849)) (node (node (lf 8117414155484147122316) (lf 92369446043676) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1441187619047702584) (lf 140754333827084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 9445746397716005191888) (lf 9002839851673342902292) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3522881)) (node (node (lf 15637749925) (lf 12214501430) (lf 15637749925) (lf 15637749925)) (node (lf 128106595147973) (lf 891802896575283236) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282128667113555558440) (lf 134154915053656) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 13087522846) (lf 286739) (lf 286739)) (node (lf 11068532865973856059428) (lf 123159664394326) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8560262142083443769480) (lf 1130522266074546232) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 1153022670682914852) (lf 15906726093) (lf 15906726093))) (node (node (lf 92368171745412) (lf 918823944785068062) (lf 92368171745412) (lf 92368171745412)) (node (lf 134702322458773) (lf 8264952085320225423400) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 7305586267904576503816) (lf 16309182611) (lf 16309182611)) (node (lf 138554908639412) (lf 1153051260938453072) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10182836931262867980292) (lf 1008913531129298998) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1466523) (lf 9298077857433082495048) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 114358605185036) (lf 1810587) (lf 1810587)) (lf 3522833)) (node (node (lf 88255274414894044026257412) (lf 10603888670) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125907840344261) (lf 1130522263658627092) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990851) (lf 127554355527716) (lf 1990851) (lf 1990851)) (lf 3539279))) (node (node (node (lf 7158066364012550996100) (lf 688195) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049777679) (lf 9297942725255005323292) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082885) (lf 140754334285892) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449960495) (lf 9076843010646034153510) (lf 7449960495) (lf 7449960495))) (node (node (lf 3020136461) (lf 900827139132686376) (lf 3020136461) (lf 3020136461)) (node (lf 101717107957911) (lf 7379481350381815316524) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254295) (lf 7305649318299359805448) (lf 65426915254295) (lf 65426915254295)) (lf 7986815065)) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953559221) (lf 1130517864806744072) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 90169483231246) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 127005338427527) (lf 98967589650476) (lf 127005338427527) (lf 127005338427527)) (node (lf 963880284776317062) (lf 1130538756467507222) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15638241445) (lf 127555697705016) (lf 15638241445) (lf 15638241445)) (lf 3490139))) (node (node (node (lf 10000375941) (lf 774704902311346204) (lf 10000375941) (lf 10000375941)) (node (lf 1433769) (lf 7379454321087469649950) (lf 1433769) (lf 1433769)) (node (lf 8707854107422429315212) (lf 140754334384208) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2105581) (lf 1153049060304551992) (lf 2105581) (lf 2105581))) (node (node (lf 918828892453707908) (lf 94563637682220) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515577) (lf 864786791604420654) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 7305793433487435923464) (lf 135804250415255) (lf 135804250415255)) (lf 141304224719085)) (node (node (lf 1269899) (lf 117653516222531) (lf 1269899) (lf 1269899)) (node (lf 4228243487) (lf 1130511268005314572) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401323098192) (lf 7305739393590442262542) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3522863)) (node (node (lf 57727112224777) (lf 138550143057966) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874309) (lf 16846258284) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 130855172161606) (lf 16577798375) (lf 16577798375)) (lf 3228009))) (node (node (node (lf 9597689991) (lf 1008895937198424092) (lf 9597689991) (lf 9597689991)) (node (lf 31339638464533) (lf 8264961087021922041886) (lf 31339638464533) (lf 31339638464533)) (node (lf 663629) (lf 1130538762373087342) (lf 663629) (lf 663629)) (node (lf 9224480056519836713138) (lf 1153055658179723332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435940873) (lf 1135002774548742190) (lf 5435940873) (lf 5435940873)) (node (lf 105565532897448) (lf 9298167918430513791028) (lf 105565532897448) (lf 105565532897448)) (node (lf 6510288981) (lf 8560262102494514708488) (lf 6510288981) (lf 6510288981)) (lf 141304157438144)) (node (node (lf 999886538786652302) (lf 100066027552796) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 175926223011896) (lf 1130504671069667342) (lf 175926223011896) (lf 175926223011896)) (node (lf 1153045214564909264) (lf 118757322850326) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3227973)) (node (node (lf 15637881001) (lf 109964048269376) (lf 15637881001) (lf 15637881001)) (node (lf 114912455614601) (lf 1130534359360454692) (lf 114912455614601) (lf 114912455614601)) (node (lf 1049465172316979368) (lf 135255500439656) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 7084261378811794538524) (lf 15906218155) (lf 15906218155)) (node (lf 13758980235) (lf 1130537659237564472) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 9076843009546522525732) (lf 16980484325) (lf 16980484325))) (node (node (lf 109962438189190) (lf 963857187447791646) (lf 109962438189190) (lf 109962438189190)) (node (lf 9002839869819446395028) (lf 8265006128515753967656) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972254741) (lf 91268592222216) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986896951) (lf 1153049062452035672) (lf 7986896951) (lf 7986896951))) (node (node (lf 810733704834072708) (lf 918839888039215168) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056347) (lf 1135030259721961556) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 135249326424076) (lf 1826971) (lf 1826971)) (lf 3211543)) (node (node (lf 8412490009117514285188) (lf 94569274638376) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 918844288368394372) (lf 1130537656821645332) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315726437) (lf 101166210285606) (lf 7315726437) (lf 7315726437)) (lf 3424597))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (node (lf 11745452175) (lf 9297978754052024352796) (lf 11745452175) (lf 11745452175)) (node (lf 121510062301381) (lf 1130533262130511942) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 1153029269094957112) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049483) (lf 1008898686447255592) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802505339063) (lf 8265006130714777223212) (lf 135802505339063) (lf 135802505339063)) (node (lf 12618104419557713788998) (lf 6789149491433807593480) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 7852597305)) (node (node (lf 118209782210711) (lf 963880284506996808) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 1130534357481406472) (lf 12685058205) (lf 12685058205)) (node (lf 8389369885) (lf 108861181181966) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 8486285992611741450374) (lf 112161729380396) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 16845832248) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 135252279214136) (lf 16443547845) (lf 16443547845)) (lf 3408225))) (node (node (node (lf 13221666949) (lf 819740898585133084) (lf 13221666949) (lf 13221666949)) (node (lf 1581229) (lf 7379472335485979164702) (lf 1581229) (lf 1581229)) (node (lf 5436399631) (lf 1130537661385048152) (lf 5436399631) (lf 5436399631)) (node (lf 1908945) (lf 7969885260326791331908) (lf 1908945) (lf 1908945))) (node (node (lf 385039) (lf 1135001672419401772) (lf 385039) (lf 385039)) (node (lf 4362543159) (lf 1008901980485746734) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 9076680864566774104072) (lf 135804116066455) (lf 135804116066455)) (lf 9445872513899808129212)) (node (node (lf 10478164998020038606860) (lf 138549404860500) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 972862741059141644) (lf 12953575599) (lf 12953575599)) (node (lf 193520556769360) (lf 7969876223440722624526) (lf 193520556769360) (lf 193520556769360)) (lf 3359035)) (node (node (lf 101716168335525) (lf 112162266251316) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259970569) (lf 16509747227) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 127557308317776) (lf 16040911047) (lf 16040911047)) (lf 3309933))) (node (node (node (lf 10134610055) (lf 756694358199435294) (lf 10134610055) (lf 10134610055)) (node (lf 93091568025198314593337364) (lf 7527172388865490616350) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 140754334695542) (lf 5436448841) (lf 5436448841)) (node (lf 64329148440629) (lf 9002947965552190685254) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 149538950184968) (lf 900818892459933748) (lf 149538950184968) (lf 149538950184968)) (node (lf 516139) (lf 9298023804341949300790) (lf 516139) (lf 516139)) (node (lf 123159866687688) (lf 9076842994153359736840) (lf 123159866687688) (lf 123159866687688)) (lf 3260675)) (node (node (lf 303139) (lf 10469670940) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130531059349127182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 6789140491931134230550) (lf 1892581) (lf 1892581)) (lf 3211591)) (node (node (lf 3154485291) (lf 123158187999296) (lf 3154485291) (lf 3154485291)) (node (lf 119311039013061) (lf 1130511269750145062) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 17181818990) (lf 16040943787) (lf 16040943787)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 12885450816) (lf 1204359) (lf 1204359)) (node (lf 15906218149) (lf 8264898035527627112476) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 936856485035114564) (lf 59928820162629) (lf 59928820162629)) (node (lf 16980484269) (lf 7969822193439333613606) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 1135014319085289502) (lf 9597722763) (lf 9597722763)) (node (lf 31339772796967) (lf 9298059825442386935848) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762089264516544363790356) (lf 114358336749576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 135805928259766) (lf 1153056760107286632) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 810733704834072708) (lf 105558753960000) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362575901) (lf 1130484879457419272) (lf 4362575901) (lf 4362575901)) (node (lf 1663131) (lf 1153022669072302092) (lf 1663131) (lf 1663131)) (lf 3440925)) (node (node (lf 30239724216359) (lf 105564391079976) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 10403102742) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 127554489745446) (lf 7852630117) (lf 7852630117)) (lf 3408215))) (node (node (node (lf 4630618117) (lf 15033983072) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 9298059818845317169180) (lf 16040452263) (lf 16040452263)) (node (lf 130306960629957) (lf 140754334302278) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958121) (lf 9076689898154307928120) (lf 1958121) (lf 1958121))) (node (node (lf 112710479093893) (lf 810742501865848876) (lf 112710479093893) (lf 112710479093893)) (node (lf 135802505322663) (lf 9298059827641410191404) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 8560036922513145774088) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2072827)) (node (node (lf 963870386419851410) (lf 1135017070347386952) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091037) (lf 140754333794312) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 129751902421006) (lf 16980353229) (lf 16980353229)) (lf 3326247)) (node (node (lf 31338833174565) (lf 138550008840236) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 13288824902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 118760409858116) (lf 7449944167) (lf 7449944167)) (lf 3539297))) (node (node (node (lf 1543577607) (lf 900827138327379996) (lf 1543577607) (lf 1543577607)) (node (lf 7717953587) (lf 783713202218582046) (lf 7717953587) (lf 7717953587)) (node (lf 7449665551) (lf 1130534363923857512) (lf 7449665551) (lf 7449665551)) (node (lf 7986913395) (lf 8560226106682844512324) (lf 7986913395) (lf 7986913395))) (node (node (lf 783713206178758790) (lf 864786796906020910) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 3825639465) (lf 7527136372163099492404) (lf 3825639465) (lf 3825639465)) (node (lf 9076798002144061472918) (lf 8560181037701221892104) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 210014640652350)) (node (node (lf 846763051944411276) (lf 1135024762163740739) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819226783) (lf 1130534357749841932) (lf 12819226783) (lf 12819226783)) (node (lf 123709890961617) (lf 107762072190996) (lf 123709890961617) (lf 123709890961617)) (lf 3408193)) (node (node (lf 15637749927) (lf 138550545711156) (lf 15637749927) (lf 15637749927)) (node (lf 57730333745161) (lf 2097307) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 135253889826896) (lf 15503777959) (lf 15503777959)) (lf 3252619))) (node (node (node (lf 13355901063) (lf 783713201077731358) (lf 13355901063) (lf 13355901063)) (node (lf 134702322573477) (lf 1008893184392724510) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027432137) (lf 6051171642093026263048) (lf 14027432137) (lf 14027432137)) (node (lf 68727329169461) (lf 9003056051943247773766) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 1008913530995081268) (lf 12013707411) (lf 12013707411)) (node (lf 1548467) (lf 9298167919530025418806) (lf 1548467) (lf 1548467)) (node (lf 761939) (lf 78074720927756) (lf 761939) (lf 761939)) (lf 3514795)) (node (node (lf 1351843) (lf 92369580261406) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 1130537656418992142) (lf 680003) (lf 680003)) (node (lf 1876131) (lf 8560036930209727168534) (lf 1876131) (lf 1876131)) (lf 3375433)) (node (node (lf 15772016811) (lf 138551887888456) (lf 15772016811) (lf 15772016811)) (node (lf 119310502109321) (lf 1130533259983028262) (lf 119310502109321) (lf 119310502109321)) (node (lf 59930564993069) (lf 6789149506826970382372) (lf 59930564993069) (lf 59930564993069)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 13087506460) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 14362001492) (lf 59927477723173) (lf 59927477723173)) (node (lf 7969930299079227113608) (lf 1130511270958104632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429720636300764741676) (lf 7305739405685070168100) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 4899020807) (lf 878307491057238046) (lf 4899020807) (lf 4899020807)) (node (lf 134702591025317) (lf 7379508369780556333096) (lf 134702591025317) (lf 134702591025317)) (node (lf 102158438002440724053245970) (lf 1153002877594271752) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754100) (lf 9003056057440805912656) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1220629) (lf 963870386754863158) (lf 1220629) (lf 1220629)) (node (lf 1564843) (lf 9298167925027583557696) (lf 1564843) (lf 1564843)) (node (lf 1810643) (lf 101164465455116) (lf 1810643) (lf 1810643)) (lf 3408145)) (node (node (lf 55528894341157) (lf 105563719991326) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943860034904130) (lf 1130494775867523092) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 108862657576996) (lf 1990891) (lf 1990891)) (lf 3359055))) (node (node (node (lf 1597579) (lf 13690830915) (lf 1597579) (lf 1597579)) (node (lf 8707709974640019669132) (lf 6715398554930970476572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 1130534361507938372) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 8560226090190170095654) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7453250302387237781643) (lf 819747502097350696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633159703) (lf 9298167911833444024360) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106587207) (lf 17180983304) (lf 48934106587207) (lf 48934106587207)) (lf 7986913385)) (node (node (lf 10256777044238822162438) (lf 1135012670153392192) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094009373) (lf 1130504670667014152) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1153051256375050252) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 100617059377319) (lf 123156577386536) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007083520135) (lf 1130531059885998102) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 108863999754296) (lf 6778560549) (lf 6778560549)) (lf 3391835))) (node (node (node (lf 10000343173) (lf 711654507528044572) (lf 10000343173) (lf 10000343173)) (node (lf 12953444525) (lf 8265105201110486532124) (lf 12953444525) (lf 12953444525)) (node (lf 8117504253868195217548) (lf 1130537660848177232) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709713) (lf 9076734934150581715000) (lf 15906709713) (lf 15906709713))) (node (node (lf 918828891447050372) (lf 918828892922937388) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9076626847213796245654) (lf 8264952088618760306734) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 8560117987306438590472) (lf 122610110881943) (lf 122610110881943)) (lf 1711436585662906428)) (node (node (lf 1286299) (lf 1135019264605519939) (lf 1286299) (lf 1286299)) (node (lf 532543) (lf 1130494775330652172) (lf 532543) (lf 532543)) (node (lf 15101321375) (lf 6125057700878335901710) (lf 15101321375) (lf 15101321375)) (lf 3457325)) (node (node (lf 57727112241161) (lf 11677630510) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964745) (lf 14496784472) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 114362497499206) (lf 7986798631) (lf 7986798631)) (lf 3342691))) (node (node (node (lf 2617434119) (lf 107212853379100) (lf 2617434119) (lf 2617434119)) (node (lf 8929043885775664726162) (lf 810734799982854174) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 1130537662727225452) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 1153040265016705092) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 95663149309998) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864792845495992488) (lf 8265042163909842763828) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 5973401685) (lf 8707800026287440527368) (lf 5973401685) (lf 5973401685)) (lf 17249050817)) (node (node (lf 1288063580369010710) (lf 94568469331996) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1441187619047702584) (lf 10403037198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1013431976714764496) (lf 1153035863748902932) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3547567)) (node (node (lf 101716168319113) (lf 117659958689846) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 1130512369127571492) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 135254426697816) (lf 15638257865) (lf 15638257865)) (lf 3375485)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11544059948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 138552827412566) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8560262142083443753096) (lf 1130531062167699512) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 8560181053094384680996) (lf 15906726061) (lf 15906726061))) (node (node (lf 109960357789828) (lf 918821190502998046) (lf 109960357789828) (lf 109960357789828)) (node (lf 6936804533563976614036) (lf 9297969753449839362088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1089988771729391762) (lf 7969669054559328321544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 1153052360450097232) (lf 2023543) (lf 2023543))) (node (node (lf 10182981059645083369476) (lf 1135007172595253302) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 2056371) (lf 1135017065582329928) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 127552744914956) (lf 1827027) (lf 1827027)) (lf 3195157)) (node (node (lf 99517413531813) (lf 117658348077086) (lf 99517413531813) (lf 99517413531813)) (node (lf 112713432342661) (lf 1130531059751780372) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990819) (lf 134151425392676) (lf 1990819) (lf 1990819)) (lf 3293523))) (node (node (node (lf 1089541) (lf 1597524) (lf 1089541) (lf 1089541)) (node (lf 11142328850567594852366) (lf 7379508363183486566428) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130305886871749) (lf 1130517868967493702) (lf 130305886871749) (lf 130305886871749)) (node (lf 909415) (lf 1153049059096592422) (lf 909415) (lf 909415))) (node (node (lf 5167620109) (lf 918826693899681832) (lf 5167620109) (lf 5167620109)) (node (lf 135802102669491) (lf 9297942734051098345516) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 7969732104954111623176) (lf 65426781003847) (lf 65426781003847)) (lf 7986815033)) (node (node (lf 118209782145171) (lf 109956800512067) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559197) (lf 1130522262853320712) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 91268994875406) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 127005875298439) (lf 100067101294636) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035937878814244998) (lf 16845668388) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443613413) (lf 129754720993336) (lf 16443613413) (lf 16443613413)) (lf 3539291))) (node (node (node (lf 11074117765) (lf 878296495806578716) (lf 11074117765) (lf 11074117765)) (node (lf 1581231) (lf 8264898036627138740254) (lf 1581231) (lf 1581231)) (node (lf 8707854109071898083468) (lf 1130531064315183192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941713) (lf 1153055657374416952) (lf 1941713) (lf 1941713))) (node (node (lf 1171471) (lf 107213927120940) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 8265006131814288850990) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 7674728314962298044424) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513900345131228)) (node (node (lf 1286173) (lf 117660831105108) (lf 1286173) (lf 1286173)) (node (lf 516143) (lf 1130512367516958732) (lf 516143) (lf 516143)) (node (lf 1585320401323098192) (lf 7674674275065304383502) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3391797)) (node (node (lf 57728185999369) (lf 100067638165556) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120437257) (lf 16846274670) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 135253218738246) (lf 15638257863) (lf 15638257863)) (lf 3309929))) (node (node (node (lf 10134560903) (lf 1008892084880957468) (lf 10134560903) (lf 10134560903)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223433) (lf 140754334629998) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 7969930297422576746566) (lf 2007157) (lf 2007157))) (node (node (lf 5435924489) (lf 1135002771931029550) (lf 5435924489) (lf 5435924489)) (node (lf 105565532881064) (lf 7379562420672666271798) (lf 105565532881064) (lf 105565532881064)) (node (lf 5973385289) (lf 1153040260990173192) (lf 5973385289) (lf 5973385289)) (lf 3187075)) (node (node (lf 999903581552459926) (lf 105563585773596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575609) (lf 1130511268139532302) (lf 12953575609) (lf 12953575609)) (node (lf 1153045214430691536) (lf 135249997512726) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3260741)) (node (node (lf 15637749897) (lf 112163071557696) (lf 15637749897) (lf 15637749897)) (node (lf 128107668906183) (lf 1130537657895387172) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 17181769832) (lf 7449976939) (lf 7449976939)) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 711654508668895260) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 1130538758749208632) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 1153049058962374692) (lf 15906676941) (lf 15906676941))) (node (node (lf 109962438189188) (lf 1008895937332641822) (lf 109962438189188) (lf 109962438189188)) (node (lf 9002857884217955877012) (lf 7527172394363048755240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610133) (lf 101164197019656) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1153055659521900632) (lf 7986667575) (lf 7986667575))) (node (node (lf 85771907383428) (lf 918839882200670272) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227824150015983770) (lf 137997836312584) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 17181016076) (lf 1728715) (lf 1728715)) (lf 3277079)) (node (node (lf 8412526037914533249156) (lf 95668786282536) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412634141899923931268) (lf 1130538756333289492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 108862791794726) (lf 7852597349) (lf 7852597349)) (lf 3473749))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (node (lf 16040452267) (lf 864776895999770652) (lf 16040452267) (lf 16040452267)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 131407344877742) (lf 7674737348549831868472) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112710479093899) (lf 1134999476013858856) (lf 112710479093899) (lf 112710479093899)) (node (lf 101717107859607) (lf 7527172396562072010796) (lf 101717107859607) (lf 101717107859607)) (node (lf 12617969311018801217558) (lf 7305658325498614562824) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 7852466233)) (node (node (lf 118209782145159) (lf 1008916280780783688) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091061) (lf 1130537656016338952) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 114358739402766) (lf 15101305037) (lf 15101305037)) (lf 3211559)) (node (node (lf 8486322021408760414342) (lf 11543412780) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535120453701) (lf 13154607172) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547813) (lf 17181376568) (lf 16443547813) (lf 16443547813)) (lf 3473761))) (node (node (node (lf 13221798021) (lf 864780749122306076) (lf 13221798021) (lf 13221798021)) (node (lf 1581225) (lf 8264916051025648255006) (lf 1581225) (lf 1581225)) (node (lf 7449747471) (lf 1130538760896692312) (lf 7449747471) (lf 7449747471)) (node (lf 2105553) (lf 8560181070686570725444) (lf 2105553) (lf 2105553))) (node (node (lf 3154370575) (lf 1135014320024813612) (lf 3154370575) (lf 3154370575)) (node (lf 3825655849) (lf 9298167915131978907694) (lf 3825655849) (lf 3825655849)) (node (lf 8191327264458147414166) (lf 1153029265873731592) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9335178535360133824700)) (node (node (lf 85837127663780156267462668) (lf 138546787287107) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 1130522263121756172) (lf 12953575583) (lf 12953575583)) (node (lf 123710025179345) (lf 1153035863346249742) (lf 123710025179345) (lf 123710025179345)) (lf 3391803)) (node (node (lf 92919941079177) (lf 12080283700) (lf 92919941079177) (lf 92919941079177)) (node (lf 57730333810761) (lf 16510050422) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 129756331606096) (lf 16040911015) (lf 16040911015)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 774708756708950046) (lf 11208351879) (lf 11208351879)) (node (lf 93091568025198314593222676) (lf 8265042151815214858270) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 76974940848136) (lf 6510223437) (lf 6510223437)) (node (lf 8389566549) (lf 1153035867104346182) (lf 8389566549) (lf 8389566549))) (node (node (lf 1543675923) (lf 98966985932852) (lf 1543675923) (lf 1543675923)) (node (lf 516123) (lf 7896107283534492270646) (lf 516123) (lf 516123)) (node (lf 15034163414) (lf 1153049057083326472) (lf 15034163414) (lf 15034163414)) (lf 3416479)) (node (node (lf 319523) (lf 117658213859356) (lf 319523) (lf 319523)) (node (lf 565315) (lf 1130533258372415502) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8560027923010472411158) (lf 1925349) (lf 1925349)) (lf 3260743)) (node (node (lf 11745468587) (lf 138551351017536) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035269) (lf 1130512369261789222) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 135256305746036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 13087801408) (lf 1335431) (lf 1335431)) (node (lf 12684992653) (lf 7379472334386467536924) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 1130517868833275972) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 8560118003799113007142) (lf 15906480301) (lf 15906480301))) (node (node (lf 11476770955) (lf 774711505823563816) (lf 11476770955) (lf 11476770955)) (node (lf 31339772698647) (lf 918826688598081576) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 118756383326216) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805928128694) (lf 1153056760912593012) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 98966516703364) (lf 963875879145463872) (lf 98966516703364) (lf 98966516703364)) (node (lf 8389140541) (lf 1130485978969063432) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956932425629850) (lf 1153029266142167052) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3473693)) (node (node (lf 88859811120685952419553314) (lf 109962437656616) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 5839069255) (lf 16845553686) (lf 5839069255) (lf 5839069255)) (node (lf 7315693637) (lf 130853024677926) (lf 7315693637) (lf 7315693637)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (node (lf 12819226767) (lf 918820091528314908) (lf 12819226767) (lf 12819226767)) (node (lf 121509793800333) (lf 1130522267685158992) (lf 121509793800333) (lf 121509793800333)) (node (lf 17248936145) (lf 1153030368606601272) (lf 17248936145) (lf 17248936145))) (node (node (lf 112711552835717) (lf 819749701120606252) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968320663) (lf 7896125292435443646508) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441748167) (lf 1153012773199069192) (lf 119311441748167) (lf 119311441748167)) (lf 2056435)) (node (node (lf 963870385950048390) (lf 112155823800355) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 1130481581190922252) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 130851414065166) (lf 14832738461) (lf 14832738461)) (lf 3457321)) (node (node (lf 22542605918217) (lf 98967723868206) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933703852103) (lf 16845946950) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 127556503011396) (lf 7047274567) (lf 7047274567)) (lf 3162467))) (node (node (node (lf 2617319431) (lf 918823944650850332) (lf 2617319431) (lf 2617319431)) (node (lf 12282405043) (lf 7895990176750040891422) (lf 12282405043) (lf 12282405043)) (node (lf 1504262754050588742) (lf 1130537662458789992) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 7986896947) (lf 8707800059272789360708) (lf 7986896947) (lf 7986896947))) (node (node (lf 86871016292486) (lf 864786790463569966) (lf 86871016292486) (lf 86871016292486)) (node (lf 4362543145) (lf 864790090139303988) (lf 4362543145) (lf 4362543145)) (node (lf 9076798001593970114710) (lf 9002902895471056437256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 25636552766)) (node (node (lf 990878240020267148) (lf 1135024766928781398) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 864796144030826654) (lf 1130537656284774412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 141302345474265) (lf 134150351650836) (lf 141302345474265) (lf 141302345474265)) (lf 3440961)) (node (node (lf 101716168335497) (lf 105565330604086) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 2097403) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9076870068535266164902) (lf 17181573200) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424633))) (node (node (node (lf 13356032135) (lf 810737553727979550) (lf 13356032135) (lf 13356032135)) (node (lf 134702322573461) (lf 1134993975838146590) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 6124958618387998687240) (lf 15101206733) (lf 15101206733)) (node (lf 139104664576181) (lf 1153049061244076102) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161191059) (lf 1135006073083625524) (lf 14161191059) (lf 14161191059)) (node (lf 1548459) (lf 8265042170506912530496) (lf 1548459) (lf 1548459)) (node (lf 761931) (lf 6789041407241773760524) (lf 761931) (lf 761931)) (lf 3547567)) (node (node (lf 1368227) (lf 94568603549726) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 1130538755930636302) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 7674674279463350894614) (lf 1925351) (lf 1925351)) (lf 3375437)) (node (node (lf 8633859947400709554314) (lf 13690896460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1130534359494672422) (lf 128106595131529) (lf 128106595131529)) (node (lf 59930162339885) (lf 7305658340891777351716) (lf 59930162339885) (lf 59930162339885)) (lf 3506559))))) (node (node (node (node (node (lf 155655) (lf 10940039198) (lf 155655) (lf 155655)) (node (lf 59926403915789) (lf 15033172052) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 1130512370469748792) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429788191944845393964) (lf 7969822192339821985828) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 4899282953) (lf 900806791725080606) (lf 4899282953) (lf 4899282953)) (node (lf 134702591025301) (lf 7527082322370501181480) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 6124994647185017716744) (lf 16309215443) (lf 16309215443)) (node (lf 134706416615604) (lf 1153049061915164752) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190509587) (lf 963877534855512118) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056383) (lf 918844280784126024) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 107761535320076) (lf 1810635) (lf 1810635)) (lf 3457297)) (node (node (lf 88255274378863047984037892) (lf 109961766567966) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681079912863791333380) (lf 1130504671472320532) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925315) (lf 114360215797796) (lf 1925315) (lf 1925315)) (lf 3408207))) (node (node (node (lf 1335443) (lf 13691805772) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 7084333436405832597532) (lf 1433647) (lf 1433647)) (node (lf 100344237589254090412032012) (lf 1130537660042870852) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1957999) (lf 1153035864956862502) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 864783498371137576) (lf 1155085) (lf 1155085)) (node (lf 93696104730989123407855638) (lf 6641611587432091074604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65426915254343) (lf 6125057697579801018376) (lf 65426915254343) (lf 65426915254343)) (lf 7986913369)) (node (node (lf 10256777044239291965446) (lf 1135012667535679552) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107757) (lf 1130511267736879112) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 82472901722126) (lf 6510321693) (lf 6510321693)) (lf 3473695)) (node (node (lf 100617059360903) (lf 138549740404776) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023044231) (lf 1130534358420930582) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906709733) (lf 114361557975096) (lf 15906709733) (lf 15906709733)) (lf 3440987))) (node (node (node (lf 11074084997) (lf 756694358065217564) (lf 11074084997) (lf 11074084997)) (node (lf 1433773) (lf 6420223629252828135454) (lf 1433773) (lf 1433773)) (node (lf 8707800064226900869260) (lf 1130538760359821392) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941737) (lf 1153035866164822072) (lf 1941737) (lf 1941737))) (node (node (lf 918828892453707914) (lf 918841537910636588) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9076653869361651826838) (lf 7084369475098456277038) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9076626821371245559816) (lf 135804250415303) (lf 135804250415303)) (lf 1711436585126035516)) (node (node (lf 1302683) (lf 1135019269370642508) (lf 1302683) (lf 1302683)) (node (lf 4228309039) (lf 1130504670935449612) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 8560027918612425900046) (lf 14967038111) (lf 14967038111)) (lf 3408175)) (node (node (lf 31338833158153) (lf 117659421818926) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729259986953) (lf 16846094424) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 118760544075846) (lf 6912794663) (lf 6912794663)) (lf 3178857))) (node (node (node (lf 4764917767) (lf 963856087936163868) (lf 4764917767) (lf 4764917767)) (node (lf 1482805) (lf 8264952079822667284510) (lf 1482805) (lf 1482805)) (node (lf 5436448841) (lf 140754334613612) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 1153049061109858372) (lf 16577880275) (lf 16577880275))) (node (node (lf 1006739465) (lf 963865983540813870) (lf 1006739465) (lf 1006739465)) (node (lf 105565532897460) (lf 9298059832039456702516) (lf 105565532897460) (lf 105565532897460)) (node (lf 6510288983) (lf 9002947931467330224136) (lf 6510288983) (lf 6510288983)) (lf 141304224555201)) (node (node (lf 1288063580369010702) (lf 95667980976156) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 175926223028284) (lf 16845488142) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214564942040) (lf 91269531746326) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178821)) (node (node (lf 128104447385737) (lf 123157516910646) (lf 128104447385737) (lf 128104447385737)) (node (lf 119311039013063) (lf 1130531060825522212) (lf 119311039013063) (lf 119311039013063)) (node (lf 15638241481) (lf 17181638744) (lf 15638241481) (lf 15638241481)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 12080930868) (lf 1106053) (lf 1106053)) (node (lf 11611234469) (lf 138553498501216) (lf 11611234469) (lf 11611234469)) (node (lf 630859) (lf 1130533261190987832) (lf 630859) (lf 630859)) (node (lf 139104127639757) (lf 8560262117887677497380) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900812293645844612) (lf 86867056287774) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759972) (lf 7379517376979811090472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 8559964864919107715080) (lf 46734814781461) (lf 46734814781461)) (node (lf 974935) (lf 1153055658985029712) (lf 974935) (lf 974935))) (node (node (lf 99516339626131) (lf 900825483422752832) (lf 99516339626131) (lf 99516339626131)) (node (lf 1400987) (lf 1135019264605585484) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 130851279847436) (lf 1827019) (lf 1827019)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 123155906297886) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907840311429) (lf 1130533258775068692) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 135250937036836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375445))) (node (node (node (lf 872488965) (lf 14362001443) (lf 872488965) (lf 872488965)) (node (lf 11142328850567594819598) (lf 8264952078723155656732) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 1130522267014070342) (lf 112713566560397) (lf 112713566560397)) (node (lf 909359) (lf 7674728341350577111096) (lf 909359) (lf 909359))) (node (node (lf 5167751181) (lf 918841537642201128) (lf 5167751181) (lf 5167751181)) (node (lf 105015777091751) (lf 7379508371979579588652) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426781003799) (lf 8560027915313891016712) (lf 65426781003799) (lf 65426781003799)) (lf 7986683961)) (node (node (lf 100615985488007) (lf 109964249694280) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980123837) (lf 1130531058946473992) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 101164599672846) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 6715398561535624495238) (lf 105564659515436) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 16845684774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676933) (lf 130854232637496) (lf 15906676933) (lf 15906676933)) (lf 3318163))) (node (node (node (lf 13221601413) (lf 783715955829489692) (lf 13221601413) (lf 13221601413)) (node (lf 12953428137) (lf 9297915704756752678942) (lf 12953428137) (lf 12953428137)) (node (lf 5436432455) (lf 1130533263338471512) (lf 5436432455) (lf 5436432455)) (node (lf 17248886993) (lf 1153056756886061112) (lf 17248886993) (lf 17248886993))) (node (node (lf 3154370575) (lf 1008900885470511148) (lf 3154370575) (lf 3154370575)) (node (lf 3825655861) (lf 7527172397661583638574) (lf 3825655861) (lf 3825655861)) (node (lf 135804116164759) (lf 7969876220142187741192) (lf 135804116164759) (lf 135804116164759)) (lf 9445872513900345131196)) (node (node (lf 10478164980977407000588) (lf 123156241842260) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516127) (lf 936833944040112140) (lf 516127) (lf 516127)) (node (lf 193520556802136) (lf 8781478919489890746382) (lf 193520556802136) (lf 193520556802136)) (lf 3424565)) (node (node (lf 10920940896786378424328) (lf 105565196386356) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57730333745221) (lf 16375832692) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 17181491270) (lf 15638257831) (lf 15638257831)) (lf 3195245))) (node (node (node (lf 11208302727) (lf 1134992876326379548) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864341) (lf 864777995511398430) (lf 64325255864341) (lf 64325255864341)) (node (lf 663625) (lf 1130538762775740532) (lf 663625) (lf 663625)) (node (lf 8389566579) (lf 8560226107782356140102) (lf 8389566579) (lf 8389566579))) (node (node (lf 149534520999944) (lf 819754099167117364) (lf 149534520999944) (lf 149534520999944)) (node (lf 516157) (lf 7527136373262611120182) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 8781695088973470040072) (lf 6510288969) (lf 6510288969)) (lf 3195139)) (node (node (lf 999903581552459918) (lf 109961632350236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12953559225) (lf 1130512367651176462) (lf 12953559225) (lf 12953559225)) (node (lf 876645) (lf 17181098006) (lf 876645) (lf 876645)) (lf 3293509)) (node (node (lf 8560118005452542083208) (lf 12885590080) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 119310502125705) (lf 1130538757407031332) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960491) (lf 135255768875116) (lf 7449960491) (lf 7449960491)) (lf 3506557)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 12684992677) (lf 8264852999531353325596) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921925) (lf 140754334187576) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676909) (lf 7305739406784581795878) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 1134996726899245086) (lf 1138699) (lf 1138699)) (node (lf 9002857885867424645268) (lf 900812290088566824) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135043605) (lf 107761266884616) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805189939383) (lf 1153056759033544792) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 98966516703378) (lf 918841539252813888) (lf 98966516703378) (lf 98966516703378)) (node (lf 4362575925) (lf 1130480481410842632) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 7674593209172499939340) (lf 2056403) (lf 2056403)) (lf 3375389)) (node (node (lf 8412526040113556504708) (lf 98967321215016) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 140754333892628) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7047258181) (lf 114360350015526) (lf 7047258181) (lf 7047258181)) (lf 3539285))) (node (node (node (lf 1409392645) (lf 15033720928) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 8265006121918684200988) (lf 12819226791) (lf 12819226791)) (node (lf 114912724033677) (lf 1130537660177088582) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960233) (lf 8560181064089500958776) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552835723) (lf 1135014319756378152) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669479) (lf 7896107278036934131756) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104419557713788950) (lf 7674593206973476683784) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 7047159865)) (node (node (lf 819742003734659206) (lf 1135017068199903304) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1130538755527983112) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 118756785979406) (lf 16980386013) (lf 16980386013)) (lf 3260711)) (node (node (lf 8486322024707295297670) (lf 117659287601196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 16845930564) (lf 48933166964805) (lf 48933166964805)) (node (lf 15369543845) (lf 108864805060676) (lf 15369543845) (lf 15369543845)) (lf 3490145))) (node (node (node (lf 1105927) (lf 864776894858919964) (lf 1105927) (lf 1105927)) (node (lf 105564794618024) (lf 7084333437505344225310) (lf 105564794618024) (lf 105564794618024)) (node (lf 7449698375) (lf 140754334449752) (lf 7449698375) (lf 7449698375)) (node (lf 1153052362330144976) (lf 1153030369411907652) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 96217938911371) (lf 810743601377476654) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953542185) (lf 7084369478396991160372) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798002144061571222) (lf 7674737322161552801800) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 7986864191)) (node (node (lf 103914386137229) (lf 138551552344148) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819292335) (lf 1130531059214909452) (lf 12819292335) (lf 12819292335)) (node (lf 141302345490649) (lf 90169885884436) (lf 141302345490649) (lf 141302345490649)) (lf 3350935)) (node (node (lf 12416524455) (lf 117659824472116) (lf 12416524455) (lf 12416524455)) (node (lf 48933703852041) (lf 16846340214) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 130855843250256) (lf 16577781959) (lf 16577781959)) (lf 3482023))) (node (node (node (lf 13355835527) (lf 774706001822973982) (lf 13355835527) (lf 13355835527)) (node (lf 101716973740197) (lf 9298059819944828796958) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223433) (lf 6789032397843495747592) (lf 6510223433) (lf 6510223433)) (node (lf 8389566517) (lf 8560262136579375169606) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570224147) (lf 963869287243235380) (lf 5570224147) (lf 5570224147)) (node (lf 11584834534455200006170) (lf 1008906378532257846) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14564376776) (lf 1153055654153191432) (lf 14564376776) (lf 14564376776)) (lf 3449251)) (node (node (lf 352291) (lf 123155772080156) (lf 352291) (lf 352291)) (node (lf 581699) (lf 1071941932995690510) (lf 581699) (lf 581699)) (node (lf 1990885) (lf 6789149499130388987926) (lf 1990885) (lf 1990885)) (lf 3293511)) (node (node (lf 11611234443) (lf 13422461000) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 1130522264866586662) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 17181868148) (lf 1941613) (lf 1941613)) (lf 3408255)))) (node (node (node (node (lf 1597575) (lf 13422362691) (lf 1597575) (lf 1597575)) (node (lf 15906218125) (lf 7895981168451274506268) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 1130522266879852612) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127590605) (lf 1153022670817132582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13624254603) (lf 878296496611885096) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508519) (lf 9298077839840896450600) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974708232082422267924) (lf 127552476479496) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 16845438984) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 8560226075896518934540) (lf 1810525) (lf 1810525)) (lf 3490077)) (node (node (lf 88859811084653856798556166) (lf 112161460944936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217821732469624815622) (lf 1130494776001740822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 134151559610406) (lf 7315693605) (lf 7315693605)) (lf 3473751))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 7896125283639350624284) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 1130531063778312272) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105583) (lf 8560226100085774745656) (lf 2105583) (lf 2105583))) (node (node (lf 112711552966797) (lf 864785697394393132) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 8265060173910305767468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415315) (lf 7231952413996934955016) (lf 135804250415315) (lf 135804250415315)) (lf 2056427)) (node (node (lf 963870386419851398) (lf 112155823800387) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362592311) (lf 1130484879725854732) (lf 4362592311) (lf 4362592311)) (node (lf 16980353181) (lf 134149948997646) (lf 16980353181) (lf 16980353181)) (lf 3375405)) (node (node (lf 57727112241189) (lf 100067235512366) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874311) (lf 13959913552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 134153572876356) (lf 7047274535) (lf 7047274535)) (lf 3195235))) (node (node (node (lf 4764803079) (lf 918820090991370268) (lf 4764803079) (lf 4764803079)) (node (lf 12148170899) (lf 8264925058224903012382) (lf 12148170899) (lf 12148170899)) (node (lf 1504246260973486094) (lf 1130538761970434152) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 13651122103080490516530) (lf 1153035866970128452) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 95667109314694) (lf 900815587818102830) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288719541) (lf 8265006135112823734324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 1153030365385375752) (lf 1777753) (lf 1777753)) (lf 25636487230)) (node (node (lf 990895282651873428) (lf 1135030262339436640) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1581121) (lf 1130538755796418572) (lf 1581121) (lf 1581121)) (node (lf 141302345474257) (lf 135249863294996) (lf 141302345474257) (lf 141302345474257)) (lf 3473729)) (node (node (lf 12416524453) (lf 109963377180726) (lf 12416524453) (lf 12416524453)) (node (lf 114912455614661) (lf 1130494776941264932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 127557845188696) (lf 1908841) (lf 1908841)) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 819744752982736926) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916265447589) (lf 7379472340983537303592) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206729) (lf 6789041405042750504968) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461493) (lf 8560262142076933308496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 1548443) (lf 8265060184905422045248) (lf 1548443) (lf 1548443)) (node (lf 680011) (lf 81373255860236) (lf 680011) (lf 680011)) (lf 3178761)) (node (node (lf 1400995) (lf 95668115193886) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 140754333843470) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 8560117995003019984918) (lf 1990887) (lf 1990887)) (lf 3391821)) (node (node (lf 1417261) (lf 117661435084876) (lf 1417261) (lf 1417261)) (node (lf 119311039013001) (lf 1130537658029604902) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792233005) (lf 7969741127546529169444) (lf 68726792233005) (lf 68726792233005)) (lf 3539327))))) (node (node (node (node (node (lf 548871) (lf 10603749406) (lf 548871) (lf 548871)) (node (lf 11068316684945203691532) (lf 16912449620) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262138234951729288) (lf 1130517868027969592) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429788191944442740780) (lf 8560118002699601379364) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9740205152082650513412) (lf 900827138461597726) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 134702859460773) (lf 810740297540993064) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 7231799291609604079624) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980596) (lf 9003074071839315427408) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 1008906383028650038) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466539) (lf 8265060189303468556360) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 108861046964236) (lf 2056413) (lf 2056413)) (lf 3490065)) (node (node (lf 88255274414891845003001860) (lf 112160789856286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681115941660810297348) (lf 1130517865612050452) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925283) (lf 118758262374436) (lf 1925283) (lf 1925283)) (lf 3457359))) (node (node (node (lf 1597587) (lf 1335380) (lf 1597587) (lf 1597587)) (node (lf 61026049810471) (lf 783712102706954268) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 1130538759554515012) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 909419) (lf 8560262118987189125158) (lf 909419) (lf 909419))) (node (node (lf 24740957888523) (lf 900812289283219496) (lf 24740957888523) (lf 24740957888523)) (node (lf 101717107957927) (lf 6715398563727063498796) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 6789140484234552836104) (lf 48934106488855) (lf 48934106488855)) (lf 7986913337)) (node (node (lf 100615985488019) (lf 918844280247222339) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107741) (lf 1130512367248523272) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 6789077437138304417806) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 127005875364007) (lf 95669054717996) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 1130537656955863062) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241477) (lf 118759604551736) (lf 15638241477) (lf 15638241477)) (lf 3473755))) (node (node (node (lf 13221568645) (lf 774708756574732316) (lf 13221568645) (lf 13221568645)) (node (lf 12953444521) (lf 7084306415907579953182) (lf 12953444521) (lf 12953444521)) (node (lf 8707854109071898132620) (lf 140751448268880) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17248919761) (lf 8560262128882793775160) (lf 17248919761) (lf 17248919761))) (node (node (lf 7527046286980775231620) (lf 94568939421740) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 7527136368864564609070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1153022668803866632) (lf 119311441649815) (lf 119311441649815)) (lf 14020088509751603462204)) (node (node (lf 1269907) (lf 117658683621460) (lf 1269907) (lf 1269907)) (node (lf 516151) (lf 882790748511567884) (lf 516151) (lf 516151)) (node (lf 1843297) (lf 8560036925811680657422) (lf 1843297) (lf 1843297)) (lf 3457327)) (node (node (lf 57728185999397) (lf 123156980039726) (lf 57728185999397) (lf 57728185999397)) (node (lf 48933703852101) (lf 16846225512) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 127556637229126) (lf 16040927463) (lf 16040927463)) (lf 3211625))) (node (node (node (lf 4765048839) (lf 963877533110681628) (lf 4765048839) (lf 4765048839)) (node (lf 29140480991253) (lf 9297969747952281223198) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510223437) (lf 1130537662861443182) (lf 6510223437) (lf 6510223437)) (node (lf 16577880243) (lf 1153051260133146692) (lf 16577880243) (lf 16577880243))) (node (node (lf 5435940877) (lf 1008901984982138926) (lf 5435940877) (lf 5435940877)) (node (lf 101717040857256) (lf 1008905279020630068) (lf 101717040857256) (lf 101717040857256)) (node (lf 5973401673) (lf 1153035862943596552) (lf 5973401673) (lf 5973401673)) (lf 17248821441)) (node (node (lf 855771350710796430) (lf 98966515908636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 175926223028280) (lf 1130494775464869902) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 108861718052886) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195205)) (node (node (lf 12416524425) (lf 138550679928886) (lf 12416524425) (lf 12416524425)) (node (lf 128107132035271) (lf 1130533259848810532) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638012073) (lf 134155988795496) (lf 15638012073) (lf 15638012073)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 12080144436) (lf 1138821) (lf 1138821)) (node (lf 11611234445) (lf 6420178592157042720796) (lf 11611234445) (lf 11611234445)) (node (lf 15772262603) (lf 1130534360702631992) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 1153040262869221412) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 900812293645844612) (lf 107212987596830) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002857885867424759956) (lf 8264961092519480180776) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327403610181) (lf 90169080578056) (lf 64327403610181) (lf 64327403610181)) (node (lf 974903) (lf 1153056758496673872) (lf 974903) (lf 974903))) (node (node (lf 99516339626117) (lf 900827140743299136) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056363) (lf 1135024762163740756) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 134149814779916) (lf 2056415) (lf 2056415)) (lf 3162391)) (node (node (lf 8412526040113757855906) (lf 138549069316126) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878649893058) (lf 1130534358286712852) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876069) (lf 17181212708) (lf 1876069) (lf 1876069)) (lf 3391829))) (node (node (node (lf 1409359877) (lf 14362632278) (lf 1409359877) (lf 1409359877)) (node (lf 11745452199) (lf 7084369465202851627036) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 1130531063107223622) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943791) (lf 8560172056890246201400) (lf 16040943791) (lf 16040943791))) (node (node (lf 42334217805837) (lf 107213658685480) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015777091735) (lf 7379562415175108132908) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 1153011673687425032) (lf 65426780905495) (lf 65426780905495)) (lf 7852597337)) (node (node (lf 118208171532423) (lf 963880277192015939) (lf 118208171532423) (lf 118208171532423)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 6241755165) (lf 107761669537806) (lf 6241755165) (lf 6241755165)) (lf 3309861)) (node (node (lf 8486322024707362447522) (lf 109962706092076) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 12349300792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676901) (lf 134152767569976) (lf 15906676901) (lf 15906676901)) (lf 3375457))) (node (node (node (lf 11074183301) (lf 819744752848519196) (lf 11074183301) (lf 11074183301)) (node (lf 1417385) (lf 6420241643651337650206) (lf 1417385) (lf 1417385)) (node (lf 7449747527) (lf 1130534362850115672) (lf 7449747527) (lf 7449747527)) (node (lf 2105577) (lf 7674737355146901635140) (lf 2105577) (lf 2105577))) (node (node (lf 253967) (lf 1135001675037114412) (lf 253967) (lf 253967)) (node (lf 35737953558569) (lf 9298059828740921819182) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068439) (lf 8560172030501967134728) (lf 135804653068439) (lf 135804653068439)) (lf 9445872513900345000124)) (node (node (lf 10478164998020038606868) (lf 123158389325908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 1130517865075179532) (lf 12953575607) (lf 12953575607)) (node (lf 193520556802128) (lf 9076626824669780443150) (lf 193520556802128) (lf 193520556802128)) (lf 3408183)) (node (node (lf 11342766245) (lf 109963242962996) (lf 11342766245) (lf 11342766245)) (node (lf 48933166948361) (lf 16846323828) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 118761215164496) (lf 16577847527) (lf 16577847527)) (lf 3244397))) (node (node (node (lf 13355786375) (lf 1135014318951071772) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 8265006123018195828766) (lf 64324987297813) (lf 64324987297813)) (node (lf 794705) (lf 140754334679156) (lf 794705) (lf 794705)) (node (lf 7852679253) (lf 8707800060372300988486) (lf 7852679253) (lf 7852679253))) (node (node (lf 149538950201356) (lf 864790095440904244) (lf 149538950201356) (lf 149538950201356)) (node (lf 499739) (lf 864791189650931766) (lf 499739) (lf 499739)) (node (lf 123709622509769) (lf 9003056017858387312648) (lf 123709622509769) (lf 123709622509769)) (lf 3219847)) (node (node (lf 8191210140077751713934) (lf 112160655638556) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17248559289) (lf 1130517865209397262) (lf 17248559289) (lf 17248559289)) (node (lf 106994141370981130044981282) (lf 6125057705276382412822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162439)) (node (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 1130504672680280102) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 135255903092846) (lf 15906726059) (lf 15906726059)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 12886237248) (lf 1138823) (lf 1138823)) (node (lf 11611185293) (lf 9297870667660967264284) (lf 11611185293) (lf 11611185293)) (node (lf 59928551710789) (lf 1130512371275055172) (lf 59928551710789) (lf 59928551710789)) (node (lf 16980484301) (lf 7674674288259443916838) (lf 16980484301) (lf 16980484301))) (node (node (lf 1006739467) (lf 1134993975838007326) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 8265042157312772997160) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 108860778528776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 135805928259798) (lf 1153055660595642472) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 98966046916740) (lf 105564055699520) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362575917) (lf 1130481580922486792) (lf 4362575917) (lf 4362575917)) (node (lf 2056395) (lf 7674674273965792755724) (lf 2056395) (lf 2056395)) (lf 3391773)) (node (node (lf 1368103) (lf 100066832859176) (lf 1368103) (lf 1368103)) (node (lf 1026932878448541828) (lf 10066550806) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258149) (lf 118758396592166) (lf 7047258149) (lf 7047258149)) (lf 3359063))) (node (node (node (lf 2483134469) (lf 15033172035) (lf 2483134469) (lf 2483134469)) (node (lf 11745419407) (lf 7527172387765978988572) (lf 11745419407) (lf 11745419407)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958125) (lf 8781541992974418231352) (lf 1958125) (lf 1958125))) (node (node (lf 95118293049477) (lf 783720904101576748) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968418983) (lf 8265042159511796252716) (lf 135801968418983) (lf 135801968418983)) (node (lf 12618104419557713690646) (lf 7969741112153366380552) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 1693418338862694456)) (node (node (lf 963857191810515078) (lf 1135017065582231619) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091053) (lf 140747891343368) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 127552879132686) (lf 15101304989) (lf 15101304989)) (lf 3309863)) (node (node (lf 1384489) (lf 123156845821996) (lf 1384489) (lf 1384489)) (node (lf 57729259987013) (lf 13288128539) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 900805692213452828) (lf 1006706695) (lf 1006706695)) (node (lf 3691421747) (lf 7379481342685233922078) (lf 3691421747) (lf 3691421747)) (node (lf 7449698319) (lf 1130533264412213352) (lf 7449698319) (lf 7449698319)) (node (lf 1990771) (lf 7969930296323065118788) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 819750800632234030) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362543157) (lf 7379562419573154644020) (lf 4362543157) (lf 4362543157)) (node (lf 9076770979996205891734) (lf 7969885227341442498568) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 25636552814)) (node (node (lf 121506572181645) (lf 1135024764781297750) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819292319) (lf 1130533258238197772) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490641) (lf 101165002326036) (lf 141302345490641) (lf 141302345490641)) (lf 3375425)) (node (node (lf 11342766217) (lf 123157382692916) (lf 11342766217) (lf 11342766217)) (node (lf 57729796874249) (lf 2097179) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 134154378182736) (lf 16577781927) (lf 16577781927)) (lf 3539315))) (node (node (node (lf 11208417415) (lf 783715955963707422) (lf 11208417415) (lf 11208417415)) (node (lf 101716973740181) (lf 918821191039942686) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 78074452492296) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852433461) (lf 1153040265150922822) (lf 7852433461) (lf 7852433461))) (node (node (lf 10134659219) (lf 1008905283517022260) (lf 10134659219) (lf 10134659219)) (node (lf 1564861) (lf 8265105215404137693238) (lf 1564861) (lf 1564861)) (node (lf 15034163400) (lf 1153056753664835592) (lf 15034163400) (lf 15034163400)) (lf 3482023)) (node (node (lf 417827) (lf 138548935098396) (lf 417827) (lf 417827)) (node (lf 614467) (lf 1130534357884059662) (lf 614467) (lf 614467)) (node (lf 1876163) (lf 7305658333195195957270) (lf 1876163) (lf 1876163)) (lf 3342663)) (node (node (lf 11745452171) (lf 123158724870216) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906181) (lf 1130531060959739942) (lf 128107668906181) (lf 128107668906181)) (node (lf 68726792478765) (lf 17181884534) (lf 68726792478765) (lf 68726792478765)) (lf 3441023)))) (node (node (node (node (lf 1204363) (lf 13423370312) (lf 1204363) (lf 1204363)) (node (lf 103915460010125) (lf 8264916049926136627228) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625468997) (lf 1130531062973005892) (lf 59929625468997) (lf 59929625468997)) (node (lf 130307497500845) (lf 7674728331454972461094) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 783718705078321192) (lf 11476787339) (lf 11476787339)) (node (lf 65424767508503) (lf 1008898681950863400) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974726248130400518164) (lf 134149546344456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 135805122822326)) (node (node (lf 47832447049751) (lf 1008911880586788928) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074909) (lf 1130493675550572552) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 8707800028486463782924) (lf 6510321749) (lf 6510321749)) (lf 3522845)) (node (node (lf 88859811120682653817520134) (lf 11274977320) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023060679) (lf 1130504671606538262) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 135251071254566) (lf 7852564549) (lf 7852564549)) (lf 3490135))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 16040452239) (lf 8265060165114212745244) (lf 16040452239) (lf 16040452239)) (node (lf 130306960629901) (lf 1130533262801600592) (lf 130306960629901) (lf 130306960629901)) (node (lf 1958097) (lf 8707800052675719594040) (lf 1958097) (lf 1958097))) (node (node (lf 774704907278172292) (lf 900814488306475052) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651925158) (lf 8265105209906579554348) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 7305739390291907379208) (lf 119311441748119) (lf 119311441748119)) (lf 2072701)) (node (node (lf 237595) (lf 112163272949836) (lf 237595) (lf 237595)) (node (lf 4362592303) (lf 10403020812) (lf 4362592303) (lf 4362592303)) (node (lf 1135030266232406172) (lf 135249460641806) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3391789)) (node (node (lf 31338833174537) (lf 105564793733166) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120453641) (lf 16846028880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986864231) (lf 135253084520516) (lf 7986864231) (lf 7986864231)) (lf 3228003))) (node (node (node (lf 1543626759) (lf 918841536836894748) (lf 1543626759) (lf 1543626759)) (node (lf 16308936883) (lf 9297942726354516951070) (lf 16308936883) (lf 16308936883)) (node (lf 1504262754050588686) (lf 140754334580840) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16577896691) (lf 8560262135479863541828) (lf 16577896691) (lf 16577896691))) (node (node (lf 95668115988618) (lf 918829992434565166) (lf 95668115988618) (lf 95668115988618)) (node (lf 101717107974313) (lf 9298023803242437673012) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 7969930263337716285448) (lf 53332287348821) (lf 53332287348821)) (lf 210014640652350)) (node (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1441187619047702584) (lf 140747891376140) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 141302345441489) (lf 17181081620) (lf 141302345441489) (lf 141302345441489)) (lf 3506497)) (node (node (lf 11342749833) (lf 112162400469046) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 1130504672546062372) (lf 119310502125765) (lf 119310502125765)) (node (lf 7047028777) (lf 130856380121176) (lf 7047028777) (lf 7047028777)) (lf 3187075))) (node (node (node (lf 1122313) (lf 864780749256523806) (lf 1122313) (lf 1122313)) (node (lf 103916265447573) (lf 8264916056523206393896) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 8559928836122088685576) (lf 5839167571) (lf 5839167571)) (node (lf 138554908754148) (lf 1153040265822011472) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14161207443) (lf 864791188510081078) (lf 14161207443) (lf 14161207443)) (node (lf 2056381) (lf 1008911876090396736) (lf 2056381) (lf 2056381)) (node (lf 1558296054108602394) (lf 90169349013516) (lf 1558296054108602394) (lf 1558296054108602394)) (lf 3211529)) (node (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 16845537300) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 91270471270436) (lf 1892547) (lf 1892547)) (lf 3440973)) (node (node (lf 24741897609229) (lf 123158993305676) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107668906121) (lf 1130538757541249062) (lf 128107668906121) (lf 128107668906121)) (node (lf 13429788191944845590604) (lf 8560036937906308562980) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 10940022812))))))
set_option maxRecDepth 524288 in
private def p24864 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2427cec4a10d353af6006801d1d793e6e10d820f06253e663d687369f2f14342204f95843a10f40614f938b0618ca261c4c3097e146a285c5830cfd13661b9859f091e0e1a26bc4d70a161362787c07b1e1d3e4624883869f1f16c47a04f8d86f63af2001c0590246000c0434f8585463e12380c7ad0e013e2e035808e858b175403783ac85870b0c18082c49f1301047af4f3182e23cc27c2c1731f0904d6008800d02693e1e00681369f0b16f4031819e874f0df41d347d382461cd4389c7d30e250a5603a83aa85230a5417c82909f0715042b14eff80f63bfa7c0c4c5074d04f60208089002e030a09cc13d003204e27becf7d1efe36240e28da89eff07240e58d809efb327464981c7191d3dee6fa8d8f04de357a640cc81193e09bc6474f7982f2012c0c6468985b62732341c6890aea1a0a7bbc01f01663b027bac53508fa3dce37085669ee314b40568f190bfa082c7b7c7eb0e871f543a14b018cea19dc5804f6d8b6a06527b5c099017d3da632f868082db0bf417b854302d9347e0568d1e9ecf0d5415e4f6589d225c251fc0ad147d06160b88037040a06127b1c09901b93d8604c80d89ebf0264061469f8d721ba234dc69b0afa1a7a764c1451d92146a2b5c37b0a660e5a2b4c56b0a0215a27aec37b0b620e5a15dc6990d2e0aec269415f8286057a7adc5430ac53d660a4814301813d5e04c80da853b0a740cf4f55803616327a9c0eb1bad3d461ba806707393d3e07f84bf09151cae39587e10dfd3d3639887c48edf1dbc3ef86fc9e97006400f80da9e930f5c1de8b269e8f30441348b909e8b19cc5c84f43892e1fa43c8c7dd0f213d061bd83f9008e0e5279fc58d0d76199428d47e582e200dc2cb81888fb70bd43ab87f30ea11bce3f286f30f62153237ac6f50fb53cf629186c0870b0dcc1c24f3b8fbe1dba79cc29d15193cde0b881849e6b01ac04546618d761982799c3730b2a0f241c246618cc2146a798c2690b2e00ec0c340c9881a148421240c5818a003c064434982820d2406981649e4b0cfc7924f2f8d1a1b5a78cc3250bfa1b12368c54f06ca078e3da87b70ebd05ae0a2816a823714e43684115822a004408d409382f201142d9828303c6064a048c093001a02426b2c06b01211bbe02883908ddb002c37786ec9733133428d41b580f206d21d7c54f07531b740ecc7f10f5d06d61be84d10baa0eba070c5a7071d020602c805b00ba015c02a80811a62359c6c9823702f63cac6e380e10bae372c3558da303aa0acc0d640e19e56371c0bd8f19036a368c15d86ab1b95020e2cb81848103016402d805700aa0df40408b991a4a359411b85d901c20ebc784854506ae05aa040c0eb00b6015c02a80811a66365411b85d91e563c2478c8dd1057636943558dd881030204041805b00ae01541d485d907ce3c640ec8f2f1e563cb67968d3683b3176478c83e7046e0764796cd350d6a34b278cc17b1e590f9e1be8f1883b308dc69b83e703b2266a797cf090bb20df40708131075d3cb60ea82b303653cae0bd85cd03b206c2794c25b057d3c9e02881169e4b0c6c1b24f1d81ee04ea1d4c05507523c746cb43a986fa0ea278ec0551e3a36641be8f27075e17547924f2780aa3c746cc84d11e4b1aa46cf470b8fc21c2a5bacb7716ea146a791c5b500a60e4a3b6c7ad0ed93c863f0872a9e3f099417243a9898e0f941d44f1d87ce3c6e2e58f149e33131c1f283ac8d3b131434e40a38292028a11ac235045e0c4a050c0a101b53c5e1be83a89e2b0df41d54f0f86fa3c52390cf0f0e413aee22e86f70e491e1e75d87869e2b17641d54f1381ee04d2788c4770ac53a8e29b8ea29e1f1fcc3d74f0d86fa0eba785c37d0bb20eba779c1431de53c260bd85d903693bc6299847708851f660a18ef08f071fcc3c1470d8fa61c323e7c7d90f9d3c1e32f867e9e0b14cc2214f038a6a0ccc780c6b90da11d9e3f087669dff17640d94efd8f9e1f643b447978fe61e5a77dc7170f611bde37b87868e7f1f9c39f4ef99d661ec277bc7970fe61f8a3cfc7b70f3d3bd637a879a9ddb050c7764ef38a763bc6195815e817b14ec05e4eed8a7a3bb2777c7670fc21f1a776c33902bd3bae33a83210d853ba638187ec9dcf1b6c772c7f10fc53b8e3fa8eb31da30c7c7684ee1858e3b7e18382409dbb02e40af4edb82fa05fc1894ed98822146a76bc6b9066e18843694ed5837a3632769c07101b53b4629886750d853b3e37b870501dd3b363ac87178fce1c5a383cec306c11be63af80ef0df21c1a55cc31b062e2ae2765c0d702d93b2607f816a8e971f9c3a54ec786fe0e0428d41f384b607ca51cc31b063228e2758c0cf1d6107ce0f9832f06253b1609f8531029d3b0e75987589d83057c0ad8331022d3afe29886c29d7b16c41ca47bb8e521cc63ef873081bf037c00b80e08ec31ff41b086fb8df61d823a4c6fb0e911bae37587bb0add3aee3ea87f89d731b7411587f90e8f1f543a34eb781ee00a275ac14502d93ace3f387e49d6305041a0836502ca3abe3ab8ead8fe61c82755c7fb0e4f1edc39347f18fe61fc2754c56f0f8a1f7c3dd4ea786ca3a963f887f30ead02f60a180bd1d470cd40af4ea1867e1c7618c813f06ca02a43af81510e071be438e43698e2e1f9c381415d828605721b3c36905da0d9a74fc1410682058a74ec40f0881) (q (ReplayFast.packedGroup 6 0x41c602785b30512064a837c04d072141b62da8053072d17c610685f103f541ae0198086a0d3160c2b986849dff074477f5067898e0f7c3ee506583ba0a0c0c9506380a60e52830c4290862417e26084bb0a35417611482a487e7169c1f987c2a0b701447c647c3809a1f0a82cc2810325415e2d18384a0ab103c2f9505384b60b02828c29b1519413e10a81b30ae2064c0c88275041a08d418982ad0359085610a827d031906c62ec81b0a09b0834189503b84fa40ea825c06d011d412614d8996a08f0e1477785e09f6701a404c8fb2a08b018c14d819ea08716cc0c950418ae23c5281fc5a9032140f62488386a077087c0c64fb19f6206c40c981f3032140e62da8190a06f085c0c8503580d60222376c3750dda3f32819c045031940c679082cd030d0fbe03783ef011940be02383fb011940b61988f898a7605723a7c03f0b2e17843e387671e420e1479b841303fa3e22152c5bd03860672133c6ff0dfa3c8439881871e6e06740cf831d04ce07c41a282f50e9e0a92225c05b03863f3a222c4450a0a112a7d9c5c500ce1cc47d9819ca04b00a409380d89fdf3fbc7b84fcd80ca3f326b8c4a71ae117be2f79024a057153437887b0a053175c0d8502783f21632812c09b03f535be2538d6ea047193c6c7502188323cca80fcd890d6a360280ec5350d95406e154813a9f77018c7dd50198082022280bc5d11e19405629984409ee300e47b850138b3e0e1a808c50d0acd403e2e485e89fef01b47fb500d86560572805c35302cd402612e8100a00f14ec0ad50058a1a158a801c1d700da1fca800c54302d13ff60378f16814710440514be197c22f8c28d4ee186aa3b827f7ceef1f313efe7cc8595007a1f1c3b383869f3316542f04f919f323e8a7b8c41b1e653b761ab8ecb8a863ad2760c33102bd1fce11c85d303611f9e386800a8fbb17641d642bb8bae0aea0d9c1d503651f5e0a18ec08fab0c947b847c386f63ff23e0c0731fed1efe0208fee8f6f01a47f747b580ce3efa041c1710105032623380c8829f04fc0a74165828205923d6c53b1db906260b88188830f05c40c34151827e05420a9c13f02a5053609f814c87070dcc1c141638282058a0d0c17303410e761ba839c833b05cc0ce419b82e6066a3d5c3591d951d8e1e68f908e3f1d8c38f47098ec61c223a9c7b70ea51ea63db87b489071eb424147758f5a1dd23c0c7d50f011cee3ea873a8e0b1f54382474d8fba1d32378c7e70de10bd63f382f48efb1f9c3be478b8fe61e2a32ec7d70cb915be3e1856e8f4f1f042b747a58f7e15ba27fc7ab09fd1e8e3d284fe8f431e9c27f478b8f4213fa3a9c7a909fd1bc63d184fe89071e2c24142f58ea60bd2005c6f100153ffe29b8f5a9f47019c7d1429586fa0a527b6c1791ed906162ce81849e9f0e047a7411b8d72046a798c1c71e611bbe1bd86ee81c30dec07043e780f20f9a751c1431d4504060a381008cd31aec33441fb82fa07ea0d8c17b036106be0bd81ae82b3050c0ac415b8286056a0b0c14302c106560bc8194832705e40c9418f82f2063a0c8c179032106b60bd81ac87230dec1c8439786f60e5a2f9c6bd0be51b3e35c86ce8d9b1ae436646cb8d721b2a1d6c37d0759098e0bf826289170e04245418d82f206320b4c14502d105be0a2816e82cf05140b346d38d721b4a75fc3271d7d0e4e1bd8392871f0dec1c74fc98baa3f22108c17d04213ede0398fb69e1301ec7844f2386f63c8a76bc5391dad3ff621a83929ff700a42bf81b09ff3003c11b80dc9fef075c0464ff583ce35927f9c06d02f6075c11b81b09fe30fb478a4fef83ce02227f6c06f1e193e4601e8f909fd7007c05f4fe98ba23c52162c3ed06fa13141624faf80da075c044443b8b5a10ea0f9c35503e51d5603681db1f5d1ce63aa87389f7707047dd4fe78822111a153c2a70625027e06c82551ec2027c32482229fcb0ec47cf4fe38b16160434b4fdf80d23f7a7f0c5cf0d2d3d367a685e09f17011c1fc8f8a9fbf02247eec00f01b91bb63768770836705ec0d981b1054e08d27bbc53b1eed3ebe0bd8fae9f0317547c0478f8fce1e3a7c8c3730b2a3e427edc1d51dfd3f66766835e9f9b0dd47e64fd7846e3d8a785c07b1e150e1e1b98386833f05cc0cf4fbb82e616f47dd42118bde08427eac33306253f4e0ea82b305d13f461128f629dff05ec77f4fcf805e021a7e6c4a707391e6e27f879b0fba1e9277fc2b31dfd3f2e03a8f0c9f5f175c7d74fc986fa01e426883ac8fc3172c1d5c37d00de0eaa3e6c7e10f991f4e02e80f3054612bc3e98fa29f8f010c0474fa18b4e3e823a8c7f30ea20bd27e2c24f017d3f0e0798491007a042a7e0c22504a93efe14d8fa29f7b010c04547df82f63bfa1cac37b07291c3e3ef870e9f770a6c0cf443b86f6013421d427784fe09dc18942b18bd6180a155c2ab05623e6a7dcc0f302453ede11b8f2a9f6b0aa41894fb3844a03727cccf990ee910ee21e8392857310ec216851a842308c4108809f03f50ade15b82b906251ef63f087bd0add3ec60bd81b28b87172c1f085a70bd10a760b9805b0b860a727d7c2b503653eb61b98033070d3e861bd8fa09f571c5c3914fa983f20c4a26cc03309b13e9e0b985c30546067a7d2c65f0d2d3e860288fa09f4705cc2e2819e9f3b0dd47ce839c9f430fdc1ca4f9f83ce) (ReplayFast.packedGroup 6 0x18be31786310b1907460e8904e84c70edc13151378b7a451a20ac4fb08292ace02d9136806f00dc5594fef87923fba7bbc00f1eed443e2d8910ea24316848b050bb8a72448282ec33721750206016808088970f64225503d80b6417280dc03d207903f607e901a9f2b01347ca448386f2120a898c32322611a4e1a38692a2d70c9c8b54fd780e63f5a82bc03f20ad41ee033907aa26716cc89944d9879e1362809c03d20251b1e19286c6a077012c81d421583ba0852833c07920cd3e061be8f80a2cb0d4c76547ad82861eb23d5c1450f5503e613d80f8a1f316c48b2503980a640e2876c32d21d941fe29e90f883cb079483f47dd80f61f727b6c0531ed944c62979130a2fb057c89780c2a2f70d3436d50b7864e14c438b8eb3029e42dc75f517983463d9a8bbc53308f615828bac31706bd443e1c7853b221d45a6295910496a714bc8b44b518a4a15323f3cb5316a2146a04bc097006a1f9a8b9c5430dce159a8b8c54d22df076436d44ff881a149c27f516d863642828b5c53102a11886310811aa2d302ac0a844ab89561bc28b3c04503be43ba21cc42b0872146a131c0330b2a16ec04386ff0dfa1d9c79d838709c644f207cc0f904c50a9602d82a4a2cb01441cb47e187f61f828b1c03f0b460e1a8acc147029245628b0c26f030d10ce2d68432a2bf003478a515d9d7a3c527a6cf4d03392f0e5d98bc3076a2ee279bc03f0b463cda7aac01d1ea9456e394870f024545660bc804b0051455e2ca8384a2730f7489c4221809608828aac05321dd450e0289142844316bc1108190a2a70f8c0465141828e05248a050ef843243ba832c5b320c9454642680a9116d1cae3958f30a27f16c489f514f809202fa11fc23f01bd453628c81430a12052406280bf009a11028a5c5c1079206f47f75149856606b28a3c591038617828a2c531064e1b120d8c07b0361450e0a3814302251f9e3f3810aa28315dc2bc8028a0f30f8c83c513f87e20e3a895c04f225510ce1f88433071d44f602e839c82330a2408c51398b5a44e289dc2b50d3144e62198392a26f06fc0434ab3a26e061250dca1b01562aca7f4c3e51fd144de3978701010144d6250829700b23ee260cc4c505812d361a08362968f2d3420e8419168d2d365a6842118313ec62ec807b1f6144ce141818ea26302bc0a846098c12184c2c6512f9dda0124857412f825204bc014512d827e1494378512b851213f2894c37b06fe1102754c67b0cfa16322fdd08f03b215322fcc5fb0bf23aa275cc1f101a23ae2893c3570a8a04c40b551258afa15c434251238a4a441275cc34b0c5a3ae2890c6170891447e29291051df6153288ec46f2237149488291199df6153a88bc0cf08de05943908550a22b03bc38487b8a227021407851118bc60e7c200510f8b62416c1ca910d81720582885c5130a1a1352884c165220f1c842a65105864602a40a851039cb233841dc8e6ca2030f2c1e48cf2a1ff397466983d71cc93aa675485e0a1f30ce436750e58a7a4392857c53d21f11d3629e83390d9e192436942738e9a09ca27ec5b30329105627e841509313c6629090af1e3142e630b8440a1331b6c84c82d7217143f634684b4a1f71e64759909ea1f30ce40ae443786723bb421b811a845718b411550f79d4a1b6a585c6750cee2c2a86cc1f1019a18b486c50ed8a6a43b2775c5231dd543d60f887d4a1e70cb478050d9869a08ac3a387f921e11fa686c87e8a1e30d3436e4273863a060416c8272a1df16bc0c8474984561d2422f50b7820642da876c6e51e01122e332848a9e270acc03b8f12a1d716bc0c74ee59dca4282874c51f09d21522873c5b30b5e1b4a363c5fd0a5a1b1a872c3391e01438e2968f18896b11fc27184b4a1c315042b350df86c243763ab90db8fe242f2851d0a30eb143663c8849a8c2b06947b3460b8c2a182c2c650d78d1a43561a186daa1a71fc4868c34d21793b9e1a6868d1dce427a858c3372161433e12d828ea19b143422350cb8b5a0e52864c7530fd9431e18d87070d853b0e76186c48ec31d8484750c58a26111a858c5352161430e2e981aea18314dc0ae47958e3e1e52858c6e1216142fe38390aca17b1a3436d50bb9dda14f410e8f00a17319dc35b50b78cd60a3a579c68d0d1e2bca85ad005088d42ce339867515c142c630c8f00a15f1fb43d48548a1371a3c84d908ea15b14a477550ab89ca1542854c34d0db63aac0b250a78baa0e9a852c62d0db91b7e36f845aa1473acc77547878dba1e1c22f50a18a5219cc3614427881a109a84fc6731d7d1b7e3c386dea13b3b94361509b8d6e426637a87f6a12f3b9484750958f22125a849c53720191a4e34986daa1231fc4847c347211b1a3c36d4789a11a10920a9c31d0a4e02bc08381528e931d243c4508d8f021c6a3cfc79f0ff5422e2d9818ea113013c0c65087823a1a2c16050858dee1172841c5370fb1420629b815e9aef01e478b4c898e0a1c92642cd771912019c0328c84991335dc6598063191135de02c805b00ba35da83fc5a920fb01140c84eb780e23ada83dc5c503393f56342867f04b63f52040c081010d0d162de805b054a067c12b834505ea1d14115507980ea3fa2809c495202541de2da83f10f8541d63a8873d041541ce0258190a0c716d483146638a8a3ad2131c66304c53ec62da80531f61))) (q (q (ReplayFast.packedGroup 6 0x49860fa91b323d22ac255ec091244a2af292fc3250e2a1d5c8b092211469497650284eb13ed496e929924f2476496612482e8a3670c944f88975236648828ded1bd13e12af655e8c92a4af031450f8d02a4a7494c92ac2492475494e9278a8f0e85494607380e91a064924649524f849648ea65dc1c1197549361cf8408814707dc05980a2825b04b430a51ed85161c240c84fa98d7a3ea2093c12d024e00a212fc6bb04bd324664e8c91037a323a55ed1ed134528fe19981f50236344c50fca3f143e02ac55e524b801e02223f2c7e520fd492680c8041002e02fa923c06b203128fe0548a3ea48b19b4375510d8a760cc4886523ba476451a921c79f09614906243851aa407096c1ab9202a47f3a948d7c31706c9413e19881430a761eb47bb91af209d48f63849073051548ee75c89c6a10f0d3484352398fc64282843cead0fe2421a384c28b0b660a3a078c70901e148de0748da4a46b0d2c068862d08d210343a4517f84b645fa826d04d2441461e2349186a467113c69d47eb851a16bc3f55231864a4282363c1f10d8d17be2f78312a45f3ab4916c34d2309322664480eca45314e430b86d2a4430d0c1b250a5869642928fdc1f1040d47260348088a37301347b54605815246f4302514783ea26da115c34b01a208aa7b7c41920ad1b1e19286c71ede451a7cdc545026205ba76bc5d50d3132e68e491609963471c103436981520da2652ccb1194a071c65c4a1594a602a450a4c7d81d631f23f2c285215d181618c83630eae1d643f887170c0907d612781f48e8f034407741f58e8e46e43f2861903e91f9619790af050a48820fac24523720b24128874703ea3b5c91489f083eb268c12891b90e8e27c4164832f245a18841b3875d0e0a1d5c3f88ead0c9e194c31e828305d2096c35c91fb03ea3e6c0a287e483eb1d1c19786210c9e194c31e853923721ae4111844703ea1f942869190a3f70cec8fd522d84a246e44f882c924530d9c3ac8717245225d2915d035203201b4163522986322d4c4ff52218a7a3bb410e86d2a37309148dc47c98bc21f3c3e44a8f951e488454851b984a227c48dc8db30c7a36b431689c6a09b3abc8265227837a36420d5cea9005206ac0969210a44b46e44f8522386a60dc2910c2d313c9487e1a6825b057e48448f0c68b023a47820a6c0ab029947968f28714a43b18b469d521b8d1a42a290cc3271d89466e066919aa42f1fec3939184a42b141c8274af78d1a2bda909c3b719a9484612d82bca3af0c9c29891d6a41f034469f415982d601c475a410f865e043c05b8158a41b022480c804302b1477e33f828c995f32bc65d4369a2d60da407646938e4e1fec8bd411f869a1a4c08f91dea417482c0e281bf1afd482e64881b9191d482690481c1037e3272904cd9903963242692c34b21791d1e1288746845b0d2c316822c95a3071c6bf474795a227c236cc07300ee3492116c6d90ff21d1c116520780d604ea902c2d31b2146068c087ee95a30914568422d8c5a08b2901c13105812b46506831b06860d943ac8eb315a2480618d91ff868647f61b287570fe24292657ccaf037a33ca116c0d1045947ee4e3904d217a26348fcd127141147b604289f6a32b47b457c4af586361b0a3f2c26501be46543f247438dd236ca392c69f17b5181e3a187248c0b054429586db0d1e2bd22b6c6070ada18128fbc2d123eb0d9c3ab87f1211b0d0c846476186860b443b051f3819e3b3a889c471222547c68dd8b529f573eac5a94a9fa2d22a7a08dc617023547be18c8b52a3db2a8c0cc8ad2a3d742443ab51e986363ac28f3c75723cb3ab48c251e383ee0c4a8f0d17b23bf3aac0b15087a2f6421c0b14abf957e290a8eec2db06cd476e0bf825ca3b30b3c48351d78d8a3ba48b550cd8a0243328eac75706c946a618d91a906c9474e034808c9d9f3b3c3924abfa2c22afa8e8c3c51c79473e236839b08b9073604285df0399473629883272392053a8dac0d723694436087910ca39706646c851c99dd23afa8e3c7430e352b468b68ad0a38b4584774916ca38719fc14751c19dfa180a8dfc10d021e00a28dec2d113c92a3e16d82d1151d46ee7668364a3730b6c4d151b7892a3efa53cd16d14f10c3618382fb061a409a8dac0d500513b260b58ec902751fae146828f009e064212ec25d0051109e29685fd015a438c3f58781084d46ce3ac871722c146c629d83310f5a05743d58f77235f043401445199fda00340238f0d081114262848519229a111a8d6cdd11b0a06f46ca4d379a5634a40de8d36a357013420551a582ba46940af50279db6409c1894a6986820cf4534503f809640fa8d4c7591d6645b28d3c3412309469602480c2a34745848d0cecd06cd467e0678d32a33b03446a0519b833234aa12fc25f062546661bd837d0801413606681648fcb07f469d8d371a6634e45b185eb0b22413469481c901da10743f28603232f1f3c396519581a2033c52e519383ea03728c8c16b1d6a01c406e504d865e09d4826518f809a0e5a8c6c01f02751996332858ca31719fc6fa4fed88163fb4200518984ea0c4a213c469084d451e2fe9146a30f02b407747bb830e1eec0cf5185819e05928c1c31b21c61f543f782f123031bec1b2517f86ae0c4a81bc04b206d144e2898440a2c314c48825147815a082a827c33102b9) (ReplayFast.packedGroup 6 0x3a46394df980de01140464c779a6633e40758c76996f441c0b14cad89ca13a45014ca784fa46224cbc99705a22662652ccad196e329c0de81c9194932de65681cb03823292653cca7038637e2656ccad196e06e40e28ca4996f386c0dd8cc2995b381c6ff81bf195932ae9278cab037a072465b4cab9956070c6fe524f9c1a33a40dd8e26a49716c433f5247867e460291ec30705f60a4a268c4d102d548460388073242148ee06688d8a46f0cc40a1825d9db6097418952358f52153a913c57d0ae219fa8efc17902fe477a912c4e91311487e33591818636460457a51df8b1615e48ef4707a2da0c6c383520d8682153c3908164a413148c290851f161947c627489eca3cf0d0488451c3851e197c38491c2a31b005c8c64ecda2623b348d750df8686437a8f2c5890aee1a12875d03921d63de42224ae78b661a02244cae709122ba2573c67515cd34667228d1901d6331a8bcc66922f216328f1c071026d4786034924b01b546f6007800d01b546ce02280888ccb3b1c332851aa2f33d5401180d89c970b3472545ef81a217ba8a7c181152145360de8ce089ff11fc27f4ae78ce62b9a85dc1811b1d1b3684590eb0d993fde6818f791b0109c618a82709f57121428d4f3f8baa3cfa7cdc6831be93e4e0f8831d05e917be316845e85c315f47c9401f801e007c08b4247a15e44bc08b40f9a1ca41fc19c86b902860d4c9118eed215e0b8407c8247049a17ba55ec0cb1579068e1aa81a3069a45e48f082be9eff0d3c17083708c430cdc3104ee98682479a588cfab230928562d886848cd3008400d80d8891319dc5884125891219a2090c31514290016092800502413b1618c91f09b53181477490ac88bf1034234845e9a2f1fac3ab4a15868628525d7c6170d95290e7568a4295ef0dec1bf8a7921752af608e868b0c4a3b8254fc4a702c52a3e2e5858c94d30d5c7cd474583e248d2115c7450455290e3ab9174947f0b2c8fa4a1585ae0d8a35bc3270d6d242619e91748fd73ab40f7475b869a479237ac5f508891ade38b8eb31d8a09b475f4605863e14ac083814e8467010c08842318cea32e20fac011003202220d5c02100260302096c1f5247604b435c83330c0a096c1aa8231028614f4857831303ee45f40d58285245106ae91d824903ea04b419982310a7a48ec302835504b61ae40a1831303ee45f477690af0fd644ac0d592251b0229a43278235046609ee9138da8835742bc12d853d0fd644ac19983550d72050c18981f722fa04347d48edb225e3bb43f28235242206ac1198d811b2206ec9238c928357484412d82bf10723aa401481ab0b9201ac904921f149508c691d860506aa096c09683330d7207d41258909147e0b2435b823104f60d0c1b387571d5a1fc485e86f5136e449c0548a428deb461450a4231967e0c4c31e865304623434684845319f11ade0fa923b025a1814484835504b60ccc35c80c50a72185c35b8145062607dc05f804d0ca608c4220850d1d691ade096833303ea031491489092476092c3028a3f05be49244f882c906ce1d6c37a867d0cf619ac30b8a7906aa096c35c864f0c7a194c8a68313204e08d40fb8231017e0044006804d0d6e0b1c2ed8137073e131c92e8dcf193603a469a46b78d16175435b840524b928fe91d8249147e04b491d824b0c0a0d5412d83330d7207d49128abd175e11e418982311b4a49446964a3f83ea48ec12592570492489250fc1bd1a1524260fa812d0666046c50f8835818a344a3f2c3330fca0dc2302ca3f025a42bc086912f247618141ac83330d72051476d824b237a2a3c124890905d220d48da8c931a5a194c91b4a8fa47604b41258a3f237a3bb419981f50fca09245344a3fa476493c92c8a3f249e46f4547923b025a07d492b8d030c2e36ac1248653088a26dc81c82051b0128fe5478a3f02592a3e927923b13e249640fa812d018a0ccc914924f237a046c1b387590e2e26dc91d860506b2051435c82490c9e492468b8da9192625d413c8f7f153d1f363478af68c0b04b45478eed0c0909ee55880a9146908ce20983330d721afc112827b22561b2411a83131b0236ac6c88231046616746968dad00c217ac2e0819d0e661f342ff4a8fa4aa493c09683330d7248ec0fa8a8f0c0a050c29e90af05d229a43278da913461924369827b225608d49138d8094d344bc872811b0c9604f47af8da5192603a46964605a49e07d44f88a6912ea18144db4d17a3c63fda490cd17198203946a54909924246f48fa8908a28f3d5c03a806908091fae19987eb0da53fde8a7923c95fb005c00680c2957f1a6c7264a798046005405f47d5869a058a392c0411fed07be1a68164825b283491d924f14f204b492d872503ea0b7c893825b228e0b241ac81450dd22afc1988835062613cc65181ef046237943ea8d4124ba27fc07484791bb52afe92f87f113e20d9c1a187590e2e42f455f483586b24832096ca0d2476494c12d8a79025a451c8d98afd106a460c9304afda476494c12d8a792366451c096924f15f946ce8a3924f23652bf62138afca4c320e482789fe95fb248448f904f15f9483690680d700d6059a53cca791419479e8f3835ea3db47b4022828a94f307d4927925b0dd249845298a6f064a48843ac8eb314f149865ec872524760d5412d926106620c4c11880cf1a81)) (q (ReplayFast.packedGroup 6 0x1abc5fe4ed78d763b5a83bc3b7202541ae1418b329f5b175426286969f3b30943578c1c9f2316541e88fac9f0b0f4460d4ae78d4631a2141c6bb0d720a0c57341e18d761a5c34c84a1052e3db2001c00303c22f1a7b6cf910b892a3e35e86bb06fa2a3a7afc413186f012c10b8f5e80072ec400186bb0d721ad435586b1258230da642c6bd0a2e0c442878507184e305c1be8f3e986f1aec6288c6d18de13247f0869718ce175461a844f0ca6310a609c44f18cd2e7e35d8b9d8d7219fa08cc05302312e4e35c86a3244e3042001c1df036e07840018b2317de302c5cf805b0b7a2e4c6098b9d186e300c7cc87cb0e021dd261bc1df164607846058b9d0b7a06dc35e85170622143c283817906f616d495d8f3f0b9e30146078c370f8a1f2c79d87011f9a30242278081180e41dc5a24c3783be2c8c0f08c0b173a06dc35d86b9190a304461b818b15cd32162de85930bc130de7b682ff0d720c2c89591c2973b0f441e28c03180a175495d4b9383be000c5918bef00b62e7c0f08c0b036e3e1439b8701049e2e4c1d883d120c6300a5c9c6a3182244ac7e78b8489b310841c2400383c206dc00184d917262fdc02d829d0e6e1c045ce8c1f0066021c5d4c3cb187a2e863298c5e973b078435d86b90b6a1a9c33f8c5a97271aac00144d983c2077c3558b2c800707841858305057a077c0db86bb0006136476b8b3489b30df435e85170d760c44287850702f22e4c5fb8b9d17fe01642ea8f3f25761a842d98bf1098a2ff43ba8bf509b21bfa5c9c05b0536175462e8ba91f761cdc3808775184e2e4c3dac3b120c51dd61e8906a8537016c1be86bd0d7605e495d858d0b660a6c96786a1098a1aec28785150d32135214dc29b0d76317460f8c5b0d4200cc04384c50dfe312c26cc76709b10a6e35d829b18ba307c35083cf098a312a14dc6bb07b20f44613869d1839000e0f0830b060a0af40ef81b70eea4aec00192af05360f141e88c168537077c9698b268007321435d80030d322cd2001c29b00062e8214dc6bb0d322ea2001c29b00061ed47dd8c2e80071aec39a87370e261c040018087094200cc3508c2697431aec95f477583be32140f0830b060a0af40db85b70eea2fdc5908bf317fe0f145d086fd1e763e725d0c3c50102021c5a1802f042e2e0c89592b48eeb077c64281e1036e1dd42e78c5d166a2ea461b83c51f761cdc3808b938102021c3588b5d005e31b410b912b17251dd60ef8c8503c20c2c18282bd0bb61dd414d8ba30ae21aec35c86b10cfe2e9a3bac5b703c2077c0db819f0e6a1cdc38987010eea1a6c25092d5185e2e84593800307620f448318c16a5ab077c1ce83b125a60f1483192aea5a70ec40ef8b2d076e418c59252d198520ee459c49058d1a2412958d2b118264b3e3588c6ca5631aac95852cd988a4b2e3558c06a5931aac60152c7982a1aac63852c5898e35da961d2c3077a0f2460b52c398560edc60d52c18b6619fa95fc69917fd4af62b88696a5771af435d817906f616d42c652b98b32123c20c8382a56f1aac63452b58d622ff2959c6b118c54ac63518c10a55f30bc60f83b916594ab62ca859318491b3e19686cea55701b40ed808c83a701b402281d30119180e2f582050c054aa61408f789e9b16f47a652a7992207240e18d7e8d830d0c29186c0a54b13a4951c51f0a994a861a086d0a41b033c237920ca53f150c1a9816a870f00cc2cd8386a53b4a7466e8e55079e39da94ed29d19d60ee4731529d876a0f0c66951d99162476448f529b9146229416588a0a53301a4045529783c23d4281fc21720713d4610b903e8b8b17147a852959b0236440dd8c92a5270d0c87b9266a46b48d486a46cf8dca1b3a948c5310a923be475f46f58f621c5c759916b228a029437a4d179a2e0d9a360c31b0a9a45c43d887b91d661bec57a86a706c5105e27486730a5a11fc87487af0f621e3c75984970d861b0417784170f154a3e19686e302354a362e583a6a5170c5416b90de8c1b183482a522389ca15323f4d0ad0cf21fa2890c31f029d12de34684b6829b14bc0a6426380ba098a7bbc1431eed4096195922284c300ec890412584c20492133c03b04cd0d160e183448ddb0194376407180e2409284cc343213148560a18281242a329a7ecc3191fb10ea61d4854ca4c70df40bd9262a51333341e48ce8a50f0c8c0a84ffb82f63fea7eccfd902a14a162d3926ea507218c339886ea503005c00680bea4ff17642c64dff887a37fa711c1c90376388a935cccd24d633a291ad2350ff545be8b7854ea4fb0c0417b828ca4f70d0c36852798a7a1b4a93bc40506f60e242c6527586860eba939c3d11cad45fe0a2917ea4e3418c10b8444a4df01341ca4601a32e1802936c31902a149a69348e5f077239d2935c3b719ad49a61e283d11ca1499e18d9220a4cb16bc31152638bb21822930cf23071e1bbc2d88290a4bf14f4776809922f9142e2d5850b0c45496e28f85faa4af169c1ca4eaf9d5e46ba92ac9ed09be27ba929c343230128ee29285210a3e28ea928c5210a3e24fa927c3331d521b4a12fc25f0cfd476e19891db051e0a340bc91bea31f14ec220518986820d9213dc27b1b01441e29185250a3e290270dce6b1cfa0f1466f4dab9b0208146d54e078b5a0e3a6ffc5ad231d31de63b8dff1a12039464c4dff81ce) (ReplayFast.packedGroup 6 0x2a6a2dbc2bb0b3604f401e80670ade1aec35c85b70b7617847df87c7092a1d9c81085c68b6f0aec2cd813d007a019c96983990ade000c61e8c5f08322a4c1c284050ed201143e7819103fa0ac431e8c58857704f4033856f0d761ae42db8c3f0b5e0aec61e85bb1f7e12542e3c67f188516de09e806725a615bc00192d7161618d42db8495152a22bc58785c718ad2c3e00186bd0d7605e411085af04c62d5231ac00308362a6c24a8c63182618d462d4b0b8b763fbc09e92d70b7615bc8db85b6953b086431147098b763e622dbc00318c608845ad428f88322a4c45682638bc6163209ec00304c641c403392d3073215bc35c828f188604f42db8b4f0e12101454e4709800641c462186b905761c2461f45b78006019c11085b7187d2b8635c8a9d952a2a163398a988b6f019c96983990ade000c35c9037042e16a42028a99152617f453e413d851e019c96980030b6e2d3c10b813c8b6f0a3c03392d304c616dc61f800320e2310c35c870988422a743398a9a89b300e426c45b7800641c462185af20b2301c15d86b118790aee3208c48851f098c1478419083616dc15d45c78b52000c81b8b568b6f013c00185a9206e000c8778b568577106c20c800320e20aec2db800320e2088460692b318ad16de5a28b5b0d622d5215dc00320e2019c1cc856f0d72416414085af18c64b7496d8404851f000c03392d31339098e03392d300062e1c14782631536000c35c8a9d05063d12147c0030832106c5c682211679098e03392d3170e098c35d86b90cfe019c5c383990ade000c35e86bb05fe1ae4185817917220a3c96e8193002a01142c68405089e171c5c7426380060bfc35c830b0b5e16cc3848b8d1722106454d8a9d0cf22a12033d2d71752019c26e8f9d00ce13745d482bb0ca20e642b7800304c616dc5708a95080e011460a86af0b762e443b187651e762e9a570c48f09222ccc60a8b908b6f44ec5d444d38d5e3f3a15dc6510576307c03384dd0732134c203856f0d724b5c62d8b0b0d66123c3528ae11816317414085b68577134c03384dd07321aec28785150d5e1aa496b8b3318da070c15d8bfc89a74b5c0338651172a307c62d84d30d66302a269c48f0b3e13741cc856f0a1e1ae428a8c151716406c3b5870d20ee134c5d184a71f8619d45875077808a000c81a4b9580ce01142b780030b764ab45ca8c2520ee2e9e7e69035174d44ee5ca8fcf00cd41de2b787710ece406c5c88c151f9f1ad46084c1580064b6a5cac6af00cd163e3588c0880cf2ea42c780670fcf194c3f3445588aa1e2a3f3c6b11829163e96b8bce873b01747e741a18006145c28785070a2a192c3f34067a58219442b7800325b20a0c0d08c5b18da16ec95685d717fa019c3e285e103864b5459940678bae2ff403385bb0e623cec1ce84a10d360a5c7d181c316660ff47cf41a1a58231c496c86510ade2e540d0858f171506860d08c1e972b175c5ca86531801163e329858e8baf1aec2eb913a972b194c0cb8283255a16ec2b780030b1e2e542e284a10d360a5c96f8fa303864b8497190770ece1f1c96883fd09e94b8e96a8b24a5c34b5458c4b95972a1dc296fc733172b1d9c5ca45b7983e2e2c0d0d0130eca1cc479d92df0b6e175c2e78bf718b2019c2e284a103421a6a96fc6bb0d2e1a6425082b50b8a2fda2c7c6510ade000c35d9059050242242c785710b5e0b9c34b82b509424b5496f8c1f165a315c5fb80330b8a1dc43b38217070a10845aa52df967230040e181e0a5a34b442f041a1852e18b40d052dd95322a5433c8a82a5b7011414081f5022d4b663298c548fcf313481b87e6a5af16cc5cf52c1a5822ea2348c6910f794b06328865325814b561fe8090a5a32ce40e18c00a5831a2c7d68283258d2e566378c2920ee2e5282cc04f20b149163518b9f18a13eb662f86a318dd3d469228764853b06fc14e47e788421f9a791cbcb08b22d922b7c3b11f5a4b047a88f230ade4b5432692d0a5ab4b541df83b918354b5659483b3164915be7d683b11ea23c8c2b792c1164e305c1e58c2b259f193461c4f51a582000c7a89039042e4b3a7a8d2c125a6000c28b85070c963d4422452d38006145c283844304421102967c0030a2e141c96790390886190c22452cf8a2e141c30d8651088d4b065e3856f1f5a2eec1e28b1c9e933d2459483c518553eb61d8800301212ea63288bc6974330bc60f83b3187915be1d880030ade37e45d4456f8ade2a3c1d88fad183e3c8c5d092bb8006145c2839155207e111a5d0cfad151e2e827d6c56f07ae0f645c9cc1d25763eb435586a317260a0c621865318dd3eb6287837d02f2141c35e8517062216d479f8c4518e3194c6384c1d8d7630748208fad184d410635586a318060a0c6124ba98ade1ed4592456f97520f441d883c90ade2ca43298b388adf000c6fc40558b6616bc2b8859506e60a54820805500f201ec0378b1b16422cac5978b33162e16f431f8b310bd608a42b792af166915be0b98659054615bc39c81a09753000c5478ba9165a0ec46fc4a8f82f216a4547469d8d76175434e4c198fbe30643ee52bf8c7630e295acbcf0d622ec293fc0332041470e35e86bb06fa49fa001c1cf03ba000a5ffd1c317ea0a0c5fe92af0d462ffa957c6bb1f59470e1be86bd0a2e0c44287850702f21aa45ff8f3f0b66)))) (q (q (ReplayFast.packedGroup 6 0x118c969808f0b6e3082047cb0f151e015423192d30536019c019807f161e2a3c02a8463011e102c79987650e620aec0f28b0f00ce0a0c5fc85bd00b6067c14b868f0d3a37b2141cb0f02f2470c2d98a9a83cb2c3c033805508c64b4c0e585b7181a0a0c54d408f961e2a3c033805508c64b4c2b78003152616dc62b81c31e1e2fe2033c08f00ce2a3c59381e503fa305c2d4805508c64b4c2b780030b6e40dc6188b4b0b36106426c87690f9e0ac431c8c32811f019c0478bba827b114c5b6408f80aa118c969813d0706023c2db8b2e8577015423185c6811f023c1be805508c64b4c35d817925ae0c4435786a918c631b415d85d50c150c461be86bd0a2e0c44287850702f2313462885af0d463cfc629408f808a000c0474383827a015423192d3053716dc62b413d827a0a6c1c18bc6811f01bc0474383979605e435d86bd06fa17442c685b300de01140018383011f0fb40474383870618f462a43838d5e18f4637429b827a0df435e86bb02f22cb459885d10b1a16cc0d0cb330d461abc59a92af165504f602a80030bd604f45968b250b2216e420c81a1162a3fbc7b887650ed21f3c2ff8453162e0a6c590823703610a6e592837302e607043758b230cda41aa0d0c05508c64b4c61b8453162d04f609e81a10ae216cc1d583ed1f3a015423181a10b6604f431285f50a1e141c35c83ed0caa0a6c269836f0ac61ba214dc05508320dcc2dc85910bd6118c969856f0d72314414d838312763d44586429b892a2e2460a858e834304f402280030322085c03381790e120114001819103fa143c1be81790a0e1af428b83111e7e1644037805508320ac43e8876d1ee240845ae803d0d52491459e83ed1f8d04f602280550bd615bc0018c1f0b3610640d08191206e07f409e8b54834301bc2b885b31fe2316c02a8c1f0832166c1b985eb08c64b4c2b78c4b091e4ae449d876503421bac2e085bf0d662fdc62e87551815068624786b90cda2c3202ac055070a019c0d08c2f00ce4b3a0d0c055151e2f1a02ac38500aa0684611863b1851068602a838503422c3c5858b310c762ce20d0c055070a068403392bf1865068602a8385152a15bc00181a1050618fc63386b905362fec0e191370d5e1f1c627876707ca2a141c3429b8fbe0ad457341d38386016c7a641a180aa0e140e9863f07ca17742b78003060a0c2c60781cb03420f9c60c82bd174a2fec546829f0535074e02a83850c7e313c35a8c0e8343175495b4055870a015458781d30b722a542c8856f00061ae42eb8ae10ece1f9c0d084dd07ca2ec40e58a990ca62e4c01984d922ae17f453e821716c1068654a859100ce15bc0bc8b19039617843e287cb0e621c040d08c250b66470c642829d17e106862c8856f006613648ab876318a216cc0d047638ade00cc8ab841303961d8c559877500ae2a745ad8c3716f12a7600181790b6641c454e4b198006300c6048c110ec641c45c247e7870a01543f34ae18b7216442b781790f8e178489b81cb17de470c2d98c110d5e3c3c1f28c088baf2c8c35892d71665015658781d3152a16442b7800300aa1f1c3e287670e620a0c57085d7164a2ccc26c9013162a2cec58c45d785061d9c54a85910ade000c2eb903d17e22ff426c901316862e0c59dc2172551175e54a86250ece2cec2dc85eb0b2215bc5a281730386016c0cf82970bad2d165f88b6709b201d47b18b42967716442b7830f060a089412082a517e213640198b431ebe455a337c2250549175e3b38a950b2215bc59d82831dae309c6368373070e19bc3de405585060df454a856f0d7a145c188850f0a0e05e459d8b450d5e31c479f92af0bae2fd489b805518392d165998c6d226e175c5fe4b3b850617743298fac961f019c5dd41d380ce2c2c0e983fd185a2c3c35a8c04961f019c04986af1869074e02286250ade000c187850f060a074c8e9808d17e62db4120806b045205bc0678a569617000c4574ae18006143c28a85d90fbe01ec77f82b51e2a3c341f284d480ab2cac1f28054953b470c5c14a9b98c61a8c9578dec952b192c3298c64915f0fa46fc4709a08232121c2c06718562a3c61e826300ce30ac5478c3d06fa1af428b83110a1e141c0bc85b31e7e0a0c96642bb8d7a1ae4932426398861a8c3578c45255e30ea09ed1c109b1019e09e8067177d04f61c28639070a18f41318385027a019c96986bd115e317c2288709186e2d0c0e181c1162a0aec5a2470980060c3c1828b671676070410b8b691ef248540624263870a18f462f86bd070a22bc13184511ee21d943b38f3b0f8e1c22457c2390ba618ca384c56f0d7630042e284a10e123f84963470984c616542dd856f16fa0aec96845c7a5a616da1c2c06725a6113c1c285b718c10e162278263027a15bc2cd84190b8e2cc401983850eca3cec384864f18d51c265988c590b76072c0e1913d181e2fec34685d718d1171e22785170a1e141c28a85c708a22dd22e3c00300d246ca2dbc6bd0d7216bc54e42bb808a1eda147c633184504f609e826380ce306c614863d089e308a09ec06725a615bc00186bd0d7605e415d85b70b520a3c2db85a9027a019c2b7800302f22e7c35e86bb18862b8424a88af04c516de15d813d007a019c969856f000616dc2d985c70b7618d48db8c428c6b408477787088b8f30f462d8419092a) (q (ReplayFast.packedGroup 6 0x92406e45d186fa0dec72885c705ea07ac73a83c91cd6194c73b45c7802a00741d8808d05e916ce2d98e57076e39f22d9c3bd0766397a17ac37b06fa16cc17a85c70c9a4a722e3d26907860f641e78e528b670bd42e3864d0c160df41bd85d1076a0f0466742f585ea16ca305c37d06f649aa2ebc84b015623122e8ccc9079a33622e3c37d06f64a722d9c37d06f616cc6668cd70766337a2d9c37d06f616cc1df83cb1ca116ce1be837b1cae0ee4735456f86b23ad22adc44f1bdd12562278df080cf0aec35f85770b12019c24a85372506462a24ac06706fa37342ad86bf057612542bf8577004e00741bf85890702146c2a085430d2e19fc09b8df71bea35b425786731295123e6ec844f1b95019e15d86bf092a019c2ad848e894b14cc894448f8d9e1b9c1be837b094a15bc367848f06fa0dfc1c08859121e14dc7ff83430a36221c2a090f11262171c3fd868d0e4e378c54f8dca894b1b3c247837d094a370c2298dc50c9e46646e388590d523ffc8548886894b123c1bf8381089e11246e785b310b214dc7ff84590a36221c2a090a9094a24c22d9c37d06f615be32784008ab7019c1be8bdb17762efc31e8557889e2f2a033c6bf0576123c24a847d10b211ec494842711823a8c0338387891e14dc2e8801d06fe0e042ab851b070e150c6a080cf110d12560a185770b124a0c33f8bcc891f0df41bd84950ab6123c5e18bb9076611222adc37d17760edc1d985b3178d123e247849506fe0e042ab856f0aaa156c28d456f86fa15bc2d9828e8aaf0dfc1c085570aba146a247c49506fa373424783b50892379224ac60b06fa0dec5da8dc11b6a2ecc1dd86cf1b710aee15d83b106fa0dec24a85b30bae36d46dd83c50e0632522ebc2bb0bae0edc24a85b307620ee464e8703803a005404545d7857612542d983b106fa007400a8dc707a2022c64b45b38c9e19446ed456f878e0ecc6e2449585761254327848e892b0df41bd84951b6a0ef46dd449587660f246e3448f86fa0dec6e083b31b990bd617a837d06f6123a248c3d12425123e2478cc90776332a247c3c7076a335217ac3cf0add05de3d8855082eb05d40bb82f48577125415d85d6891b12343c542bb8b660aec224c5b7177a2efc3678dda8577112400a814b00460aec24880c10b6624fc055847d1a1111262c486bf0aee19fc224848f0deb19cc6f0458f86b205aa24ac5b30a62153c2c7849505760dec3d887171d6645ac8a280a50bea191e23c84448b1f11242c787b10e2e3acc8b584212289163e2d985310a9d12562d985310a9e11243d88495127d14fe0558788889316cc1bd8db7089216cc30585d70a6244648b54449814a163c32380ab057611e42d9860b0bae11240a586bf0a7d11261bf837b08921bd43f687a90aa213a449f46f5864e428449f460b8c16163c1bd85570aba2ed45d98ec68c170dec6db45c78afe162434b449188ee12422d9c2bb0b6611bc305837b0b8e253c5da8dc117661b3e2ad85551d8d171e35f85770b1219fc1bd86731b7916ce2d985c70d9e11bc4a746cf88c6124449f45c78b660aec24a87b10d9e182c26e85310a9a171a367c46309222092305c46306fa0dec20086cf0c151bae1a183628d9f1b3c2c486bf0aee19fc1bd86730dd6123c3278e928dd7193c73446cf802a052c0118463092203041bd893f015616cc682460b88de175e4a785c79b52171a248c5330921171e09688f88b67106c20c91d6892b1c5c7599219092a3afa15dc92d0ce616cc49686bf0aee16241bd8ebf0fda1c0c90c867f057637822e0c66b020647322d9c327029600541bd802309ba16cc49480c101562d4c38b871f0f621fbc5a89145126617042af855b0aaa2d1c5a08ec68b830dec68d8b5f0832174469045b78abe2f642e845b38b6e118c2d985c70ba2170449945d18abe154c2ac8bdb1d8d171e23185c11266157c5ec45c18a62153494887b10e2e486424a892c8b6716cc2dbc53106f6124429989330dea15322d9c5b31266157c2c745b388c64a44339892c89230dfc1bd9129088617d405291d6891f123c24891cc8b1f0dec6e0456f86fa0dec1ea83c31c9d13667aa80dc855b01048d542a7855a0a9a269c06d1f8d0eae02c83aa87cf165c2f043ab8062071404343878a6e3d5c2a18564870b166c26c428f851e37746e783bd1b890e0e1c18d670952372a1c1c4a7094a35aa188c2bb1ab2123c6ad42bb892612446de429ba03e361a147c28f1ba20f046e1428f87a60eec6e342839126034c47341e58a6a1b3a001c00300cf194c5ed400380ce000a047c451089e2dda033d2bb20d90156635844f1871000e001817900aa118c033807f161e2a3c04781b10bb201ec8e185b30fe608dc7878f0d0816131414181e518ce114c5bc41e583ca114c57341e58d462dea047c08f03c90a0e5b8845318b107965878a8f00ce015423192d301d203ac5b88c3716a9023e047806700aa118c969856f00061af42c881e517e2070c89b81d30f8a08943988283083a2d2481b8c370ae22dac81e828e85072c3c547806700fe015423192d30ade000c549840b09ba30720f2c055011e2c3c033856f24fe1d9c3e3913703ca072c5ff8bee83cb15bc033808f00aa49fc3b387c7226e3e642dc8c010c7a2fea047c2bb00aa023c610841b16ae019c23192d301d230dc5b9408f80aa) (ReplayFast.packedGroup 6 0xdfc1bd8015004602fc8c785f506a229f427984dd0a8a1892350c37d003a0dec20084030bce4062312c46f0aa21ebc3d88ead1d6648b444c8523064a1b12311c34d222d16de033883311391256033837d092a3732251c6c5228a0c94425446b88d6128c013801506f6008c05f844501c620e400e801508ea22b42db446b804e11ac25145fd8a461bcc362446b86fe0dec8c7832b0a76038c41c801d02ba3ef423585b786fa0dec54a864110dd128e0718839004e4a3c1bf837b118224e42918325057621648c785f50d8a1fb43d481778a46031e237854e804f038c41c80c71202031c2bf8577004e17a401381eb06f605dc2db8e5b06fa39bc0638ce30772128a2dbc645004f031c2c28577004e007400a80230b6e188c129824b126643bc061808d1ff6361454a88a910c620522dbc177018e0df41bd8e6f1cb63a041db84a39252230400a80230186347a0bbc0670bea05dc25186e30ca9128e0bb80c7003a00542518253011a2a520bbc0c70afe15dc12985e8818f092c06386e30b6e008c00e80dd00ce0df47398e8b08b2354a063c177018e179c00e80150111031e03385850aee188c00a80230bfa031c2db8027003a162432a825304960dbc7fd86250cfe3a0474386b11c7d05de2fe80e310720df41bd8403080a137432781768bfb038c41c85b70aee0df400e801506f624cc2fe8403080a13742f381911b0a2414125864f1e56339c0dd8e248bfb005400e8253011116de071846f107115667918bba88bf0d2c31680d10f0d0d4622f8350894724a446085fd12710d461be83510946194c61c44a386a2128c3298b7c894711640338bca86a3019c1be8351188230ac255845f8b0a15dc2bf85890046117a1a8c5850aee15fc2c4802306a2117e12584d886a3019c04784a281c71b9c033838701c6156429b85330a6a16142bf8577003a008c12982510c46092c32a80dd0bd2459427788670fce220a071c5b70a82117c0f280e306a20b748f243518afe162434b88871bed038e2db854108be0cb4381857f0b120dc41a8834f0d42221c00e802301c6019c1be8dcb1bde22d622c8d3e8b6f159c2db8386915b094c04648678aee162433f857f0d2e219c941868d1d352276033837d1b8634c4447c4531b91220e447894b10bf033c90d483388a248ca255c45916dd128e033837d186604f4615445f870e16dc033857f0b12159c2a085430d2e128a033c4ab08be019c41c44ab907e117c41c84ab0dc218dc87248258d1a4262255c4ab08be20e423d863709491f9e419883f1dce2022255c7e70956206a40fc85f05762512312c0150aee06446c2837b0c4a205410288c50842387c0de8e58902b34540de8d1c8c4b22b445a85fd113912ae255845f1072205418c83870c4a20942388b53103e1c5427787f11e5e20ca40ac46910bd18ee168909a8957117c41c8449070d117e3f3863b08be148448e891488bf18ec3f3862508de49d41d7854f1106245440a87af095629a43c180cb08bd220e93a83af069a220a48ec46f0c761894412852124e924062398475125121be72e8e730772339a40ac343068e2402255c6250f5e1ec43f887830dba1b5c1798343122a247420684ab08b50e061be8381102a20cc2a2813109b51f9e2c2857f049618ca31dc37f06f618ec31f8637231d18ee3f3841f0c762a123f3c7e708de18944378523075e153c17687b11d664a0c3614905913a22b478c88b4910f1a3c482417782ee221a54cd10121fd2a561be837b152a440c1db83c519952a561be837b1c9e12447364a9389e6379217ac3b105e92a3e0f18362951b448c4694a858c422bda415c4e9105529f60a1853b1d8d256e16e8370926724cc776494f8a7a0ce4872811b0f29107e29c841e8f2b18648be449b8c0a1e5424d42f589ee0bd249fc6e3127718648794933802a008c94786e320ba030a0b0c33902c124c633990c6921f1a34771917a91f30c8485f488790be21bc2c28577002a0dec01180c70c46212c87185fd0fda399c69187a9083615420bbc2bb128a16142bb801506f6008c063862311a602bc8988d1b1a461c5c20c817690c7216449480af11811f9e15d883e8fa3255415d88628f130d0c8b84765994606ec6d047639bc2369c1358d868eab047434584d68e131ec475990ac8cc711cc2a7464d83b2152220fc37f06f642e21c3c41f08fa0e1c321c64f0ad1174616d90de8947019c44c895b0d1a37646f784532151107e17a841f0ad21b842e8441f8cc60e1c17a837d003a0dec01186430c9a11ec2b289290a82150c206893101b6221c0a080cf069a461469a8d311a5e34e439184a3083e1bc2331c5350cc51c0e29a86b906fe0e040a28702870f0e1c370866306fa0dec23e84008cc70bd42e8438785ea15a423d847d12520e1c68980ab015a216475188c0870f15a423e847b002a008c7ac80c10a6e159428783868ba3019c49c45c7870635a22d9c3530cc50bd617a85b30b8e1c2432785d08e13194c17a45c78b660f1c1e683b505ea0df432786531cd90bd62e385b305ea0dec0f58709076a0f04732470986fa0dec72a83cd1cf5182e2a185370ac917461be837b0ba2394c1e98e4e8ba30f041dd8e588b670bd41bd85c70ba2182c0f585b28c17171c17a81eb0ca63a442e883b706f6182c6a8863f08b23982381c5430a35182e00e85c70046))) (q (q (ReplayFast.packedGroup 6 0xc1418582bd0d3a4ac20f0c30b1e9217742db8f8f008e0c1479a82bd25621aec34c85711e81023e04f826d04c617740008bdb0006023c0f681e104a61a7a0f0c2270abe2efc5d68bb10d562f541628bbb089e07842e78bca811f09340008263013e089c287830506162eb45d88eb5058229243fd834d0e4e058c08e808e85830004131809f044e09342878305175a2ec475a830722f62922126c00104c6027c11385dd000609340f680cb04da143c1828bad17620c1c8548bd5149205ac26484f4849b01a403f80cb0002098c04f822700060bfc28386b906163ef4145824d17562ec40ae8b7f04d22b945158ad70a621ac4929424d80060c2c17f828b0a0e1ae45d58bb102ba2dfc1348ae5150628ac12683691559027e2528001060a0c2c16080010a2a12ac5ed82630a2e027c001830b05fe0a2c4e7451780060c2c17f828b1e1e177435d86b90ca61a0409e85588a2b12ac5ed800104c63c3c2ee80030d760bfc35c830b0a2e1454146905b0ca619fc2acc5ab1efa000c5dd8bab163a2ed45df8bc9006218d228bc06d03ae3f1a28ac00104c61ae434192b4895712945ed800104c63c3c25586531e9112ae182830b058301b40eb8d65058112967878239046e156224ac5290fd111d60238390858340a416081ac8337066c5d543618062016404342a180062eaa113c0030542089c5ef42a18006071c0e08bdc84db098c0008bc50d6a2ec2113c1c7037a2fba0d0c64f178d066e5d8826b179d027e001809f17be2fac1368b80813f3d1c135826f1709023e15e905080032f6c3298000800f08dc8a4400197b6000c13180010b2e16440cd400180022f6c04781a104c601c40038bad052e000c04f82270f8e1f147908f3b06de0d841508bec86c3000c76b869b094217145f182a180623c7c0c342278b7a178204fc08f04c60004038868f000d01c600181c303922f72003c00104c606845ed808f0c7a000c0388be917f616f402d800680e3000413181a117b6000c2dc809f00b6067c03887310f8a44dc0cdc64917cd027e0478bac80e316e4003c19f0e621f141f34001802a027c13181a117b6023c31e82c900062ca45908b31163e2c4c1b781730b7a165c0de83e7089e1f1c3e28b270ece3c843988061162e01d423a80a501321254003800100c6061c0418b1b063a3f2459a82a10336089c1b082251ec204c432483ad165e16047b78071009a2c921b0caeb0daa18a41b087bd0eae196c3a842a1863a001c0b982a104ae1a442f685eb20e912560018b1f037a16f41f387c71e4211d403a85971fa23d3223ac003163e2c540c28649165d027e13181a117b6023c31e8003061e143c182809f0482079c5d68bab1d6a06f423a4061845201847a6409f80060bfc287830500d23fd41b781e7173605ac5d68bab00c6027c2cb81bd044a3d32131c495178d068624a8bc71f3e068409e826307ae0f2459242639f0a2ca20d0cf4903420f5c131413d8d761ae4925408f97b618f424a8f0f011e30f462c844f185d023e24a8f0f03aa1294001808f1b0a30ac620813d03922ca436284aa827b18b422c8a81046e2dba047c4951e1e0754252813d0a2a145c7eb808e8a2f113c59880eb16b1145600185170a1e141c28a8b2717c230cc0e4862d08a62a0411b8b6c827b1b14047813d18651b160368ff90f8112962528f0f0b6f4b0c5d044a59e1e129402392aa894b3d2461e8b2d077e30ba24ac64f17b511d6540837f14910c1e182830b0d160afc79c415186820c6429291bb02a10bee18382fb0515115665f8cc3077a3302224c99905ae26521c3d25513e10e060088f8686ff4294755834886f713b423a8550857712bc6e240678f5e009e3f890d680471e443bf401d88fe147c2a487af0fe21e5c36d86d709620bcc22a4015804e20e400a8143070e019c3678494802b009c41c83870892009c41c801d0046118c15d80150e06036c2db401588c600541bf837b004611a440f8ef1094a186c05f42bb804e20e42368859057611a449c892921622bda013c82b0702009a20fc341222d0e063608381254a15342a8895524a2118c20f43818f5e3ab43f890d5211e0e0491688088c9b11bc2a845898a4a15340f1837c804f009c40d45579d5a1fc474f875521a90df618c86ea80cf0e1c033837d0892155c5dd4495870e125422445859b9637bc2bfc44f1bb115de6998dd508b2370a071c34f01c50e06345868d0701128e6cf8def045234fa013c251004d11ae27485fa85eb19348474027804e200c013858481c70b7482940279266128c07182f51072009c2bb846b0afd15de2bb85890cfe24e4496882b0de911ae1a9832b004e008c23c91a50a0211aa251c0e30656009c01184f708f2469428084a3004e15fe329857e8d4332bc0dd81c91c5518963b28d8e81fb03f4189457f849615fa0ecc1d921d1175e3298df48b0b038c41c802708c6189453c86e3150a16142eb8d128b0b02a4689457f8afe16142c4857722f2019c1be8df11b9a11646a046258a4a0aec88c8a8c89470d4c235c24b23210d463f687a92549009e013835108d6038c41c837f06f64a3c46985230576212c29d918f088617d435084dd0a9a1ec47598f3d0ce6232a1a8c02701c620e41bf837b06a2110c222851d0a7614e42fa87d109d215343d88eb3094620fa1a8c46b0d42038c41c8027251e) (ReplayFast.packedGroup 6 0x3f521dac17b022205fc15f85790b162e740a18579002605f400d817f00420ed418983391ed116ae01080130222006c1088d0f017e12ac5e786db1b5e16ac2eb83550cd234f434382d7247621fa343c87b019a23522ebc5ab0042004c00d84ab179e1b6c0bc8d8b1b5e2f340bd817d02fe0af4189811d02aa356c13488b911de1d9443d45ab8042004c00d84ab179e05e46c58daf179a05f40bf8357062605546ad82691019044607681b7042215e40bd801302fa162c0bf8021052e0b7c08880bf028616ac3438681179e36742eb912706ae0c4c0aa8d5b03d2079c6f38c9f0b7a016c0cf87370e02112c6f086f51d9613ca37ac2490fa1175e07685790b160b7c34386810b5609243348d3d03ce327c07485d71bad1a1e0098021052e084407682df022202fc01282468b57004c0108297042203b416f8111017e030c33585ab067248a22d5c0ed05be060a0d0c35706aa225436788e88223044477681a084df22e433a88ce834315e42c586811a1e060e4068675107504460bc8cff0af2004c012858b022233f401d818304de1a14687418382f634040bc8cff036e07a40f38d0b18e6165c2de805b0f7503b6405821102fa05fc2d581a116822cfc07688a5069e0c4c196832903050c1623d844481db084407681a11a062cfc5a085ab0b0215e42c5817f06ba09541aa83050d0e211437a83331166458438b875924cd1a1e0bc8cff168215e4009817d0036162c0108eed076a228413586871a1d06862d580ed0b0215e40bd801302fa006c2c5817f02f2008405f814303422ec46c086db04aa0d5418282bf076a055419c88a11aae09bc7b48dae8db7050c3aa41a18b5603b40098021017e0684452825502fe05ec1aa82bf02861b6c19886f585ae228236dc68b06aa3b6c35c9293116506860a1817b002605fc0bc834f06560dc415e8edb206a2eac5d68001163a0ec40e281a08b5703b410883ef02f6006c0bc86f52032482a1f7c17b02f233fc68081b91a0503b6108817b002605e40768cff1a0216ac0de81bb1a1631cc1f786510c72341c684844f1a1916ae10880ed167e2d0439082c90b0215e42c5817f113e0d5418286db065a229477688451a2616ac370852511611b6e390889f06aa08440768b4105921efc16e86db11491efe10880ed0307228445985790b161a0433a8d0e81db1c8416482110af205ec009817d0b1605e401080bf0fce1fa417b815506720cc43df88a5113e22cc45087ed03061a0433a8d9d1ef60d9c329863d0c9e1d746eb82411bce1c1406580ed07ae074a3f6c8a1116615e42c581790d0219d46c547bf803605e43f688030f7e323a401c17902f635fc0e190231b111fb60098021017e1f9c3f483310672060447788fb05920d9c3ac8eb322da23ca3f4c013004202fc3f381430b0215e40bd801b0b1605fc0bc87e904aa0d541828bab175a06ec3df8b1c8fd31f9c0a18721042216042bc817b02fa162c0bf8179114a227c1aa83050d722eac5d688b324ce2f6c000875d0c9218f432783b10e0a2f241208bc70b3a032c0e980ec8fcf050c2bc817b002605f400d858b02fe05e43f34721842215e40bd801302fa006c2c5817f02f200841128721017e050c7e087e7869e0cac16e831301121ae45d58bad163a1a040dd8bcf114219d4459472196822cfc39082548fa3006c01080dc8f8334a41028d388f570d5c7f182be842308444054797889e34c2108c0ad014a20841088013004a14ec3eb47878c2e3bb442d477f819e21023b2c3411d5e058a3aac34f06563b6a37ac1b702f6004c00d81790de91c861a7870386da3b6a37ac08925291bce44d80a910891b6e010801b002605f41da80bf02f605e46818cff1a022cfc16f8edb01120ccc63981bb1166226c8d1884484231ffc054880a81fb0d4c2a18159253e45940a286b9065a43b43728371042203f236bc25b0c291b5629780ab1fb11b3e1a0904c8c1b0d6476541f983f21832362d18508de47ca355c52108e64a8200ac35900291a7e18a8ee88d3b42b477c90e88d23147c338d22d0e42031a31ac32b0a6e420431a815c89ab121c09484d48cb742f4752837c889b113422786f10fea1b5a31ad29f0b6e4592317c31b1d860d92304c51f0de642b22f6c1030e2e48622e9c0cf1a2d17162a187aa875f18b41d740158a863b2c00a816a893714ac083849a8b6f026402480148b574684882459f8a6a150c19c815d210244bc765816b013200522c6cdd91a7e03a46504097a432025c8b544fd871602e4221421f8096087c14384fc8ab3167c1b98f37030e19c42fc45178ba608e415381ae8a2b16542dc8421208d141e0268dff072e16c43694015802a3ada255c01523b5129600a924e84bb005412e43b5802a48da1b4c015237d049e00a8126861b0054827430b802a46c2183c01523690c1600a9026858b005418642c1802a4562136c0150c5d04be00a812e84c70054304424d802a3aa2113c0150b1900a600a8028838b16f402d81c50062089c0cf80870b2e40c437f422780b6071401887370e02021a0f0c07518ed073e0e78fb0827b077c457409f87e244fc27a84310852130a047c08f192e0ed464a408f879e0f0c6da400197b60004131826d013e023c32981e1258a0784182830b057a1a74113813d049a31141e48c26849b09341e492ca849b04f4964422783c2)) (q (ReplayFast.packedGroup 6 0x2a467f8249030222c20abc0c101b21ae40bd801302fa05fc0108283028a088c05280bf02ae0a7419b83130c9e194c1ab856d11ce04b448388b123b20b8c8e5456d82f605e43a3889f08de46b2111c0c101b2088c047856d0bda034446c884d11ae0cf43b246698a4a1c722f6c0d111cd15b6111801b004215b408880dd19f115b611185870b02006c0bc80210c2e037469c8d2919f20814319921d116d0a0e35f81790cd20a0c0db829d044617b408884130c2e09bc6948d390f8206148cb856c8bdb0a0c14e866904de33e214ec01300423f12141c0c101b20a7405281570c9e194c14188a510e20d043bf42838cd205ec0bc8d37235a11bc141429d81820954111c17d02f20cdc30c82228183036435c801302fa05fc010832d053a4a3c12586690f0e0944060811104a62cfc67c83130bda0dac1f788b1113e1b6c43847878dc64a3c196853d127646923a3d0a50ff21c143a346db88e61b6a367c8f7123e224c18a86ce8e8f11bc3a3477f91621b1443847658a4a0c643b1c46f0da11d56429911d11791c8642780a91175196e322864f21c90d6e18f8b52833722c4452889b11560c5c29086d081b3008429a80d9067242c4370811b22f9044632d819a81b30364858872102f2023c1ad875502220b94681880b015236ac056878686b742c404786e10a6a004c00d802105ee3c0432585670a86036c1ad8c77049202223aac6e10a6a1ae4009817d00360084199825d1e021444325856681b31c84009801b004243b4125829d0c960364129808918ed1d461b58d2c853b051435c829c8e43004c01090b1017d12462368db70922374237ac77f06320d943ab87f108a61b7236dc349019a3b3a343ccb3037a33622ebc5351eb50b3e16783628b830b2415f41838ffe175c41d85c10305179e16888108b8305e41a185c08baf0b242eb883b100a0d0438388268baf179c34391270bad1a1e16487ff068643dc1be41838ffe0d0c18c818311f60b5c1af87590e2e18144a84183868614c40c191808b8314c418c83650b82460232dc0a90156230a2f6c8df019a22222e0c66b0eb217b4148428b851a170414541ff827e1d5c3ac87510e2e07fc94345e78ffe179c1a1858b0b021a5c0bd817f0cb60b2416b82c3057e047417b835723be21ec47a90bd1d561f5232dc3430d0e196c4ab468786861a1c38389468d0f0c6486f45e78ffe0d0c343837d0eae1fc42f3468785a2242c48186818d1a4a4a2f3d0bd211e240a2ebc68f102116ae0de8b208b470cf486345a18e2a44c2259c11d0965133e7598eea899b496c48b41618a7a0582088c111102112ae347890a86230f24823429d86a60cb476d429b85fe0572134c54300360084800816b06b20372108c533216906ae9538c911b3206ec6c441a182f605e46c78da1037a19446f5419b908e02b442d41578026008405f862103550556521918482232034165881681db11dc2b4408f8026006c010821101da04440ab866b011e055425580bf1a0607ac3588d0a82ab04440aa819b02fe05ec15f8211011e01fc0d091271fc5068643d80cf191207ba0cdc155011e01fc0ab866b022208440bc835706aa49f443d868711aa32241a4415582ae19ac0888211002600940bc802104ca0a6c05f80c303420a743b1815505ee045c134415582f219ac0cd814302f605fc15f82bd09b23b6c26684cf028619ac17f815505720c4433a8950853b05ec009802502fe045c13482f7057e132415e41a18222009400d81a1053a04da26cc1430d720ce476d43b588ee3ffa14ec17f02f61eaa0d0c11102ae05e40bd817f057a3d9c1ab81a0853733fc1358d0284df03440678876834319a40d080cf02f204440ab817b02fe3d9c33481a101a221da0d0cd2d04d634a2047c1570cd60444076817b02fe05e404782bd1ece0b0c1ab927d0d1619a42d1829b069e09bc33a831d0342248a14dc87b0d0e42a2047c17901da05ec0888157036e084414b808f19fe34046818c730b4209ac01881870e521cbc39887011f460a746838d111f9207b61d88ab2811f03b4088815702f205ec0f6866b0026006c01080bf018612ac29d85e702f205ec0f6866b02fe194412486450c9e1b2c04782bf06ae19a42c686a71b65023e14d85870b0215e42c580211f9213646e68fc90af2023c1da919d11a90ed633581790ec619d4264839b12ad0a6e47886751269023e04783c307761f0c64c4157822203b410882970b560ed41ab835502ad09a60098021017e3e2406141578cd20bdc13481570af2004c00d858b0cfe1a1414d808b0b4705ec0098179004207b432886450c9e31dc87280be853705ec0bc829b0bce07b214dc1eb0042004c01281131dda030c33482f7036e05ec08d84790c7a1b84096829b1e5a168c6c88d970d6a36622d1c3b10b4611bc6e845a38b2e01846d686b51bbd0a6e0bc829a82af0bdc0db857902f6004c00d858b02f2008433f85d7017e030c0ab86811e823ef41d883ff07da0ff408d863d0dc213cc25085a31afe3db46c145a38db63db42d18d308db7364c6ca844f1b35168e7b68db51b92371c2d180608d03008400980c302f605e40f686170c9e3c022ebc013004a3bb408942698cd215e4009858b02fe05e4010828b0d0242bc05f8cff1a0633e467e82690d0d0ed62d582110af2004c0be858b00420ed405f8b41167e) (ReplayFast.packedGroup 6 0xd846fb8d6b06de3f4a032c1eb1bd235740328d8d037a0234650805b04f2003c006804d1a22027c6f982610e521cc40ce80e5044a037469f409f84f2013468880651b1a07ac6f481bd033e0234650802f17a62f5402e80eb06c2376404f8d6a80bb07ac6f4859700b909e60328d8d033e0234650802f04f234441c98df30b620e541f88344872707ac6f481bd0b2e0e4c6ae427980ca36340f58de9037a067c2cb8d5d04f237cc1c9c2611e421f1c2f0427983d637a401785b1072e0e5421a83df1bb2372c133c1d30d9d0236046802e833f01946c68189032f3f946504189876207ac6f481bd032e00bc02d83c507ae372c6ec8189001e00340268fe91a2206143948731033a089406e84a2830b00bc0c284331bd9062689c8ded03120814688843520dd062689c8ded03d637a40de8d5d0076065c04187290e5a1cc43e7819d0c7e37bc25184d504f2104c2b8839280cb1ed4032409387620242032c1dd005e07ac6f48065038632841fc809080cb014c2da81dd206e34448328df3005e07ac6f48065194202361fc8f9e80cb164c040805d8e021f2c2f0402f83d637a46f180931b6202340f58de900ba372c0498db10212378c0328ca11aba00bc2cb81c90312367c02d844b0dfe1bf47908731030e067c132829705ca0dbc6fb418983d637a40328ca1039201746e580931b62378c1ec81d5133606c41ee82370b1904262de85b91b3e37bc03d809583aa1fca049c1eb0c0237a202ecde303d637a42a981eb1bd235746f1806519420174046cd8d00a6419431c405d859201742dd839907b200bc5e885970392021c37f86fd1bee3c8479d836f030e44f47e682650706099c6cf81d505660b8a032cde303d637a46ae8047012636342cb859d011a372c2dd86b51b6237dc0f386d106de1dc43b987770e163c84389873900ca35ac7e982e91b3e0a5c0de8fa280cb00ec0b880f300ca129c7dc86ed052e02541718265031204240fe80a7029602fc68846d183d637a42dd80471f9a40d46b546cf88a234fa046c08d1bc519b67878d9e811b07ac6f4804707c602322cec04703d637a41d883c11b960236037859d0119024e0f58de91bc6154c04986398d5e37ca314c3df0c0109e61ee829483d707ac69f83f319421f8413c461988b237ba1f9c1eb1a7e01fc0728d1107e6163213cc6511b9611446ec42038c9e37da0f5c2031b1a07ac13c8ca0868b03ac6ec4279a52e344407582788407080c7db8d9e8407080c13cc6511bb1080e0e98de904060f846e581d31bd2113c31c8dee8407074c6f481eb1942169c075926f1a2108061308df283d701a40f5902e83a709e4688804d03a63284034820107620f4c0468de303ce3e3c1438db0840301a402681bd0b7a165c2f087c51f66372c1f1808a83a709e468880991f2a37b40de859701962f4401883d7226e074c3e387c5044a3c843988083030e080c1008345089e372c03a8f6284f309e40758ca084f309e46e58603889e37bc31e8df6883b3e3c143c6b11be509e602381bd20f20f8c6f7841d219637b2004c1b70c0635740048df32266422c14382791b6247b4085c1cb1941002601e85b90b2a0dcc339866d0cea1e9c004810a8c0741c48448df305021ac46d841d7a00637bc6d881d7038e363402291671bda18041fc83fd1b7e376420c86b11be641c4821828704f235748f6803d03fa408477e84d48c031ad46f143e99bc6177435a86af1bee36c46f980931b1a06f46cf90031bde180469f860307d2114c6ec46038bba180469f90031bde11646e546019fe6176432984008b3f194c6fb459d83ce154e35a8db089fb003478b44f1867249e226cc51b20be154c27840118022003409d441d883a16740c291970c05073e29d84fc8007000c0e744d58b220ac2021c0432069134e2a284d4860713642cf41db83b6134a138c30304e117b60018b1e8b37000c5f2456d808248aa266c1591d910cde10c9270861f02b488941d180060742162c003194d09c618782c484470d048d7922f0ead07fe85590d30f5d0446547854c81b311446e440c182223bb405284d9018203640ff891f04460d5c1aa887f11b2023c05e86db1221088e06081ff11fa036448f91f1099907fe08890af0206136419d80c101b207fc09688f7062a0d943ac874b0e9a19ac111890706ae0d5436788e684470b2c12b827083ff044426c833b1dda029436281ff08de088a141ced51b3d088e08883390a7a1afc0bd801302f2008411191a503fa417430c86d31eba193c31e8653049e36dc8d68dd51b0a374c2cd8f37113e18a43004223822202f404791f711ae3ae445d41ff8222136419d824506b20d54439887d23d646ba0cdc7b1018d055e237833d0da10546292831924f5044606080d90d72004c0be817f0042055c12280bf04460a0c0888b3f049207fc199831306760d640cd84731112216c0a88910833705e467f817b1a0234240cd8651143d0a76237927a85070a0c0ab824504921bcc0ab8245011e0a0c39080d90182088c16991f50ea90a0e009802102ae091405f86170a72036406082230d7205f40bf8b3f049207fc1998f010626194c19d823b06b21d5468486f519f107fe0bc8013004202fc67f808f03fe0b8c1f741ff914a211444d88a311424a6c18c8525067a095c0ff89088447004c01080bf02f221a409688f7119a))))) (q (q (q (ReplayFast.packedGroup 6 0xdc00182031bd200246c681c919420fa480183ed07fa1612004c037007606dc0018dbf040637a42ca8bd3002e1fcc6f785eb03a2012c688838508421da43b5876d0f9e1c3415885ff03fa002201dc2031bd236c40eb810a802f06dc1018de917a62f5400b800d00e601b403d8d3f1942372c0e58db1042a014c106803a80a708540c6819104ea15c42b98235035e07ec153400f8b5e0864877818f001e003413e8275036608d42bd81fb054e06b201bc59f006d00e610180391bd100de01b8df6807316f43364037806e32840018dbf040637a401980530ece455c6ec841b1a2240846f6808308263e440748d3f007230dc6c640399e42000c6df82031bd216540c386771be61b2401c4083840637a40db81c904423632029c0371942080c6f48bd317aa1ccc04181b70396070c0e48db11b3e36347878dcb012a37bc029808d002e003486182150be20a9a04acbd308b234fc11b80731fba0742049c05b00b2367c7ed8d6a8107020c6fb408d840637a41128239054a367a041c7c7000636fc1018de90b2a17842dc808c80c3157c6fb40398ece3c8482b8f37082607f42854037800636fc1018de9006e367c8018def00c21c9468880390a2a01fe6f680658c9237da030c1b7012100de1018de9006e07047cf8db0806f00dc6c6806122ce37b2030c0371b1a01846e581df1bf101860018dbf040637a42de85950bc21f1c3b383851a221f14398907b1f66483a01bc2031bd216f40018dbf037a00dc1018de9037a000c6df803f1e42020c2ca81870ece458c8ab85bd02e601fc1b980611bda40842fc84210ab2120412c80f10cb901861018de9037a16f40018dbf0b2a18dc3258def1bb2452c0308d110e9e34fa01bc7c71f3100be3e58f98805b400c6f740079bb21b3c6e54003800607ac6f44003805a372c0018ca1005e0fd46ec86cf000e36340168dcb0006328401783f51bb2074c6cf90030ab5001e00380371be643e48958289017a045201bc02f000632841fc80e4805b000c65087e107c600bc6f4400380060fcc6f44003800e00bc00190f91be600b41f880e4805b024c6ec4003805a367c0018dcb00ca00dc6ec4093805a367c0018dcb006f114469f8073006d01962188435005a367c0038051006e00643eb8112805b00bc04a8389005a001c04980651b19024e04987010f96070c2de802f07620f9a04ac02f000e43e46f986af1bc60f7c1f8906d1b9637641338d8c8127016c0e1802f0762024c6c68031010d024e01680070b6a01960ee9058805b00bc1d880071b6207146c68065005a344410b912b050d019600386fd0e623eec3588d6b1be603dc87c912b017a0462016c02d03d9000e03d8002806f001c0288bd3006e072c0e48db103a2363201bc0031b9600bc01b8def047202546d886b51bc60fc46ec84511a7e03ac7b18d10806f000c6e585bb005e0ec4003805117a600dc6f186b51b6207540e88d8d00ca35ac7e6876f06c101960bd800700a203dc78982b3035a0c1c45a4037805e0fc42bf400382f600bc1d8800717a60f746ec80371bde16e40018d8d03920f9c3e5870101d234fc11b81b103aa36c41d580811ad616dc6884053836e1fca01bc037012a36c201bc629005f001c82d8df30d6201946d88053005e07546cf402f9b62014c0f38ca1012600bc00380510dde432c6f6809f086a00dc688409380a6001c5e98bd503ce32841ec83c507ae378c6e58dd901261bbc07d842908621362029c00720b637cc02980e58d5e378a029c05301223284003805117a62f5437783950ae203941e283d71b96376483083ac81cb00bc4cd409f9bb2074c2c6405381223284003801900a6372c03a858d0127014479386ef022609fc21a843102bd014e01783c5133500be00381b700a636c40178d8d039206f465081db1b3d00be2da9058800f07ac6f480071b62024c0178053838e0192017c0071b6207ac6f482870126014c6e580071b6200bc0f58de91aba3e3c6509063078a0e743958d8c8127014c6e5802f07e2180c6ec408d8c7a37ba029c02f07be014c032d0631b1901769628d6a80a700bc0038db103d637a4029841d1941014e02980071b6207ac6f4805d1b3e06240e2405d805e0f7c7874053800e36c401781eb1bd235745e985bb0b7a16e46e58d9f1bde0f7c00190670fba400c11c8d8d1ad612846508f091e620164079829722b5001e0f58de9000e16ec0848dca800f2f4c5ea80651b3e07540038d8d00a616d410a800303a206446e58073041a34fc01dc5170c31001e01780651b3e075402e8ca103d637a40e480071a2202343f98def012600ec1ef83f1091d024e0f58de9005e075402e8ca10392357404f83d70e223764790843504c244fc6f9403b80ca367c0ea802f00ba328404687f31bde07ac6f481c9000e344421d8ded0bd6165c6ae803b02e2229c1f387c71e421ef413081870cae37cc1328a14811b07ac6f481c91aba00bc039807b00ee34fc6e58d6b078a11441b08dd90dfe0fc47908ebd0401017602383f92095001e0328d9f03aa00bc0468df31f1e3284049805d06c203946b58d3f0db2001a049c1eb1bd2357404f83d70e2237647908184811b01946cf81d503d637a46ae82610e521c3c046809f0126328204fc3b103aa0f146e58fdb0fbe1f7489a8d6a811b3574130872f0e0201946cf808d1942) (q (ReplayFast.packedGroup 6 0x65c28e8529000e499c3ab87f121a225220cbc14106f20ddc3c586f10fc61fd457a86a522f505f60be834d0a82256490b90d082fb060c0a0837906ea0ddc4a9817d0342118c0cb41a18306158c2b485330a6e1b9c4a1886d124a0d0418c8b10833f0de41bb87a10dee06761ba8377019e11720ccc14106f20dd41bb893d0a5a065e06790850f41063e0a08185129106260c4883c831b0dcc1bc86730a523d0c8b6418982820614414417d8a3a149c788894281cb05f40724187828203061bc837506ee1bc4060418389ba13bc0c18830830b14a40ab418386f20dd4346817d096105fe1b981e50cd604ec0819093251e21720becef50fee43420bdc6730a52125a0bcc33902e31b8408d415786e60de41bb8673027b42543d140c18f32030209dc49d09f2127a097c2130589049e022816e8233024c4df411384b6433c14982df20e5042e7248cf3037e38aa084c09309f6117a07dc08f1df60d6a078c37706f21bc2072c4f901831a34258409f85a20b344e640598a8601640b5409586860c6c360852306c61ab4359909d21a9024e1a5846f075d023e2908662811b0ce492f4087862e49ea041c12d15c5020619a815e80ff0c0476f40739a9a1144720400f801e16da00ac00f00290196007863480c7003c2524061801e49da02ec00f0cc9016e007836880b3003c0934057801e0c32029c00f0615011600783068087003c136403f801e04ba01ec00f04c500ee007824c806f003c1134029801e00a2019c0631f4d00be29c8bae804b0c5493d4021a1fe2a6474283d119cd006e0dc8e2a802f392470e81bd1c11004e3508caf1c02070c709400f8036094412585870b0215e40bd80130b16008401791790066023c00780bf004a005c390919b22a1005e59f801706d60fba012c08f02f621cc43b8841004a21f2007c01b005e162c2bc8587049616048bc8033065609bc0bd81791a5634a400781b90ea100ce12882530496227c75c889a805f006c12882530b02162c047802f11461a64018c68f000500be00d8251011e0d4c0a28253049605ec0098021005e02fc00b872122a206645d68edb06da4812017c353028a05ec009832b1db6143c1508bad02d606ec81a8b1c804b02a40cc8d008037205c01780250066030400d818317b62f6418d8523066a3b6c19d876280370094017831b0a4600cc047803102ae05e40bd80130036228c0448624806303040c18249011e00cc0bc8025005e363c0bd8da117b62f5c5ec831b0a4600dc01d8031059200f446a88ed067e07c479282990fb500f6009817d003605fc0bc802106620974146833b243d00c60db83671b661d7c0f381e90f52328c6f580310b7a165c0c38f210f8e0dec1f3403b916e0cfc8c08673118d00de124808f006605e4012802f1b1e148c01b82cb04d6491c46b4037a1460d9a012c033004a247c01b88cd025a023c47b8907067a0b2c12b91750eb200ec458824911ce2f5c7c9403b82f242ea01bc025123e00bc1278245006e239a01cc2db126100de19f812d11ee22c416a88f9129900ce01280c10dd100be060802512ba00cc017846f1bb500be06081a11166093c047802e8067257449186530c9218f4327817b02f20d0c2378d951ba636146ea91ad1166092412788e9119e08a410286f9235d00960608025107500be2c0858b0d3212ac001402d8d1a000a012c817063600b4017802506ae20bc2c0817b0b1605fc34b85c121bd009600d8025027609a2017d127104e179c40885290ce6168a016c81706363ac4402402ba2da009e01387e2802f2d0438183ee801f2d8c5b28eda801314e4369400789de3e0a001c0031b7e080c6f4800707620edc1e483d11b96376465080091e1e04f41414009840637a40018dbf000e0f4465083c91bb20edc6e58009027a3632004c0091b62001c1d880031b7e080c6f483b71b9600e41e88ca100de0f346f18f0f1b3e3ef46ae8f310e521cc4822805c8013080c6f480031b7e001c1e88196800f000c6df82031bd2002465080171bb2001c37f876724fe01fa003c2030006002401b8017081610146ec8ca101d234fc03a800700b6367c2ec800e800f000c0048ca11b7e00cc0038086802f080c6f480091942000c6df80171b96001c2dd8037080e16542f087c51e7644f4250806109e5005e01b82031bd20f946f180170212154a00bc03707ca378c0018dbf001232840198007040637a400b87370e021ad46d88093010d005e00380091942005c69f8075005600b40408d10805b002465082031bd23f5c7b1866f1b3d00ae0018dbf000e080c0158de8802f080c6f48007000636fc00b802b8e0200ba00bc0091942001c1018de9000636fc02b8774801f016478684c71ad5002600380031b7e080c6f4859500ca37b42cf8dd9083200242f083111fde1f14015803d007e34443988d5d1b1a085c0ef903300860a046b58db11f763ebc6cf4009840637a42de85b9005a367a003c0071bda003c0048ca0801f005c6cf81b7040637a45e98bd5039607246d8800f1b1900260038ded006e00246f782031bd2000c1f483ed07fa123a00bc203002e37a2004c2031bd200246cf8017838606f465091671b1900260db82031bd22f4c5ea803b001e400c6c681c91941001e01b8003040637a40048d9f038606f40e08ca11b1a36c41f4804507da0ff43db80068013) (ReplayFast.packedGroup 6 0x39401181570dca05940c2813d125d06160b281eb0dca03940ab818510ae21b4270852903310616072852b035d05960f58065030a0594072802302ae24bc44884eb031d061607281650a5206ba0b2c1eb0dca008c0ab816512b103f60f580e50046055c07e852b0a520614372886d12b201940b240fd830a07ac37280e50046055c0ed892f12b213ac0c6818f01f9076e07281af89c6066606082f303bd061623185690046055c27a413d90ca06344ac40e5804625240728157125604f44464165926e225c09ec34d03310396072813d0046459494f80650196047443281af0f3a1bdc011886502ae215c1bb91ce827b04f448c40fd90ca019444840e5827a246407e81ed030a04fc1ba81fb09ce03040b280e5111505960ab81ed01fa076c947816483f7055c0f680fd03b60614493928f126d076e09f837906ee14c406086f109ce1fd40ed416583da04fc0ab8375126e225c27380e5018103f60f6813f00464a7c08e81650a6203f441e41ed804625220c2c023027e14bc4a4818502ae0de41bb80c102ca1bc4273811d0fea4a7c0edd0d111090616011813d02ae243448d84e7018105961bc83770f3606ba011c1fb104620a4101816503b613741b983790046149c10687930932040c8498213030a07b2109c17b10d90836101816506e60ddc3c08425014a02ac84188008047149c0b281db09ba0dcc1bc837721da07942fa866b0045080e0ab81fb08da11a449341fb8a6605942a086e708f6159a0f6c52b02ca076c26e837306f2125c33581e5107905ee1b9837902f5059609e8157121a11b40ed813d0a820594440912711fe07b4347816b0992000a0f6c37506ee0cec1ac88db0d1e18b436f41db83b607ae09e881883b7076c209837302ae07ac3738de51b8203841c88deb008e0f6465141eb83d6055c1bb824b08be23720f5c46903b71b9c2a0815706e637946e085650ad210c41c786ef127a16c46af84931be905961a68164831b13ac0ed413d83d604f41a18199106104f62a081ed09ba04f4299847b0ace1b840c641ed83aa04f609e882283d7055c40e41d58a6611ec2b1418d831a20a20d9c04d1f19066627381de827b07ac0ab813d0a8606640d9820103d906ce09e8199036607ec29b81d510c107ee0f585430402254c0ab83770ac6118c0fd842708be218446488e3016f0cd475180b102ba02dc00a42018a6a080a0e8c37306f242b433c8f42836706cc09e81eb0c160664370818d831a20f20d9c1d5100106660d98828827b04f40d9888d02ae24ac0f5841309ce25242a081d508e2218429b85650dc206644a941b382ae13ac40e413d868604f44468157036624aa09ec52702ae0de41bb818d040224dc0e88885028204f43c585a110ad0806100818d03d6055c1b9820d112e1b8419c907f221e398a106c18d0a4e04f441e42038dc21592100c20103aa210a100c52706e60de41ba837702821e2c37887790f1a1fd424b917b0d4611c41ed413d82820dcc1bc83770dc241fc335813c83f707b40eac47103a907b649b818d125507ae0f5837303da1b846e041ed8a6a104c0ab838f1c0e16c437086ca83d720f426e818d105107460ab8937216222fa0d9c46502cb033c0b2408b808e01bc04540238846008c24b417d89fa0e420abc47d02ae06cc0be81eb03a2225a0f5c1570bae06cc41e415782ae137427781e98686077c41841e78cee126a0efc37906ea079a0d9c15706f20dd40d984dd09de0d0c0ef894903cf1a3492190bc83bf055c26e818c836705f40d988071ffe20020d9c1b302ae04fc1a1831b06f20ddc3c586f10eae1f8c3fa83630d86075e35390d4836705f4298852d0a5224f443083b5111906b6534908f10a10616298837306f219cc24b415788fa05f40eb8157030a225c032929f10da047409f89530a5606b40be88970a860de41ba83770a66068400384dd12b21e6c25b41ad83ae11f40ab818502fa225c032886d03be250a0c2c185027e0c9c0d681b283b714c41b98379213e19cc7a141b38366150c94f811d0a62052c09f81db127a077e05586e704a220d20edc3750a66068400384dd129212dc0788798836714c409f817d06f20ddc44690c9213d06160be81850a5222340328860830b0de41bb81b30f161d4c3f187fb030a0bb419281db00ca094442441b385e60bbc0c287e30fe21e0c0ed806522ca032c8b981b30a6621720edc17d108614dc00390bd112106160be8185214222320c2c065214221820abc1d708fa05f41bc8375124a22040ab88551ffe1374277891b12321a340c285290ce612c41778ef70d85055e23e837306f20ddc09f85310f161dec0ab891308d2076a0abc531027e05f444085430a66158c26e8157123107762a185370acd076e055842483af075c0be88810a863dd20ebc17d03ae42c4947887511161d14125887883af1b9429a85430aca13bc07e41d586e60ddc8f7852f0a7d05961ba83771d7605920e9ce9d006d06be1bc83750d1a12e20bec17d0dc206ba0e8c6e10ad106ce1ba837708d211720d8c47d000d065e29b8562831319cc8c041839d5a1c9c3ab87fb169a1ab486a417d82fa06240c18141032e11f42b486e712320de41bb852909c61e2c48d87e3000e427c29b8854835f060c2b4837306ea37341ee8dc0835b0de41bb85290f1648e20d0c5331e21065e0be818908fa))) (q (q (ReplayFast.packedGroup 6 0x914510426b8c5a29520b2c165018d099e292851f146509863388a6c8163449c08480b0848f1ba46ed41f3a11e449c5174147828e490204fc1f3013e276a0f9c09f03e504ae099812b005108560678a5e83e70b5c4e541d996022b7c3398ada8397096c16341698c3e183c01b41298396042a093c4d707fe176a08cc091004102c68478ac481030d640934019803219c428e8081014a0d343624019803202f44c180b1244a098c36085fb0286263c4c086b903e6043e0d1897c8163260c05e898712fe14841354019823204a400c810f017a449c04a854503b23bb405280b1007e05a4065821508de445210ad2a5011e27ea0ecd209140e11ac4f340198a8a076400c89d883b30c6c0bd89d282530464893854702520764897826904cd076613282e50dd236cc16589e68253099435f86e904c1046689380bd23e20464136912f04d211bc2a887af0fe2423c57682151589046689380bd0d7e148c094810f04d20462094c5470dd20b940ec4019a15e3bb48978247003202c4134812884db48242fd8af084cf09942a280bd04da42bc7768247003202c4094c12904cd09b6904826b01262702135c31508e649ea134c54506b23ad40b581290089099e06e816884c7147c2908a7684c319d47cd425d82fe26fa0ecc68303b22bb45778ad515e211cc34e41d984ba423c56c81d915b509765808e4a843f09440ce4201812e1b8c0ce4117843e025c0ce824b0dc6080200cc019001a045a114d08f13c5087e04b853d033a1f64806835302860cb435c928f0dc624fc4a7808d15fa0dc404d900b06260aa478e419d812e08a40ce85350c2e1b84365811b066611ec2b485670a1a4334220821f009a3e3c2d88395224a1a141fb85830caa18cc124823905d632944d042598dc2344a0cec097045242c40ce89fd136a262c05681e284af0d64181422984522822126c607069108a64f7824d045232b4326424d848a068c4e242358c96376a114c3430f721bec8d789b4844f11bc0a84123834e3ca2005c1230e26002a112c3430cd1076623981d8842b11cc08441ed818a07b4689421388f64332106d2112325001638980048407148c2a78ef921c5080606f8d41019e034452d41cb839632ea0fdc32502f507b60f680ad015628720f6cabb015228f20f4c3f70ca9055e373815683c711a406781e2812f025c50541d78122329204bc1d103d248044e281ed0686075c4fe81450a86025c4da91af0eb21c5c759916112e6014c4ea90ad1405025e0eb89fd03fa02f44b98531068620b4933862f23021d5c2cc87f1012d075e0eb81eda3d2262a0ebd183136a0d0c0bf89c5016e25cc8f786d50e2a1c7c3f887ef03ae3afa04bc6dd21aa189c31582b10cb2025a05bc537016d025e3e781ec8047008c04b400b8046002a0f6c0230f4907ae01187a683d327bc12589ef03a227140f4818d06fe262a0f4c9c513fa094487a89b483cb3fac09b41e39d9e07ba0efc55f1b7105de3248444812b02540bb41db86360a720e8c1af141105fe0bf85ee835f11bc65684f3035b37943298dce834711bc08440c185ba03020cfc0a3005106762a182011eea13d20cdc53721020574024805986ae016404c8eca833314f449f418fa12e42820c5c32f0316096c145418d8a6611ec8b9418785d60b0a0c1c343062e47f20bdc351214105be233862d24e902560f1809482cb1ee437d812082af037c6a040c18652096c85b80c08277096c16f81a281c70c6c3b040c18e461fd48bd87d50d160474071402380460304292837906ee44b40cd40fd83064612060c0c1004503c61a9854502f616ca072c545007e05ba060c0c109d220a2060c0f102ae008c0c38523018203940b2880681cb148c2a291271026039440c83530b660564065882901fa203c02b882308e615243d78783027503961a3837906ea0ddc815917101ca2f045db829f098e2e5a060c0c11291061e41e8023030e11bc2a881030f621e3c414837306f2147c24c4187a15e055a0c2c75f0f5219320bfc6f70ff24292011c023106d05ee007816a82cb0de41bb8141205504362438129021a40220abc02310d6055c28f886082af008c43580f106f20ddc815854d0f5e1fc43c188650282210c011886b08de04ec06581ac827b1304263816a82770dd41bb845c81fb14a40e840f1804620dc0cc85211046148c41e84a103d24a3c40c40e586f20ddc2a680e50f5e0bbc3c540e586f20ddc08882f32055034e19c853d0a0e058402890f9072e16b427840c1a5461ec43c7817a8047055c40e80d300460394295813f09c20302069c02301ca055c06980fd10ae13840c3815710ae07ac1bb884301e245943ce80cb0dee473a07ec1eb00ca201c069816481e307ac072815706f20dd442b884309c212cc94f40d3804603c407285290a4e07ac1ba837701fa21744a18065049605fc44588e10f1a034c316878308c103f60f580e50a52147407e8377251e11ec4369173017a092c44b88d111d60d34067862d03e21d22078c0e50a52149c09e815709ba13842b4893710ae10dc4934023827a03f40f580e500460dcc07888650a6e019480688910206061429385291282256421b81e50ad2067433584dd0f0a1e3c09d4185804607ac032889102cb050407e819e81e303f40f580e500460dd41bb813f0a5603c43c2845b0c5a092c472413d83d6) (ReplayFast.packedGroup 6 0x93628f89c2846b488c86d87ae84571ba455f420b8386350a0d8c1b10127082c04982a684170f1c1e983d5199d08266708e1b078233520d8d28919bd04165298a650302292a005c1050015062616b818882cb18740b2404f867214f4873804e833711fc27181e683130b6c544418381a2033c4be41618d1a43ec25a41218a6a1b942b340af8d1a1a3c4f140218042094401080af049605844d889c103e204844b7822b064602a438b873f22c2082c50085f521d90486032812082c31b9c154806502c225ec3a2897c82c3420c05281e282ab1a344da40f38d1a282a010c021048a02bc01090b101e628044e0920113d503ce079825c82330dfc4df40f3815e00848588343049e04640bf89c9050625f436a80f312c904661bf91e9139103ce19a819b01e61c1c4e14021815e05540108249133a27ac4d891dd0eb21c5c08c896f22d227ea08cc9eb133a47743ab82db06860464500870713f504667568257230a261a010c021135a05843708021135a04644b5813f22621c6c38f87050492266418789e908fa15a4277819d09fe27b208cc021135a02b412b81e31305034e8de92988043008406989b90a5a0d0c0c489b281a7008406983431d9a460c4bb40d3868648fc85e819d0a6e0d0c12491af0eb21d74759870521c6269418781b113f10086370818300420aa437090e50a8214d4124865b0c96158427780d3023226ba010c6e10552060c37090e504ae150429a82490cb6192c2b084ef01a60244056802103c626120c1c19d03060d0c85e87fd0df647741248990830706741a190dd235d0556057815502fe26fc4d38343230627240c18ecd12c9060e37090e508d208d20aac9eb1362060c4e04121a1b2261a057c12104a204841258209136e27fc0578a0d049a271a057c9b7138e07c40aa898d02420c744ff82531346060405780f912e905564e389b713fe05545068209136e093633a86c682ab04844ff8155041304b44eb4155938e0c7437181f104a6268c0c080af12ea43942fa824d041102be0578cb12261048615989f113fe04b44eb81552516048450487570eba1fc438282c5211a2792162c24514d226dc065918682ab0acc4f8898d048a0d0409689d705ae05544db42b3825a275c4f88315138e0cfc16b835f0eae0acc84889e4856727c409689d7062a271c19f82d706be1d5c75682b3131a1fc469291f8856727c419f918485630b2c4b442a9815620d2153ce591cfa0f3c67042a592d60a1e4f6810713990a0e4df82db132509ee22482d90d1103ce13d89be815702b40558962804703cc011419986863b1207cc6e303320ce429e81430d720d4c81280f90fca02348d28eed05ce402c04d8fb483db044c08b81ec84fb385c0e18e3c83db080410f81ec83ef1a6c016411382260a0c089801913d609bc4d8846f010d065626787b0831f0c940c7411388e6044a0b0c42713e5044e2908161010e0584089826f0a4206544d541618226148400c89db068e09f48b74113a24e044c00c89830a4209bc4bd8473010d044e290867080c70c5c35540198496006202dc6b902860ce41aa825b062607dc7d4853d034e0694031803b02c2016c308811284ff0c6c18c8a16828f051c014416f8302081a00cc16f08ce0062101c4e9136500660d1826f04fe148400c854f0f5e1ec4759828704062722143c7f1211e2aac5538eeb069e2a9416e825b210e449c527427f88ce0a9413f90e50c960a946ed427f84de14842a787b10e2e09fc14342a58dc60062150c4ed09d227d214ec4e913850a6626f92a2843f09bc10f408b87c6022a146c0692031007626f801c80a7050c02941118a4a0c64088401988de0062145c5210507147c4fd4019803205be0d189c080330a0c00c816f0a42021c4d3416f82de0a0a143c9a7226225920b7c52102dd0a0e4df89eb04ff14841a583ae84fb1a3c4ed427b85a226f20cac68f2469058602d8160809f0654027804b02c109e61a7895a84df094400c426d87161012130c6a31d1906fe33b8a7a825314047cb410b890a10e200dc27b00360704568401b9b1206e46cc4017802e006c0e081c71c0103260858129198e070c70e401b8036384a058cda7193606fc6cb409387b20f346654019848a11bc2a3809323e200642a887af0fe2032427b847901620832064c5510f5e1fc404980b101be07cc69a4019812647c400c846f0aa21ebc3d88ead0fe21c5c3be80c9069202c44c140c9959228940648ac6841b037c69981f3819e034452a41098802011c20440c78a06144a049c2270032031c12282610a3e483404940c78212006412281f30d72098428f80c70f5e1ee43f886fb041909860d18a2683e7441c06387af0f621ee43f88eb30df607ca049c093141d08361b3832f059208340d190d50d1e288a0f9c26103e613a452042619e4a2bd43398a26841b45fc1ab820d14d107ce86a868b03e6289c8b68a2883e73c941b382c90bf6480c51841658a72018a0a8c1650c09053616b8343022104260848151003205340f98525018e1ec438b860504c107ce51986911421059638b87b1254905360848151029a149406387b10e2e18144f6414d803205442378a3321d21ebc3f881f2821305442378109048a2b02064c525027e02ac206814d091a03220a8c46f02a209b400c826f0a3e0592137c109048a289a136c0190212)) (q (ReplayFast.packedGroup 6 0x19c04a8343004a26e48d7875f0f5211bc01280b10a9d019e237810d004a006412589f2809f091400c40258032013c12280250016019c3af87a908de153c087851f062e1d844f0402588de0092033c34301e1009600c8245009e002c01289a9010e274a012c08f00160ce4914912500320d5414b8245009e0d0c1ae853d0286151c07880250eae1d743af851f1d5a1fc438287a900ce43542a881170d161374093922d244a05cc2a280ef221619840b340f1a35e03c41b2408f809e044c08b834300164a2c11a852113a1013e047928f23e200640478245251e11bc00589cd135a013c2a887b30e7609244cc81810246361423c89e8811f023c07cc24b0031023e4f5808f0f621cfc08981170016273400c80f905e20bb412289ad015a066c0b789988337092400c410f9356080c15489b281e30c544d44067a51627b200ec2430033068c08780f1003a271408980670032259494789c91b52270a00ec1a3003906564bb8605140d043e08781a3049a19c20b9ca03026227820a8c96302a226ca077c0a5017202cc16280ee821b148c08640d181a208520b3c03d08f2111a0b2c0d114b1056e035813682ab3de4844815a82a725840cd899e829f11fc27281e6827f12842a3838704ce27ac4b589cd13da0a940a7813f08fe1c5438c87170f161e443d884150a95046608c8982829f27b44b5815313590536271882480330cac00c409389ba024a093c2a124b9018e0318ac28247060416c81cc823f1c2414c4111a5160672086c1950a9d03d618a814c810f147c04340f3a51e025a072c5d51f95032e8938116814f09c42f9405f82d607ec0b3405b9c6612bc721403b83ee0672005c00b04ca0914053400b8016099405380e5022632b402f810d019600ec145834301e603d402d83a922e2442455e8cb681eb044c08885210a9a45c43d7868d0fe208a2079c1131316098c11a403b80160394141400b801604348f88203007602c427481db140d00ee1508cad01ca489426e8265014e0ccc947922902ca47c433d804306820c5c0fc803b073e155c8ea405f8162017c0a0854d0f620d3475983a922e232dc88485bf01e6055419285fd0d8605d42fb85990cb207ac22b902b01ea12b485084828017002c072862300bd02c6291851f140d002e13280a70a8e0ccc94792290236059433d804303f200ec05884f30196002c8168285051208046d38d8700ae06bc36b81a500d601e4329864f1b2e326c6ee828f0389002e2a384f301ca09940538123024e069c6cb817300160d04165811f12e1002e4da89730016280a093c1390d3606bc6b4800313c60a7c0f640cb81ca260c4f7834d029d02c6199922904ca029c33d8165008607e401d82d5205a0a1413c80e5066648a433582d105ba0d0c816828504ca029c33d8165008607e401d80570162147c31d89e081630e940d4854723ce32dc8b880cb023a1a2c12480b1024e01f216ec63b130109e61aa805b04f10b4694780e505a10b56199922904ca029c33d8165008607e401d928f01ca0b4420f812381ca0994053895f006a17ec3c4858913021a2c164835502450b463118982859b0d540d281ca805b00b404b4111822604444fe429d835e1a6c01889e2850728ec2a687af0f621fc438b828321a2097608989fd04ba25ca141c98712be44c44bd42798d2a3ca2137c3f9025105962b8857302c9095e7a591e2816313dc0488da71b2e35a40589048833f08dc0d2819e848f0efc73a41ff8a0643120b3c16702d63dac86641fba19a013409441ed92e616244f741af894207da044c06d0111039607284a10a8e06ba086c2650496029a072c265014e092c13280a7033a09bc08980e5021a06b6101911d1ec904362a38265014e044c2a283591d6a09a40b581ad0226099405385470666185c914867d0cf6010c0fc803b021a07b4150847907164442086c4f708f204320f6c113066648a413280a70cfa19ec02181f90076151c30b811b0ca611bc6e7810d8992131c27b838b0bc611147eb85da81cb0d64086910d008a028c07241d193062624015898e82f70ca413c414f823e27b207cc0f913d5047e28f82348223047c4ef40a78346018a02fc97b131e07ec4c440358a4a147c509400b8682149427492a523ce044465b87b100be0b4438b800a8047017c011814e80170c8c94380a7029e00d40054063937603c4031897d02f607b44e0847303fd05ee0e8928f13920c940bd89c281f3148411a406381e2018c10f80f90a8e09bc2798a93048e18f46ef845301be34d2123c54700c6087c07c826f09e615443d787f101be34d486b81f282370ccc08d406380c60a7412b8547035b11bc0d684f708f2091a0e9c03d03a5095e031828323e2095c101428384aa06dc199811b0c7a194c32785470c2e1afc209846f035a37446e98dd509ee16442f585b907621f242ff4063937e25f44d38063138103e6250828281e3068c03389bb01e2044c4e089c508e603e44b2911b03a309444d340f981f2270c20b89c881e3151c07881d1003b1a3400e89c281e30ca4078826f12ca44744d340678346019c4df401d88de0072165c525046903e694780f8858b032c07242b3889a12c2154c51f05e9057e05e89ac80330064078c53b201a03c40af428389ca271212ed1311369019e0d1825d043e11bc03390aa84bb269c12bc46f010e) (ReplayFast.packedGroup 6 0x2a44e7808312da02dc30289f4815302dc05680a90dca020c4b6800b13ea18848b489ae81532614041896d13f202a406089dc8153020c4b689f9064e423c77289f480631b9c05480ad253e13d489384c900622772066d22704b902a6056854303aa094404180a9106902de056800b031a1c54756922d130902b612880fb1d7207b2041c08d029e1b9c046814f010602f44d780ad069e424c195853b06e205ec7bf813f139e42ec4cd40ad93ba020c046814f0336150405680bd13ea26bc0c789f8815b1b9421b81208107020c046c08d13d1020e0418065210602941258251037e02b40f18acc815b0194125825106fe06fa041c08d032a07b4046819500ca06b407e8083019a094c128810f01f60604056831d03e2081c3f5873c811b02dc949808c816f02dc4c291e9011902de04680b701c648045548359029e150c1ae816b0d1e1a344ee81310339038e0468343235e0d743ab87f101c61a040ce40e3a24e423c4ee408d811a02dc55c834306ba0d943ab8ead0fe242f40ce91a723ee29d489389dc816f038c04681b1011a038c05b837f14e902de04680e3029e052c584818b12da02dc0bf8ace83170234071814b03322c220a5c08d01c602f41228a3923fe2b3a071c0e312da02f400540e38296038c4ee414b8a620c6c0a7818b065e096c91087590e2e3acc8b59219228a3afc05281030bea19ac149814b20c60c120c5c31b06860d943ac8eb321663afa061c2df03150236005808d029e14d485886e1023611ec870835d033a080c945822314c102360a782591dda44bc02c89dd03361a3c0018179216244bc7768543028a14d435c808d0186400404e8b9884b3053c1388279018a02a412c4279a162053a138c14f08f6053c2a185351ee5099e346819c84bb099c74b825d1d35099e13386a30d5e3a52133ce990d4a3a4212ec6a91d25080e5578aad25162ad20a5c3430632052c8f780fd04ba080c1b2425da3de09743ac8b091d6645b4582425da4ce2c22101c7590e2e25b493690b1015106c61228ace820f054c0c48107036106fe52b8a710e8a2942054c0a91435066e34d8af3000505ce01286bf003a024a012c0250247007408fc00b251e068c0b78a3f0311045e08f81850632045a08fc315063e047a012c025033647dc0df402584a606fc091824b0d1e0092091c123037e066c00e8173062a47ac10142478a8a15ba104c20904ba091c1338cd683fb15d495e40ab83120b6409640a983fa02ac0548a3683af06dc0eb4225810a04b204dc09b0051082e6878f531901072619f8224837b06f463f8d47037635120dec1c918f606f463c41c98392082a0e1c1c31c4206ec70541c38392070c6fd426784ba0ef467442639b0a388c8a68cb484bb082412383d307763362123c3d707aa091a126ce451c920f5c66342098412386c1ec83c31cd9036606c8d3a830f072c0c342358526096c174422d800e0e52114c27d1981089e1df91d0844b0d0452240398a5200e2004d0cb07223e34004421f8a0a404210ac5052009080e19e82ce83ef07dc85e41fb803239320fcc3bf079638ec2e18e3083ef1e7c87e41ed849607120aac0ef0a3504fe140815480cb092c128806503b63ae40e240938dd2024a010c02105ae013e00e81888043008400e804e80430924127810d1d7204fa005c00b0041020e005808283d7002c24441e7801626320edc00b136d07360058a5c838b002c4e341bf80162be20d8c00b140906be0058afe835b002c53941a9801629920d2c00b14dd068e00589f08337002c581419580162bea0c4c00b13ad06160058adc82e7002c574416f801627920a9c00b12e905460058a0c829f002c4fb413f80162ac2096c00b1345049e0058a7e8247002c551411f801628d208bc00b1459044e0058a18821f002c54b410d80162b2a07ec00b160d03ee0058ab681f303e407d80fd037a35f42538e34820b01e4035840481fb38542538d7481f7391c0de8e1881f338146b88e0281eb10142af840681e313bc2a081a081df1aec35e8036804f009c76840b187060aec0014095812a298c3398a66812b19d40df4093801612247cd408f8362024c04782a70796397a047c3d724e5021e0058ab1229e2b72033c00b0209013e005818915ba0b645484035806a2a8433a8a86806b19cc33b8a8a804b002c569919504590076005812c80331f34005c00b01f2007400c804f139a08944d4401d803200944b3401981f2009400c801d035e087c0d6401d803a006411391f0803b007410f819d224e00640128963063a021c1a180fd12bd00762728019804a007488380190a9a1ec43dc87170df600d48908605032a1adc8b0837d1366090c1524035804a25c400e8025220e15343d887170c12065200ec025003a06bc0588035062a0ac40c286ea806b019c0128095003a06bc05880250bf625a200ec025003a02c4047835d068603d40ce9127222e00d2058c21f0a4a15343d887170c0a447c4d94095a51e099a00ed28b011e053c4f6911f003a26ca047c067251e021e012896a80cf009451d80670a9a1ec438b8113012e00940ca811f12e203ec4fd4067804a28ec2a687b10e2e019c9458025147615343d8871700ce044c2a3804f027e0cb4371825309e6054c3668e0f03020542033c025043e0972012c0250016019c4ec852301f2076c4e64067809e)))) (q (q (q (ReplayFast.packedGroup 6 0xa7404c801f004a150c1ab816b023a00ac4f68681140d00ae01080b102c227ca013c00b02f21b8408d801e804b03ac0ce81d1069a42f401287fd13da281c37d9266804b03ac0ce829d03a20d340a0868d217a486c00187f70ffa07f477a86fb1e0e060c09d802513e647744d240258d1a11fc29486730566375a00fc00b0942026426e801f02e242c437086171eea0be417b802f043e40541098543224a41a47d283f70caa18cc11c8103058e0a7200fc0eb003e27b450389d3004e25c200fc0eb08fe008400f89cd13e60a1c24a401f8056007a010c0eb12ee00ac4b5401f829a276200ec01d0312068c0108111003d00860b7802503460c843b0401f803a007c08b8153004201641a1835f0eae1d647568717234e262430281a8803f02340d28093215e007c032837f00c5023604990af0042007c032806303120d0c18a83630eae3ab41a481e680cb0ce429e86170f2901660c281af02fe069200ac0750151003e007801d00ca003c01082eb011a1d0a007c00b017a019429d800f02ba1eb484080b3002a0952007c00b0a860bdc0b6815903ba02e402c800e83bb002c23d83310016401c17b854302d603dc793817703b9076e17582be839b14cc7f340ff81fe36da0cac1951cb903fe64c80ff1b85071664a811f1b6906fe2298796836308d417541ad992a052c64e419b835a066c0a7814b198506b67168cc102e638f20cdccbd01ce38ba0ccc14f1b75062e0da8f0b057d06066b98c8d037635e20bdc17b01fa047c669417b99ba053c72a4157826e3262089c319062e258a086c157193102ae74880e71cfd02960528e631cfe053c67540a5814a397409f8cd2814b02ac0188ce6810f32740c08c9a80cf05ec2ae818b0225018e8728063038a1b8c0108eed014a007487286e304920bac7fb80870ba6019a031c53d003a24fc010824500c6073434f810c832b339c07f8e72831f197c50a40dd889e11446a6409988f2002a007c09901ba003c06d418d9b46369408f8c928303055464a417f8eb618120abcdd102e636da0a8c6670d2d04b60068394824f0abc13b41139b7605fc6ee410799de3a0c08f8e7881d703ac005804f031a092c0c1410387024a040f240eb8016013c0c6824b02ad017e81c901504423c12027c00b00be14ec806825100be013c005825302a2040c09681db030207b41908ef3014a47ec3a0867504e5017e027826500164a3c12980eb06de017a075c151009e094412980eb024e044a075c0eb009e060412881da81d70544027832104ca07b4005825104a6063c8758d8501d6323c0fa8233020e3552075c0eb03b6054c8fd91c722c1063e02782650016094412984790122063c6479089020e320a0c7c08502590546005928f02a10356277809101aa193c64e418b8316052c0aa8dce831736e406b8db682ff02ac6e8417b9bca37040aa8dea8223449c08841278462049a018c3cf006105ce1e8803082ab0f340184085810a00c20a7c3cb0061052e1e48030827f0f54018413d89ce00c209bc3c50061048e1e18030823f0efc018410f877a00c2085c3bb006103fe1dc803081fb0ecc01840fb87b200c2073c3d70061035e1e9803081ab177c01840c187ee0382058c34303ed008e193802280bb03bc02e40ab878e00c2047c0b10b8d020e2368030810315ac116407b8bb201ec2a08f0c80d724840608c7d19f5011603592071dba04da00cc08f081600c2008c39b0061003e1258045001e150c06b8018801f0114008842f087e186c1ac8eb502d61334073800f05350116008842f087e020c01881450a8a01142f1839f0215011630980fb0079004612580450102150c008835902d6091407340118102150c02280111e16020c01884791eea17147ff80530d063c341f683eb05ca027c2b88249206e329401a8dae8103011492c8018808b0924041803100220e8423c9019008a02ac040824b02e502061cf8545028a14cc27784d3055a102c0408389085a132c0aa40ab8496193c17480cb1b65017e08a80aa808b00442a2835909a1004607e8249010600c423c83590022043c02f80190a8614cc7658f750d3605ac06a8045051a003c07f8245017d03fe1ac816b01fe020c0188479028a014c0ae868305fe049426682b9081e02a42f185e5006d017e1ac805e8033009435f8018821f03f41248083006211e41ac82e900bf019412280e700bd004607e8083006211e41ac80b90176004402f40198042006207ec249010600c423c80fd04d20e2c05c8049080613bc01286bf021e092c06b410f803a02ae34181eb0156041c6b0410b810600c407e847904da09a207ec04104d103ee0778faa81cf463400880be81c7042c01e40d7803a0b92041c3b10496092404880cb05d203ec04183b101c6039c06b8f1b0492092c17480cb0122093407e81230dd103f62a283590a6604f42b140838492092c17480cb0762024404180fb88f6194c1128cc681cf092412582e901961a6c073847b0ca607ea073c24b04920ec404880e301ae3c5c06582e90107020c3278cc703f23912041c455044e020c71940e386b2091c76580250d7e092c1248021003200741714019803208aa065c99705b60b4c4ed40c181d2039c63a40b78812082401840ad80f2405a054c405092200c2046c01d0312068c08f928b0195020e1eb83bf1c6900c604680ad0062) (ReplayFast.packedGroup 6 0x29c28486550baa17641d1811d194a00bc33f82e905d60d540918049036248f419891b9048101c60188087009601c2009c1b7002601be0379018802700c4043804b0162049c7858ca506de049c78580128163021c025803101da05bc03d836f194902be03281d2810f00c41f085cb020601940e983eb07c2040c2d280ae80c700c403180870b9605a41f58103015d021e03180310206021c1f6821d015f04a40b7408780c6012c0188103003201c60938086805f00bc038859b03762fda031c1b7017e012c01883e100ca040c05d80b507be0e242168063010f3c2c0d54063829a49341d080ef028d012e0db804b207e012c01883df020605b40db9154809706dc01880c9015e018c0db8571073e0e8c025822102a614340818134809741640818647032a031c02582c10822064c0c8802904ea04bc08082af010e0ba2031c031036e019408180c9015e02c401b85af0c8e04a405081271e1a40ec04e90eb0502018c94040b180ca02c2064c10300ca172c1f085a9006e02c62078e9d0442065a057c1b7015e01bc8d940af815e00c408181b700320e241c5903721de05b2057c0eb0062040c0db83ed07be049c785809d033a017c058864700ee40dc007857103fa00ac78681050586032c11480c901d202bc6a740c98d1a3312058c031020606dc1ef809d00be1434110813480ef040c03b8646813b086410b864680ef012c04e403181d601dc0d981a31e1e06dc6fc80b100623e0496282c30196066c04c80c88063068c0d98077036e37e401840b1836e01dc6fc81b3034602c49628030816301dc0db8df90366068c0aa81b705d23c3c7c08181022206dc19b825480ef06cc78781b701623e0496280770122075c174812303020d5c06f8183037901de05881a3036601dc0a68f0f00ca06dc04881d7034a3c3c04c8012816306dc04881a3036601dc00c814d00ca05ec058418186aa048a0aac111003101de7878ffd214e35dc07584f5033a01dc65581810952055407d8cd083671944946814d035b01940ef41a3836e170c0d141a586de02ca0d1d06303333c3c0db80bf0355063e0d281a9031d04de09b8ca2830332ac0c084a919e238a40dd8e10826f37ac09b8dcc831b0194050417580b2044a088c1110015058e0ea801882af1144693414f8016007c0b8414988a635220a2c44f08b2352a0a0c07b1e1a01e416340e581ca472405b40a7807a029a011c531064e0504346834d121e3b9c86890a90fea1fec38b81750e4e008c0b14077995601dc07d81808243070c090413580ca111432480b2820f041c09a8137021e339209accdb01ce39c2098c129014103fe0d180b681b704c406d40fd81fa03fa099c69b0b9e1a5c33382bc8263072c08f80e71b8d04863438ca8821b04340cc81ac81b7370c0ab8dd0810f0d4c09c40779916321c0aa8c8c80a3053c0288e3301ce38d2028c137023e38f2004c00903c63e2c27a84c703b9002604281e309ea0024098813312f2007401fc083233d007600e91bd072100768de8f5701b6432c00e400983c63e2c27a84c7038a13d425f814d000200240f18f8b00a20e440a4803f1da631da028c4f5098e00240f18f8b026a01441b782e880a301440a6906300ee021c09086831efa00d4105899480ef0514028906324c20a4417d838d00ee021e065818c80ef04841a9832904bd00260f18087009a41bc0d9842d072a15d47a78001001201dc15c811b027101de0a2813880130e5483184c306120bf48a1914100120a4c03b82e703ae00d45e641e39aca4b140544199821a039c0cc41df8c9e02ca0eecc99039732740878c96838b07740e581c5023e33ca0eece851ce604dc67341c5821e072a0a7ccc1197e043c66140fd838a03f40a78c96825b3c5c1d385710259072e73d80e719b9048e17581cb05d1042e0ee812319ba042c6734123827e048c73941dd9cfe33ac08f8e76810f01948374031810e00c40b980fb1b7100c6018808682f7021c01880fb02e605ea018cddd006236ea0eac0e1071e11d41c8857122be02da0e6c065088a110c320850d01350316327865101ed029e01b8043014d02fe023806f22a5027605f80c5013a0652040c5a70101052603281491db106be08d826a803b073400e41a99e0600720d2d01d0039068e321801c80cf019c00e401f803e007202fc05f0039035606a801c8343084c00e407b80f60072078c0f100390116022801c832f3c1400e4195a02a00720c4c19700390206040801c830b087c00e417f842a007207ac0f5003905e60bc801c8243048400e417b83be00720b8c1d5003905be0d0801c800f001c00e416d84220072076c0ed003905ae306801c82c345dc00e415da00200720accf5b0039054e778801c829b150400e413b8aaa0072093c4ef00390476370801c8237150c00e41178dce0072088c47b0039040e23b801c81ef15a400e40b38ace0072058c565003902862b1801c8137158400e40998abe0072049c5370039023629a801c80cb14cc00e40258d1a0092024c0f7024e012404d4063a182007202cd0b10039013e07c81c7037235e2017c5ed0b562cb2008c011033900ae03a80a0804f05ec0ca402586863a9c86a401d809e0072010c02112e1007e00584ef01d60674013829d003e3ddc012854306ae003c1249190804b217c0e8401f89de1374075819d004e)) (q (ReplayFast.packedGroup 6 0x32c0cd403180660022009c005005a18f400d802700fe002401180b9002600c4019c01f09e900c600d80a3024e04ac048807d1ece015c1754027805a193c01180b9022202240138f0f01b5009e016863d0c92006c1179055004602e4044864f001200140bc8093028604440938f0b01ea10b41c480270026067c0d3806100ba0492009c11105d2032c009402d81260102013c0930286492c21686608047002400280931d820444175827b004601aa00ac01b05921854065400982220622002c00f012604448f08005001203dc32780b7005601d47ab84468013009c00d8237001e08fc0498111003e077c27a800f23c23d2c8de81790036091404981430222002400087d71eae005403a8ebd20720ae40188107006e12f41668034804f0014007823f022205340948027027607a427a4027801e001408890cd1eae01d48f080fe800b006c11b823b001e478411f91bd02f204443248645000a053401380e5016e03347e54027829a003c7a591bd0126044427a87d7087a451a002c00f23c204440b08027024e0024002402782c2044400791e11e96024c27a8257004e02a46ff842b0222024c0a1802d0a36122c09182c301963462016c0551891009e015807507be3d5c2214023803e0242010c3ed0121006e07580210016006c08d8170804300844cc801f0045008601080271326267c19f852b23523a844d280591321009e16d83670eae1fc4011812721ae0672011c111012213d4042808301aa339a010c01b001e0444010819d024e02444b2896112e20cfc042803912ee020c08e8ce68043006c00789610ba205d4010401b81d6037c088802d003635046ed80d108a6033c6f88165004e0b842948673000e494c011401b805a006c06f81110c9e00cc0938091021a036c8318199007e009a019c01b0276053c27a402d80b2095200dc11101ee193c00d800a804729ac234820c8037044407b8649022203dc0b8811d029a025c288850f022e04a40d08255207e086c10780bd005a1a6c15b82ab003626944b0802312f1009e4c48a4d148e07248d44013802638cc0a28e40802703740a48e36801b26642e98978800b010c00285dd038a00340138ce70296334c2ee81c509ea131467b8f151d7a004a013c17301ce39747c08e8f0d464574746400d800a17740e2804300021754013817301ce39746238e8f001a0982013c5dd038a17540008ce7166e33dc0a58cd3001a004e3518cf4801b15c42be91250cfe13d41c7808d035210ac82f4005800a020c6734005808600046b68083188e3a140028fa11ac603040068e73004e3a3c009857d0b9a00f43e98e2480270034008814d01c6004c26d40278002311c060800d1ce6169c80785c90022053407184bd0572418c744818f1a42093c6c282051e0e26e44d986731d1900160218d6d004e172c787928d1f020a5471284a11d1e354c151800b008a00cc39a80cf000901160db80070aea17a2021c111021602940218045008e3a1409f8cf2808f03ec06b8ce6808b042c0528043015633aa021d28d029a026c03280e0801b3c6c0069256802b01a400a401181d60042020c1110165005e089805904fd004e94281fe800f001c00b8013022203fa00bc0410206001c04c8017002604da020c01f007b005c003801301b500de0908263023e113c0878cec8063032c1748050805f033c04a4017802e13d40a681110359005e08883f70079001e03281b7006e00bc04881f5002e3f7c003804502b900be0db802f0122005c01b801300ca07d40ad804101d6095430d80311fc218f4047826f016500c60db8037002e02440188fdf01d6095430d801300860274323804900da4062021c1b7006e005c04880311fbe03ac12a861b0026011c1fc808902da40fc024404181e60672018c037006200f62f185e5015d00be01781b7024e0242017c14d036e00dc0c64017836e00dc0328091000e005c0b58017036e024401b8065005e0ffc0ac402f836e01a48d982370086006a00bc1b723c203ac0db8091002e0ffc0fa815b008600dc009819d005e010480c8faf007a18f403f861501961a6c025814500e500f60ce803d0caa08f409982c30196012c02781571af5013e257805b08a2353a025c68d1c7100f601e86370bb601fc30a869a805f06dc048801707f200dc0cb8185036e00dc04883f902ed005e0db8037002e00c403286450261005e0db81f502b6010c0488037002610040848faf0096090c81c802f0402005a025c013008606dc0fa815b006e024420081091f5e0e240ce802f22ce40dc0b64043836e024401b80130086012c122864f0c7a100408490391f5e1edc024404b836e00dc07b804381d606dc1748043048a069c2b881b701220fe41ff8037002641f4318804f0c9206140258152809f06dc04883f907fe00dc009844500970a34024d1ad1a6e1144447404385d60ba412d83550122049c1fc8037007a1a5c2b68444806f040c048403187f60242017c0f9005e071c0e08dfd1ade37ea017c02f009e06e471384a71c4100be7068e0b094e35ca009c0130062040c01783e107d60732017c013006200bc1c480370bb2010a01bc065006e103c0b34043836e00bc05f804b035500be01880130096191c93181ab02a6040c1f6817e802706dc03780310026021c031804b020606dc12a807100320e24216843d0086) (ReplayFast.packedGroup 4 0x6400d81110012001c09d80230c9218f401381ab207201da013c2371e160072011c0050026044492483f90269001e0058021002603c40ce8009000e15f417582e904b6006c1aa8019022205fc0b8851900be008c0a0808f206a02da011c013001603c4003857d003204447f6851905d2039415a91ad1a6e06ac229845107c618f46e440218026046c0a7401d8aee06fc06c40198c9e005608880f7003e004e00980910222005405b801902c605c40a6812c802b0314009c091022213d40a6801301fa036c0d680e0802713d40a6801b098e163c048811100263c5478d8571021a0e5400e804d18ed004e00280130122044494081e08027091400d400f8222036c04080fc801b006c1aa8f0b001a095c056807f03150036785801b06aa061c7b385d502a10016002800a801325e44cc822313210016009811101ee002400a807b00420534002801b048a003c31e807f0046003403c8139036a015c1aa81da801b003400d82c91ece032a011c1110c9204a4045807b0a1a017c0d540158042004c004814d00360914088850d00be0014051800f016e02440fa815b039e00a404480f70c7a01fc00a8049001900860628013801205340194009800a050c00d81110012008c016864f0c7a009c00980210062049c26384c50976000477082b905d2))) (q (q (ReplayFast.packedGroup 3 0x2c4f389e106860c6c8b685290fc61fbc3f886fb1262462404f898100a642944de400d81d647dc00389f3001627b484787f51d66427c918815f12d500261278004800f000c088808d023a02ca001c0eb000e033c00140078006002434981ef000705340ce811b0d1a00340018013000e005c0124013800a05347f0824905c1001e08d800701be07cc0d78d3a801b002c0bc814d033a046c0e84009829a099a003c249000b03ac00a8013000e002400280210032004c088829d001a007c05b4009800a008408891e10012006c006801d8c7a007200dc03b0013004c003c14d029d001600d824500260014010800b01e2) (ReplayFast.packedGroup 2 0x2c00180090022449c08880650166000400e80d3237a003a000c065224e12ec26284c7000604440008007000a3c3c04182c3177a0b7c28d86830056375c0178d328023001c04b813d09ea000c0888011014205c46e2928d02fa019a004c00900260034003896913ce27848e289aa8027000c1ae800d000e)) (q (ReplayFast.packedGroup 1 0x449c1248118800f001c00080eb12d627cc00689db000a00244f680c30ce632e44d64009822a0a9434181d91ab50006001814f000600040b8800a8003) (ReplayFast.packedGroup 0 0xc08880070126028400080eb001a00144ed814f09ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24864 : (runProg 6 (evenMask 217) (s24864,get4 s24864 0) p24864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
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
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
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
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h39 h60 h63 h64 h72 h76 h80 h88 h103 h106 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s24864 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4051 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1102,(R (R Z5027 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1865,(R Z6448 u64 64),Z1865,Z1865⟩,⟨(R Z2756 u56 56),(R Z7500 u64 64),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u8 Z147 8),Z4211,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1347,Z5330,Z1347,Z1347⟩,⟨(R u45 Z2089 45),(R (R Z6749 u16 16) u80 80),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z2994 u124 124),Z7803,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z455,Z4472,Z455,Z455⟩,⟨(R u93 Z1489 93),(R Z5736 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2313 109),(R (R Z6933 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨Z894,(R (R Z4925 u12 12) u76 76),Z894,Z894⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6180,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2514 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4086 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1140,Z5102,Z1140,Z1140⟩,⟨Z1943,Z6552,Z1943,Z1943⟩,⟨Z2780,Z7599,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z233 65),Z4262,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1378,(R Z5401 u106 106),Z1378,Z1378⟩,⟨Z2189,(R (R Z6791 u16 16) u80 80),Z2189,Z2189⟩,(R Z3051 u127 127)⟩,⟨⟨(R Z535 u12 12),Z4536,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1507 29),Z5980,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R Z7015 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨Z962,(R (R Z4946 u12 12) u76 76),Z962,Z962⟩,⟨Z1800,Z6260,Z1800,Z1800⟩,⟨(R u49 Z2531 49),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4122,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1200,(R Z5176 u106 106),Z1200,Z1200⟩,⟨Z1971,Z6616,Z1971,Z1971⟩,⟨(R u120 Z2877 120),Z7708,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R Z295 u72 72),Z4332,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1409,Z5510,Z1409,Z1409⟩,⟨Z2220,Z6831,Z2220,Z2220⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4599,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2409 109),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3530⟩,⟨⟨Z998,(R (R Z4970 u12 12) u76 76),Z998,Z998⟩,⟨Z1826,(R (R Z6321 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2588 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4163 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1299 93),Z5237,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R u39 Z2003 39) u47 47),Z6676,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u113 Z2927 113),Z7750,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4387,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1444,(R Z5610 u106 106),Z1444,Z1444⟩,⟨Z2244,Z6857,Z2244,Z2244⟩,(R u120 Z3304 120)⟩,⟨⟨Z722,(R (R Z4905 u12 12) u76 76),Z722,Z722⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z6100 u64 64),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2482,Z7245,Z2482,Z2482⟩,Z3619⟩,⟨⟨(R u88 Z1028 88),(R (R (R Z4995 u12 12) u76 76) u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,⟨(R Z2651 u56 56),(R (R Z7471 u16 16) u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4056 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1117 u24 24),(R (R Z5042 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1869,Z6508,Z1869,Z1869⟩,⟨(R u120 Z2763 120),(R Z7521 u64 64),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4218,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1353,Z5347,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z6770,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7811 u64 64),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z4496,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u93 Z1494 93),Z5759,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),(R (R Z6938 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3399⟩,⟨⟨Z908,(R (R (R Z4930 u12 12) u76 76) u106 106),Z908,Z908⟩,⟨Z1750,Z6208,Z1750,Z1750⟩,⟨(R u113 Z2518 113),(R (R Z7405 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4095 u12 12) u76 76) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,Z5113,Z1167,Z1167⟩,⟨Z1951,(R Z6568 u64 64),Z1951,Z1951⟩,⟨(R u63 Z2802 63),Z7621,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u8 Z261 8),Z4276,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1389,Z5421,Z1389,Z1389⟩,⟨Z2199,Z6797,Z2199,Z2199⟩,(R u60 Z3060 60)⟩,⟨⟨Z551,Z4556,Z551,Z551⟩,⟨(R u93 Z1527 93),Z6000,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),(R (R Z7068 u16 16) u80 80),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3488⟩,⟨⟨Z981,(R (R Z4953 u12 12) u76 76),Z981,Z981⟩,⟨(R Z1813 u103 103),Z6288,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7438 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4131,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u120 (R u88 Z1234 88) 120),Z5198,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1975,(R Z6628 u64 64),Z1975,Z1975⟩,⟨(R u120 (R u88 Z2881 88) 120),(R Z7722 u64 64),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4343 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1413,(R Z5535 u106 106),Z1413,Z1413⟩,⟨Z2225,Z6839,Z2225,Z2225⟩,Z3195⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4651 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1567 29),Z6064,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2456 u47 47) u64 64),Z7119,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3543⟩,⟨⟨Z1005,(R (R Z4977 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1830,(R (R Z6332 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4170,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1321,Z5253,Z1321,Z1321⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6696,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨Z2942,(R Z7767 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u8 Z360 8),Z4414,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5645,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u60 Z2254 60),Z6863,(R u60 Z2254 60),(R u60 Z2254 60)⟩,(R (R Z3313 u124 124) u127 127)⟩,⟨⟨(R Z772 u80 80),(R (R Z4909 u12 12) u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6128,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R Z2486 u80 80),(R (R Z7300 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3635⟩,⟨⟨(R u88 Z1033 88),(R (R Z5002 u12 12) u76 76),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1851,Z6388,Z1851,Z1851⟩,⟨(R Z2678 u124 124),(R (R Z7477 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4074 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1125 88),Z5062,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z1906 109),Z6524,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2771 120),Z7555,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4231,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1357,Z5368,Z1357,Z1357⟩,⟨Z2151,(R (R Z6780 u16 16) u80 80),Z2151,Z2151⟩,⟨(R u63 Z3012 63),(R Z7822 u64 64),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4518,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1498 93),(R Z5845 u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3424⟩,⟨⟨Z932,(R (R Z4937 u12 12) u76 76),Z932,Z932⟩,⟨(R Z1760 u106 106),Z6224,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2523 49),(R (R Z7412 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4099 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1177 88),Z5136,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1961,Z6584,Z1961,Z1961⟩,⟨(R u120 Z2820 120),(R Z7696 u64 64),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z281,Z4294,Z281,Z281⟩,⟨Z1393,Z5459,Z1393,Z1393⟩,⟨(R Z2210 u47 47),Z6807,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u60 Z3067 60)⟩,⟨⟨Z557,Z4568,Z557,Z557⟩,⟨(R u93 Z1532 93),Z6016,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2339 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨Z985,(R (R Z4957 u12 12) u76 76),Z985,Z985⟩,⟨Z1818,(R (R Z6308 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2556 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4143,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5212,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u39 Z1984 39),Z6644,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7734,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4363,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨(R u60 Z1420 60),(R Z5567 u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2235,Z6846,Z2235,Z2235⟩,Z3208⟩,⟨⟨(R Z695 u16 16),(R Z4666 u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z6074,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),Z7130,(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3589⟩,⟨⟨Z1017,(R (R Z4982 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1834,(R (R Z6341 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4190,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1330,Z5268,Z1330,Z1330⟩,⟨(R u8 Z2043 8),(R Z6712 u64 64),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2956,Z7773,Z2956,Z2956⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z4430,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u29 Z1474 29),Z5661,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6872,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,Z3323⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z6148,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),Z7309,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3644⟩,⟨⟨(R u29 Z1044 29),(R (R Z5007 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1855,Z6412,Z1855,Z1855⟩,⟨(R u113 Z2720 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4079 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1134 88),Z5083,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,Z6538,Z1936,Z1936⟩,⟨(R u120 Z2775 120),Z7581,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4248,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1362,Z5380,Z1362,Z1362⟩,⟨Z2158,(R (R Z6785 u16 16) u80 80),Z2158,Z2158⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7842 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4527 u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1503 29),Z5964,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2326 109),(R Z6991 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3454⟩,⟨⟨Z941,(R (R Z4941 u12 12) u76 76),Z941,Z941⟩,⟨Z1765,(R (R Z6234 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z7417 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4104 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1181 88),Z5155,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1967,(R Z6600 u64 64),Z1967,Z1967⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7703,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z291,Z4318,Z291,Z291⟩,⟨Z1404,Z5471,Z1404,Z1404⟩,⟨(R Z2215 u47 47),Z6812,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z561 u76 76),Z4584,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1536 93),(R Z6028 u64 64),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3506⟩,⟨⟨Z991,(R (R Z4964 u12 12) u76 76),Z991,Z991⟩,⟨Z1822,(R (R Z6314 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2576 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4152,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1261 29),(R Z5228 u106 106),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u39 Z1996 39),Z6660,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u49 Z2895 49),Z7742,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z347 u72 72),Z4378,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u60 Z1428 60),Z5599,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2240,Z6850,Z2240,Z2240⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z718 u80 80),Z4687,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1593 93),Z6088,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2472,(R (R Z7192 u16 16) u80 80),Z2472,Z2472⟩,Z3615⟩,⟨⟨(R u88 Z1022 88),(R (R Z4989 u12 12) u76 76),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1838,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R (R Z7466 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4199,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1342,(R Z5293 u106 106),Z1342,Z1342⟩,⟨(R u120 Z2068 120),Z6734,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2965,Z7784,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4452,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1485 93),Z5700,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2298 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3337⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4921 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6160,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2510 113),Z7326,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3652⟩,⟨⟨(R u93 Z1083 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨Z2744,Z7490,Z2744,Z2744⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4052 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1113,(R (R (R Z5036 u12 12) u76 76) u106 106),Z1113,Z1113⟩,⟨Z1866,Z6496,Z1866,Z1866⟩,⟨(R Z2757 u56 56),Z7513,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z148 8),Z4212,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1348,Z5342,Z1348,Z1348⟩,⟨Z2107,(R Z6763 u64 64),Z2107,Z2107⟩,⟨(R (R Z2995 u106 106) u124 124),Z7805,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨Z459,Z4490,Z459,Z459⟩,⟨(R u93 Z1490 93),Z5745,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2314 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3393⟩,⟨⟨Z901,(R (R Z4926 u12 12) u76 76),Z901,Z901⟩,⟨Z1733,Z6184,Z1733,Z1733⟩,⟨(R u113 Z2515 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4087 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1146,Z5103,Z1146,Z1146⟩,⟨Z1945,Z6556,Z1945,Z1945⟩,⟨Z2785,Z7606,Z2785,Z2785⟩⟩,⟨⟨Z244,Z4266,Z244,Z244⟩,⟨Z1380,Z5410,Z1380,Z1380⟩,⟨Z2191,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2191,Z2191⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z536 u12 12),Z4546,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1508 29),Z5988,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R Z7030 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨Z967,(R (R Z4947 u12 12) u76 76),Z967,Z967⟩,⟨Z1801,Z6272,Z1801,Z1801⟩,⟨(R u49 Z2532 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1229 88),Z5178,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1972,Z6620,Z1972,Z1972⟩,⟨(R u120 Z2878 120),Z7710,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z296 u72 72),Z4334,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1410,Z5516,Z1410,Z1410⟩,⟨Z2222,Z6833,Z2222,Z2222⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4615,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6052,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2412 109),Z7082,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩,⟨⟨Z999,(R (R (R Z4972 u12 12) u76 76) u106 106),Z999,Z999⟩,⟨Z1827,(R (R Z6322 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4164 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1304,(R Z5240 u106 106),Z1304,Z1304⟩,⟨Z2030,Z6680,Z2030,Z2030⟩,⟨(R u113 Z2928 113),(R Z7753 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4395 u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R Z1461 u124 124),Z5612,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u60 Z2245 60),Z6858,(R u60 Z2245 60),(R u60 Z2245 60)⟩,(R u120 Z3305 120)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z4906 u12 12) u76 76),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6110 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2483 u80 80),(R Z7271 u64 64),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3620⟩,⟨⟨Z1029,(R (R Z4996 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1848,Z6368,Z1848,Z1848⟩,⟨(R u120 Z2660 120),(R (R Z7472 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4062 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1119 u24 24),(R (R Z5045 u12 12) u76 76),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1870,Z6512,Z1870,Z1870⟩,⟨(R u120 Z2764 120),Z7533,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4219,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1354,Z5350,Z1354,Z1354⟩,⟨(R Z2133 u106 106),Z6772,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2999,(R Z7814 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z483 u12 12),Z4506,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5772 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3413⟩,⟨⟨Z920,(R (R Z4931 u12 12) u76 76),Z920,Z920⟩,⟨Z1751,Z6212,Z1751,Z1751⟩,⟨(R u113 Z2519 113),(R (R Z7408 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3704⟩⟩,⟨⟨⟨Z35,(R (R (R Z4096 u12 12) u76 76) u106 106),Z35,Z35⟩,⟨(R Z1172 u24 24),Z5117,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1956,Z6572,Z1956,Z1956⟩,⟨(R u63 (R u39 Z2804 39) 63),(R Z7622 u64 64),(R u63 (R u39 Z2804 39) 63),(R u63 (R u39 Z2804 39) 63)⟩⟩,⟨⟨(R u8 Z262 8),Z4278,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨Z2203,Z6799,Z2203,Z2203⟩,(R u60 Z3061 60)⟩,⟨⟨Z554,(R Z4563 u106 106),Z554,Z554⟩,⟨(R u93 Z1529 93),Z6004,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2336 45),(R (R Z7069 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3489⟩,⟨⟨Z982,(R (R Z4954 u12 12) u76 76),Z982,Z982⟩,⟨(R Z1814 u103 103),(R (R Z6296 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4132,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5203,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1976,Z6632,Z1976,Z1976⟩,⟨(R u120 (R u88 Z2882 88) 120),(R Z7731 u64 64),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z300,(R Z4344 u106 106),Z300,Z300⟩,⟨Z1414,Z5537,Z1414,Z1414⟩,⟨Z2230,Z6840,Z2230,Z2230⟩,Z3205⟩,⟨⟨Z671,(R Z4652 u106 106),Z671,Z671⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6068,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2457 u16 16) u47 47),Z7120,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3564⟩,⟨⟨Z1009,(R (R Z4979 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1831,(R (R Z6336 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4171,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨(R u39 Z2035 39),(R Z6700 u64 64),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2946,Z7769,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z366 8),Z4415,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5653,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u60 Z2256 60),(R Z6868 u64 64),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3318⟩,⟨⟨(R Z773 u80 80),(R (R Z4910 u12 12) u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1637 88),Z6132,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R Z2487 u80 80),(R (R Z7305 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3637⟩,⟨⟨(R u88 Z1034 88),(R (R Z5003 u12 12) u76 76),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1852,Z6392,Z1852,Z1852⟩,⟨(R u49 Z2682 49),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4075 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1127,(R Z5066 u106 106),Z1127,Z1127⟩,⟨Z1924,Z6528,Z1924,Z1924⟩,⟨(R u120 Z2772 120),(R Z7556 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4234,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1358,Z5373,Z1358,Z1358⟩,⟨Z2152,(R (R Z6782 u16 16) u80 80),Z2152,Z2152⟩,⟨(R u63 Z3018 63),(R Z7831 u64 64),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4519,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1499 93),Z5874,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3427⟩,⟨⟨Z933,(R (R Z4938 u12 12) u76 76),Z933,Z933⟩,⟨Z1761,Z6228,Z1761,Z1761⟩,⟨(R u49 Z2524 49),(R (R Z7414 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4100 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1178 88),(R Z5141 u106 106),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,⟨(R (R Z2839 u103 103) u127 127),Z7697,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z282,Z4306,Z282,Z282⟩,⟨Z1394,Z5464,Z1394,Z1394⟩,⟨(R Z2211 u47 47),Z6809,(R Z2211 u47 47),(R Z2211 u47 47)⟩,(R u60 Z3068 60)⟩,⟨⟨Z558,Z4572,Z558,Z558⟩,⟨(R u93 Z1533 93),Z6020,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),(R (R Z7074 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3500⟩,⟨⟨Z986,(R (R (R Z4959 u12 12) u76 76) u106 106),Z986,Z986⟩,⟨Z1819,(R (R Z6310 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2557 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4146,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),Z5217,(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u39 Z1987 39),Z6648,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7735,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4364,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u60 Z1422 60),Z5579,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2237,(R Z6847 u64 64),Z2237,Z2237⟩,Z3209⟩,⟨⟨Z696,(R Z4667 u106 106),Z696,Z696⟩,⟨(R u93 Z1582 93),Z6076,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2466,(R Z7151 u64 64),Z2466,Z2466⟩,Z3591⟩,⟨⟨Z1018,(R (R (R Z4984 u12 12) u76 76) u106 106),Z1018,Z1018⟩,⟨Z1835,(R (R Z6342 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4194,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1333,Z5272,Z1333,Z1333⟩,⟨(R u8 Z2045 8),(R (R Z6716 u16 16) u80 80),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z2958 60),(R Z7775 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4442 u106 106),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1475 29),Z5666,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6873 u64 64),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3331⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4915 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6152,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z7314,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3647⟩,⟨⟨(R u93 Z1070 93),(R (R Z5010 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1856,Z6416,Z1856,Z1856⟩,⟨Z2731,(R (R Z7486 u16 16) u80 80),Z2731,Z2731⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4080 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1135 88),Z5092,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z6540,Z1937,Z1937⟩,⟨(R u120 Z2776 120),Z7582,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4254,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1368,(R Z5383 u106 106),Z1368,Z1368⟩,⟨Z2159,(R (R Z6786 u16 16) u80 80),Z2159,Z2159⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7852 u64 64),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4531,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1504 29),Z5968,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2328 109),(R Z7000 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3455⟩,⟨⟨Z958,(R (R Z4942 u12 12) u76 76),Z958,Z958⟩,⟨(R u39 Z1770 39),(R (R Z6236 u16 16) u80 80),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2528 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4114 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1182 88),(R Z5158 u106 106),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1968,Z6604,Z1968,Z1968⟩,⟨(R u120 Z2874 120),(R Z7704 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z292,Z4322,Z292,Z292⟩,⟨Z1406,Z5475,Z1406,Z1406⟩,⟨Z2217,(R Z6817 u64 64),Z2217,Z2217⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z562 u76 76),(R Z4593 u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z6032,Z1553,Z1553⟩,⟨(R u109 Z2364 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3512⟩,⟨⟨Z992,(R (R Z4966 u12 12) u76 76),Z992,Z992⟩,⟨Z1823,(R (R Z6316 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2578 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4154,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1281 93),Z5229,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u39 Z1998 39) u47 47),Z6664,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u49 Z2908 49),Z7743,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4379,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u60 Z1431 60),(R Z5601 u106 106),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2241,Z6853,Z2241,Z2241⟩,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z719 u80 80),Z4688,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1604 u127 127),Z6092,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2473,(R (R Z7199 u16 16) u80 80),Z2473,Z2473⟩,Z3616⟩,⟨⟨Z1023,(R (R Z4991 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1839,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1839,Z1839⟩,⟨Z2626,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2626,Z2626⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4202,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1343,(R Z5296 u106 106),Z1343,Z1343⟩,⟨(R u120 Z2070 120),Z6735,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2979,(R Z7786 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4462,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1486 93),Z5712,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2299 45),Z6890,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4922 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6164,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2511 113),Z7345,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3671⟩,⟨⟨Z1091,(R (R (R Z5022 u12 12) u76 76) u106 106),Z1091,Z1091⟩,⟨Z1860,Z6436,Z1860,Z1860⟩,⟨Z2753,Z7492,Z2753,Z2753⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4054 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1114,(R (R (R Z5037 u12 12) u76 76) u106 106),Z1114,Z1114⟩,⟨Z1867,Z6500,Z1867,Z1867⟩,⟨(R Z2758 u56 56),Z7515,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u8 Z160 8),Z4215,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1349,Z5343,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z6766,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z2996 u106 106) u124 124),(R Z7807 u64 64),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z466,Z4492,Z466,Z466⟩,⟨(R u93 Z1492 93),(R Z5754 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3395⟩,⟨⟨Z906,(R (R Z4927 u12 12) u76 76),Z906,Z906⟩,⟨Z1735,Z6192,Z1735,Z1735⟩,⟨(R u113 Z2516 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4088 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5104,Z1148,Z1148⟩,⟨Z1946,Z6560,Z1946,Z1946⟩,⟨Z2787,(R Z7611 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z247,Z4270,Z247,Z247⟩,⟨Z1383,Z5418,Z1383,Z1383⟩,⟨Z2197,Z6793,Z2197,Z2197⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z537 u12 12),Z4547,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1509 29),Z5992,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),(R (R Z7053 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3464⟩,⟨⟨Z979,(R (R Z4950 u12 12) u76 76),Z979,Z979⟩,⟨Z1811,Z6280,Z1811,Z1811⟩,⟨(R u113 Z2549 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5194,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1973,Z6624,Z1973,Z1973⟩,⟨(R u120 (R u88 Z2879 88) 120),(R Z7711 u64 64),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨(R Z297 u72 72),Z4336,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1411,Z5521,Z1411,Z1411⟩,⟨Z2223,Z6837,Z2223,Z2223⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4616,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1564 29),Z6060,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z7089,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3538⟩,⟨⟨Z1003,(R (R Z4973 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1828,(R (R Z6324 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4167,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1307,Z5242,Z1307,Z1307⟩,⟨(R u39 Z2031 39),(R Z6688 u64 64),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u113 Z2933 113),(R Z7758 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4399,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5615,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u60 Z2248 60),Z6860,(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3306⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z4907 u12 12) u76 76),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z6112 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R Z2484 u80 80),(R (R Z7294 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3632⟩,⟨⟨Z1031,(R (R Z4997 u12 12) u76 76),Z1031,Z1031⟩,⟨Z1849,Z6380,Z1849,Z1849⟩,⟨(R u120 Z2666 120),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4070 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1122 88),(R (R Z5049 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6516,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2768,Z7546,Z2768,Z2768⟩⟩,⟨⟨(R Z190 u72 72),(R Z4227 u106 106),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1355,Z5353,Z1355,Z1355⟩,⟨Z2145,Z6773,Z2145,Z2145⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z7816 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z491,Z4515,Z491,Z491⟩,⟨(R u93 Z1496 93),(R Z5800 u106 106),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z6942 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3417⟩,⟨⟨Z930,(R (R Z4932 u12 12) u76 76),Z930,Z930⟩,⟨Z1757,Z6216,Z1757,Z1757⟩,⟨(R u113 Z2521 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4097 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1173 u24 24),Z5122,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,⟨(R u63 (R u39 Z2807 39) 63),Z7689,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R u8 Z263 8),Z4280,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1391,Z5433,Z1391,Z1391⟩,⟨Z2205,Z6800,Z2205,Z2205⟩,(R u60 Z3062 60)⟩,⟨⟨Z555,(R Z4564 u106 106),Z555,Z555⟩,⟨(R u93 Z1530 93),Z6008,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2337 45),(R (R Z7071 u16 16) u80 80),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3491⟩,⟨⟨Z983,(R (R Z4955 u12 12) u76 76),Z983,Z983⟩,⟨Z1815,(R (R Z6300 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2554 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1238 88),Z5206,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u39 Z1978 39),Z6636,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 Z2883 120),(R Z7732 u64 64),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u8 Z308 8),Z4350,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u60 Z1417 60),Z5542,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2231,Z6841,Z2231,Z2231⟩,Z3206⟩,⟨⟨(R Z693 u16 16),(R Z4654 u106 106),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6070,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z7124,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3566⟩,⟨⟨(R Z1015 u24 24),(R (R Z4980 u12 12) u76 76),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1832,(R (R Z6338 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4183,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1323,(R Z5261 u106 106),Z1323,Z1323⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6704,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z2947 60),Z7770,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z4422,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨(R u29 Z1468 29),Z5654,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u60 Z2259 60),Z6870,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3319⟩,⟨⟨(R Z774 u80 80),(R (R Z4911 u12 12) u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u88 Z1643 88),Z6136,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2491 49),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3639⟩,⟨⟨Z1039,(R (R (R Z5005 u12 12) u76 76) u106 106),Z1039,Z1039⟩,⟨Z1853,Z6396,Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4076 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1132 88),Z5068,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1925,(R Z6532 u64 64),Z1925,Z1925⟩,⟨(R u120 Z2773 120),Z7579,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z194,Z4246,Z194,Z194⟩,⟨Z1359,(R Z5375 u106 106),Z1359,Z1359⟩,⟨Z2156,(R (R Z6783 u16 16) u80 80),Z2156,Z2156⟩,⟨Z3045,(R Z7832 u64 64),Z3045,Z3045⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4520,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1501 29),Z5956,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),Z6963,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3451⟩,⟨⟨Z934,(R (R Z4939 u12 12) u76 76),Z934,Z934⟩,⟨(R Z1762 u106 106),(R Z6232 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2525 49),(R (R Z7415 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4102 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1179 88),Z5143,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1963,Z6592,Z1963,Z1963⟩,⟨(R u120 Z2867 120),Z7699,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z283,Z4308,Z283,Z283⟩,⟨Z1395,Z5467,Z1395,Z1395⟩,⟨(R Z2212 u47 47),Z6810,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u60 Z3072 60)⟩,⟨⟨(R Z559 u76 76),Z4582,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1534 93),Z6024,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3503⟩,⟨⟨Z988,(R (R Z4960 u12 12) u76 76),Z988,Z988⟩,⟨Z1820,(R (R Z6312 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2558 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3762⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5224,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u39 Z1989 39),(R Z6652 u64 64),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u120 Z2887 120),(R Z7740 u64 64),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z340,Z4370,Z340,Z340⟩,⟨Z1424,Z5587,Z1424,Z1424⟩,⟨Z2238,Z6848,Z2238,Z2238⟩,(R u63 Z3229 63)⟩,⟨⟨Z714,(R Z4668 u106 106),Z714,Z714⟩,⟨(R u93 Z1590 93),Z6080,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2467,(R (R Z7188 u16 16) u80 80),Z2467,Z2467⟩,Z3613⟩,⟨⟨(R u88 Z1020 88),(R (R Z4985 u12 12) u76 76),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1836,(R (R Z6344 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2615 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4195,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1335,Z5275,Z1335,Z1335⟩,⟨(R u8 Z2048 8),Z6720,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u60 Z2959 60),Z7776,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4446,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5688 u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6882 u64 64),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4916 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6154,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2508 113),Z7321,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3649⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5014 u12 12) u76 76) u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1857,Z6424,Z1857,Z1857⟩,⟨Z2734,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2734,Z2734⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4083 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1137 88),Z5096,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z6544,Z1940,Z1940⟩,⟨Z2777,(R Z7587 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z227 65),Z4256,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1369,Z5388,Z1369,Z1369⟩,⟨Z2160,(R (R Z6787 u16 16) u80 80),Z2160,Z2160⟩,(R Z3049 u124 124)⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R u29 Z1505 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2329,Z7010,Z2329,Z2329⟩,Z3456⟩,⟨⟨Z959,(R (R Z4943 u12 12) u76 76),Z959,Z959⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,⟨(R u49 Z2529 49),(R (R Z7420 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4115 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1183 88),Z5159,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,Z6608,Z1969,Z1969⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7706,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z293,Z4326,Z293,Z293⟩,⟨Z1407,Z5476,Z1407,Z1407⟩,⟨Z2218,Z6829,Z2218,Z2218⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z563 u76 76),(R Z4595 u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1554 29),Z6036,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2365 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3527⟩,⟨⟨Z993,(R (R Z4967 u12 12) u76 76),Z993,Z993⟩,⟨Z1824,(R (R Z6318 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R (R Z7450 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4155,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1286 93),Z5230,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u39 Z1999 39) u47 47),Z6668,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R Z2916 u61 61),(R Z7747 u64 64),(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4383,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1440,Z5603,Z1440,Z1440⟩,⟨Z2242,(R Z6855 u64 64),Z2242,Z2242⟩,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨⟨(R Z720 u80 80),Z4702,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨Z2475,(R (R Z7200 u16 16) u80 80),Z2475,Z2475⟩,Z3617⟩,⟨⟨(R u88 Z1026 88),(R (R Z4992 u12 12) u76 76),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1845,Z6352,Z1845,Z1845⟩,⟨Z2628,(R (R Z7468 u16 16) u80 80),Z2628,Z2628⟩,Z3861⟩⟩,⟨⟨⟨Z139,Z4206,Z139,Z139⟩,⟨Z1344,Z5317,Z1344,Z1344⟩,⟨(R u120 Z2073 120),Z6737,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2990,Z7797,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4470,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1487 93),Z5720,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2306 45),(R (R Z6902 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3351⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4923 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6168 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2512 113),Z7347,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3672⟩,⟨⟨Z1095,(R (R Z5023 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1862,Z6440,Z1862,Z1862⟩,⟨Z2754,Z7494,Z2754,Z2754⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4055 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1116 u24 24),(R (R (R Z5040 u12 12) u76 76) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1868,Z6504,Z1868,Z1868⟩,⟨(R Z2760 u56 56),Z7516,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z165 u12 12),Z4216,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1351,(R Z5345 u106 106),Z1351,Z1351⟩,⟨(R u109 Z2122 109),Z6769,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u106 106),Z7809,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z478,Z4494,Z478,Z478⟩,⟨(R u93 Z1493 93),Z5756,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3397⟩,⟨⟨Z907,(R (R Z4928 u12 12) u76 76),Z907,Z907⟩,⟨Z1736,Z6204,Z1736,Z1736⟩,⟨(R u113 Z2517 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4094 u12 12) u76 76) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1161,(R Z5108 u106 106),Z1161,Z1161⟩,⟨Z1948,Z6564,Z1948,Z1948⟩,⟨(R u63 (R u39 Z2801 39) 63),Z7612,(R u63 (R u39 Z2801 39) 63),(R u63 (R u39 Z2801 39) 63)⟩⟩,⟨⟨Z255,Z4275,Z255,Z255⟩,⟨Z1388,Z5419,Z1388,Z1388⟩,⟨Z2198,Z6795,Z2198,Z2198⟩,(R u60 Z3056 60)⟩,⟨⟨Z550,Z4555,Z550,Z550⟩,⟨(R u29 Z1510 29),Z5996,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),Z7057,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3465⟩,⟨⟨Z980,(R (R Z4952 u12 12) u76 76),Z980,Z980⟩,⟨(R Z1812 u103 103),Z6284,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2551 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4130,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1232 88),Z5197,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1974,(R Z6626 u64 64),Z1974,Z1974⟩,⟨(R u120 Z2880 120),Z7712,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z298,(R Z4342 u106 106),Z298,Z298⟩,⟨Z1412,Z5533,Z1412,Z1412⟩,⟨Z2224,(R Z6838 u64 64),Z2224,Z2224⟩,(R Z3183 u61 61)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4650 u106 106),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6062,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨Z2435,Z7101,Z2435,Z2435⟩,Z3540⟩,⟨⟨Z1004,(R (R Z4974 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1829,(R (R Z6328 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4168,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1315,Z5245,Z1315,Z1315⟩,⟨(R u39 Z2032 39),Z6692,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2934 113),(R Z7762 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4402,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5633 u106 106),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u60 Z2250 60),(R Z6862 u64 64),(R u60 Z2250 60),(R u60 Z2250 60)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z771 u80 80),(R (R Z4908 u12 12) u76 76),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6120,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2485 u80 80),(R (R Z7298 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3633⟩,⟨⟨(R u88 Z1032 88),(R (R Z5000 u12 12) u76 76),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1850,Z6384,Z1850,Z1850⟩,⟨(R u120 Z2673 120),(R (R Z7476 u16 16) u80 80),(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4071 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1124 88),Z5059,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R u109 Z1905 109),Z6520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z7551 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z191 u76 76),(R Z4228 u106 106),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1356,Z5358,Z1356,Z1356⟩,⟨Z2150,(R (R Z6779 u16 16) u80 80),Z2150,Z2150⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7817 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z502,Z4516,Z502,Z502⟩,⟨(R u93 Z1497 93),(R Z5841 u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3422⟩,⟨⟨Z931,(R (R Z4935 u12 12) u76 76),Z931,Z931⟩,⟨(R Z1759 u106 106),Z6220,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2522,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2522,Z2522⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4098 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1175 88),Z5127,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1960,Z6580,Z1960,Z1960⟩,⟨(R u120 Z2817 120),Z7691,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z267,(R Z4288 u106 106),Z267,Z267⟩,⟨Z1392,Z5454,Z1392,Z1392⟩,⟨Z2209,(R Z6805 u64 64),Z2209,Z2209⟩,(R u60 Z3066 60)⟩,⟨⟨Z556,Z4567,Z556,Z556⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2338 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3495⟩,⟨⟨Z984,(R (R Z4956 u12 12) u76 76),Z984,Z984⟩,⟨(R Z1817 u103 103),(R (R Z6306 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2555 113),(R (R Z7441 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4142,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5208,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u39 Z1983 39),Z6640,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7733,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4362,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1418,Z5549,Z1418,Z1418⟩,⟨Z2234,Z6842,Z2234,Z2234⟩,Z3207⟩,⟨⟨(R Z694 u16 16),(R Z4656 u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),Z6072,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z7126,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,Z3574⟩,⟨⟨(R u88 Z1016 88),(R (R Z4981 u12 12) u76 76),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1833,(R (R Z6340 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4184,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨(R u39 (R u8 Z2039 8) 39),(R Z6708 u64 64),(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u60 Z2949 60),Z7771,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z4426,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R Z5656 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2273,Z6871,Z2273,Z2273⟩,Z3320⟩,⟨⟨Z776,(R (R Z4912 u12 12) u76 76),Z776,Z776⟩,⟨(R u88 Z1650 88),Z6140,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2505 49),Z7307,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3642⟩,⟨⟨Z1042,(R (R Z5006 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1854,Z6408,Z1854,Z1854⟩,⟨(R u113 Z2714 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4078 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1133 88),Z5071,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1930,Z6536,Z1930,Z1930⟩,⟨(R u120 Z2774 120),Z7580,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4247,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5377,Z1360,Z1360⟩,⟨Z2157,(R (R Z6784 u16 16) u80 80),Z2157,Z2157⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7841 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4526 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1502 29),Z5960,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2325 109),Z6984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3452⟩,⟨⟨Z936,(R (R Z4940 u12 12) u76 76),Z936,Z936⟩,⟨(R Z1763 u106 106),(R (R Z6233 u16 16) u80 80),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2526 49),(R (R Z7416 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4103 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1180 88),Z5148,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7701,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨Z290,Z4314,Z290,Z290⟩,⟨Z1401,Z5468,Z1401,Z1401⟩,⟨(R Z2214 u47 47),Z6811,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z560 u76 76),Z4583,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1535 93),(R Z6026 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3505⟩,⟨⟨Z989,(R (R Z4961 u12 12) u76 76),Z989,Z989⟩,⟨Z1821,(R (R Z6313 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2575,(R (R Z7445 u16 16) u80 80),Z2575,Z2575⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4151,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1255 29),Z5225,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1993 39),Z6656,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2893,Z7741,Z2893,Z2893⟩⟩,⟨⟨Z343,Z4374,Z343,Z343⟩,⟨(R u60 Z1426 60),Z5598,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2239,Z6849,Z2239,Z2239⟩,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,⟨⟨Z715,Z4686,Z715,Z715⟩,⟨(R u93 Z1591 93),Z6084,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2469,(R (R Z7191 u16 16) u80 80),Z2469,Z2469⟩,Z3614⟩,⟨⟨(R u88 Z1021 88),(R (R Z4986 u12 12) u76 76),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1837,(R (R (R Z6345 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z7465 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4198,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1336,(R Z5278 u106 106),Z1336,Z1336⟩,⟨Z2067,(R (R Z6733 u16 16) u80 80),Z2067,Z2067⟩,⟨(R u60 Z2962 60),(R Z7781 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4450,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1484 93),Z5693,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6883 u64 64),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,Z3335⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4919 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6156,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2509 113),Z7323,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3651⟩,⟨⟨(R u93 Z1082 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1858,Z6428,Z1858,Z1858⟩,⟨Z2743,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2743,Z2743⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4084 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1138,Z5097,Z1138,Z1138⟩,⟨Z1941,Z6548,Z1941,Z1941⟩,⟨Z2779,Z7589,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4258,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1370,(R Z5398 u106 106),Z1370,Z1370⟩,⟨Z2162,(R (R Z6790 u16 16) u80 80),Z2162,Z2162⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z531,Z4534,Z531,Z531⟩,⟨(R u29 Z1506 29),Z5976,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),Z7011,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3458⟩,⟨⟨Z960,(R (R (R Z4945 u12 12) u76 76) u106 106),Z960,Z960⟩,⟨Z1799,Z6252,Z1799,Z1799⟩,⟨(R u49 Z2530 49),(R (R Z7421 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4116 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1184 88),Z5160,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1970,Z6612,Z1970,Z1970⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7707,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨(R Z294 u72 72),Z4331,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1408,Z5494,Z1408,Z1408⟩,⟨Z2219,Z6830,Z2219,Z2219⟩,Z3158⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4596 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1555 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2381 u106 106),(R (R Z7080 u16 16) u80 80),(R Z2381 u106 106),(R Z2381 u106 106)⟩,Z3528⟩,⟨⟨Z997,(R (R Z4968 u12 12) u76 76),Z997,Z997⟩,⟨Z1825,(R (R Z6320 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2586 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4156,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1287 93),Z5233,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u39 Z2001 39) u47 47),(R Z6672 u64 64),(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2921 113),Z7748,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4386,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1441,Z5606,Z1441,Z1441⟩,⟨Z2243,Z6856,Z2243,Z2243⟩,(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩,⟨⟨(R Z721 u80 80),(R (R Z4904 u12 12) u76 76),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6098 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2478,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2478,Z2478⟩,Z3618⟩,⟨⟨(R u88 Z1027 88),(R (R Z4993 u12 12) u76 76),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1846,Z6360,Z1846,Z1846⟩,⟨(R u60 Z2648 60),(R (R Z7470 u16 16) u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3866⟩⟩,⟨⟨⟨Z141,Z4210,Z141,Z141⟩,⟨Z1345,Z5322,Z1345,Z1345⟩,⟨(R u45 Z2084 45),Z6742,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z7802 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4471,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1488 93),(R Z5733 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z6932 u16 16) u80 80),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4924 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6176 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3674⟩,⟨⟨Z1101,(R (R Z5024 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1864,Z6444,Z1864,Z1864⟩,⟨(R Z2755 u56 56),Z7495,(R Z2755 u56 56),(R Z2755 u56 56)⟩,(R (R Z4050 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24864 ok24864)
