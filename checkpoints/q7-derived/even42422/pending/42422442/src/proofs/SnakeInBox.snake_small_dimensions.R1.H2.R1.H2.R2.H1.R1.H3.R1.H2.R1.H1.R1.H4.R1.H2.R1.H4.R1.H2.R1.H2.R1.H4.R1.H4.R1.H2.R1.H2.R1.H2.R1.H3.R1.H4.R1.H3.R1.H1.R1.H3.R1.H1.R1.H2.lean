import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s22612 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900814494413422636) (lf 57349) (lf 57349)) (node (lf 15637717129) (lf 738675560569667598) (lf 15637717129) (lf 15637717129)) (node (lf 876619) (lf 9932570644) (lf 876619) (lf 876619)) (lf 13798732086115580952630)) (node (node (lf 9740205138888510980100) (lf 9371720687753653223440) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4362477615) (lf 16510050422) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248672326) (lf 108862791794726) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3162383)) (node (node (lf 10035389090457605734408) (lf 9371909845535072895004) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1405158271937331224) (lf 1071964473856475204) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 193520556818512) (lf 9076734924254977064998) (lf 193520556818512) (lf 193520556818512)) (lf 3359067)) (node (node (lf 31337759301641) (lf 9371909855430677545006) (lf 31337759301641) (lf 31337759301641)) (node (lf 1153027620231151792) (lf 15838806024) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 15503777959) (lf 954852740864573456))) (node (node (node (lf 1335443) (lf 954862087988478004) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 1130493676355878932) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730767) (lf 1153029266679037972) (lf 16040730767) (lf 16040730767)) (lf 2105591)) (node (node (lf 11476787339) (lf 9371648634557661675544) (lf 11476787339) (lf 11476787339)) (node (lf 864788446912544912) (lf 137999849816102) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430150809) (lf 13288128568) (lf 14430150809) (lf 14430150809)) (lf 3178789)) (node (node (lf 82814444134824463330082835) (lf 117659421818926) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564827) (lf 1044949473161969744) (lf 1564827) (lf 1564827)) (node (lf 1876163) (lf 1044942872669356088) (lf 1876163) (lf 1876163)) (lf 3342697)) (node (node (lf 10478020865789331144716) (lf 9371909859828724056118) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 6778691653) (lf 7674728314962298044424) (lf 6778691653) (lf 6778691653)) (lf 130307833233580) (lf 1008913529116033048))) (node (node (node (lf 13221568645) (lf 963880284506996808) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 137998776074262) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223377) (lf 135249997512726) (lf 6510223377) (lf 6510223377)) (lf 1720444884563640382)) (node (node (lf 6346382602072256233604) (lf 7084360455804573614104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 93091568025198314593337380) (lf 882802294390292528) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778267) (lf 134153707094086) (lf 778267) (lf 778267)) (lf 3424567)) (node (node (lf 99516339626131) (lf 109964048269376) (lf 99516339626131) (lf 99516339626131)) (node (lf 499765) (lf 17181925612) (lf 499765) (lf 499765)) (node (lf 7852564549) (lf 1153035866970128452) (lf 7852564549) (lf 7852564549)) (lf 3219847)) (node (node (lf 10773348923200854310916) (lf 10402988040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430036103) (lf 78074720927756) (lf 14430036103) (lf 14430036103)) (lf 7449944145) (lf 11544059948))) (node (node (node (lf 4765048839) (lf 7379400270195359711248) (lf 4765048839) (lf 4765048839)) (node (lf 131403519221927) (lf 2056248) (lf 131403519221927) (lf 131403519221927)) (node (lf 1531287650685304900) (lf 8560226081394077073430) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3195139)) (node (node (lf 11745222795) (lf 139648446742556) (lf 11745222795) (lf 11745222795)) (node (lf 65424633159703) (lf 108862053597240) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 17181818990) (lf 1663131) (lf 1663131)) (lf 3227975)) (node (node (lf 1237015) (lf 7379508371979579588652) (lf 1237015) (lf 1237015)) (node (lf 8523341871) (lf 9002677715489687502856) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 1071986469256413288) (lf 7986815079) (lf 7986815079)) (lf 734170311808974864)) (node (node (lf 88859811120685952352403462) (lf 140754333794312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 91268994875406) (lf 110514274869385) (lf 110514274869385)) (lf 2007157) (lf 13423370312)))) (node (node (node (node (lf 1106053) (lf 810743601377476654) (lf 1106053) (lf 1106053)) (node (lf 1044931881714614408) (lf 891797947900542990) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 5436383245) (lf 127553281785876) (lf 5436383245) (lf 5436383245)) (lf 17114783959)) (node (node (lf 9731907719) (lf 9371729694952907980816) (lf 9731907719) (lf 9731907719)) (node (lf 3288702993) (lf 747687708499165220) (lf 3288702993) (lf 3288702993)) (node (lf 14430134423) (lf 135251071254566) (lf 14430134423) (lf 14430134423)) (lf 3408145)) (node (node (lf 114908697059465) (lf 100067101294636) (lf 114908697059465) (lf 114908697059465)) (node (lf 499739) (lf 1130538759554515012) (lf 499739) (lf 499739)) (node (lf 23623114832) (lf 1062957276010676272) (lf 23623114832) (lf 23623114832)) (lf 3408225)) (node (node (lf 1261038683667202056) (lf 9371765743541136310324) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 140750441906352) (lf 1062939681140015112) (lf 140750441906352) (lf 140750441906352)) (lf 15638241481) (lf 734172511369134104))) (node (node (node (lf 872488965) (lf 864791194952532022) (lf 872488965) (lf 872488965)) (node (lf 11068316686594672508964) (lf 1130511268542185492) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 16040648847) (lf 1062963871201493012) (lf 16040648847) (lf 16040648847)) (lf 2007273)) (node (node (lf 24740957921293) (lf 100065759117336) (lf 24740957921293) (lf 24740957921293)) (node (lf 16308936883) (lf 1130512369261789222) (lf 16308936883) (lf 16308936883)) (node (lf 1761433) (lf 15972810808) (lf 1761433) (lf 1761433)) (lf 3326245)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 1130534362313244752) (lf 2056371) (lf 2056371)) (node (lf 1892547) (lf 936857579513495608) (lf 1892547) (lf 1892547)) (lf 3457393)) (node (node (lf 990878240020267148) (lf 8265096213702441074752) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 954873085387358340) (lf 7674737322161552801800) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449960495) (lf 774708756574732316))) (node (node (node (lf 11074183301) (lf 1008922877850550356) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 1130531059885998102) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510223377) (lf 792716001547780118) (lf 6510223377) (lf 6510223377)) (lf 141304358887615)) (node (node (lf 774704907278172292) (lf 8265006119719660945432) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 134702322458773) (lf 936845489918836784) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 15839395920) (lf 1810643) (lf 1810643)) (lf 3359035)) (node (node (lf 117108525703317) (lf 139650862661696) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953559221) (lf 140754334695542) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 8560226107782356140102) (lf 16443580645) (lf 16443580645)) (lf 3441021)) (node (node (lf 15369347237) (lf 1130494775062216712) (lf 15369347237) (lf 15369347237)) (node (lf 57729259987013) (lf 96766418878476) (lf 57729259987013) (lf 57729259987013)) (lf 202317522337840) (lf 13087653934))) (node (node (node (lf 13355786375) (lf 98965710602256) (lf 13355786375) (lf 13355786375)) (node (lf 131403384938639) (lf 13288128539) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 1153049058022850582) (lf 14295916693) (lf 14295916693)) (lf 3318163)) (node (node (lf 9346855575561) (lf 8264925057125391384604) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 138004279394360) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1153018272636338212) (lf 14832803997) (lf 14832803997)) (lf 3375437)) (node (node (lf 100615582834823) (lf 8265006130714777223212) (lf 100615582834823) (lf 100615582834823)) (node (lf 12819292335) (lf 7305586267904576503816) (lf 12819292335) (lf 12819292335)) (lf 7449927719) (lf 10939924496)) (node (node (lf 15503515783) (lf 792718755963994124) (lf 15503515783) (lf 15503515783)) (node (lf 13490512009) (lf 114358739402766) (lf 13490512009) (lf 13490512009)) (lf 13724904574675183108148) (lf 14362894422)))) (node (node (node (node (lf 1597573) (lf 900827139535339566) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1130531059349127182) (lf 1400875) (lf 1400875)) (node (lf 182523896823820) (lf 17181081620) (lf 182523896823820) (lf 182523896823820)) (lf 140204310421687)) (node (node (lf 13490004101) (lf 7822284257551779889168) (lf 13490004101) (lf 13490004101)) (node (lf 97318524526737) (lf 891802896575283236) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430036119) (lf 108863462883376) (lf 14430036119) (lf 14430036119)) (lf 3408153)) (node (node (lf 114910844559497) (lf 117659287601196) (lf 114910844559497) (lf 114910844559497)) (node (lf 11584834534455200006170) (lf 1044943975603830854) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 1062977067220271152) (lf 17248821469) (lf 17248821469)) (lf 3514795)) (node (node (lf 10268876937) (lf 9371846808334429126708) (lf 10268876937) (lf 10268876937)) (node (lf 614467) (lf 1153018270757289992) (lf 614467) (lf 614467)) (lf 15906726091) (lf 13087473688))) (node (node (node (lf 1409392645) (lf 900827140743299136) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292645) (lf 1044920335634071572) (lf 97318390292645) (lf 97318390292645)) (node (lf 1071978771065159822) (lf 96767089967126) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2056435)) (node (node (lf 80999653353768227677749252) (lf 117657945423896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8929043885775664726162) (lf 1130531060959739942) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1745097) (lf 114362363281476) (lf 1745097) (lf 1745097)) (lf 3309863)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150015983770) (lf 1130534363923857512) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1925283) (lf 129756331376696) (lf 1925283) (lf 1925283)) (lf 3162487)) (node (node (lf 303139) (lf 9371954901322555981888) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 8560226073697495678984) (lf 1630279) (lf 1630279)) (lf 17114718443) (lf 864780749122306076))) (node (node (node (lf 1006706695) (lf 1144037459110920259) (lf 1006706695) (lf 1006706695)) (node (lf 26941189349415) (lf 1130538756467507222) (lf 26941189349415) (lf 26941189349415)) (node (lf 123159329702032) (lf 891795194289520662) (lf 123159329702032) (lf 123159329702032)) (lf 9445881521099197104318)) (node (node (lf 1215997189231337482) (lf 95667980976156) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 1098977826827436180) (lf 129754183630875) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827027) (lf 17181573200) (lf 1827027) (lf 1827027)) (lf 3408193)) (node (node (lf 117108525670533) (lf 117661971955796) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 81372987424776) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 1062977068696666182) (lf 15906676933) (lf 15906676933)) (lf 3359103)) (node (node (lf 99517413499013) (lf 891797947497889800) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 114358605185036) (lf 57729259986953) (lf 57729259986953)) (lf 7986913395) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 116557896908816) (lf 11208417415) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 16846028880) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16443416773) (lf 107763145932836) (lf 16443416773) (lf 16443416773)) (lf 3482023)) (node (node (lf 44531361898505) (lf 9371756723147742019612) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107986125593821334) (lf 138005219033144) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523620447) (lf 1153018272770555942) (lf 8523620447) (lf 8523620447)) (lf 3490125)) (node (node (lf 819738705199775878) (lf 8265105209906579554348) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11806208975238779568176) (lf 1153003977105915912) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040927463) (lf 774698305241579536)) (node (node (lf 11879637157) (lf 891797947766325260) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 135249460641806) (lf 114912455598217) (lf 114912455598217)) (lf 1103514964915290292) (lf 17046986878)))) (node (node (node (node (lf 1597575) (lf 819754099167117364) (lf 1597575) (lf 1597575)) (node (lf 11611234443) (lf 9932333076) (lf 11611234443) (lf 11611234443)) (node (lf 14966988999) (lf 129752304648212) (lf 14966988999) (lf 14966988999)) (lf 17249001717)) (node (node (lf 7379382255801213173892) (lf 6420169582758764707864) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12953460909) (lf 1071946881670430756) (lf 12953460909) (lf 12953460909)) (node (lf 9076798001593970114710) (lf 134152230699056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3440925)) (node (node (lf 936845489248256140) (lf 100067235512366) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1548443) (lf 1130534361642156102) (lf 1548443) (lf 1548443)) (node (lf 106994141370981130044981282) (lf 1153055656837546032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178857)) (node (node (lf 1286299) (lf 8265006136212335362102) (lf 1286299) (lf 1286299)) (node (lf 1663171) (lf 1044909887320424456) (lf 1663171) (lf 1663171)) (lf 15906717924) (lf 819744752580083736))) (node (node (node (lf 4630814725) (lf 1008911880586788928) (lf 4630814725) (lf 4630814725)) (node (lf 130304007577765) (lf 1130538756333289492) (lf 130304007577765) (lf 130304007577765)) (node (lf 6510223433) (lf 114359276273686) (lf 6510223433) (lf 6510223433)) (lf 25502318652)) (node (node (lf 86321394720901) (lf 8264916047727113371672) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 1130537658029604902) (lf 31339638464533) (lf 31339638464533)) (node (lf 1646745) (lf 17181474884) (lf 1646745) (lf 1646745)) (lf 3457325)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362575901) (lf 130857722298395) (lf 4362575901) (lf 4362575901)) (node (lf 1876069) (lf 8560181070686570725444) (lf 1876069) (lf 1876069)) (lf 3309943)) (node (node (lf 1400995) (lf 698134917183275016) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1153049057083326472) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 140203773452463) (lf 963877533110681628))) (node (node (node (lf 2617368583) (lf 7084234350616960499728) (lf 2617368583) (lf 2617368583)) (node (lf 61026049777679) (lf 16845684774) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 8560172038198548529174) (lf 16309182611) (lf 16309182611)) (lf 141304358772929)) (node (node (lf 9731956875) (lf 109961632350236) (lf 9731956875) (lf 9731956875)) (node (lf 31339772698647) (lf 1098975073886666779) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728715) (lf 16376496244) (lf 1728715) (lf 1728715)) (lf 3195205)) (node (node (lf 7822230220957885309074) (lf 139652339056726) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362592303) (lf 7305577260705321746440) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 9076843033735778336848) (lf 15369543845) (lf 15369543845)) (lf 3506559)) (node (node (lf 10846928735012479320070) (lf 1130531058946473992) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 17181016076) (lf 57729796874249) (lf 57729796874249)) (lf 16577880275) (lf 12886237248))) (node (node (node (lf 13745036271623) (lf 6420241635954756255760) (lf 13745036271623) (lf 13745036271623)) (node (lf 35737416622125) (lf 2056428) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330671253) (lf 135250937036836) (lf 121510330671253) (lf 121510330671253)) (lf 3211529)) (node (node (lf 44533509398541) (lf 8265006121918684200988) (lf 44533509398541) (lf 44533509398541)) (node (lf 35737953558553) (lf 1130517868833275972) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827031) (lf 7674737338654227218470) (lf 1827031) (lf 1827031)) (lf 3473749)) (node (node (lf 963870386017198214) (lf 8264952088618760306734) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1441187618913452080) (lf 107761266884616) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16040911047) (lf 864770297587589136)) (node (node (lf 15637815463) (lf 698140415144149006) (lf 15637815463) (lf 15637815463)) (node (lf 14027399305) (lf 82473304375316) (lf 14027399305) (lf 14027399305)) (lf 13798732086116386390102) (lf 878297596391964716))))) (node (node (node (node (node (lf 90119) (lf 1008900885470511148) (lf 90119) (lf 90119)) (node (lf 15637815433) (lf 747682759824424974) (lf 15637815433) (lf 15637815433)) (node (lf 614411) (lf 107762072190996) (lf 614411) (lf 614411)) (lf 17114783987)) (node (node (lf 9740205143286557491204) (lf 6641611572038928285712) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3288719377) (lf 16846340214) (lf 3288719377) (lf 3288719377)) (node (lf 12617996332616565440534) (lf 114360350015526) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3244303)) (node (node (lf 79724190736521) (lf 9371954881531346681884) (lf 79724190736521) (lf 79724190736521)) (node (lf 516157) (lf 1130534361507938372) (lf 516157) (lf 516157)) (node (lf 193520556818512) (lf 1062977066549182502) (lf 193520556818512) (lf 193520556818512)) (lf 3391835)) (node (node (lf 31337759285257) (lf 9371954891426951331886) (lf 31337759285257) (lf 31337759285257)) (node (lf 140750441922748) (lf 134149546344456) (lf 140750441922748) (lf 140750441922748)) (lf 1908841) (lf 1008895936393117712))) (node (node (node (lf 1597587) (lf 1008905279020490804) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 1130494775867523092) (lf 1417261) (lf 1417261)) (node (lf 16040681671) (lf 7674737328758622568468) (lf 16040681671) (lf 16040681671)) (lf 2023657)) (node (node (lf 13624270987) (lf 94568200896536) (lf 13624270987) (lf 13624270987)) (node (lf 3691421747) (lf 882796796832153638) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 13959299128) (lf 1843415) (lf 1843415)) (lf 3195173)) (node (node (lf 10134659219) (lf 123156980039726) (lf 10134659219) (lf 10134659219)) (node (lf 2056383) (lf 1130531063778312272) (lf 2056383) (lf 2056383)) (node (lf 1876131) (lf 129755525972024) (lf 1876131) (lf 1876131)) (lf 3285391)) (node (node (lf 1279055281468424212) (lf 9371954895824997842998) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5704818693) (lf 8560172030501967134728) (lf 5704818693) (lf 5704818693)) (lf 15906668716) (lf 10940022812))) (node (node (node (lf 10000375941) (lf 1008916274136809539) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 1130511268676403222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 663569) (lf 17181098006) (lf 663569) (lf 663569)) (lf 1720444884563509310)) (node (node (lf 702640716170477700) (lf 7379508360984463310872) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 93091568025198314593337364) (lf 1130511270421233712) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 680011) (lf 135253218738246) (lf 680011) (lf 680011)) (lf 3178809)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 1130537662861443182) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 1062977068562448452) (lf 7852564517) (lf 7852564517)) (lf 3375485)) (node (node (lf 10773348927598900822020) (lf 16845438984) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8486466154191170060422) (lf 81373255860236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449944113) (lf 11543273516))) (node (node (node (lf 9597689991) (lf 9371648630159615164432) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 13153894427) (lf 131404458762415) (lf 131404458762415)) (node (lf 1531270608053633044) (lf 1062963871335710742) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3219847)) (node (node (lf 11745222791) (lf 6641602571436743295004) (lf 11745222791) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 138001997414456) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9224371956932425629850) (lf 135256305746036) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293511)) (node (node (lf 47832447000599) (lf 8264952087519248678956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575607) (lf 1153002877594271752) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 1099008067020685416) (lf 7047274567) (lf 7047274567)) (lf 878285499884830736)) (node (node (lf 12282355879) (lf 698136016963354636) (lf 12282355879) (lf 12282355879)) (node (lf 14027399367) (lf 96766553096206) (lf 14027399367) (lf 14027399367)) (lf 7852679253) (lf 14228414548)))) (node (node (node (node (lf 1138821) (lf 878300895061114926) (lf 1138821) (lf 1138821)) (node (lf 127554490237064) (lf 936833944174329870) (lf 127554490237064) (lf 127554490237064)) (node (lf 182524299526212) (lf 15838904340) (lf 182524299526212) (lf 182524299526212)) (lf 17114783927)) (node (node (lf 10268778631) (lf 7379508356586416799760) (lf 10268778631) (lf 10268778631)) (node (lf 4362477585) (lf 792723704772952100) (lf 4362477585) (lf 4362477585)) (node (lf 14967038151) (lf 17181229094) (lf 14967038151) (lf 14967038151)) (lf 3457297)) (node (node (lf 97316510998665) (lf 105564659515436) (lf 97316510998665) (lf 97316510998665)) (node (lf 516147) (lf 140754334285892) (lf 516147) (lf 516147)) (node (lf 15101321425) (lf 1153029268558086192) (lf 15101321425) (lf 15101321425)) (lf 3440993)) (node (node (lf 84122774184073) (lf 7379562419573154644020) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 7674593206973476683784) (lf 1597507) (lf 1597507)) (lf 1908965) (lf 878287699444989976))) (node (node (node (lf 1409359877) (lf 900827140072210486) (lf 1409359877) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 891797948303196180) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1071978771065159878) (lf 1153035863748902932) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 2105577)) (node (node (lf 1946296333) (lf 105563317338136) (lf 1946296333) (lf 1946296333)) (node (lf 12282388627) (lf 936839992360697894) (lf 12282388627) (lf 12282388627)) (node (lf 15101239497) (lf 16509747256) (lf 15101239497) (lf 15101239497)) (lf 3162407)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 1130537660848177232) (lf 1400987) (lf 1400987)) (node (lf 1892515) (lf 129755660206136) (lf 1892515) (lf 1892515)) (lf 3482023)) (node (node (lf 990895282651873428) (lf 9371900858127027437632) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026930679425286276) (lf 8560181037701221892104) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 8523735143) (lf 878296495806578716))) (node (node (node (lf 13221666949) (lf 1144030864524427348) (lf 13221666949) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 138004548206614) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206729) (lf 1062946279149404182) (lf 15101206729) (lf 15101206729)) (lf 140204310388927)) (node (node (lf 774704907479523460) (lf 9371810764144247308312) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846776247694688404) (lf 1130517867491098672) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810635) (lf 130855843250256) (lf 1810635) (lf 1810635)) (lf 3522875)) (node (node (lf 99516071190661) (lf 117661166649416) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953559213) (lf 76974940848136) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 1062963874556936262) (lf 15638241477) (lf 15638241477)) (lf 3473789)) (node (node (lf 12148056197) (lf 137997836550152) (lf 12148056197) (lf 12148056197)) (node (lf 40136939708425) (lf 9395699724) (lf 40136939708425) (lf 40136939708425)) (lf 202317522141232) (lf 12080930868))) (node (node (node (lf 10134610055) (lf 100065222246416) (lf 10134610055) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 13288824902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 134704470319301) (lf 140753327276054) (lf 134704470319301) (lf 134704470319301)) (lf 3350935)) (node (node (lf 26939175854093) (lf 9371729701549977747484) (lf 26939175854093) (lf 26939175854093)) (node (lf 855784546461073558) (lf 16846258232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160135106716) (lf 1062977066414964772) (lf 123160135106716) (lf 123160135106716)) (lf 3391821)) (node (node (lf 118209782161559) (lf 9371810775139363586092) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 7674521149379438624776) (lf 17114325175) (lf 17114325175)) (lf 7986798663) (lf 9664225296)) (node (node (lf 100617059360903) (lf 137998104985612) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 127552879132686) (lf 128106595147913) (lf 128106595147913)) (lf 16443662517) (lf 15033720928)))) (node (node (node (node (lf 1138823) (lf 1008901984982138926) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 1071941932995690510) (lf 3154485291) (lf 3154485291)) (node (lf 182524299477004) (lf 7674593213570546450452) (lf 182524299477004) (lf 182524299477004)) (lf 140204310323383)) (node (node (lf 10268844169) (lf 9371810759746200797200) (lf 10268844169) (lf 10268844169)) (node (lf 12953460911) (lf 1130512369127571492) (lf 12953460911) (lf 12953460911)) (node (lf 16577650839) (lf 114361021104176) (lf 16577650839) (lf 16577650839)) (lf 3424537)) (node (node (lf 792713258540826760) (lf 123156845821996) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1564861) (lf 1130531063107223622) (lf 1564861) (lf 1564861)) (node (lf 17248821457) (lf 1071986465498316848) (lf 17248821457) (lf 17248821457)) (lf 3539297)) (node (node (lf 84122707067016) (lf 8265096207105371308084) (lf 84122707067016) (lf 84122707067016)) (node (lf 680003) (lf 882780298319167496) (lf 680003) (lf 680003)) (lf 15906726059) (lf 774708756306296856))) (node (node (node (lf 2483134469) (lf 954868685058244672) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 138004548190228) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978771065127054) (lf 10066788374) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2056427)) (node (node (lf 86321394720907) (lf 123155503644696) (lf 86321394720907) (lf 86321394720907)) (node (lf 1482805) (lf 138004548337702) (lf 1482805) (lf 1482805)) (node (lf 1745049) (lf 127556503011396) (lf 1745049) (lf 1745049)) (lf 3326247)) (node (node (lf 29139004497941) (lf 139650057355316) (lf 29139004497941) (lf 29139004497941)) (node (lf 1548349) (lf 1099005862830047336) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 140751447654456) (lf 1990851) (lf 1990851)) (lf 3211639)) (node (node (lf 319523) (lf 9371954905720602493000) (lf 319523) (lf 319523)) (node (lf 12027736550504451858498) (lf 1062963870396186632) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 140203773485231) (lf 878307490923020316))) (node (node (node (lf 1543577607) (lf 83572547584016) (lf 1543577607) (lf 1543577607)) (node (lf 26941189316623) (lf 11007123492) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 936831191234314262) (lf 5839167571) (lf 5839167571)) (lf 9408965512754617893054)) (node (node (lf 1215997189231337478) (lf 98966515908636) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 9002857884217955877012) (lf 138004548419632) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 15839592552) (lf 1827019) (lf 1827019)) (lf 3506497)) (node (node (lf 117110136348821) (lf 123159530176596) (lf 117110136348821) (lf 117110136348821)) (node (lf 12684992669) (lf 6051198663690790535176) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 1153049061244076102) (lf 15906676901) (lf 15906676901)) (lf 3383707)) (node (node (lf 125906229502117) (lf 1130512367248523272) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 127552744914956) (lf 57729796874309) (lf 57729796874309)) (lf 7986896947) (lf 12214362166))) (node (node (node (lf 13355901063) (lf 117657408552976) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 15570526312) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14295802005) (lf 108862657576996) (lf 14295802005) (lf 14295802005)) (lf 3514795)) (node (node (lf 44533509398543) (lf 7896026204447548293148) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220062870) (lf 891820488761327684) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8523604055) (lf 882796790993584166) (lf 8523604055) (lf 8523604055)) (lf 3375445)) (node (node (lf 963853893275631750) (lf 9371909854331165917228) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1441187619047702584) (lf 90169080578056) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638257863) (lf 878296495001272336)) (node (node (lf 11208532105) (lf 936833944040112140) (lf 11208532105) (lf 11208532105)) (node (lf 15638012101) (lf 17181032462) (lf 15638012101) (lf 15638012101)) (lf 2023543) (lf 17046683715)))) (node (node (node (node (lf 1204363) (lf 819754092724666420) (lf 1204363) (lf 1204363)) (node (lf 15772000427) (lf 10403086356) (lf 15772000427) (lf 15772000427)) (node (lf 16040730823) (lf 140747420925972) (lf 16040730823) (lf 16040730823)) (lf 16577896681)) (node (node (lf 1006739467) (lf 7084252369413516525592) (lf 1006739467) (lf 1006739467)) (node (lf 11879686289) (lf 1130537657895387172) (lf 11879686289) (lf 11879686289)) (node (lf 15101255893) (lf 135251742343216) (lf 15101255893) (lf 15101255893)) (lf 3473693)) (node (node (lf 936845489248256136) (lf 105564793733166) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 2056381) (lf 1130537660177088582) (lf 2056381) (lf 2056381)) (node (lf 1892581) (lf 1153056756349190192) (lf 1892581) (lf 1892581)) (lf 3211625)) (node (node (lf 1269907) (lf 9371810780636921724982) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 129751499341832) (lf 1728707) (lf 1728707)) (lf 130307833233580) (lf 864780748853870616))) (node (node (node (lf 9463472261) (lf 1008911876090257472) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 10403102742) (lf 130304007577741) (lf 130304007577741)) (node (lf 663625) (lf 127553416003606) (lf 663625) (lf 663625)) (lf 3113020)) (node (node (lf 95117487743109) (lf 9371720692151699734552) (lf 95117487743109) (lf 95117487743109)) (node (lf 64325255864357) (lf 1130538757541249062) (lf 64325255864357) (lf 64325255864357)) (node (lf 1008923978503880856) (lf 114362497499206) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 3359023)) (node (node (lf 46732801187861) (lf 117659958689846) (lf 46732801187861) (lf 46732801187861)) (node (lf 532541) (lf 138004683128942) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 1153030369411907652) (lf 7852597349) (lf 7852597349)) (lf 3342711)) (node (node (lf 1466531) (lf 698136016694919176) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 1071986462813962248) (lf 14430052551) (lf 14430052551)) (lf 16040911023) (lf 1008895937198424092))) (node (node (node (lf 4764852231) (lf 8264825971336519286800) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169894) (lf 11812429872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8929188018558074372242) (lf 1062957274265845782) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 17248821441)) (node (node (lf 96216999387271) (lf 116558702215196) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424767508519) (lf 1130537658700693552) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056403) (lf 16510713974) (lf 2056403) (lf 2056403)) (lf 3293509)) (node (node (lf 7822230218758660702340) (lf 139653010145376) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523358271) (lf 7674512142180183867400) (lf 8523358271) (lf 8523358271)) (node (lf 9003074085041038983332) (lf 1071986467645800528) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3539327)) (node (node (lf 10847144912193109418018) (lf 138004548091912) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12101532530700077006856) (lf 1062946278478315532) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 16577880243) (lf 12885450816))) (node (node (node (lf 40133315338247) (lf 6641602564839673528336) (lf 40133315338247) (lf 40133315338247)) (node (lf 26941189365777) (lf 15973179502) (lf 26941189365777) (lf 26941189365777)) (node (lf 134704470204565) (lf 17181212708) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 44533509398537) (lf 9371810766343270563868) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953542169) (lf 1044942876092203076) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114587351) (lf 8560226090190170095654) (lf 17114587351) (lf 17114587351)) (lf 3359063)) (node (node (lf 1253401) (lf 8264961095818015064110) (lf 1253401) (lf 1253401)) (node (lf 141300197744817) (lf 108860778528776) (lf 141300197744817) (lf 141300197744817)) (lf 16040911015) (lf 864780748316999696)) (node (node (lf 15637733513) (lf 1130485979371716622) (lf 15637733513) (lf 15637733513)) (node (lf 128107132035209) (lf 7674521155976508391444) (lf 128107132035209) (lf 128107132035209)) (lf 13798732086116386390070) (lf 810742501865848876))))) (node (node (node (node (node (lf 286727) (lf 1008913530458210348) (lf 286727) (lf 286727)) (node (lf 96768164659336) (lf 137998239203342) (lf 96768164659336) (lf 96768164659336)) (node (lf 1925323) (lf 108861583835156) (lf 1925323) (lf 1925323)) (lf 16577880247)) (node (node (lf 9740205143287027277830) (lf 7379481334988652527632) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 35737416605713) (lf 2097307) (lf 35737416605713) (lf 35737416605713)) (node (lf 12618104422856248672278) (lf 15839051814) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260687)) (node (node (lf 114908697059469) (lf 95669054717996) (lf 114908697059469) (lf 114908697059469)) (node (lf 499763) (lf 1098986071620747332) (lf 499763) (lf 499763)) (node (lf 23623114846) (lf 1107982273275691056) (lf 23623114846) (lf 23623114846)) (lf 3318163)) (node (node (lf 1261021641035644936) (lf 7084369478396991160372) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1153027620231151792) (lf 135249057988616) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 1621353597059760200) (lf 1008885487811190800))) (node (node (node (lf 7158066364012550996100) (lf 1008913530995081268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 137998641856532) (lf 24741897609229) (lf 24741897609229)) (node (lf 13624729743) (lf 8560181044298291658772) (lf 13624729743) (lf 13624729743)) (lf 17248985321)) (node (node (lf 7453250302387237781643) (lf 95667712540696) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1130511269750145062) (lf 12282405043) (lf 12282405043)) (node (lf 15101255833) (lf 15570108472) (lf 15101255833) (lf 15101255833)) (lf 3260709)) (node (node (lf 12013707411) (lf 139649654702126) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 138004548681808) (lf 1466539) (lf 1466539)) (node (lf 1925351) (lf 1107993268392067128) (lf 1925351) (lf 1925351)) (lf 3375473)) (node (node (lf 1279055281468424204) (lf 8265042170506912530496) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 97926681115941660810297348) (lf 1062957273326321672) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1957999) (lf 10469531676))) (node (node (node (lf 11074117765) (lf 1144024269602144328) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 1130512368188047382) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6510223433) (lf 6494001593950499291158) (lf 6510223433) (lf 6510223433)) (lf 1720444884026638398)) (node (node (lf 774698310208405636) (lf 8264952076524132401176) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 99517816152213) (lf 891809493645049904) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297153620230170) (lf 17181491270) (lf 1558297153620230170) (lf 1558297153620230170)) (lf 3211577)) (node (node (lf 86321931657349) (lf 117660629778496) (lf 86321931657349) (lf 86321931657349)) (node (lf 499757) (lf 1130538762373087342) (lf 499757) (lf 499757)) (node (lf 6778560549) (lf 1153049061109858372) (lf 6778560549) (lf 6778560549)) (lf 3391869)) (node (node (lf 12148121765) (lf 738675560167014408) (lf 12148121765) (lf 12148121765)) (node (lf 1646665) (lf 82472767504396) (lf 1646665) (lf 1646665)) (lf 7449747505) (lf 13087637548))) (node (node (node (lf 10134560903) (lf 94567664025616) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 13154607172) (lf 131403519221903) (lf 131403519221903)) (node (lf 1531287650685304852) (lf 1153035863883120662) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3285391)) (node (node (lf 783705509597364358) (lf 8264916049926136627228) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93696104730989123407855638) (lf 114359611818040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101305045) (lf 17181868148) (lf 15101305045) (lf 15101305045)) (lf 3342663)) (node (node (lf 84023517546404981246148614) (lf 9371756731943835041836) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953575599) (lf 82472499068936) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 140753327947880) (lf 7047274535) (lf 7047274535)) (lf 734172510832263184)) (node (node (lf 11745419399) (lf 10403020812) (lf 11745419399) (lf 11745419399)) (node (lf 114912455614601) (lf 107761669537806) (lf 114912455614601) (lf 114912455614601)) (lf 7852564565) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 819750800632234030) (lf 1204357) (lf 1204357)) (node (lf 127555161342088) (lf 1130517865209397262) (lf 127555161342088) (lf 127555161342088)) (node (lf 1495239061718728716) (lf 134150351650836) (lf 1495239061718728716) (lf 1495239061718728716)) (lf 16577781943)) (node (node (lf 9731907717) (lf 9371756716550672252944) (lf 9731907717) (lf 9731907717)) (node (lf 11879702701) (lf 137999715598372) (lf 11879702701) (lf 11879702701)) (node (lf 14967038103) (lf 11811618864) (lf 14967038103) (lf 14967038103)) (lf 3522835)) (node (node (lf 114908697043081) (lf 109962706092076) (lf 114908697043081) (lf 114908697043081)) (node (lf 516139) (lf 936857584546742342) (lf 516139) (lf 516139)) (node (lf 17248821471) (lf 1062963873080541232) (lf 17248821471) (lf 17248821471)) (lf 3473761)) (node (node (lf 10268893333) (lf 8265006135112823734324) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 1062940780651659272) (lf 565315) (lf 565315)) (lf 1908937) (lf 10939990040))) (node (node (node (lf 2483101701) (lf 963877534855512118) (lf 2483101701) (lf 2483101701)) (node (lf 11068316686594672508940) (lf 1130512368053829652) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 999913480043151502) (lf 1062977065341222932) (lf 999913480043151502) (lf 999913480043151502)) (lf 140753999134952)) (node (node (lf 3020038157) (lf 109961363914776) (lf 3020038157) (lf 3020038157)) (node (lf 16308953267) (lf 1130517866820010022) (lf 16308953267) (lf 16308953267)) (node (lf 1843413) (lf 2097208) (lf 1843413) (lf 1843413)) (lf 3211559)) (node (node (lf 1220629) (lf 116560312827956) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 138004548878440) (lf 2056363) (lf 2056363)) (node (lf 1990891) (lf 140750776483896) (lf 1990891) (lf 1990891)) (lf 3277173)) (node (node (lf 990895282651873420) (lf 8265105220901695832128) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8412670170696942895236) (lf 1062958372837965832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449927727) (lf 783715955829489692))) (node (node (node (lf 13221798021) (lf 1008923970718318659) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 1071941933532561430) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399313) (lf 9076590800270807924758) (lf 14027399313) (lf 14027399313)) (lf 9445881521099734106334)) (node (node (lf 1171471) (lf 8265096191712208519192) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 1044931880975925296) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056413) (lf 134154378182736) (lf 2056413) (lf 2056413)) (lf 3350935)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953559197) (lf 78074452492296) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 9076734941847163109446) (lf 15638241445) (lf 15638241445)) (lf 3506557)) (node (node (lf 15369412773) (lf 882790748243132424) (lf 15369412773) (lf 15369412773)) (node (lf 57729796874311) (lf 107761535320076) (lf 57729796874311) (lf 57729796874311)) (lf 1657385142991847472) (lf 12080144436))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 16845946950) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 117112149942421) (lf 91270471270436) (lf 117112149942421) (lf 117112149942421)) (lf 3416479)) (node (node (lf 44531361898509) (lf 7379508363183486566428) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107989974220161190) (lf 138004682096696) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1826911) (lf 792724797640802342) (lf 1826911) (lf 1826911)) (lf 3440973)) (node (node (lf 118209782145171) (lf 8265042159511796252716) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325167) (lf 8559964864919107715080) (lf 17114325167) (lf 17114325167)) (lf 7986798631) (lf 13087408144)) (node (node (lf 127005875364007) (lf 882790748511567884) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399365) (lf 15838855182) (lf 14027399365) (lf 14027399365)) (lf 16443547829) (lf 15033172035)))) (node (node (node (node (lf 1204359) (lf 1008913530592428078) (lf 1204359) (lf 1204359)) (node (lf 7181017131) (lf 1130534357884059662) (lf 7181017131) (lf 7181017131)) (node (lf 14027415751) (lf 1153018271562596372) (lf 14027415751) (lf 14027415751)) (lf 140204310192311)) (node (node (lf 13490069641) (lf 9371900831738748370960) (lf 13490069641) (lf 13490069641)) (node (lf 11879702673) (lf 1044925283906158628) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 15839133744) (lf 118211661586583) (lf 118211661586583)) (lf 3375389)) (node (node (lf 936828446616682632) (lf 139649520484396) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548467) (lf 138004548599878) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942032) (lf 140753327489072) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3195235)) (node (node (lf 237595) (lf 9371909858729212428340) (lf 237595) (lf 237595)) (node (lf 1614019) (lf 891787497708126216) (lf 1614019) (lf 1614019)) (lf 16040943819) (lf 878296495538143256))) (node (node (node (lf 2483200005) (lf 954870336271843392) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511141) (lf 1071941933398343700) (lf 103915728511141) (lf 103915728511141)) (node (lf 1071978770662473870) (lf 107762206408726) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 3113076)) (node (node (lf 95117487743115) (lf 139648178307096) (lf 95117487743115) (lf 95117487743115)) (node (lf 31339638579237) (lf 1071947981182058534) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843401) (lf 15839297604) (lf 1843401) (lf 1843401)) (lf 3375405)) (node (node (lf 46731190542357) (lf 105565330604086) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575925) (lf 1108013062084804712) (lf 4362575925) (lf 4362575925)) (node (lf 1990819) (lf 129757942186040) (lf 1990819) (lf 1990819)) (lf 3252619)) (node (node (lf 1351843) (lf 9371909876321398472788) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 1153035862943596552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 16040943791) (lf 900827138327379996))) (node (node (node (lf 2617319431) (lf 6420151563962208682000) (lf 2617319431) (lf 2617319431)) (node (lf 61026184060967) (lf 16845668388) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430150867) (lf 140747555143702) (lf 14430150867) (lf 14430150867)) (lf 17249067233)) (node (node (lf 1215997189164187654) (lf 100066027552796) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 1098981675319459988) (lf 1071953478740197424) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2056415) (lf 135255500439656) (lf 2056415) (lf 2056415)) (lf 3522881)) (node (node (lf 6641530511650192507012) (lf 139652204838996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 666607515399782408) (lf 1564735) (lf 1564735)) (node (lf 16443547845) (lf 140753327669318) (lf 16443547845) (lf 16443547845)) (lf 3408255)) (node (node (lf 8412526040113556504708) (lf 936833943771676680) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535120437257) (lf 15838838796) (lf 44535120437257) (lf 44535120437257)) (lf 16577896691) (lf 13087719478))) (node (node (node (lf 13356032135) (lf 123154966773776) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 16846225512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443416725) (lf 114360215797796) (lf 16443416725) (lf 16443416725)) (lf 3547567)) (node (node (lf 26939175837705) (lf 8264961085922410414108) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737953558581) (lf 1130512371275055172) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 936839987327336486) (lf 1843423) (lf 1843423)) (lf 3391829)) (node (node (lf 963870386017198226) (lf 9371954890327439704108) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1441187619047702576) (lf 96766150443016) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15638257831) (lf 810737552788455440)) (node (node (lf 15637733541) (lf 1044920335097200652) (lf 15637733541) (lf 15637733541)) (node (lf 13490495625) (lf 1062963870798839822) (lf 13490495625) (lf 13490495625)) (lf 69826975031351) (lf 17047249022)))) (node (node (node (node (lf 1335435) (lf 864790095440904244) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 16845537300) (lf 11745452171) (lf 11745452171)) (node (lf 14027382927) (lf 7305793440084505690132) (lf 14027382927) (lf 14027382927)) (lf 2023669)) (node (node (lf 9597722763) (lf 7895909108658213191704) (lf 9597722763) (lf 9597722763)) (node (lf 106114751766673) (lf 792724804284579878) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150857) (lf 17181311024) (lf 14430150857) (lf 14430150857)) (lf 3490077)) (node (node (lf 936845489248239752) (lf 109962840309806) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1564851) (lf 1130538759688732742) (lf 1564851) (lf 1564851)) (node (lf 1925349) (lf 891820483057057848) (lf 1925349) (lf 1925349)) (lf 3260777)) (node (node (lf 1269899) (lf 7896161326730020814902) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 140746615619592) (lf 1613893) (lf 1613893)) (lf 130307833233580) (lf 900809545872900120))) (node (node (node (lf 10000343173) (lf 1144021520621748288) (lf 10000343173) (lf 10000343173)) (node (lf 103915460010125) (lf 16845553686) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436416017) (lf 15838920726) (lf 5436416017) (lf 5436416017)) (lf 25502318652)) (node (node (lf 95118293082253) (lf 8264925054926368129048) (lf 95118293082253) (lf 95118293082253)) (node (lf 64325255864341) (lf 140754334040102) (lf 64325255864341) (lf 64325255864341)) (node (lf 778323) (lf 127556637229126) (lf 778323) (lf 778323)) (lf 3424565)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094074925) (lf 138005085782132) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 8560226106682844512324) (lf 7047258181) (lf 7047258181)) (lf 3449251)) (node (node (lf 1351717) (lf 1130484879457419272) (lf 1351717) (lf 1351717)) (node (lf 13490512007) (lf 1099008060578234376) (lf 13490512007) (lf 13490512007)) (lf 17114718383) (lf 1144003926019784732))) (node (node (node (lf 2617434119) (lf 9371630615761105649680) (lf 2617434119) (lf 2617434119)) (node (lf 91277957943850287122169870) (lf 16845766704) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1744981) (lf 1153029266813255702) (lf 1744981) (lf 1744981)) (lf 141304291655872)) (node (node (lf 9731956871) (lf 117658213859356) (lf 9731956871) (lf 9731956871)) (node (lf 65424767508503) (lf 1130538758212337712) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728667) (lf 2097388) (lf 1728667) (lf 1728667)) (lf 3162439)) (node (node (lf 7822230220957683957892) (lf 7895990184446622285868) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309039) (lf 8559955857719852957704) (lf 4228309039) (lf 4228309039)) (node (lf 1892455) (lf 1099008065410072656) (lf 1892455) (lf 1892455)) (lf 107214463729699)) (node (node (lf 10847144907794593103878) (lf 1071941932593037320) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912455614661) (lf 82472901722126) (lf 114912455614661) (lf 114912455614661)) (lf 16309182643) (lf 13087801408))) (node (node (node (lf 40133852274697) (lf 7084324422609508073488) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288719405) (lf 16846274670) (lf 3288719405) (lf 3288719405)) (node (lf 1761367) (lf 96768163708966) (lf 1761367) (lf 1761367)) (lf 3326217)) (node (node (lf 10035244958226898321416) (lf 8265042150715703230492) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1405158271937331252) (lf 1130531062973005892) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 2089183) (lf 1062963872409452582) (lf 2089183) (lf 2089183)) (lf 3408215)) (node (node (lf 13745439023113) (lf 8265006131814288850990) (lf 13745439023113) (lf 13745439023113)) (node (lf 141300197728433) (lf 114358336749576) (lf 141300197728433) (lf 141300197728433)) (lf 16577781959) (lf 878307490117713936)) (node (node (lf 11879620745) (lf 10403037198) (lf 11879620745) (lf 11879620745)) (node (lf 8560226109437932765320) (lf 1153003977911222292) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13798732086116386258998) (lf 864785697394393132))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144008874291871788) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127555161342116) (lf 882790748645785614) (lf 127555161342116) (lf 127555161342116)) (node (lf 1663115) (lf 114359142055956) (lf 1663115) (lf 1663115)) (lf 17114783975)) (node (node (lf 9740205143287027277828) (lf 7822203192758487072784) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 4362477613) (lf 2097403) (lf 4362477613) (lf 4362477613)) (node (lf 14430134471) (lf 130853024677926) (lf 14430134471) (lf 14430134471)) (lf 3326223)) (node (node (lf 97316511015049) (lf 98967589650476) (lf 97316511015049) (lf 97316511015049)) (node (lf 499755) (lf 1130537660042870852) (lf 499755) (lf 499755)) (node (lf 193520556818512) (lf 140749299974192) (lf 193520556818512) (lf 193520556818512)) (lf 3375457)) (node (node (lf 1261038683667218452) (lf 8264961099116549947444) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 140750441922736) (lf 17180983304) (lf 140750441922736) (lf 140750441922736)) (lf 1908967) (lf 1008913528579162128))) (node (node (node (lf 1089541) (lf 1144021519816441908) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 882790749048438804) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966907023) (lf 8560226080294565445652) (lf 14966907023) (lf 14966907023)) (lf 2105589)) (node (node (lf 1155085) (lf 98966247473176) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 891803996086911014) (lf 12148170899) (lf 12148170899)) (node (lf 1761481) (lf 1933368) (lf 1761481) (lf 1761481)) (lf 3309861)) (node (node (lf 14161191059) (lf 100067638165556) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 1071971070926241872) (lf 1466523) (lf 1466523)) (node (lf 1990887) (lf 140750642249784) (lf 1990887) (lf 1990887)) (lf 3408241)) (node (node (lf 846763051944411276) (lf 9371846814931498893376) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026937276696404162) (lf 1153029265873731592) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 8523735147) (lf 13087506460))) (node (node (node (lf 13221601413) (lf 1008922871206674499) (lf 13221601413) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 1044920335768289302) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436416017) (lf 7674593214670058078230) (lf 5436416017) (lf 5436416017)) (lf 141304358953151)) (node (node (lf 774704907479523466) (lf 8264961083723387158552) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 103915996881045) (lf 1130512369932877872) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827037) (lf 127557308317776) (lf 1827037) (lf 1827037)) (lf 3277113)) (node (node (lf 99516339658901) (lf 123158187999296) (lf 99516339658901) (lf 99516339658901)) (node (lf 499741) (lf 1130538762775740532) (lf 499741) (lf 499741)) (node (lf 15906709733) (lf 140753327652932) (lf 15906709733) (lf 15906709733)) (lf 3416479)) (node (node (lf 11611185285) (lf 1130493675550572552) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 90169349013516) (lf 44535120453701) (lf 44535120453701)) (lf 7047094321) (lf 11678277678))) (node (node (node (lf 11208302727) (lf 95667175669776) (lf 11208302727) (lf 11208302727)) (node (lf 131403384971431) (lf 16845930564) (lf 131403384971431) (lf 131403384971431)) (node (lf 14295916741) (lf 1062977065475440662) (lf 14295916741) (lf 14295916741)) (lf 3293443)) (node (node (lf 1187857) (lf 9371720694350722990108) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 138002668585016) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101304989) (lf 17181884534) (lf 15101304989) (lf 15101304989)) (lf 3457353)) (node (node (lf 100615582834835) (lf 8264961094718503436332) (lf 100615582834835) (lf 100615582834835)) (node (lf 17114341567) (lf 7231799291609604079624) (lf 17114341567) (lf 17114341567)) (lf 7449927751) (lf 878287698908119056)) (node (node (lf 12282290311) (lf 738675560435449868) (lf 12282290311) (lf 12282290311)) (node (lf 15638012103) (lf 108861181181966) (lf 15638012103) (lf 15638012103)) (lf 7852433461) (lf 14362001475)))) (node (node (node (node (lf 1335429) (lf 864786796906020910) (lf 1335429) (lf 1335429)) (node (lf 127555161325704) (lf 1044920335231418382) (lf 127555161325704) (lf 127555161325704)) (node (lf 182524299526156) (lf 135249863294996) (lf 182524299526156) (lf 182524299526156)) (lf 16577650871)) (node (node (lf 10268778629) (lf 7084369458605781860368) (lf 10268778629) (lf 10268778629)) (node (lf 106114751783085) (lf 882795697320525860) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577650887) (lf 107763951239216) (lf 16577650887) (lf 16577650887)) (lf 3162391)) (node (node (lf 114910844559501) (lf 116559775957036) (lf 114910844559501) (lf 114910844559501)) (node (lf 516123) (lf 1130517868967493702) (lf 516123) (lf 516123)) (node (lf 15101305041) (lf 1153035865627951152) (lf 15101305041) (lf 15101305041)) (lf 3490145)) (node (node (lf 10268893321) (lf 9371810779537410097204) (lf 10268893321) (lf 10268893321)) (node (lf 581699) (lf 1062946278209880072) (lf 581699) (lf 581699)) (lf 16040960235) (lf 10201096216))) (node (node (node (lf 4630585349) (lf 1008906378532118582) (lf 4630585349) (lf 4630585349)) (node (lf 11068316686594672459788) (lf 936833944576983060) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071971074081079438) (lf 90170020102166) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 2089211)) (node (node (lf 3020136461) (lf 116558433779736) (lf 3020136461) (lf 3020136461)) (node (lf 16308920467) (lf 1044926383417786406) (lf 16308920467) (lf 16308920467)) (node (lf 15101239449) (lf 108864805060676) (lf 15101239449) (lf 15101239449)) (lf 3227943)) (node (node (lf 15944596496403) (lf 117659824472116) (lf 15944596496403) (lf 15944596496403)) (node (lf 2056347) (lf 1071984265065775208) (lf 2056347) (lf 2056347)) (node (lf 1925315) (lf 1044949469739221048) (lf 1925315) (lf 1925315)) (lf 3309941)) (node (node (lf 8117414155484147122316) (lf 9371909865326282195008) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276495052932) (lf 1153030365385375752) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8523735087) (lf 810737553593761820))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1130534358420930582) (lf 1433647) (lf 1433647)) (node (lf 15101206673) (lf 1153018271696814102) (lf 15101206673) (lf 15101206673)) (lf 9445881521099733975230)) (node (node (lf 9961448974183116652550) (lf 94568469331996) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1098981675319574676) (lf 1130531061630828592) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1810587) (lf 135253889826896) (lf 1810587) (lf 1810587)) (lf 3375425)) (node (node (lf 99516339626117) (lf 139651399532616) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1062927586511929352) (lf 12685058221) (lf 12685058221)) (node (lf 16443613413) (lf 1153035867104346182) (lf 16443613413) (lf 16443613413)) (lf 3539325)) (node (node (lf 15369281669) (lf 1130511267736879112) (lf 15369281669) (lf 15369281669)) (node (lf 44535120453641) (lf 108861046964236) (lf 44535120453641) (lf 44535120453641)) (lf 202317119488048) (lf 13087703092))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 13959913552) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14832803989) (lf 96768029491236) (lf 14832803989) (lf 14832803989)) (lf 3449251)) (node (node (lf 26939175854089) (lf 8264952078723155656732) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220161174) (lf 138005084799032) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510338135) (lf 9076590809066900946982) (lf 6510338135) (lf 6510338135)) (lf 3457357)) (node (node (lf 118209782145159) (lf 7896161321232462676012) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 1062931984558505992) (lf 1581121) (lf 1581121)) (lf 6912794663) (lf 774708755769425936)) (node (node (lf 8486322024707295297670) (lf 1130511268005314572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035269) (lf 130851414065166) (lf 128107132035269) (lf 128107132035269)) (lf 16443416757) (lf 15033983072)))) (node (node (node (node (lf 1335431) (lf 1144009973803499566) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 1130538755930636302) (lf 11745468587) (lf 11745468587)) (node (lf 16040730827) (lf 936830091722686484) (lf 16040730827) (lf 16040730827)) (lf 9372058511608756486326)) (node (node (lf 13490135177) (lf 85772107743256) (lf 13490135177) (lf 13490135177)) (node (lf 106114751783057) (lf 138004548321316) (lf 106114751783057) (lf 106114751783057)) (node (lf 135804116066455) (lf 130853695766576) (lf 135804116066455) (lf 135804116066455)) (lf 3391773)) (node (node (lf 7674638247921714299016) (lf 98967723868206) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1548459) (lf 1071965573368102982) (lf 1548459) (lf 1548459)) (node (lf 942183) (lf 1153052358302613552) (lf 942183) (lf 942183)) (lf 3309923)) (node (node (lf 221203) (lf 9371954894725486215220) (lf 221203) (lf 221203)) (node (lf 1630403) (lf 936823494652919816) (lf 1630403) (lf 1630403)) (lf 9224444023324234301610) (lf 810737553325326360))) (node (node (node (lf 4630683653) (lf 963875884313002048) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 1130537656821645332) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 108861718052886) (lf 1712209) (lf 1712209)) (lf 25502318652)) (node (node (lf 95118293049483) (lf 6641602569237720039448) (lf 95118293049483) (lf 95118293049483)) (node (lf 64325255864371) (lf 1130534359494672422) (lf 64325255864371) (lf 64325255864371)) (node (lf 1843353) (lf 135253084520516) (lf 1843353) (lf 1843353)) (lf 3391789)) (node (node (lf 29138736029701) (lf 109963377180726) (lf 29138736029701) (lf 29138736029701)) (node (lf 4362575917) (lf 1130538761970434152) (lf 4362575917) (lf 4362575917)) (node (lf 8929278100447367282850) (lf 7674737355146901635140) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277175)) (node (node (lf 1368227) (lf 9371954912317672259668) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1062977064535916552) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 17114718439) (lf 954852741669879836))) (node (node (node (lf 4764803079) (lf 6641512492847125954576) (lf 4764803079) (lf 4764803079)) (node (lf 61026184060943) (lf 11141341222) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 7674728322658879438870) (lf 14430134419) (lf 14430134419)) (lf 17249067201)) (node (node (lf 96216999387275) (lf 105563585773596) (lf 96216999387275) (lf 96216999387275)) (node (lf 1499191) (lf 1130534360165761072) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 17181769832) (lf 1826971) (lf 1826971)) (lf 3547567)) (node (node (lf 7822122132367603810436) (lf 123159664394326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592311) (lf 7231790284410349322248) (lf 4362592311) (lf 4362592311)) (node (lf 16443547813) (lf 1062977069367754832) (lf 16443547813) (lf 16443547813)) (lf 3441023)) (node (node (lf 1368103) (lf 1130517864806744072) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 135249326424076) (lf 57729259970569) (lf 57729259970569)) (lf 16443662547) (lf 12885426211))) (node (node (node (lf 1122313) (lf 139647641436176) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1933467) (lf 1450033) (lf 1450033)) (node (lf 134705007206597) (lf 15839035428) (lf 134705007206597) (lf 134705007206597)) (lf 3178761)) (node (node (lf 44531361882121) (lf 7896071240443822080028) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339772813337) (lf 936856485035114564) (lf 31339772813337) (lf 31339772813337)) (node (lf 17114603743) (lf 7674728331454972461094) (lf 17114603743) (lf 17114603743)) (lf 3424597)) (node (node (lf 7896026202252887867526) (lf 7822230230848925761582) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441187619047669808) (lf 9127264264) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16577847527) (lf 819744752043212816)) (node (node (lf 11879637129) (lf 1071941932861472780) (lf 11879637129) (lf 11879637129)) (node (lf 15638077641) (lf 1062977064938569742) (lf 15638077641) (lf 15638077641)) (lf 65427854778423) (lf 783720904101576748)))) (node (node (node (node (lf 1597579) (lf 900818892459933748) (lf 1597579) (lf 1597579)) (node (lf 15772016811) (lf 738675560972320788) (lf 15772016811) (lf 15772016811)) (node (lf 16040845521) (lf 9076680871163843870740) (lf 16040845521) (lf 16040845521)) (lf 17249001705)) (node (node (lf 13624254603) (lf 8264843990133075312664) (lf 13624254603) (lf 13624254603)) (node (lf 12953460881) (lf 1130500274633703462) (lf 12953460881) (lf 12953460881)) (node (lf 1761493) (lf 13153894456) (lf 1761493) (lf 1761493)) (lf 3522845)) (node (node (lf 1543675923) (lf 116559910174766) (lf 1543675923) (lf 1543675923)) (node (lf 1564843) (lf 140754334302278) (lf 1564843) (lf 1564843)) (node (lf 1990885) (lf 936856480001851448) (lf 1990885) (lf 1990885)) (lf 3309929)) (node (node (lf 1286173) (lf 8265096208204882935862) (lf 1286173) (lf 1286173)) (node (lf 5704851525) (lf 7305793433487435923464) (lf 5704851525) (lf 5704851525)) (lf 15906717868) (lf 954852741401444376))) (node (node (node (lf 11074084997) (lf 954873083104755784) (lf 11074084997) (lf 11074084997)) (node (lf 130304812884133) (lf 1130500273559961622) (lf 130304812884133) (lf 130304812884133)) (node (lf 794705) (lf 134150485868566) (lf 794705) (lf 794705)) (lf 2089087)) (node (node (lf 95118293049477) (lf 9371729699350954491928) (lf 95118293049477) (lf 95118293049477)) (node (lf 64324987297813) (lf 138000520904752) (lf 64324987297813) (lf 64324987297813)) (node (lf 778315) (lf 15839313990) (lf 778315) (lf 778315)) (lf 3359031)) (node (node (lf 99516071190675) (lf 139650191573046) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094074909) (lf 17181802523) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1062963874422718532) (lf 7047258149) (lf 7047258149)) (lf 3187075)) (node (node (lf 10773348927599370608674) (lf 1130485978969063432) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 15503909063) (lf 140753327161352) (lf 15503909063) (lf 15503909063)) (lf 1144045712696983726) (lf 1144021518205829148))) (node (node (node (lf 4764917767) (lf 85771570872336) (lf 4764917767) (lf 4764917767)) (node (lf 97318524477583) (lf 1269816) (lf 97318524477583) (lf 97318524477583)) (node (lf 64327135043605) (lf 1153030366324899862) (lf 64327135043605) (lf 64327135043605)) (lf 3187075)) (node (node (lf 11745239183) (lf 123155772080156) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 138001863180344) (lf 65424633258023) (lf 65424633258023)) (node (lf 2056395) (lf 135255903092846) (lf 2056395) (lf 2056395)) (lf 3211591)) (node (node (lf 7822230220957885309060) (lf 8264925065921484406828) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8523341879) (lf 1062930885046861832) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 140753327751248) (lf 7449944167) (lf 7449944167)) (lf 123158389325859)) (node (node (lf 10847144912192639614982) (lf 1130538755527983112) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 90169483231246) (lf 13490512069) (lf 13490512069)) (lf 9224480056519836713138) (lf 13422362691))) (node (node (node (lf 9739988966106397196292) (lf 7379472327789397770256) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 35737416622097) (lf 16846323828) (lf 35737416622097) (lf 35737416622097)) (node (lf 65426780905495) (lf 107763280150566) (lf 65426780905495) (lf 65426780905495)) (lf 3195149)) (node (node (lf 10035389090457605750796) (lf 8265096193911231774748) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1405154423445291032) (lf 138004548583492) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1843297) (lf 9002947947960004640806) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 31337759301653) (lf 8265042160611307880494) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115624304816) (lf 127552476479496) (lf 106115624304816) (lf 106115624304816)) (lf 16577781927) (lf 900827137522073616)) (node (node (lf 15637815461) (lf 16845488142) (lf 15637815461) (lf 15637815461)) (node (lf 1663051) (lf 96766955749396) (lf 1663051) (lf 1663051)) (lf 13798700558169410289718) (lf 864785690951942188))))))
set_option maxRecDepth 524288 in
private def p22612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37ba300c21f066117f630085170bf90fce02583f29c9b06cc2b781de87e70fcc1d64e4b84a60772722c6e31c8a0772724c6cd0dca3802723c71f0b091cd616c82bd0d861cd2722c7050d61123611d80c48913123424484e29c8716146f087189c8309540ee45d58baa155429b4e3f8aaa11c46f34d79872a35e271ec2e10e6938ee2b5847f076d376671680570e3e020c33dc7050cf50bce2be806907850bc6178831d05e536b60d88dd88e6b06cc6d646af8d5e1a0e39a86829c7314cc293866a9c6f003400481709c6b00240b94dad8aca01740ef42d58c12182c0ba42d185aa0c541684b7389ea1452399c5190bf21c543a0873282f30db46d6417582f200540ba45a399ca31ec15f8c108b3f2d445c182bf16e514762d1851d0b3d38ce0568e319b8608b4717c74b0d731cac35c40a3886610ac05180e49c5b158c2c24e2b8ab20752236c46d09c538a645588a705ea22a2713c36905d5389609181729c47146c28e85be9c4313542164e118d9a1c8235bce110d6d387e2a88d9e9c3b161432fc65f0e31386e2b1856519f13866091815a9c2f02740724e1589f2138a709c09d018938463a387549c1f050c70741ef8afe07ba3abc4c7099610aa365c299070d1b063ad83110dae1b2a172c2e50eae1cf43604e0f89d20dda0d6c199035938361b285be9c1702740614e09833a06640614def80ae37ba703c2db03bd381633b865f8cbe1b741da4e03802e14da700c56f076b0e3c1da472d8e461cb26ffc2a5066137f618c832b048537ee02581569bf306dc2bd85369bef35d433b4df58252122422d4df381021a8e35187410cf137c66ba87189bdf0e3c1da80810dba1cfc33b4a3795de0ae451b4ded88c237ae3a486f78e7a1bda6f4c5bd01ca10b26f3c39507ea01041d64de58a6e18c42ec84e28e8b0d641b8466d8e8a19b438485049bc71a846f0c73f0db907060d881c09bbf019404c4ddd840e083c0f280989bb7018c034842c8baf18c42eb84e29bb30ae429f803503851b0e17f80cb8d561cfc36140a1842e028407240c7818e002c0654beb97d614126e8c62f09f618543274dcd86b237426e1c3450c7536f619d84ef1b6b141c5f5c37517bf1c3c38886d2871313dc317865902bf0d9c328415982b200340af438787120c4c1c3466380960ea2330c0070cc6198204fc09f01892f7631786030c9e13442ef471d8a0e1914349cd6b0e0d15d61478d9488ef1cf4349430186da194a03dc54b074d0016029805500ae0144073807b00f203d42ba847717ce30dc6488c8104be0c042ae80048ccb14fc0e0400583f232f4002800103e231cc3328ca08603013c0fc8cbd036e001400081ef194207c41748c73198614fc2b0830088ef03dc029805108ee30e420e8bdc8d8f0e5c6e1447781ee015c02884770d8e2fa46da8cca8d8f11dc028841d08362fba23bc57501ea03dc03c807b01ce01540288005000211dc6498be91906097c0fc8cc703e2157c6518c750ccb14fc180c5850e361c7433186650d461b1c0e0830104460dbc150447780aa01446e684771b7a07e420e8bea88ef373403d805500a236f41cb804f0b02107423b866b89220f0a23bc3dd17ca19ac0f88bde88d711ac23b84e29baf0ab41984dd5854a0bb26e9c04b02b5374619d83749b9f37143624daf8e7e1c62329c62f0ca515d66d782d701ea01ec02a805700a2013c002800117ce3244640825f036e07bc28d85250aba15d40f88cbd18e614fc2c2871b0cc61a8c0e082230b3a32fa6d7c0f700aa01446d78c831b7b10745f04daf85ae03d407b8051009e36ac6d78c9304be2fa26d7c04f05ae36ac07a80f700aa015c0288dcf1b7a36bc20e828d17da15442d14dcf85ae013c6d5807b00a23734130825f03f207c45f78beb0cd62f7a6e6c0f501ee015c0288dae875f0e541d74dcb872a06d402680248e5f15441d346699b92161224ac6690e5d106620a8419092a138a50aca151426138a6e4cdc50e35371e2ac804d075537163a086a29b8712441f183c28d53048c02482c902b519ae2af853d000a00042c280ad0e42070433586a8814b06740524dc1838e00926dfc41d083609c26decbe5191e097c63f4dbb836e07ba6dcc12302e136de10b828d04e106ae27481aa9b6b10842148cba9b671bfc2834db186960a641bf4daf99262f8c20e8c909b5b18bc27e85bd0ca136ae0db858103dd36960cc8da48db31d0436c46fb8ea61bea6d4c6970e11369e3a386b68dff35b4384466f8cde1bfa6d2c34d0359368e10b8d889b431b643a0871a9b3f163c2cd4d9d85260dfa392c7250b95366e35e873d0e911d4610b826c8e5319cc3a647258ea21d4c39246718ce21ca26ccc3430c75365e6b587429b2b0d2c1bf4d93837206ec1984d91842e09226c7cd7f06e5363636886978e8e1a5a6c5cd7f06e136260e2834f0485361e1cc839b09c5361622984849adf35bc2e74d83854a360610b834f0661068e0ca81a29aff35b43684d7d86a2051c1bb4d7b835a06a41a8815a9af315541d64d778d4235d639f86aa8dab1d6c1b886758cea1b5235dc7530d7535ce09180249ae3172c31d8d6f8e4e35b63a387449ad71d4c3a84d69862a0bb26b3c34906fd1b3e1a882cc8d3b0d3c12246898ea21d4c36746738ce61a721bcc6970e8e1a220d5c199029206aa1bbc19903550c0e1bc830306ed) (q (ReplayFast.packedGroup 6 0xd9c32b83848e4b1c943224f098dd6103a783cd991e0b38bc1144d9b8266068a161cd9b05853c0e19282449e030d9c32c83849dff054c1bb4efd86ca0e1277dc36504e13be62738e8c9def17d43214ef5867a02bc09d81a09de70a7c1c34ef1881e1bbc34d46cd8d9a1d32777c74b0dde103a776c0bd03591a4634b86909dd7090c774c21b0b313b9e29685989dcb078c1354ee389ce3692770c36307053abe2a28eae9cdf062c71243eb87d639ba17fceb705760bfa76fc05101de01fa756c1831d5a1a8c0004d7380d635ca76eceaf01ea37ca74fc06d1d3d3b6e01680f51be63b32002c083000a00022a0c45f0a813b662b285849daf0c4435a822c9dab0c443a186368dfb0dec198448b8ab2122a36ec5450db9045e022811689031bf42404ed3808e0ea2390c3df0e413b460778dee9d9f00ac0c187229d9b14fc7574ecb8ab201341d74ec986c6359a763c0291bdd3b1601780829d87138c093845a9cef00a40288e769d8312441ef8736891701341d644878916121c2714e478cf6391a75fc2591c753af61ee8e549d7711cc3314d79809635e2213c425084d39062b48e409d6f0aec75b4eb98e9e18f275bc54303853ad615282ee9b9f070c17fcdcf05fd3ace2b481dc9bbf063c6ef4eb180b21aba757c033044e0702756c0370572070a755c05d05b239ea357c09b01d61aba70ac039079238540e14ea59d4a1c6a754c3651acd38566e2871b1c59115622a8e149d4f0c7c12446699b5a14fc3344ea59b8a070a751c5651d211b7601c83a50386117436e4ea18ade018412a87409d3f09a4237c57b1b7511a6237846887030d8c1c04e538a0a199c384468380b6394c12b868281a70a9416540d1843e14da001c0d30006034274cc1911d313a762a38e6c88f711ec1d74e9b8a4a166274cc45d02ad3a5e1b583309caf017472b423b8476147274ac7191d2737847004e918a7a16122eac58f0ba93a3e29d85848a8315041d2494b9296058c49b472188e60eb2343c6870e411abe12986ae9d1b0d341bb4e858a960eaa6bcc47b1af139be034872a9cc72a4454984e29c8b01647374e3b8aca0772719c57907851d1e02d87468e831d0470044d98aa20eaa268c4d109b210b26ecc36905d902ce05980249af735b46cc475389ce0d440d641a989ce06a2357c0cf0d5e07723a3ce010ade094c3a0c6e50d66077239ec625070d1cde2c083c28e5715cc1e1472387a2376238bc1991af51c462b28e848acf159c722470f80aa1b0a382c3451c651c0e1a2822c8e030144737456d85b615b2219c055086517561ca85d48daf0e3c71d466580c2398a0d8c1b10cc906fe0d881be838706c40e141a5832a06920d0c195034107860d981e083b306cc0ec43b7871e0eda0eec1b303b9076e0d981da87730e3c1dc41218dae048234fc6d70d3d1bc6388870e8d9b1c4437846878d9a1a1a33ec6cd0cf9001e38280068dc71c1437146ef8e561bba373c72b0dcd1a2e395868a8d7b1cf435e46678e8e199a375c7470dd513163a984c48d7f1d4c35f468d8e461cda33fc7410cfd146638b8518898b1c0426246678e061312090c68d0241001e33380069d1714b42cd4e5b8332396a729c05b1ca538e60398e389c9b01847264e2b836a38aa6fac39b1be938060308e008cc70e54331457586ca15d20afc62f02bd1cbe1ca872e80f70e5403d46c780e61b1a095c19b0255177e31885de844306e4110464d8c5e1932327c62f0c9d19463178650834f06640d341a9833206a20d7c199035d07560da81d487530e541d445978c66165a1e1c39707850ac60dd82b088b70e6c22d4e6b868e18e21d5c39507550e9e1ca83a69ccf13f47354e438afa399a6e8c36b1ba136ae03a8daa9b8f0e546e343b3864a0c7c176424d8ac60e3c72183b283bf15940d98e8303bd091e123831704990fa6265843085e70fa41cb848f05e536be26384cb08591aae2b186ab1b5e38b2744c5511ca9360e1b48d828dbb0acc0ad46b38d9a1aca355c1b3071e1aac36e81df076e0b5c23e81769d0f13ec1804e85810a3a0e6f885849c3b14f42b18e1c9d0318841c34e7f8e121bd63a386f488f306dc105446d88f211b273ec1b304b207721d2c38d074939ee0d981de9caf06cc2b28e569c8b06cc72982591c8939e62b18e049cef03a404041ef80e206dc17481ee9ceb158c1da4e738b06083a738c0e1004939060d98e409cdf15947254e6d8b1e1662708ce110cf939ae2de83009cd337dc03f43e780e60f9a234c46909c5109e21384e29ccf0e5c0398497078515b602a856c8e3b13c438e44d386c60bba219c183057a1b0a217c42f09a610ca39fc54108be17a2361c2db0d860212340c73f0d010fce2a583f28d9313dc28a43f388e60fca188c7530d920c42725c1b31c9539962a38d9e9cc70b647264e61832200f404c4e498b1a026238ac0611c9239322b6c56d010a17442ff87150d65397e30782f09cbb01840428e499c921aca370c34b04850eb61ca83ac8d07033c34186e09cb713a40d44e59862e09aa347c73f0d1d395e16c81de9cab0e5402383aa810b06cc042466b823e05921f3c573072e0f9c3354e538ace0ed2703c4fd0ca51c56366873a8db71d0438a8518892b125436d47318e7e1cc2043c1b300aa02162b68e068003021400080869ca30e3401783a487e70e541f94e4f8ade) (ReplayFast.packedGroup 6 0x39407387f913773e6c4f247f99f4a1fe2400c0f914b629bc4008e69137528d627084d7099e13744f882271cc5284e07c880114de296c51a8e691426296a51ac9bb146a29ee55785c3156928d612a85c7165d284e52b825514f526ee21485c7162103e618c832b1b96090c5378a5b14ee26ec07c8a031c3e10247ca4a019512094c50040f986560c646e5824314ee03e4430c5231bed03e65378a5b137603e4190832b04d6200418c8dcb048602c453b819b033a3c9c4308a35004a284c7d28227151e0f4c54a4fa5811a21e2509c4e109ae284a793c19b033a0e54020802490c329bc52d89bb01f20cac40083191b96090c058819b0332067451a88610049284e732843093770cac18c8dcb048629bc52d8a7709c2135c2188e6510ff171c4fa48019f4e0ec418c832b1b96090c53780b114b629dc50989bb1cd23c9c40083cd078e2bea400c0f903322004430c091011a2184057887e900303e40cd819d10020092793c0f90336067402080251e4e20064008fa5044e02543b74fa58b8e2a52400c8011f37089c5294f2786320c9c1e283cd1e4e2a542388473044e2ccc51882d3057e1fea734ca770b1e0c641958dcb04863e8a509c3b109c2135c2e38a1313e937de29885a09b9702c453b819d033606d401f80250a5e29362a98598946b0e5c5354a139cca10aa4fcc2430a3927b60408df71c81279e2e28af693bb01547348e4093a3107450740b1816229cc0ce819b06320cac4e88243036a29dc2a381c71f4a00924eac44d01c9274628e8a76938b00b401489e68cff0f2c33f430780920c1a33fc41b162102c653b832b03360c640ce80b10cfe27144e68dcb0486387a4e6c41b139a0f5c1e88fba939b27441e489cc938b29dc33f858f01620cac0cd8319033a1d742a88dcb1373090c2d0475d8eba0f5c1ec8af68ebb27541e989cc8cff296c1d2c5c314f502c652d89b91f7a39cc4e2802901ea02c41d286619f1e04c21d2c0b11372296c7de8e73138a06740cd81b5072e009402480f506560c8420e8dbf074a19dc6ba868f07c6170c50980510e022ad42c087370d8e11f45098a35149a1c0408f817d156a059416b8dba874b00a40028e77010205ec0298fb113f104c62e18b16816326e452d8fbd1ce6271407a8029033a066c6e58a770aa606d40cc858f13ba3eec1c6853d0842106c504809b00a239dc33c86d90cfe0e9422e859d0446071c0e280b1004a0574515813102761d7433049dd9372296c7de8e73138a03d47db49c5833a066c6e58a5b13da27144fb802f083627c47c78f9b13b93f061f68471074d3efe2e389f29f7b39cc53b85531cda296c2e385c3164d3ede0148f8e93bb03bc07a89e2938b170c52d49bb89c2135c21549b994b626e42e189dc8d07026c0758682937326e44e68a5b1376171c4ea49bb883627442108e1d00b626ea4dcc9b914b6066c0ce8dcb138a3b342e18dc513ba1c6c0ce819b1b96271429f8e2d1f6d3eee20d8af29f73066c0cc804902ad3ede4e885c7083627527dac58f1bf13ece0da81b7040d3ec60cd8faf892205ca7d6c53d0a7e2b040268a8a9f5715842c24fa98aa20fb41d54fa794ee14847d2c52f0b313e8e2a3859a9f430aec16d88189f3f014c0be807e9f3b29ac1e48a729f3703ec21089f29f330f642148b109f2f10745934f91833a3e42097c12f000d280e501825704a62ad2501c4e109ae133c26e8a0304aa28527cacaa304a6281a7c9cdf701013e4608480e49f1f158c6f74f8d93ee170c4f447f9833606743fc87f700493e2e05781a49f13078c10649af9b1e18ea2cac6330b2a138a183c2c91ee108be27784f1135d08ae117830704553e1e06684349f0b0d0c05481a49a7b13c44a44bb19a7a2ec41e58d489f07079c1784deb8bce18f46f584649f0302247bfc2950235119622984649efb182c7bdc36b1ef313f43274f778c420bc27bac14705a108b619b827904593dce2a7859b0a5a17c27b8c55703a907960f2820484e7182427d864e84df09cc18f826e9cb7052472d4f4586a23d127b7c6091ccd3db66d98dc2845b084c1164f6b83c60ecc1364f6986ce19647ac4f67814e069a22bc21304f61c12095c457025536761b28d9c9ecb0d941a6865b07053d8e13e8213015e08b27a0cf410e913d8615a83109ebf16946b840a5880e02927aec365052e0dfa7a2c147034d3c560968f149deb0d947a24eb986863bd42f3869f1d713b5e1098ed69eb7049c2ecc5d908b53d661a483828d9319643644f5786221ad41144f5589ce3c4a7a9c36507053d461a48ee09e9f02b42074f4d83c609b27a5c0df04e13d2632b83869e8f0d341c14f45852e359a7a1c21304fa08b27a0c6f708c9036620380d89e7f0d6c3214f3d86c60dfa784c0df04d51c9e1a085e70c711c9639285cb097e3c243934f3b8b5e35c279cc1c5054e0b2a798c0bb1e613cde10b829101be16f41b682709e6b07141654f338b5e1912798c0b50049036606c80a49e5f0a6c796c1c504093cae15282ce9e5335fc31c4f278aa20eb26c5cd8b0c713c961b88f239afe18ea790c6cd08150b0e1a082c29e3f139c1bb4f1d86a6139c7764f1b868e18ea78cc147059d3c5e0e282cc9dfb0d2c1478efc9e2b17841674f13889e2dca788c06d00493c3e2d787249dcf147c7734f0d888635c2785c31f1b110b0e161863a870b))) (q (ReplayFast.packedGroup 6 0x19dc557868f0b021cdc6d586c708fa0b5c3358a4681f305ec0be8fb1148d013e07d80ef13a22c82013ca7300ee03e41cb804f004e1abc106404f83d203e4067804f038219841cb83b10d5e011c7dd8af68383033c07c804f072e0704357804715820e962e18b008383033c07c81e9009e29dc0e083a5164e170c56441c195822a8c34080551582281c07781c101010e962a88ebc83832b045018682809f07a407c80cf14ee06640ce84dd074a0024027806f0dbe106c70480c901ce088c120808103822a2c50086828dbf2b2436f8aaa874b13740f480f9074a198620d8aab00aa198420d84290dbf282c0778f930e010e9626e81e901f20e5c0678077074a2a7402a86df008a082236fc19b0332067470480250192039c0da822303822a2a1d2c68114060e9402886830daf03bc04046838cee35d471d8a7a8d0303341d2c5c30749137607c84dd019d198620d8ac889bb0e5c357804500ee083a1d2c4e109ae133c26e8f97142907a62e38a5a82630324120820881f3033c53b80f9026207a4013802f005a00ac0cc819d019209045478a1f0aa211cc1d741e9833206740f483a501ce030a1d2c5c703d23e3c53b8199033a2c34704810501922824111824100a22a4404086a3036107a653b858f03d20114004822301760e946e281b114a50e961d286df1cea29aa1d2c19d00ae01540288aa7141209a407241e9808a010c0238199018e039c1d286790102015c5798a2b152214f40f443a594ee37141d28a27151e14fc0e1859d057e153c58243a58a7a3e3c5158a9103d33ab4570413194ee06640ce8ac500ae04c40f480810cf219ec6e2871f074a03247d68e2c874b29dc111824103622a2a0f4c199033a07a2098c057033206740738131004e030a098c0e70332067406180e7074903e606780f901ce04c456280571c12009c1d2c5630332011454580c704460e92098c0e7033204c402b85630b8638240638027008a088c54c83a58362378c1da40f9819e0e943308a77004e00b42e18199033a03e454c43a5819e29dc0cc819d145e07a6013802d151603e612080c8819f025c067806d03d203e453d8a9c81f3025c067806d03d229dc4f980f9074a1a040148f8c8d03159404b804f0162020433b8d751c761a0412a8def15891a062b280b11bde2c5a1d2c097009e02c456689f5155e2cbc01489ec81f3025c00480f9074a2a2458843a587a21b5a0f4c0cf0842025c067806d13e602c40f483a5162227d455780291c9d0e964f980cf03d202c41d285631bde00a47df89e8874b27cc56285c7161907a61d28b2107a22c32067c9f3012e013c0588a7703d2154c3418b11158a28244f8809b0dae39dc33b8681019e095c7368b168daf0f141eb8dc715e51a0e04b804f01621a0c1e885631d8e158c1e889e31c0a2792341ca77159a283c4fa809700122a243418b2f03d217562a98e6c83d327cc04b804f016229dc4e280f9010219e46e281e916222b1451a81b1152107a605889c514ee27cc07c8f8f012e01dc10481e900e202c402789c514ee27cc07c80810cee378433c8dc5002e2b3454a89f5141e291c7578edd0d061b5c57d8543165e2cd42ea8b3281f337f404b800901f22ad41e88a8995120f3c5904ab596220f5c5798e1f02612a261e883cb1f522bea517c0f9158a2b3456a855f1bdd284e1ee84d893ef2b341eb8ac093e7025c03a80770419279e1ee8dc693cb39dc4f249bb9b6618ea4dcc6ff0c75125624a873e84bf097c21a48018336067440048e383360674297853100491df627084d71bb6025a3b9c6a31b591d9e2aa8fc08ec70f2c1da46af833606740db8075004907062a280391be607021fdc18100010e961e78f9881f32b341e88ac48163025c52d89e501d603d44fe80631381025e04b80b101f21abc1fd8a5b13ca0e94075842113f9025e05886af012a024452d832b03360c640ce8097004a06d412189bb0edd025e07c80b10d5e0f9453b887f012e02541fd83c506560c640cc87630ece27945328a7314d614f43be8243015e1dca3bec319064207cc52b837f14be01843be82f903bd0e961d28a728d5f29dc18c832b01621abc01f89f88d5f066c0ce86af1003148429180248d5f29dc058832b03360c640ce88e3004a14bc357820113711abe0ce819b11c600942978a770b3a27940ce819b11c600941cb8a77016203e443f8a5b09c20cac18c84d70642090c0f989f313ce2bcc551856300c2200443f8aa308421abc50349f3872e2abc588856f00c227cc21086af141d27ce1cb84e10656135c190880093cf0e5c195832113ce09b47c88a0310220f2409849e7872e0cac190842104d6279c1e48aa71412159475849e786320c84408828106fe20c2471ca7706560c640da8531137121fe2a8804107e20eaa43dcf9d14c920061368f91086903e605880f9036e21fc4f98a7713ce163c52d832b03360c640ce81f30486200443d80250a42167243dcc7515ca0c640cc8327007a023451782cb0572238c055887a90ff02c407c81b71e4e296c43f81fb0b8e102457d487f816203e452d81fb10fd279e52d8a1313ce27d42e189f693cf296c05880f914262a240db8f270812279a544cb270b862c824f3c9e71601284e05881fb01f120064f9822718e91fe609c8dea81f302c452d832b06320c840ce8dcb048603e4509880104da) (q (ReplayFast.packedGroup 6 0x1b4432e8637067632b46f18acc87df0a941ad833b06ea1b446b68b1086030fbc180865d14f50c061f7862f06da376c1528d831a1e135c305830104c20bb26edc6371582366c58b43ef869e18dc6ed862f038a380c152860b06d62cbc4f682cb05de0bb42f785eb024601c40ab8173002213ec1f786529c07238c31b8b170da20cec6f188de962f0c0c1ba8339159b227c17c88f4854f0a9c16642d3864a0b4a202c2a51b060da431981ec829b17bc0a682d0843f087c2024975814e069231bc33b0516381431b82a513e617844ba835b13673ca41ba49758c6e0a9458b8369159a0a2c0f182ed0c160c3618689748c6f0a2c19d8deb01ce0acc2c48e05028e0d44566828b162e0cec56083750da2369c3758d6d1c0e26cc4ba8e030c6d381e0bc86211ccd38165668913146a237a701c4e9136e02b421e8df3873e104a36ec31d064a1b72562c1bb15892b361458acd0c7e197453d8b169a1f29746f94acd962e0acc0738589159a26cc32e8447051611441468d0e959b0a2c5664dfd8e521382566cacd162d37de0b082ee9be7296c6c14deb86b629ca6f1cd6d0d2e068c735812d0bc22b826edc9831b9737346cdc6d11adf35b45eec33b0c752cce319821b06612cbe1a781d30bda0b32588cb110c710b7e16f825a962f2ccc54e82a505160cec47183750da235b45978b16943f1c0c48946378c6e06bc2f080a7143e3dd259ac21304512cce54e828b054a238c1a7833b06ea1b446b6880111be2cbe51389f2964f17840e28f7496430cec5394b178da21a5c5864b118bc227b2586c9131f0a237a582c589128d2c06109870481c7038c7384afb83360a9c6c04af3868e2bcc0d14af783a2052c1684af38e5239aa56ac6b90d352a460a0814f0049238e1ac89228b132b544ad858906760a2c548860b11c52a46145833b11c60dac703480583ae37522c4c95b15222b542c4880505162b9619d863b0e9e19d46e6830d12bd20164028a9c91c72aac5394805854a184e31389ec87df15ec0db83ef0a6e086c198824b0086238a2c4c8050b12184c3058a9d9556205619d8814900b20141458a9c900b163419d88050c5a182c5558815851629ca402c5eb100a192c5428814900b129c25c8ce7195a3dec0ba880518852b860e282d0902b15dc1a7862f1b260cec2f085b10a6e0a2c40a8f291b992b564ad828b159b0cec733860b06572b0453940d1864a0c5c19580d095930c9418b82cc900b0b7449e4495892a00da401c803100a14da154c2a90bd62f722cbc6091d0d10162028596958b0a9c01246138bda18b2308c6130c212ad61bb8ab5035903466c980d106612b061ab893c850b09fc142895e95570d64555448582c6121255ac04301892abe142830c95570d5c4bd4a2f945e0b4a553c3311b26086c29b4aa3808e0eba54ec2a1193916e62dc853695232a444ad4a9984fe3732308c6110a6d2a464c6833b05162a444bc8a959e463732548c98d05160cec31d874f0cea0dd41ab8987151f182c7334a8b86ae363a544c67506e529ee1468c9c861b0cec6e187050e9e0c3433a837494e73c8c1ba422d8d7208b24e8c35113a1295e2218d6f0c75291e6b6863a946b36643948f8494630be465641ed8a6e18340f682ec945f0c941254a2b854a27b2513c5e10c71287e0de822a8c1b18143068536942b0d441bb4a0f838a083a505c3471e0d26be19d89ae9413151470a4a0787923872501c555074d28061b08f3293fb13bc6c245438a763eaa0b2c54302c91d8e02b87628ff30d043fc49f781b63e024fac02b1f3d27ce1a88f1893e30cfc6cd4005805200124f6c34f1e2d27a602a8ebe832f01647254121832e048239ac17f0e6927961a18f8a8e470d7c391454180e63ec201bc0370a81278e0328e6e93bb0d4c77649d189d23bfa390c04b0e4127360398ec083570d340d540458aa601120e0c55503811cde03a8736938b01347154885887e141a400c3470d2e35b40d18f151cd51df609a875d868e068a3a0c1e31c4d1c8e2798ef68e0313dc1b5864e8dbf13c428246dd854e19fa363c0bd1e891abe30582ee8d2713bc282468f854a0d3c79a42df9ad6191432084c105be0c42321c6930c851a0e1b48ee48d030c9418a81c5048919fe1368271013a3c42330c34f0cc119ae1a781c50cc33c0c78b45678d3e1d3c31d447b8c121932218c47b086113861a381a489bb02ac0d2447b9c2e01bc2154045808a09040ea43ef8a9e3ed21d2c02d0a7e1c8a0e1c6d91b8a1b720e0c04b08f506760328123031605da0b2c2bf0385033e2a88fc0812f382404b402782ca009c03483a514ee238c400859881630bbc6d54027804e27041d281c1074a0fbc0678a7706560c8443f819d0162025c033806304d6138426e8a5a89c3018c4fe44dd80ce21ec52b8253011222121f7c16507f207041d2c0090076025a0e0c77d0382382203fc06100fd07a603085668383138426b8103085906760868e0882cb009c4e040b181ce382405841318032380a07cc3ef09b1009e01380cf8c562a1203fc56f0e81013e350868f02c9009e03b8a77019e009c1e28e8913ee013c1eb875d139a0e92027c027019e29dc1e28e8913ee01dc0cc819d15f60f2c5888397009e1abc098404f87aa2c841e58b11005e0f1419583210012010c027867f14622cbc20e8a0f04e2014407c807f13ba) (ReplayFast.packedGroup 6 0x3e960b481eb05e1287e50f893c826316dc098853686f3018c1bc8098870b078c1d98682867f0d341c2430d861a05e419f4f3588a210ba19fc33f1e6a096c65689471f4a3c6619d8f18867f0cfc186834d1a1d287e50f88b29f5b02fc7d4c145034d2f265e48b7501d22f8a098c131003e03927c9c4fd0836057a79acf7d0619176e2ed82b08e83059c3a046d58daa1c8a76ac33b05ea1c9c757cd7f0e892c5e0998f34844b0cf411282bb056a3b52186cf93162e0dbc1458eaf04b6265c19a830d051a3c644c1430d85160c327d2c97905ea25ea7cfcf2306052c5e58b8f929bd70cec6f543018602378a6f2c57d1bc910f621e81009f3b04e42324f9b87f239827ccc51b0aa63bfa7cbc00b0036056a7cac4a708a13e4e4a386cb16013c4612d8f11158226ba7c8c1c9040d3e361ac833914e517562ea82429f1704cc0aa8bfe8b6f007400b80e48b630dac27e85b70b62194a7c3c60b0ca53e161478f8186960e127bdc34b05320e122dbc4fd0a6e18442db86529ef3291c3684751855a0bb2160c2a305810fa626383e88bbf0a340f183690ea10f961f2809888b311642ef4e499c92081226ec01b001a030a161c5e702720b0a19fc25b1262237c19f84dc9eeb0d2c14c8f3c9e6b04e447f4ead868218ea394cead0e521c9a3adc3470eb52a2617d872513e11d6e3aa875b03462a22799c03b01853ca628d85be85cb058c1724f2785560bba5e1c13b178515ce2b9853695ab3d0c56a8f8a9e333c8c54c4f1586d6182c32b864e9e2324c4783c2f512793bb61b5860b0cae3de20d1c34703451d06155874085cb0d7c2fa82e50e453af62a6824683471a5c6b681a3057a39aa756c33f0276068a717c6d1161b0d5c1b94a27807a05524b3c01d001e030a31bc0f116e916e609a8b508b6716cc2dc45898b2210d22a7c00902ad0cae167804905990c0600980090189096e12d832b151e256c195825b06d238bc1808947067619745438a85144e0a942c48edd12260d4436885bb1b4e33742a786ba8b13244c4a38b0d068a363476e432b86023ab4513858912ce26641a2832a8b130c047568a270b1218dc1a2894711662b04582c2f91e4918de18089128b133ab42c4863f06020acc0738637160a2694223851d08a23322366c4130d9a370a756c25b0b120db475e4ae582ea30ca2c4cae51c5e24f44a388b305f21622717c25b1b970d246ce4ae586022b9459ac65d1603147466e4ae595ca0d446ce825a95cb0c045728b0104b60a4c6b34b0184b60c041b28ae58c6e25a451a88f8944f0a2c1448968943f058c4ab454f8a9e166a320c1b9036e09b2300c5530b3517b615285ed0bd607b22ddc6330c010cde2da85bb0a6d097619b837484b7096c12e828316020c041418dcb12d10976180895f0512096c572897c84b7096c32b825c84f71784096846484b70974180865d1226248c320836312b60d14109827b0b5e096a320c93d12b60d14109827b0b5e0b7c32048e59b8638bc78342858a3a325212ec25d0602039c15082851939201603981768c7b38bc31e4285850a3bb44be425d91ca0d44687825c8d770b3419881bd042208a212ec30111ca0d44489825d068a248c13d821312b616bc50f825b84b619063a1863a84b739dc6b586bb05be190412d893d0be6201250fc5af04260d1418e8363059a24f40de82df0d6a2cd212ec8e506a2343c18089131246256c13d82131cee0d142d78a270e861d2c35d86b90ce209747568a1e9e0f02b41154f03873e1184261c4c308153bfe103820f00ce36ea77bc03d02ad3bb613f827b12d13b962a98d9e91cb3b1c18088e908ae239216fc3610d760b7a76ec35b06e93b1e1a384dd89ba159e1a385669d830d741884ebf86ce3af632b8f589d5f197464e4ead81da172a34dc0a904260a0c34d44d3854a134a743c7431ad62c4234dcf850d361ae438140fd815203f273bc36112b50ffe375868b081e03fc1ff8f868e4b36341b9469188860a0c1b085af0e49062634881889ce30ce4737c135034539a611b82ca9cc7018c033826a9c57004401181569bbb15ec2df43019bba0c041b28e2a9c9f35b431a4e4b868e137271dc5e105990c0618089471bba0d8c18f831d069e0a6471d81c513da09142a783870c4a083c0338e9b1b7538ee14c8ddd063a07144f6873d040d38ae180894684eb16f413a4e1f99160b6c6564ba987922ea2523c347148d38761a7814f017e069a70acd6b0e45382663e8be304b2325a702c4c7099610d2701c54f048d37de0508e17049137761808ddd1bed29ee1a7803d007629ea6fbc34f06fe251a6f1c03b01310de600580e481fb13841bc80fc858b0b1419841d1869e07440a782ca9bbb0c0414c89469bb70a9430582ec9b031d543204d0f86ce0e0a54ec0271b051b760e9866088df019c237430186de2c5c18045898cba32b2180c0e70c6e0acc2c48a9d042e0c040cc834f038a0a341228d89017e37742a385990c6614bc298858f0dba36041b6895a962313cc5004a9d86762c4454e4b1786762c461458dea953b0d3c31b82b301ce16240e28a9d054a27b4165812d05160cec51387490e9e11dc33a8a9906ea22f44c1897f06aa01f43058df703092b3619d8f2494f7362419282ca86030a2c1804405854a2cbc6c1863108090fbe1ab82f906e50c0618083ef0c6e0c041ad863f162e)))) (q (q (ReplayFast.packedGroup 6 0x18cc26f832f09aa13340da8de519b62b9c2bc8b3b073a17044168b2507ba122c38a8471146610cc59e4841908a2b7c57388410b0e2ba24e4c02901ee0202422caa1108a2b8c4e48ae9032e272c02a8a069393065c4e5884515c60f2c55081ff157e277c2b889c893bf2afc55089bf13933a8457649bf8c6618bc2df807f849e01fa422c6330c6206d41cb884115d215342b94841832e160c10684db15d506760ce84db14f120b65568aa513ce2aa226dc63309b519960cb856d8c66276c26dc2390c01125e29b855313b507661eb8ec4833b065c1068587036a0ca419182eb032e08342a686230c6618c426a84db15ce14dc1cb84990c5218ac2c6819d03b2125c58f86650796290c56f8b0708fe15b2332c9cb137e0b6c23f882c892f277c58e83cb161107664e48aa907962a920cec4d509b60e5c24c832906460bac317882b108221142fa8af115760b645284197833a065c1e281fd06360c8c317849703b20edc3328b1f13f7144c390c37f0cb919961e48a66892f06740fe84970cc91c562ac87208ccb29c42e38a5c892f06740fe841b14ba170c53e43b7876e0f341e98af4876f2c3c1e48af883b300fc2ac83aa833b080453a4197840206740ec8197162507660ce8201158607cc7498ab0832f06741008ac31aea2ba40f98ab103fa2b3c1db8a490c6218bc3328a1104a601640cb81d9010a157416b8497166d199610081f303fa06745678397158635d45748ab10c66137c19784d5099a06d42148b310ad209540ed866505b6379459b46658aa62cb21dbc05d0cca0b647208b1303b2284c598419d958637846ba81fd03e628fc0ce83b71c8a159438a8a4113f6285c52882db1c9a076c52282550852293a50bc2f31c02291238ac5651d5638f457882f31c022b8a1dbc1f314b106760f981fd158628fc38a871b0db20edc2ae8565033a3fd21dbc1f303fa2b0c51f8d750c6218bc54f8ab71c8a39ec16b8a17076e15f62be8497892e185a1dbcde11aea390473d82d70c6218bc1db86170aee380458c43b788fa0edc5364a17958635d47208a17140a2bb42148e9315c5285e5618d751c8237840428a17168a10a47008b1c956f2a7c0f98ac31bc22adc1da8aa8956f07cc0fe8ac3147e1c5438d86d9033a15e455b419d86520c8c0f98b0305da0e5c3198631036a2b9c29b8aa50aae2ae401b8a2309220672581c3970c66137c19784d5099a06d45818de4953f2a7c17981f31fe52a7e0f98a9f1fe729b40308a58956f170c55b4b038aa62aca54fc1f306520c8c1768e90947f35d41918329153e2afc72b8a3f16060bb456e82db1c9a2b1c748c491031e05d2581cde10c66137c19784d5099a06d47008ac715b70e5c6f2855315a52b0e0fe81f304021c645818acf153e15947478adb0b0a14f471f8ac296071c640fe81f304021c5453a4ae78c6618c40da83950ab214da509c2530852284238ac03f0c6618c40da8715072e2b9c2ac85370af2170c2e38b3b14262ca2573c3970c6618c40da8ae70a6e15742bc8e910b862c0a573c5530aae21fc2b28ab290ff3a3c59e4715865a0c8c43f8ff31fea1c54127826b15ce171c2108aac95cf3a3c03f8b1b0c4e2c7a38acff50e2a2b8c55085c715ce10843a38a049feb158c2b28aa88e2b18cc31787150aee16fa38ace8f1fea1c545a38b498c4e2d2238ac2db1db214f438a8af49feb2aa47f88aa49fe700fc2ac83f5075521fe43f85c3163121fe2e18b3b1fe22c0c43f85c71651121e2878486937710fc4dd4ff18a7a0f247164f41869a069a1dcc05f08fe0ee224ac2bd092939fe2d7871c8dbb1bc428246a38d463ada321c4f10c85153e00a854e8d830d247f2838288cb13bc2328e7f0a050b9615182e484bb0a1c12e46ab86760a1c791825c8b6b084c3608a0088b31c9c2f38f4082cb00d40b242af855e116210fc5b5043d19fe03086aa8c83190433f41a5867206922a4c5490db93fbe2488bc09fdb0c4c1774feb926a1c8c4a44725897212a41e141a58e4a06927f4c4f109de25625e4c4f110ed2f0603983c2969b160429b40eb979203ac5a680f5178118de245820a81e718dc0798b4d01f62fa2026c04d07513f9e28d83c28c87190c2834fe5863a0c4c1664fe3803600340624fe1824e055a7edc1b51fb53f7e26a84df08553f7619c81a49fb706e41224edd86763b727ecc057140d3f5e4f2869f0e9e370a7eacdc310c915566e383a70cc615541684047808e0ea27e9c8fb0156224a4d9c35b13653f466d5820a945f0d8c1b28daa809b0134517414f8c4e0b42023c351029e011c0d34fcf86a22b1416782cd036a2a4223cc1b508f13f367e68864954706d45514fcd93ca217a7e5c0ab119d2f8e48589e511ad03ce31b80ef01e62df2005c00b00120392553c34f154d2a8e0db820481db154455140eb81de03ac5a540e997c603b45e880e916f903b607680f116952f8e5f48bc101ee2d3231bcbe30c6e324a74bc62f054a3a5a517c34f008e012c5174fc98786149c22d425784ae094c64349b3867626ca3e2cdc30f893f1e436845712153f1637885089f8713a44ee4fc18536024c08984210239057600a800902b936364f28d8d04b91ade7a186b714013dfe0498f7e9f7f0d6c4ad4fbd8626193a56ac0af15a93eee6cb8a009f633ec41c34fb783c63c226cbcd970c753ec6186829f10e9) (q (ReplayFast.packedGroup 6 0x3b3463f81f318e11aa62f48395072e32bc255869919660f445bc819f05661ca442486d90d52300a36cc023002206440aa46a9826612cc3d046a58bd20e541cb8caf095619fc34c8cb307a22de465883c5003213845e686970d3e0434384874f1cc214247358c030aae0af464f45e9895617a41e486990a5e14842cc8cd28bd312ac1e283970cfe32ec34c8cbd198a0f5c5bd83970c42189c6618ca1198217442b0853d033e0e5c2f48c7303fa07cc6488c810d4a0e5c00c80111cc2377c6028735186d1a961cb810d02122f3c7588be68bd30e5c011801100720aec75b86a50e5a1cfc2f48e9918091a661cb86990c56331234cc699079618ac5c386230c52339c6728cad040207ec63d8c8b1c3e00e47268d771d6d1a661ca862b197119fe25586650c5619f61cb83950cfa32bc1e68cb28cfb0f1c1e98cbc8ccb0e5c1ca8cb9078e331232fc3d717510b4e29785290a4214cc78d874d0ce61d744f2812d10060d3c0e282d31b11159e2b3875c8afb0a046e644db9e423c6a255c4ab0afa197c26d87e1033e199433e8c07097238aa33ec849026a12e43d046658afa197c25588490e52155c22687e08cbf136c2aec2e914de29c42868cd089571f84255855c8aff0a94400455d8afa157426d87e10a5e14842268599199115f61da84db0a1115ce377840a8a2f0e5465844db8fc20d1c26d8517094e12d425c84b1109e1e8442484530ae51436288850d1b0d15ce73781350adb1a6437b84628a2f291c38484a70a2e14122aecec70f0d155e3c3825b1049145e27787e889b710240f044978bc204b457944338c5e13dc6c343fb8a0a0ed6523870885d3144c54282e8873b0d1c4dc850885d3144c285850f150e361a11cc0a703c337f478d41df80a600b40c0808283b3163c794859883970d1c6c78f1a833b137c710419780b639d20c6c0571ce903ee38c8de10ac61d8a058c0570056060c041408794da0f444e1408196262bf41e38b22806f1acc0f04001865a0c8c1948197010e07d40f88001078a00dc2c0873715ce02c407d89d907aa020459140fb878a1cdc2c0832d06460ca41eb83d30102275a058c3c50e6e160419683230652273c57e83d915f202066df8fef091e02c2000c001006d0016029818103b100060da808703d2154c0f88ad3036a021c0f4855300022c9404085c308362cea000c005010e07c40fa81b50002155c0f48239162500de0028a6c8003001404381b5000215640f48a6c800302040ef81cb010e07c41748553039e07345758aff15a62cf443f80fb0e361c7c36c867b031a00dc1fd800108ba28cc0ce8a4a85d30204002808703e206d40f482398b8e2b1a0f4c6330c620e5c5a641df800a021c0f8863309be0cbc26a84cd036a077c2e38561158e2b6c56e41df800a021c0f881f50c622b3c5898b2d0b8a0e5c2a98fb51661072e0028087032e18cc31881b513a60e5c2c08496800b065c0028633149a276a077c49303d100160028081810e07d453a4005810e07c43198631000a0e542ac8df90c6602042e1859916750206319859915a501162e385c115ad00161e88057010e07c40ef8005157e2b7c5778045039607147f8802f0e3e19ec04080e701ea03bc4f58e131409001602b8a07000901162ab86310be211747f88da1031900160ef8b07000a05ec0c181811452290c23a86a8800b077c58383d10ac6015c1da86e50cfa020c002802b13de2bfc51482c9008907a6318862f0afe0ba430b41df87a2158c02b8238831b14f41eb8e50810f06340438a74833b05ec70c418d8b0e06d42a6817703fe063442086330c622b9c29b819d0c562c7a0cec323065206741e5862305da077c2c6882b05b618ac55e41df95762b7419683230b1a26fc1368b4504aa20420cec62b16150636043819713b218ac4f041778c6618c41cb8572810f065c2c1820d0cca07a40cb8583041a021c02b8a0702ed021e0f481970b060834043817789b62bfa043c1970b06083429e83d7010e1b6438d8ed90739021e0ce88410aba021c1eb853d1ca211740c6867b0e3e161476c8517157205dc24a8a22831b0674420855d010e0f5c0c6843303be2ae401b8a2283bf0f5c29e86310c5e01540ef81d905ae060c2be8a2c831b14f41eb8e5108ba0674420855d010e048c0bb805503be076416b817b14da124440241778246012431984df065e135426681b515522aec1cb8e431bca12e40e6815a810f0f5c29e8323065217cc2b082ed0b0a1c6c38c86d91aea021c5548ab900e600dc5118491024606340bb455d87ae14f431986310aae15742b085850e361c6436c8d751ca2021c22e85f1038a1684559455d8aae0f5c29e863309be18c419784d5099a06d42b683970a6e37942ae85850e361c7c36c867b1ca210cc22e82c90be115b630e8b1c88672aec51c8055030607621cec4db156507a61ce843307a2015c0f4856d1572189c55e456d95ce157411cc65f1d1d07a6219839d15ce065c2c1820d033a15b42bb861d15ce157418d832903d20b3c4e2823907a21c5459e41e987a22b9c2ae8123031a11cc24583ed105a2ca459581e90a762834035867e905b0f4474987191d1e17045a1456d873a10cc1e88ae70aba21042b68b49168e1c5674a8e8e8adb0f4472e4433832e160c332820c873b065c2c1820d0ada065c2c1820d1082136c58a8559072a) (ReplayFast.packedGroup 6 0x26c3f7801904421efa00cc09b0fde00443d58269086e099a008c011053e0a4c1a683990a5e14a429085330261004604d807f069a0e2c1cb802300320e6c79e801102e2007c25d8e810931007e27c84ba80230d341348011089a0e62008c07f071609a401180190022007c1328f4102b63aa44ea407f869a066412684e91b0e04bc74689d104d2369408780110a420754096809b0fde13b41c58269086e008c00c84f902e6141c385847708ea0ee479e807e87733db43ca412f89d20d3400f8ab480ff1f3c097807f187e0aec6174399806e0e5c00f8e0515690e2e1c58269013612e4228439586c216d21c5c29f006e0e2c1b28d9d062e3d2a1c5cef30c56024c14f85290a420064008820f041a07547648dba85d30d3479e42698a5e14842ce8cc9013610fc3f7426789e23db2132c011003e0414062424d8a5e14842d08001072e0e5458a8a9715fe2d043158627165a2bac59e82bb1411076e1e683d9173d067604d87ee830f0d241c041098cfe27c201bc03705d200dc1dc8824812f195428a407f825e061a030c29d06963c0201bc5290a5e16fc3698397073200dc27a842d04d2099406f80610032004425b84b5013201fc221855c80ff1dfc21d87c480c3025c00c801100c20f1425b8099040a000408440618c5612d41c58432806f1b4c01b862b0fde10fc66840378fde10fc28b852f0a42166429485bf0da6093c1cb8d5f0cba1884313819d00fe33ec6ac8d491a5e15bc0308e0105b600dc372407f849e0e5c1ca8e1b00fe34dc6a68d2919f214f416d8ed91be2076a0cec5290a5e16fc1b287ef0a421664369839700460e64299826904c2099c216819d09ae13b428084ab0696091419881c5070a0ac203fc07f072a340467a8cf719fe14f42e884951826281c126805700be11f45c589e3188d145e3f7852f0a421664222871d0da6145c369852f0a4216641cb8d4b079214bc29085990da6355a38ec6d30c56357a369c41f0da6143c28984328da71b4c294852f0b7e1fbc21b85090aea12aa369c7ef086e14243848d6d0b4a1b4c5ee883c8da71c741ad87dc8cfb0d0c56a45e989e21fd2275c001065a0c6c1478244899f0d346ce4489869a0dfa215c09b05d308843f742d39ade1c22110c2d3004600643b685e9044205c43dc87910faa1f3c3ee87e905ee0cd42778b0d05cf1b7436942219efa08842f4876d151e1f243e787dd0fd20b9c1a0835909de2faa173c7c905021f72110c39b072e182c27d84990bd20b4c24f862b094e10ac244862f06d62a3c27f80110046056c17485210cfa13ac11081a70e5a0b9c086810f03aa0812174c397072a361c1bb887b05d10886297801f099e13ac198872d044112261cd839709f6126431784ff07320c6424484eb06a619f421b8509095712ac384467d8fc219f41cb8395196232ec1e48cc68bd30b4c31784ff004600641cc85e906320d443b186a902e6127c27584888ec70b4c2f483510f16008c00c81710f7220ac3b1478b80b61e2a2f4c2d30f4e17a441587908bd314bc0118019003e0dac30586a91baa0a940b9849f0c4e0b3c1668fb90bd23a5a415c2d308560e5c0118019072a05c43dc812f09fa18ac41587e1186e30d41e48c3a90570e5c1cc8395089a0ff42168103178a30d42048c388f730e5c1cd882a8f4f0b4c3b687a706d61e443dc87dc905713ec30484988f7328c43ea47a784e60064169802302e61aa43c8812f004600640b98c42825f04bc3ea476d80320b4c011865706ce09cc0b98eed0f221d8e3ea812f188510ae27f87630fba0cec4dd84ef0fd23e5421547638eda1124169879106ce195c13987e909de20143d387631eb21f3a169c82b095220c4416805b05a61ee4420c33b106920c629785210b3212e425984a9100a20c419d87e9106b13bc4dd466d8cda2f72418c395106220d41cf8cb4900b0d9c402482d8cae3bca415c4b909fe1144215c4fd072e00641cc801f1bd210aa412c05b0f4d1f161cb83950f8a2ec41e4881187a22e82402c6571e8d1f161cb83951a6e197c6a447b585f230ca0c4ce6f026a06223d9c6ef0e191e865ef83728f0f35ec38447638a0636a44f8475f83c6081a39fc5e718191cb6011801106a602f47e1815b034d1c56109827d14151b661a48f2a8d5f024c0c946a9854a0dac35746a58676362a34cc33b07dd0bae152836305d519fe6d485088ccb1c246b687268bd307140f182208ad70dac6ed45578882141a286c4f11e7d12ae6b687c4886714bc29083990736166453b8b4109c5025e00c8011012d0ee60cc84e708650e2e27382e980b61ed2169c05b0f65032e04282db01960bf20cfc56b077104be0b187e88137016c7d382e9025e12d404d87b509ce067c1cb8a6d0a19067e04d84330a5e14a41cb8399073613d42718fdf085a16fc13489bf14b104be04d8fa707320e6c54384b50f6a139c27a84e281370e5c04d405b872e12ac02d809b813604bc0848a6b078e1572097c39714da0f2434c8a7482131434332855c81370e545338cb914ca143202dc67f073a1a942f48395072e32bc255867f0d3232cc1e88b7919620e2c3af86a90aae04440848c8f17ca016c04d80930f421b640cf8c03006204ba0cfc4ab072a17a41cb8caf0cfe1a6465983d116f21aa42ab8cb10222024c41286a5014e067c715847505a51b6635886a71c8a))) (q (ReplayFast.packedGroup 6 0xf2c60145a796b22d5c5a983c916ba18a45aa82bb16c116763ba87af00fa16e20b5c16b1cbd16061ab81ca8adf1d3c33a805a8aaf155c17b82f50f35155e3cb82f9103914de0078021037606d416682cb0bde055a062c0e70a62148c0078017003a155c29b85e1018a0ca4060859b17a903163e585370aae039c00781b5003a03145e382bb179514de07381b7036a15bc1b183690b02167429b80e70b4d16c6007801d0189169e0db800f0c3a377c178459d81ce15bc1b183690b1a0a847d94581854208122b7c537036e06ec30e82ec8a6f14c429185368abb1fec3c981330f51156e29885230b36329a2abc0ad0f81150e63b8227192914de2cd8cd88a531e240548792811f023c0e38204815702b405588e680d701ac0398dae89bf137c5b58c5303062fea26fc4df16b6060460b44df82fe05f45cb44d78026002406144d586b209e46c6409789ee025a255c39f1a7d0ac600d80150651038610b826b1b220ac412140a5842e02dc07080a4892b13dc32c83670c9d123e06f8f7e88f70d6c23ac335151108ce119823f066110ce75b85d10d421cc42ff442d85ba0b64677442b989a0b6c622440585721252008c09d00860042083c525054a149c28d810687c3182c38043b780a21b5a078cccf17e203c45c243ab9afe1a621d2c45309de120a041c0831c22150a19bc1051c2500460088d72865300447e7432380222a9a17ec01115890af60088a9084e300442d8425f802217b210ac011066d07b600885b281c7004407140d1802203420dfc011080906ce0088610831b00443204107802207b207ec0110c1903be0088f30819b004429b402580220092065c56500aa14fc01680cb1cf6033404182f71d4a3b62066c53f1c8d032e2b2853f1d05021627d847a810301041f083aa80eb03c46f74045950e1884040807509ae01142c18a870002081c194832305da000418d862f0c4e0b341db80850a26197452c8a5514c22a0c53f842106de06cc2b284ab05b6174453e82fd103626242d386db0d89021652c862706520c8c1768a6114fe09c4538806f07b2270c0838e911cc228f439a8a1c8103135c0228583150e000410386270c420004040836f14b2295453089ff150612ac02c80ca810309dc31383b700020ca418d82cd06461884176862f14b2295453089ff150629fc0d985650956016416d85d1010a261440d89890d5a3b746e286db0da23adc0df82151b4e00cc3814075808a135c54380750002296452a8a6113fe14fc02c8711010101d626b80450b06000403a820a81031884541407589ae01142c18001040e018c03b80cd09ae0114000831b0c5e0ca413b81071cc20b2c03a8a5914aa298450e85651b5a0ae46e2899113161c6c74789b280eb0004194831b059609dc2668a5514c20ddc50e82b911da222c14c80fd12c1011602284d70b0601d42158a5c80eb097c319862f1bb901160fb8081008a2a1c26b80750c4e0af41d280ef03190e96000832906360b2c0c98a3d1186270c0be8a1c831b00040c68ae315262c6c58e8a2d0a52150a0c6c3b7000238b438d87191b8a37840c689c7139636b44de4081950e000418d832903ee0204043c6270599020654384d704be02043138075000229b452a8a6709562822040c07506460ca40258473075a146c0408dd3002a048c6dd862105dd0206000817b14da29541d289c2808b2a1c26b8075008a07dc0434045885a097c54384d700ea160c319862f08ea144c2568433010237746f38551008911d618d832306fe2a1c317865c885b11d426b427194da0f34538425f950e135c03a84df09aa09c4130825e8733114c22c4271950e09c41cc8a8709ae01d47ef439986360c8c31789fa84e3135c0f18a8700ea3a7c54384df06361354191862f13f610b203ac31b064618bc19485810e6e3fbc24782ef1b5601d413084a30e4107a602083a880eb160c31383290e6e123c19185811fde0bbc6d58075036e07a42ab858300020cb4191862f0e4a128c299820f04e2037c04c803b0731155e000832d064618bc2ad8725094614cc10782710082037c04c453385261972297c7431b85070e091818b007a070a23ac58308e914a66e48dac8a431d3433989f08a2f0bd458644ab8956298226bca870c5629d2255c2bb14fd0af600084ab151a2a6c15e8a20895728dc15d82bf144912560bf88a688eb000410743b7800214fc29d8a9a81030edc0404433959e2b2c1e68ac6885729f42e18a74808b09dc0228b248773088c28e439b8a4616621ccc001065a0c6c4fc4397821a378a032c03d00ca062c04c4325851611246da424580220924122809d1b8102e61928317059502ce00880b901650e2e6198b7702fa3002158c0110aa63ed2134c00d1c69088665a845f19b1067637b86ec80230674008825904421fd212cc33b049b26e436f409b842e0a44138405b866a0bec1b9403789ee1932008c7dd00222092011c0cd00b5004604d87ef087e10ac2f481990046141c38387091ad635b475680370c6a178429785210b32004412c866a806f026c12687ee804700441a580370a5e1484011853306ca0a3c10b859909d60cc42ef8681056109962cc8cdc84b30a64008425785060d84787424d9016209c098c4f1140104be1b08e7e80ff322466f825917e1016e12b8e08803f02f4121401989e2155a008c05b0022) (q (ReplayFast.packedGroup 6 0x15742d1847b004206e40da82771e361d3433984e1014e090c1a787cb13e2053223dc5310a4609dc33587a2804306e40da8277003e1e8c13b8021067206e42ff85a10fa1008613b81b50372007c1b781b7002e00840dd847b06361904713849302e5168e2d1855c8b6b0db419845a38c22168c2d9c0c30f46055c3e585a705161e0c0aa87768b4f0ce435645a384ee1a021cdc5310735007e1a9801e8abb09dc060855c8b430da47db459f86760a0454a42658a62148c132456f8b862c82113c22719c20c4c2b7837b04c603022b7c227036e321c189856f06da0dac3238cdf0b3e0b6c654459f86aa20a4406859d85022c822b7c65d013e06d40dd8086844f0c4c0dd81b50ade089c324865d010e027a2b7c5310a560d9c706455d80ba1ff2113c3130a62148c113825504c714c4291864e844f14c429582630b7e0dac32581b7044e1f4212ac59b19b9008e0118e0917de09545f0455b8f62207400780211f161e6a072c0e50181155e1b2828f01c914de1458283101d0dce1ad8359102d095e279825685ff112473f416b8f5a16bc3de41558f461f2c007802102d605ec17d813302aa30020b5c1b705fe05ac3c642ff836e06ec1b9860b05fd0dce3f887cb0f4617a47f483391e461d6c322833906e60dd40d187090b8a141a1d7c60b075d14a61ac86aa82af0d3c2ab414d85161d82061c14d06de030c32a84f7096e055c7de853682af003c01081b5096e12b40ab861d05a105361b780c30f4605342f486ab0a52155a0a6c7a306de030c0da8557069e156c2f082d1025a1d7434b86d1029a3b722adc36f0186155c1a7814d1365155e0dd81b50a8b0b3424b82ca8a530d3c403447b869e14da22fc2fb1f3d092e17a833b151618e2113ce1f19cd062e061865c829b09dc02ec0c10a46003c00b81b5044e05ec3068fb3154616341ca805d056605341d6818b1cc20b420c5c1b7036a189430d8cf119d2341c68d8d0b05b6151401c8dce80bb0304113860d1f660e5402e861f1939017606082270c1a3ecc1ca8aa3036e01740c582f1049603143bb405d844e18347d98aa308f603041ca817b031e0172185c6251939089e2f6830b001e00840da801d08be055423d8c7b193a30442ae822701922f6223dc62b1f6511e63128fb288bf0c2c29885230b36325429b8313018206dc0dc8f0901d5116e2a18bd48617003c00b801d06163ecc19486250897218466e442d8a623ecc7d18ca686170c2c3c682fb0ab50c2e3fd8861050e3252161c56f06160b0a215c2a305850ebe0db81bb05ff0dac17642df99ae32742e38cd085b30d5c3e842b9842616bc16f405d9a0e06dc0da8c4f19e233a460a805d05b20ae401a86c305fe346c30d8d18872b0e5414582870edd0e563bd82890ff90c6e2ab881910520bec3cc42bf868a26ea075c0eb0fee0a1c40740eb84fa0a043fe40c1837606d4060831301d60b3439e8fb28497092c15f842b18910afe170842d19d9092e682842d189903ae12580c106ca0d8c1b387cb0fe21f4427887c70fe21f04298852b0a46166c2df80eb0b5e2ce2125c09f0fd503ae151834107290306060831b06fd03a66d484e08183009c6c98aa3069a0d2429881b7001e06e40da801d1f660e1c07486251f4603040818c95194e31dc6428cd904d62fb415d8253101103a62988fa3036a2f54653838718ee150c31287fb05763362072c1b903760d2c0138330813f030c110809f018612dc291800f002e008429a824b069a055425684b50be2026407283ad01d20afc03e80ea857f003c00e80c1004205543cb87610f1214a45e1879e849712dc0078021095a0ebc0ad8f1e813f092c78e809e8497030c1a582bf0a62148c0dc81b512ce166412543af804212dc00781550186196c29180170a6a06d425684b50be203941d6809901d21da403e85a30f2d0afe06182218cb63bca061c4b70a62148c00780210a6a06d422584e7018612b42f8815b06ee0d4c2d08c0b18ee0afc66c40c38896030c25b87751e3a12b42988523001e008429a85f102b620841d785a10442302a225c4b70a46003c010853502aa12b42f885b3089616d4410444b889604e409987b6889730342f387e281d71dd43b2878102661cfa074c1b516f22d442cf8b8308be2082072c00f0042056c29185350be21e7440f883f02721cfa061c0c301ce12dc0078017096a18ac04c84788187039c061809f89ea139c2518199096e003c0108535095a056c38b845b06ee0c6c1a9809f09c5030e07380c3004212dc00781550a56148c00b8535095a128c25a85f10b660f0c04c83ad01ca169c2ce8c0d0bce207a072c83308f62082061c4b701ce003c00b801d01d612d404c80c301d205e407240eb896e13dc25685230a6a18bc010800f01ce14c40dc8017036a007422581790b32030c04c85b701d60a841258313063209cc328845b082e143c27145b3896e16cc3cf46d39d5a2072362cc7b195a16e615c85b88d5b0bd42ff46818a62148c335c3530c9f16647ed40c5836e06d40628c9d191a31f463786250c3e32647d08c9a8c9b09dc5904641836e06ec6ec461184ee18360498aa28bff291c71745ed836e003c00b81b51c923eca23dc7b708f6212a2f4c35b0fe115be2b787268b730aec57945b58f461ca43e545b38f2e1ca43c445a7826a04e43d7459d836a167409c85a7180a) (ReplayFast.packedGroup 6 0xdb46c9833300a21ff441c84491ae216942cb883700ab13bc7b64051875e0b64326404f8072003c00b801d013e189c19440398ed21e8c51a87c0806b00d41a5837d089500d601a85310a46166453c8a771b2500d6291853106f60a6412a40318b623d12014ce8f1b923ada002c5ed19aa00a465b800507ae2e141e98ccf0792330c20d8cdf006a31e40fe8030806b32ac0028029196e17b466a83d3199e0f24661803907ae2e14027818f032231046078dad0d4235d47558c8903ee00d464d404f995600141e28029196e17b466a83d3199e0f24661803907ae2e140348035193607dc0888c891cc20264607800d1b5a1a846ba8eab1f5e310201ac5ed19aa00a465b800507a6333c1e485a1198500c62e18c9a800b00a465b804f19360014667840919b608ec5eb4005800a0f8c0148cb7006a2e142f6803119a9013e2f68cd50b86337c2e38ccf084217b466a80050b8e333c1f18cc30ac600a465b8035170a00bc7688bf080633f646614005800a333c0148cb70bda33542048bd719b6171c11d8c9a800b32ac0148cb7006a2e142f68cd5009e1c6438f80fb1aea330c33d80051882106c20e8bf100a200c42488736809f00a465b85ed19aa14f47168585198600e62f68cd50abe14da01ac5ed19aa00e46618563006a32240148cb703e631e4655804f1fe219a40e1404f9882017c2f68cd50052281c65b40398072326c2f68cd50b4e00e464d85ed0b4500e60788035807231e40fe8c9b009e330c01a874717e100d62f68cd5007231e40fe80351935013e01c8c7903fa326c2f6854919a900e62f68cd500721c6c0274039805232dc01c85ed19aa37141dc81b0809f00a47518cb68063322466f807f1d6500ae35181de805300c401483f5170900a6015802907e63352014c03107da00ac667802908e63b2c63c4029805232240278cc30ac600b403a8bf100da02c404040298aca00c41e2802b195600a40658c9b18f2033c02a8bd7046e0c1c6718e8f0e3237841e28e0107be330a067c56500620f14067802a80ab01541e289c907da333a014c04f1986158c01883c501da2f5c01480f51bdd03b601580ed19b5033e33d81c10e3e3a3c67140b1809e330c2b18031078a02c466f826103e231e401683ed199e01d45f880cf01ce03dc70b8bd6819f00b47c740b180620fb406740818b8e326a027c3df00633aec015c0311986047c0278c41010232ac0158c9b0bda335460780b119c63b3c39a80f1170902c608f8031198632ac2f68cd5181e38fc2388b8509160f44058877318f1047e0188cc3195617b466a8c0f078a0fd45c28057032d013e02780818bda335429f853b18f20204671404f8062330c65585ed19aa303c08f8c791b5a1a9c33d804f19c638fc5c283d10161013e65585ed19aa303c08f8c791b5a371438d80311986013c0158c9b1d9e3a3c5c283cd0082377c0888cce823f00c46618cab0056326c2f68cd5181e3b3c0fe8b8480630f7c01885fe819f1704667403187be32ac0158c9b0bda33546078031170a010471f8ce3019e310439a80f183ee3222067cddf1fde04442bc8ccf0b82337a018c04f195617b466a80311912033c06540319956303c03b85ed19aa36b4353867b07be2a0454189cd0e6e31040ef89f50062039c0788415090e1142027ccab0056326c2f68cd5181e158c2b2855f1986322466f83df03e2273439b81f704c231e4620847d170a36ac6d6805302fa047c16b804e819f17b466a81d700aa0f441ec8cc3199e106c06786a11aea0edc0ee40cf981e059467180cf19b50ede20e807e832f39e4058408188e2122a015c02b17e217b466a80358b8e333c2e184ea80630f6420e8cce805717b466a803100562e141f885a6805700c41e2802b18f217b466a8c0f006a0edc33c8cdb1b8a15440d882231b3e1572018c02b18f217b466a8031170a014466d8e8917ae3b6c2e385c307a2333c66f841b198500c602085b6805717b466a8c0f0ab20f74018802b17ae2e140f98c891c8a1ac437180811986065c66783f11ca90f761ee8b8503e60f745c285ed19aa322472286b10dc602046618197199e0fc46e340818ab202021eec5ed19aa303c2df8dc70c22330c1ee85a68c23371c1e28edf0cee37840288e748bff371c63c4075879e01d22f6c62b19cd16fe0c18caa8b6f136466d45a78b8e333a2d1ccd50b43106c2aec5c319bd15262e185c719be106c66745378836337a275c42119bd0ee61dc8cda8387303c0e1871a8927181415682ee81db11cc0764233800208ca23dc3d30cbd0b9617b82e4865b0da419642b1801a0ac21f0c3631ba9065e1e6819681a30c7c068439b8caa0f8212fc36904bd0136397804c865b0a547db42738a8e3e62023c9d1008d098e2a3854881a30cb406841a586ce195c139414d8f421412010c55d029a00820aac1b9037618bc1b38330829b09dc1314021804215740dc81b504ee0e6c7ed82470d3a0ccc1a9814d02aa14dc3bd415584ee124a0a6c7cb014e1e8c0a68359034a065405381b7036a138434a869f0e9e39ac15b82bb06220944636414d81861e8c40985a702aa2032010c55d04ee00840a6847b0736124e0da81b9003e1ec4123869d014e138434f874f0da511ee0db800f037206d413b839b1fb6091c18983531c1609aa0a6c14d0ab9098e1a58262829b155c1cd84ea8043))))) (q (q (q (ReplayFast.packedGroup 6 0x2444144815e842b28d47c2891083db3fa44ac821503d9089e439822312420a0c11388dd02be0a6419f415f8cae057a113ca351ef62442111c92100a22562070cd9104860384156823282bf11240f6891109da0d147af815e842b0a3c00c87091ada18ec1a08ea9125d07b60278910836f3be427381990c5e13dc1c484950d92105c0db8f5b09c5074e1a781c5054a1512018c34b1d2e00c40e98ac883bf3f143a6407f86c201fa0eec3670cb23d1a0dcc34b0371075e32a817883871e1c44241c1851e3aa20dfc65b1dc106ee19d82811ae106be0598fa882ef0ce41f740fb837603ec21f8176831f1714322418b8bde27b20b0c2951f1105361a980bd035d03f61a0824c81f703ec07e81ba820f0d044dd40fd89e20e4c1c88e53061226ea07dc0fd0fe603ec3f381a50fb503ee07d814d109a041c21d84a71085053621f81068293370c13c8eae823f15cc37c40fd8f4a053407e814902c2047c277818b087e0e341c885011eda1c240c78770831713bc1c68391031611042808f6d0e121ffc0c7c6eb06a63d9c206418b89de0e4c1c8833b1ca60c3c192411f82c203ec3c2811f107505860a480fb071a0e447a080a702c21e140c584430819062e07d81ab108e0e341c986e90dda35ac37b84610bc2179c402882310a21b64391882e82c305247a080a7071a0e44277843f038105260a3814901f6062c0a48145071a0e4c1c7839109de394c531816114d1062e0c7884681fb05340c580fd1cb506760b381690165062e0a687e501fa3d140ce87cc81fb029c05e838d072203f43e1416187be0ea20a6c78f0f4a11f40dd84ef037e05840e187db071a0e4c1c8833b1ca605340c58a6302fe11cc50c414d87260e440a6830f1ca5070e0e187e509d23f0c6d287c3014e0e3421f86cc838713bc3f2876b09d23694053838d072211040e0c5050f6610320dfc1bb071e0e4c27784830cde1c2c28241bb81f61fb20d9c65d0619058607d81610fd9063e0ce882282c305840c7845d08fa062e07d838d071e29a40c58a62831f06ec383869282c31fcc07d8393071e1fb4277819d0d261f3438386fb090605840b186a90fa5062e1ef84ba81f706cc07d81bf03161fcc0c785e71ed21f3207dc18b03660e341c981c109e6070c0ca81bb0de603ec23184610bea04b409d85e10fa61b643e641c3831606cc1c6839303861bb437b87a509ce3a340968462838706fc1c683910815070625187e6837f12d421d87de83770e4c1c884f3098903ee1c9838f01f506e632c8d0e836f142c2738e8d033218bc1c4841708d106d62738b72836712b43f241b1853a3b220c5c18b0fb506761c683930e4e179c6f640fb81f612020cbc3a9074e00247f3418f871a0e4c1c8840b033a1182083c38d0722041a0c5c4b5071a0e443ef843b020d05de1c6839109b505ae6b7875482af0d6c2ce41078676041a0aac1350ada39c208fc33b071a0e4422181079e4218ea07ecdc30e961bbc20840fb87220e4c33340f786d23daa07ac72708b21d3425e86dc80df01bc39540f1851a1a0a077c587038a1a741318661043617ac00e40ed89e22552075c67f0ef903961a981ac806f195401b40118b1e1622007c00f0021038e0078106819f003c12240b3801e02ca066c00f02ed031600782bc8183003c13840b1801e097a043c00f0429017e00781ec80bb003c0714035801e06fa018c00f0365009600780fc8043003c077401d801e033200bc025001f00d40dc805f036a017400f85310a46166c01a8c9500be021c0588035037206d402e801f0a62148c0db800f0412166c075836d004209ac2a1810317a9003e018805f016201740608035037206d400f8087001e005c00e8625085a0ebc194831a818300d40dc81b500ba007c225405d806a1a0404380350a62148c2cd8395192900c602f8087006a06dc0da860d040e1a041ca803100ba03143bd40b180be021c01a81bb036a09940c5835108f20b32043c0350d02030202fc035010e030402f834b0446029c0138155004229740728557044e07840b540878f4602c40438339019e3de41ba40cf806a0084111805c81631ec405880350a62148c0da80cf0f6200d4111802102ae156a067c7fd0b36150c0f040b181621f62065c44901870ed428340b1806a06dc0da82070c1a06ec02e85b318de32341858c9913da0aec3e5409f89ca3c4a043c087013e0b6401a80c10fb1027e01a80c1075e17a43ec4087813e021c3ec409f806a0d546ca408786aa00d4111802114ba00d43d182230a56148c29a81bb036a00845238c6f14b61b4419183030b721f2a03fc43f1cfd017e01a81b9036a1b84060403584ca00d414f803500fe021c02f809f0fb1021e0dd81b503160d44043409f8196193203fc035053600d4067809f0186197402f807e813f00d413b80b1052a027a067c03504ee13fc32e805f019e032c3e08d8d0f45033e06787b080bf037c02f40cf8ffa19f440740cb86b21f1a058c7fd015e1ec204fc80f0ffa084c040c3451c6101fe298852b0a4614d441c8803102613543dd4075868a3c146e1405f836e06e41b6827480a30d8417f404f88923db201ccdb30e4d00d601a87691d8e1e8a01ac0350fb200e41a9819904ee0cec027805106e629ca028c33b0c5e364c1aa8a72809f0a3401cc44b0072066401a82a10ed209dc02785330c5e) (q (ReplayFast.packedGroup 6 0x25546e1839f1e06104c48a85e1014e0a7411b43959ada06941c4438f814206941c74109821222d21c7c5090e1235b4097838d9d5a24ca163c347058d0e2678d88e08623022408d42c78682234a084c8e1021224ca161c91513ca23820e1c4f1025e24140e188d0815702ac43180af110106be00681ae84f30bec16141e5858e0792129c36904f1091e1a78f38805700b401540f1801603ea071c21701e102fe1b480e2814310fc05080bf048e24942788372848f246c05fc59f025e02844a4400787460e8400340a1817e246c050800b1f8d028645580a101d6127c4a140a18142235a0cfc87904ce22220afcf6d1b8612fc777414989fe2cd208fc29b046d028e19d8148814313e423e8609093e250c05184bf097a13040508353017a069c09684a712820e7c08f8462814318fc3eb890b0a3a084c6e1834504fa028466d87430e9616942d486ef0ce2194c205835507420c442e9815e81473db4280890b0e120d4c05e86eb0dea069c09684a7014625020b7c2471c0608da051c39f0986118a050c34504fa35c204cc0211b1101b61a38fba80cf1c241ff870c8083081c106803f0131002e00585750081018e0e28a0f14f6081c0338329016e08da020c16f00160a641a58f3d00160a641a5804100c601b46fb819f1b75018e020800b04a6018c05083f9077613e405140a180160a6402080630696028410084f909fe1144051843f09fe1144214838e84a7002c14c839281470a641a58df70712028a020c38d008236ac237825307f210ba129c46f1b5613fc79a4041871a0e54005829907f20104129439580160a6402084ff08a2094e21f8be91926320c1298866871b129c27c800b05320d2c27f8451087e0dfc5378367072628bc6d784d1071a10ba1c9c62b04190aee15d8c548143028470b82428723151c75e438f9926331c2e18cca871b16546ee438984e639b2199ce231c090c6e0c08b508617178431a42ef8a363a6a16ecd0d1aae170c6ad42479dd6091a11bc1c515923622118ceff033f09cc74d416d9cd2069a07ac19f02da0922020c0f500160e1c005804101ea0d2c1bf831d0c25067e1248553048505be07a8387001503d614c800a8083002c2ba849f008103b649280fd122d010625480410016069407a80ec82db00442cc40f5922e03d445240ed81da041c4bb40418892002c0d284a90081056e000834b04621bf2020c12f008104ae47d8fd309c101960328cd681e71b743ac400b81e621b4079800b1d8e235a079c43f017f0b4c284408386b60d5c49f406b86ae2052032c3c91989014e2c58f908083255449980f5116900ce02084d8805f22540978886801f18bc10b85b48017127c00583330c7e13fc23e86091ede00142538451087e30e466886270c5633346638ca30ba2158416e85f90e761ce435986e31cae067c6418cbb078236ac1b5849305de030415581c9047631d45e880330865002e253833300163dbc00784ff00ca1244228843f0cc632ec5be8cb1079621ba007c4a709fe00bc1a9845100d6124400781a68017127c005402f86a60dda005c4a9066600bc2538f6f06a613fc248800b08a2069c1bb806b001f385c6d7400b805e0ccc25384ff02460194005800f0476114421f807101e6334411b862b0415002e0918491094e3dbc27f80e508a201ac6d78db9001605b40ad402f86663dbc30484fb06a613fc2538451005e10fc0d380bf00a60f0411d8e1701320c6c09580f30c560aac11b8fd080a70c2c24c402f8666182425384fb09fe114421f866302de001461c831b16fa32c4313862b005e014c6668cc719460f5c041416f9cc20f0403184d1093105b61b5861506a6066470e8e971d6a08640b7816d002d0df614185ca86670ccc43b825906f905ae0b5850c86fb0ccc43642c586b6016a026ca030099079600082c482732ec423d88111a6d03d609c80f481070604041408b851a071404581e486f70cd428b423b816e08ea1bac06907c90dce1698506867f0cd422f4333888213fc32e831b9f2a3342187c217051a090a185c4c906ed0bfe12182470a8e3ba216ccd9702610af617b842a802b0054004815a857705f460d42ad878a12ea13cc1e30ea108ee05f801681ab03542d586870b0908561b48f4c836f147c74540fb81f612dc0db40fb92ae03ec19d8873042a3fa41388324842b03ec4398215102a2a3c11d421581f60854439426586a63eb2111c92f0bce25420afc2650b5a15842e640fb844625144ab815f10e5001e00380fa84eb2c9c31a4235846208d41984223928a21cc13a822312ad09d64028ec711b905160a280bf1e8108ce32d8efc83db18c46eb41b7836e07b411981d710e60a2c590827186b6256207dc0fb0a3109ae07d86da800f03ec003426581f61cca119c1b710e608cc0f6425586b22482119c4f506760a2c1198f2304a908ce32a828b06763c3459085a506aa19420dbc1b704662372130c07d087906de4a281ed1eca21cc0db8ee3014e2564348892084bf3b4c33181a884ab2a6476e8980848b013c6e184bf0e961bbc7a742339d8e21ca113c4f1019507b64ab81ed044e08cc4a288b10b7a399c0bc8a8f1276187c17c8357195215bc652423b86ae24ea119c1ed10e63fa44a2895906760d6c192422790e6251410acf19124107b64ab8873044e057e0f6821511ba057c147833e82bf) (ReplayFast.packedGroup 6 0x393c384403186d618bc1a782a503320cc410c8b3303a200c419484d300e23752062c03900b606c41a784ef0a0a1c24152880110bd016e01c8003036221ca01cc0190006016c01c80ab80aa24a201cc0391289016e7768018807321cc017c34b053a195c1c04019803200bc00180e7108203ea017c02f0032000c01c895909de141438986750d3224fa01cc039005e0064001826706a6016c27785050e121bd4055806313a2225415281c5059609ec4f640ab8156016e4398fe904e2016c4ca8063817a0a6c0e28d8901720864062808903ce3cba02dc2e700b500e60178019000600e403188410031018e07f8900807300e4420890113420be42c0403980722104480843f054a03ac0c589b4807310fc084403584ba2572017c4f10cda00660018101005e03ec117801911261104281870b08ee1c246b686970e0e1bec27f865d02563db4756896b131e18d42f08a2b1336058c0e282d1025a054c0c289ab1b0a01f42f989a70b1a18b200cc01900060404017822f006a110408c4035857e21f200cc003020200bc01c886d088200641978199006a04bc48d4019820200bc43680190e1235b4756892880730404017886d005e089c46b402f820213fc017803900c6110428e8cc919ba114431583e307da0fe46698cbf196a01e45c040638072000c07d84ef057e220201cc003007203ec27785050e121c346b6867110ee02ac0e08441124a0a6414186350b9e17842c18062815713bc28287091ada0e3202ac4ef020d00e60018039088203d405580e91202015447340e981f603a434940f58072110407884ef0a061c2434b8e4b11c103b6152830b13d900e60018863038621ca017c10101ea03b40178441000603ec27885050e0e35ac391834d033200e41b1812f04c2056c15285bb01623cac19582cd03ca087419481eb05da0734012415b88823db4083890681db000c07d84f10a0a1c1c6b5872301da07040ad8107124d056e14782e881db00bc220800301f613c428287071ad61c8c076812f123103b6001802f09e214143848d6d069a06641b1805101da0a9431a8b33165e178401282b109a60f840388172805f10fc27885050e1235b47ea800301f613c428287071ad61c8c435800301f60d340cc8f3d1dc215d41c489d1054a05b4017815b025a38ec232438989e201fc083888281eb040407a4245800603ea07ac4f109fe14143848697048a031c7e680f508820e8c5e8862b17a611441f683f907c62f345a58bcf00f301e45034245887e04bc2ba88d11d8e219a080c101048a25240018fe9087e14043848d6d075e0e82133cfe9087e14043848d6d07410916001824504ce0cbe278843f128a140449a8e150e0d099e122810109e210fc28087071ad604c448d80df01c20462122c10109e2091421f8885025e1c1c6b582670e46133c48c4267887e04bc00184cf124109161a6824509e210fc097819f04c33db44824259853e0ba20cfc34d033d070e1da86928203000c0808fe90a0a1c246b683888203000c7f481c30202093e28283dd0e11040621f812f0201091614b8f3c83873fa41fd88dc820314043838d6b0e1235b40e18f1b0201070e28087091ada070c14b8ec9058e18ea0e1c0ed0362070a080c72311a903fe7eb897281ab00d41978a9c81431114284400381aa000c05088b504b222aa050c1a500060284451843f04ce22d2050c5750141000e00180d59ede0282001c43f0006002c06a8915048a21da06ac0a10006002c1d584f10a0e1c34338868b0e121bac6d3824f078202b4144822b0202098420780ff0b96173c29f8079080603521e0c003001613c427f851d020e241c24f890f094e1144486855509550eae27882d30a0d0e9e1ad825c85a71c246b68fd482a30da46ff40f5874e2f64064c85f015e2192001c15105a6000a052c217003d00e67b689088007032400180a11ede028469e849f128613e406f843f023200e41a98217017a0a44052892901ea069c1e080c482a310fc284414382a2050c162c0d701b6005a070c36903320d4c10b80bd0522038404d42c3825a3caa001c0c90142000c16282d31ede221416184f111c10b0e44284bf09e2245416180af087e3bc2162cbe31b520f92001c0c901420b147b783e500061b7c1c483ab127d000e06f80e7049e11f427f82d70c1e001432e8bf300061a1434686df0bf90f9644283df9ede34f2162c0a11ede0f7c16287130cea0ed434c88d4858b0f7c050829101921c4c33a87091ada13fc32e8389148e2a1c1628a9d11a50f7e38480c907bb291c46b43bb842e0cb208ccf6d1215032605084cf0142069406488e109e210fc4dd8f6d058e070446740c9834a3f5c064891509e20fea064c1a503820fec278838d0a4224ca01dc119023600ec06443b98546130476043af869a0a7405e8fc31e7a0ebc785848880db13c403643af92aa24cc15e893e83bf11240ef8dc2871f0d2c0cfc29d1e79028621f83b9048a0ebc1c7800b014206940cf43b9875e0e3c0058904875f0e3c050812f075e115c0d2800b12290ede76388ce875f04bc00581a511022f247b643a797b20e8e0568fca8743370c48a438f894e0e3a1cac44d19910e3e050838f034a142449284f10e1235b40768f6d1e3624144688635053a02f42f08236871f02840d285090e121bac37a8d6d071e04bc1ca89d1129e))) (q (ReplayFast.packedGroup 6 0x52c0158111011213f4653808503ca0612044c44d006900ae047814b04ee00ac02b808903ee0234653808506d6182c1d982ed0556036400b4085828203dc4c64057878a023c0428057012a13f44b4898d02da061419e8f5e812b0bec4b1852912f1015e042808f02f6073c0a0849f00ad021669a8d3107b22e6a02bc98d13320af44d4402b806a0254015403592da25fc29489a48057129c0a5808f006a02143058cdb06d60b5c0bd863f0c4e12c40e681f103ce045401582691c3205cc15784fd01da061429c842900ae028c2b08fab0e321cc42fd85d119b100ae6538b81187a33640158c7681472edc0c18c2c80af039c69a8c19173634ac051856100ad073610582f105da271415583fd00e605ca042c94d094e076201ac08f02f6052c0f58085011207dc0e6836b0c16374401a41cd82f60734304862d1c7e332466983d3196902160f5814b1efa0f14047817b039e0214304862d0432082c7b883071c6e074426f42199d3e04520f5c08f02f6052c7be894d094e07320f2c41b19a62e041e88cbe83b305ec50f81751879074621d894c839f287c0ba8c6318ce0f645b741cd943e05d4635407592fa084c03a40a392c625e4051898c82db10ec4d2414b853614720a0c2f905f6261a09fc3431ec503fe13e8ed681d703ac00e40f785ee266206bc3710e8a0d6c4c140a585f205b2047c947014a18fc32e806b01ae03fc5ee87430e9635ac37780df011e03dc0a5893d129a029c391814112ae12844a940ff8a3a03fc143891281af029431f865d027e0a6c491863f0502035c0ec8d14827f04fc05241b986a6099405e81a7029604f416241b18536044c09b818b81ba005a09fc63f1669022e045813f048d05b61ad86d481ef037c2268f7e81af16bc1408d16814b251c03580a501ad036e14d809302d9029606d80f705220cec31d874f0cea1d3433987490d7a023c4d180a512063f741bd80a70172265a052c29106763f0c36380a5136e265c0de85e705ea0b02047c29103c61d0404780e281ef0cec31d874f0cea15f44c140db9e6e024c14d80db12460d64140833b09fa3c9407b8185127a0bd40b6893081ef16940dd843b0972253206dc923067618ec3a58671050213f419d892306b2024c14d8f2501b6061449e827305ea166449885250b223cbc6dd8dab01ed06161b58f8681b7024c14d80da82db03bc50740f781ba10d206dc5a51f8217241208e7281af244c06d82870a3a0a5464a40318c163e940498295070a078c3a0820504a603dc06b8031002d056e0538f4481b7248c2948912811f036c06b808f002d022e14882170115052e04982950225050621d8df2813304fc0a580168117022c04c413784320362057c969015e23e2095c12b1b8504be1e18756825708b43a541219ec21d0a08fc34709e63eea08cc10f1a2904260ba8c4e8203037418840ff852a345207acf6f1cce0b54305851d143e0a5462540ed8c160302075c36903c600943a840b9838a362411b8497017102ce1a88a15028202cc0d64079889e27da035c8b300d601e4055c51d0cb6337203cc221046601e477181dd014e214c4528691116901e61108233037201e405585af0cb633740ec8ce081572154763889880f3217476388a080d702ac455806b00f21d3c33a857d117a2a3c2be88bd118e0d5c1bd88150d562c84462885b117209dc0e2834f042e02941218239113d01ae055839b015622ac035833b0c761d343a786730cea15f445288a906ae2c3412e8e2911460d3c0e28f1d061e25d444b400f83320d4c007406b8736214c03588a8815722d445580f5115602ac1ad86ab11663c7445140ab815603ac46588a11e363f5c763874f1176217433a857d077622fa075c0ab01da03ac07ac35b102a214a076c8ab06b61aac5908281114a0eec45140eb90b23b1c44d40ab915622d444b835b1fae2c840f081cb114609dc14080a71c52368c452407997ba232201cc163126900d617882ed055605ca00cc5e71f39001e0038d9b00060064003803910821a642be8035151e24ea01ac255006900e600380190006210407d8f371b3615f44904007800e039c01c8245088213bc28187091ada1a5c38386fb00323ab4725892911ae27444a1845300f2246c54780ab1ccd01e600380390006039c12284ff09de26ec18484410a061c2434b8e4b11ae35b4756892913a2250c2298e53080218d42f185e50fae1c3433882830b96173c2d6826b0e360ab42c2403980721104073801909fe147432b8d5f08a23e4c1fb83f907da35546b28bbf00f2351a055c5f3090a24d2003c0ab000e000c074c94509de14143848d6d01d903160b1886a815703a40758007018a02aa076cdc3121503ae00380c500062512062c003018a21cc27782d30a090316416801880af04dc6f74031839e017a003c0030062031407480eb01da03ec44784ef0a0a1c1c384870b0e261bd46b684770c7618d418283090bc22b8437d816309de1de40968153030a224422983a513fa178c23184c50242015c2fb84010806001a076c003017a251427785050e1235b431a85e1023d03ae06280e900062514277824e81d33afc00c40c5800600e4055894480733dec00c4031807200c4062806310d9031601880390006031427785050e1235b407640c591ee016e21f839c806300e400c805b018a00c42f084ef0a0a) (q (ReplayFast.packedGroup 6 0x1561af85f50892190a018c1c301e1001e00380310112229c07e805d116a00c6036803100ce13bc02a4031800600c403384ef042e0d4c0cc805d089201fc28387070e12041c6b58d6d125218d47f585e1029501fe2ba803080db03dc42980030062019c27785750cda21b2033c03100b603c2001c0f70005014607884ef10be21c4349811101e61c244348723069e15fc435400380ba000c7f4806d089213fc44287070e121c343898d6b1ada19c433a807f009e02241a780d305060144763837d0afa23842d280d90c6a051c0a28d7d1e8a178426384cb014e02dc167843100ce0bf41de845080ff0174083813080db017443b807f10cd017605a808900da18bc027836d15f605e473385bd0c322bdc02e40b581ee02d401a80cb01e2210405a40cb800e00c445b8aaf10ad02d601a8149125101b6036803501ad01b607b800700da13bc0a4803502be21b422485070e1235b405a8929019609d446b406d806a052403680f1006223020a1c8d506ae0c9202ec05d1b6d01562248372806b03dc001805501f5002e01a823b02d23e0a001c003001600c2070c14d028603820afc031009e229a0a4c0071ef60694018804f114e00c402a88b0826f0c547f640f780b6022400180071162015445340b5816a229a02dc05b01ed026600d8099048d0136259804c81ef03dc018834b053a04dc04980bd034e051409ec113027a023e047818a826f0524159803101ee0a747a4813711c20b1c16c4137806203dc14e8f49087e052409b88eb1d5a13c46d9414991a600c407b829d06960dfc18e8387012627b43128a0e826f00c407b834b1eb903de01880f7026d035e2cf80d6826f235c0a481370b3e234209bc031066a04da0a4c8d302922104036414980620cec09bc9bb09e23cdc470401f8536007a07bc265017a0d4c0d3813d012606c401840d581ae25e205ac2b301ed01b6159806c811f02d409b400782f6001a018c4b3011e243c047803101aa013c4838805122a13c439387431ad62804267890481ab023c0278907119e04ec1cc80d4811f12a40478031100a3fa415f40a1869a3d72047c04f011e0afc27788dd1d722542047c08f125d00c6018890b0062028421f815f015a21b2050c0310a3a10fc6648dc30e9a1bc422680a0806300c40a488650cda13c4277891501f63dbc78c8904829300c40a4851d087e0e520a4c04f120e24342598439121e19942844031895212cc0a4804f011e03ec49782230a52092c4908031127502860508940826324cc09880d682cf16940c2416181260582090c2811f190446332869281d31c8c344837a8187037c089400180021aea051c3451ae1013e06182b3009e028a061c2b3009e01b427780c31d7e19b448540c3922a013c03f80d28147023c036404f8112030c254804f01463d14053843f02bd028e4208910809f022402784a91dea03a2027c04f0112030c051811102ce03ec34987090e2635b433a825d06ae04820b3c4a9011104460448865121211241ab828b1b7a03562548910809f372c485886d009e13bc1ef80fa8147051c1a88199054a0da40518f2a8187035408888651dea242c4678167122a13c41ad80c31bd603cc0c7416782ce13bc7b7891082cf0fec467411181aa3f5c42f83450222093447041119dea235c3558357151e235206ac0e701a903d6278835b010903567638111119d02260b382b301ee05ac14880d502ce0acc07b816b1e6e05b400380f5116a22ac04488a882db059c15981c101ed05ae15980f702ce070407884ef000e10fc28387091ada2f74455416781ea13bc00382bf114503d600180f482970a940a8800180020b32051c5bb016102560518094822f05fc18d403f807e045a0a0cc651a6605fc615412f8a3e146c30b40f781ae03dc0038ebf00fe22d2090cdc3121103de06b800701ed04562c6820e81ef167c45540d980fe2522040c62713e501b606b80f701b203ec07a808112220a743638d6711ba0d9c03689588103020433e88dc8103056c040411183be217a040c21304fa0202085c0a7025503de06c80d70b3e251207ac00711610366254800281af245c069c0d901ea042c49284f1022203dc278834901e2035c28387070e1235ac391891901a615fc4684111920a24941a2824c82173afc07a40f78d8e0fec46840f581b2246c19d84a9106a248206ec1471e8a067435740d39afa13340a3819906920d8c15282e9046a034a06cc0071149035e2248866818311fc00240a38576060c0c08bfc812b2dc45ce817f16c5023e6e186ff0d25023628e8d14811317d40b5408586720c9203ac0d104d9015e1b5860b006b059c793402d842600b415a822501fd00b67ab82b70c7a08a2014c29f005209dc016898d1bd6265a016c2950052197404782770536052c59f803505f625a44be89b1005a0cf46e1821306c2048201ac3410c761d3c33a80d7128d00b603a89688057037409740298052195c7d88029811e052c014858b03f2023404240298536052c14a808f02f600ac085810f04ee00a40f8808506d6182c02b8035094e0732014c29b02960a54047802b0216043c13b80850c16336c653808900ae189c5c08c7719a633640168561005102267be8084805700ac0a5858b03f20224046c36b0c161d440604089811e02160428ca680570a6c047802b02f609dc07a402b811e) (ReplayFast.packedGroup 6 0x1360d284a30099015602a803083b312b4287850b1d850676251810502e901f603e80aa819314740648bd4829f067468882dd0b82344a09ec43b015501c632e86a908fa04f40388e2503b22ffc646818316ea07cc0a741d983e2053a032c0ab00ca32e20e6c175031e312a0c9c011006103d605882d081d703ac17a80f482730ff409c80aa82bf0e7c055414981ca00440e8413b81ca0d14267816704fa04ec12c882d0206057c04e413b842609f401880ad00aa04ec381865702061ad415c809c820f041c0b380d706ca1222083c0e5020e040c13e834502be3afc04e413b869a04ec10981cc82770a24382410784b20742055c1070156196c0a440ab8276250405583868293250409dc107096e01ac0bd8107094607640bd893702ea252c3da411785ee30ca079c62d03fe1b02064c3a3019103a61c581170131034e06980e901ea04ec0a440d3832603cc06941d9915a366c0ed886f051601142be81d90606247448682fb051a2a7449541db83b623640ef890d03ca1b442be83bb123907960ed8a4711b1077e6cc8d7f03b1076e78e890d1b3607661d3839b129d074601a803080ff004403f8030839f0cec1a280e280eb01646ba81be80bf0db402f8074839b0d8c06b837e83933b1c06c41c386ca0a5c1bf8317065907061a68f52837f15a473e41b389ca11520a8c2f905f605420bbc4430b5e0df20aec72901d20af40ae416d82da11d2079c13501e5057e15c852e82670cec31d856702661d3c09686750afa05dc347815e82670cec31d85670e9e04cc33a857d01a906c609a8566827b15ac32e4139827a04e423d81da80572dcc01583e8834f30f45c0817d1815068e61d817d181104f609c813d07aa0f1c5d5413d97460f3c69c411f82f2013a082c34d037d032e140816d019611d406a41018202038c1408168820309f414380b681ef0d141ab82871609036e32d8f5481af0a4c0b380ab853202aa05dcc2d18ce05fc69a409987162d940c18bf8811f329c5c081831815021e28e8d0c809b013c0b380030b39004608f84a9053604f402b829b027a024c254811f069e12e404581c5141e3cb41318737010e0bfc02680db017616640478105002213f432e8cc5170e0f2c65c408f8236040404c808e810f035c07b8121010d047e254829d06960dfc1b3813d1eba01740b38131023e027209ec265012602f41a9813d034d067616e85c50b8e3582001c00311c5064e0018b168053000c014406b800601aa057c003015d063e0018a1e8317000c7df4185800639da0bcc003158105b60018aaa82d7000c45941698006257a0b3c0031245057e001897a82bb000c47a41518006261a0a6c0031331052e00189528293000c46641478006267a0a2c0031351050e00189708263000c4ab4111800626b2083c0031299040e001893c81fb000c46440f78006269207ac003118903ce001899281e3000c4c640eb8006231a074c003113d0396001891281c7000c4b440d9800623e206bc00311f9034e00188ee819f000c47f40cb800623a205bc00312f90276001895a810f000c4bf405380a6177c14680870ae20e4474e809c810f014c2ef828d016e021c11f81c9062a078c1b482ed0aee027610f80ea810f0a343af4053813a0da41a98217033207b414685df03c6014c043409d83c6032c11e828d01c6081404e81031e65032e14685df01c6078c10b80df013a135c26e8e0b1e66033c0e38e6d0a8e082205bc2170baa364205ac51d1a7d026e3188633003902261898ea6810b01a41e1407f853236c47ba86cb0aea0c7c03f81c51fca1a74312823080ff000c6d883550aea0d9c7ba829900a201fc04280030b4a11bc04480030506323463e895b0006237c49e893105b6068c6c0407f80a23dd43658db106ce15d414c809b00fe0e4a04dc003010b0214044cec711d102160018283192e16bc4ad407f8af636ec038819309660572028c0e700a101b62738a1480af000c4a38007800612dc4988007096e01740018ac11e0e072a010c2811599001e0368057096e13f47be8a8f030a01fc7e08007004101fe00188df0006238c355812112bd01b600184b7126212dc036800312ae256c074893c80db000c46f80031f7e1d6c355806701be0da4001895712b6244c27986450b4a026a033c00312ae256c588892280bb000c46f405b800606ca028c00b095203ea005c4b70016133c028405580060c32028c051009e00c40018f1080a3000c0058031151e06ca027c003128d002e25b800a806b000c12d400b8016000c016825b0063000c43a402d800624c2005c4b3006212dc001836f06820acc4718953124621d42f3827f03661a9476a893d0016244c150802d15b23dcc568400b8c160dac00580e51e1a131c0b34031896e000c4a38923035620144a9895b1d0e1c9a003c16903ce3dda001c0350062013c044800700b601b400184b301ea0142001c031009e022400181c100b6017401a806710da015449a406d8062013c04480030382001c02d805d00ce13bc46b885f0676050a02ec0030062013c10b81c1069e017427f865d150a2a1c0a84035806a00c402780890006070427f805b00ce13bc02e865d150a2a1c6c188771292020c0424035800e0174470403181ee00c403f822700d900c601a800700ba22344788a350062259203fc035000e234a036c03510d1)))) (q (q (ReplayFast.packedGroup 6 0x399a0d0c031006a0144035804f067e00b20abc001021e00c20aac45302a902d60e080b482a7153c7304025843600941d941498316013a0a2cd2d0292349a078c1450ff203c204dcb2f0135048639b8156808f00c477c815310e2011c25a8030808f00c4023815f0cb632e2087c2990159036e10181fb04d902d60908d40810f144c095402b81b6251422784ad096a139c4ee800104be00ac09e815f016900ae4b78287027a021a000c295021e0004015825505361aac488410f8056000414f894481ef2d740f38b58814b03dc05281f703e22e6207bcd1f172e082469740a5972606fc69040018946000204bccc7034607ac2488cbc810731840fb8c5880db057c658402b80da068413b8083067600ac1ad84f31f762b3417d8295122d00ae036808303420a6c04b89070ff207240154097834200040e4802b0ff203dc499839b124d020e00081cb095a00aa036c1b1053e0a6c000806d1216235c2738753068a043c04b894909e63eec0e8406d83620004041839b067601b447084f3052a3eec468406d80022744036802b025a114c5ee87490dee118c25a815e810706840008277014a139c3a9810f012e020c59040a5867611f40bd817511aa0be40b180a518aa195447041b18342000425681b10055074614a891a8397068414f87f9125107262568000838307040ed81eb174d07065d781f71a7506560ca8d3083772e0465a81e5197d06b65c38cb903ca33120d2cbbf1aaa07946a341a1800212dc0354195973607dc69140f581ea2df20c6cd4b1fde318a0c3ccb919a2076c662415d99ae07c4668415b9da607a408e415785d6390c1f0412b8256055c65981db1979055e0f881e7195d05360c3805d193a074c080414983ca2e720a1c05302cd04fe28e81011a2901c6038805d0286052454780b71e361d2c35c8011027e038a0a4c143039200c20a1c14302d600c20a1ca8f00e2013400180570d560522038ca8f00d60174026814d03a2000402780030d56074c080814300e232720a6c04f0006054209dc5d70c5903ae075810b01f902b6072813b01ae1a6c02e409181ca0a240568bdb08ae059c1b280d701ca0a241a080e70a3a3f8c221870511ca3c3452b8d0d042206f42d2858308a20634048820e8297017409cc1390362018209cc17b093e063a069c0bd05fd033e01680d302ba159c067412b997632c40ef8cc682432ed40f28d4e82330c4c72c410b81d6053417b80f081ff106c13740b181fe01fc13b80b105120d9403f8489076d03fe145804e8017002c07d40dd81ba083207accc7041232c2064c20d041e1cdc24580af815e032206ec20f01b31cdc09c40c996f22dfc0ef8b7a81730a2414580e281530bcc05440b385160a0c05b40b185060a240b440af815e32cc0f28cbc815f07b41048cae81531cdc17840a38952065a046c15f00c101e600584a501f5018601b894300c225547bd890f005621c40a581dd11b602a40ca84f71e2a24e4064865b070e3afc06b892d06ba0a8c07f4061806e250c0a5865b00c21b2c4874061829600dc4a1865b005601844388345146a236c77184e70382029c28a891f09da1ada030c0371286052c32d8437070e09dc06b82990b5e028c4874037805621c440a8aaf06ae0d64487893900a6247a015c14b011a01844878287005625541ad8acd00f224b40a582fb096e22ba015c14b0056075c48f402b829612d40268655015e169401b8607089e00aa057c0af1286052c25a813d037502be0a586551de5018603c892d02963c7446d80af00c2250c1cd804d1272001c1ab8475115d02be4aa814b1e3a236c057808c80f3052c03c808d8442250a03cc14b0172243c14380b1123e0a5403c89550caa023203cc0b1123e052c05788db09ce01e405940b18172243c0a580b112aa02bc46d84e706a2042c0d640b18296195405c890f0162135446d40b982963c7446d80af12aa3cdc090891e8163052c058895509ee3c742738351035a243c28e8515050e0462058c14b015e3d5446d40af86b61aac4878157123e37ac13b8053039624e40f082f5014e02e44964029827a3cea000c00100520a540d2402985360392000c29b044a0a6c014812b068a18ec3a586b90002037405782291e8502be014812b0002037414d83450c761d34339874b0d72147413b80d7016e02bc06c81a1045604b40de821f01e9000614d821d068a18ec3a686730e961ae428e8a77005204ac152827702b6035c05b822306d20d442dd80b10001056e14d83450c761d2c35c8f4302b608a614f80ae82b700a414d8107009d04ae14f804f00520a6c11480e50206370c17c82950e9601ac0b386b9027e04ac0ad805c845309dc0bc8acc844f15e45e04225853e038a111c0d91cde03f210ec29f052a00a414d8277029627440b3821d01c6000c590421d868a18ec3a586b91e8606940574219970e32e40fb8cd081930d1c1a288ce818f031c064421785de053a109c04d00b502ae1ed80aa84130f5c05541ff888e02aa0fbc3d5015507c61e980aa83db0f4405541eb879e02aa0f3c3cd015507961e580aa83bf0f2405541db878e02aa0dfc3d9015506be087848c81c313a4070405980b206fa0d4c009035d026e04d8322807b139c0d4803d0e2d05ae763805c82a300b40b5847500b903ae0a880ea834b14a40b3404d9ede013209cc48b0271) (q (ReplayFast.packedGroup 6 0x3e04007800b00623cdc003817b0022042c026811f003626bc00e800b0022003c003817b011600c200ec011000e032c027401b800e05ec0ba818f001600c40008c308023003c0058031038a004405380bd03c20172008c00f069e002c018800102dd003e008800f001600c40008b3506ca359c007800b0062007c0088b3501be006c007800b00623d7459a401b801e0d94005803103861474003817b003a000418b834d023600ec0678e630036289c0b880bb093e001c0bd800b006200040e6818f0b8e318a00fc011166a003c005803103861474000802701be001c0bd844d008a007c0508023019e0c5c08c8efb082e107c012810d08d2023a012c00b0062000400780df022607cc22d80e48047003c0058f5d0061007e005803100222cd477a800e8023381c007c16701ca09f4005803100020a12003c06b000e007400580310002024c107800f13a23b2c008400f801600c40008093003a083c00789c50023002c0188001003a024c008800f0a3a053c00f802302c2381c01f4023801600c400f8101089a008a008c00b00620044005851d0b4a007c00e80310002009468a865d009a024c107820d00a210dc0e78d70804b002c00f801d006204040b085bd007d008e00e800b006200046888b8f0412342200fc007001600c403580010356007c0118191095200740644023897201aa00fc00b00620d34000838709120c740408f491e8212e41bb84a9069a002c0188f5d0356000479e81a900fe007400580310002024c00f80dd041e36ac19b833303a9001e00e800b00620004003806b004602e4254800f01260834107805500a1008e02e84a900fe002c01880011e92070c0128066800f008c035805d003a002c01880010126083c0de800700ae01fc0b3871501c9015e003800b0062000400e809300ae283c08080b6800f002c018805d00b6013c00380b301c9016e0818131001600c40008f4900fe027439180258eaa35b46cc80e4804712a4035401f803a002c01880010126083200ec089003a00fc012804d031e05d43158c42803b002c0188001003e3b2400f801d03c6002c01880010046053402d80630201008e00f82a5003a07d431286cf0171007e00e81e30112007c00e81f50046022400e81f500ba02e4362802c804b12a400e800b0062024c2c68737002218ac03c401f8c5602b200ec05f003a002c01880930402007c0358f7b0046017479b8133009d008e005803100020d4c069401f801600c400e820100be162c00f8023007d007e0058031004a007c02e8f750cba1b140e9802c80bf002c018862b1de6017c315809106d202b2048c01d00be18ac2c3858b016202b406880db1cca337202fc62b003a002c01880930b0e162c0008089007e01340358091031e05d40808c5506da017c154810a817301c432e40b780ba02cc00781691f1a038a059c04f02f21aaa00ec0b30112002c0188001040a00742a38587016e090406140b7801600c40008ee50c0206dc2c9805f042a00fa059c089001600c40008205003a02cc32e858d016e090405640b7801619740188001023a044c20e8dc7035902ce044800b00620004102801d0166090479781c7023a044c07c841d0a8e002c018858d0b3214b400880ed01d618ac0a240b38a3a0072044c00b0062008e0008022803b002c0188001040a18ac580854d001600c4000858d1b8e0074011c62b070d00760058031000203bc2c68587003a008c0058031002201ac05980710cba0862011c5870b1a00740058031000203bc008806b0112008c20d80b300e219740d640b3807e03ac0a5804d15c9008e0058031002201ac02e8001004609bc05b80d5028605b2044c58d083a06ea00ec00b006200041a980bd13ba047408980890492131c210821b004a007401f86030ca5022e7e1808a816318143a8408b81fa03c40884037805a09e401b40078372022c00340ad8202016a048c00b006200040c78108807f013c0a489af007e01ac17c810280b7002c01880011939002639580091d0900fe00580310126016c01f800b0cba12a4018801100020454107873700f314740d284b300f5016e01f800b00620004102403f8016197425480310002016c106800b0cba00c400880010b1a00fc28e813f1b8e069406f80fe807f16342a6800b006200440008079138a075405a806f007d01e60058031002205ec00082b3091e04045c88cf11a0e1c3c3118d1a80b7002c018801100aa07d40284055801600c422687370a3a371c0d24051896612e406c400f8326002e007806b001601fc05880790509002e10980e7001e01ac005816a806b0bec016400f806a039c007805b006b05ac028817b012205d40c78035005a045c081405182d6013407380550cba02b4083851d00a102b60268035005a0274756874b0ce205dc0b380e700aa01342ba865c81230ba4029c091021e01e403580ad1dc60774029810501ae039c07d8175016602e432d8b708173058c49f81ff04ad02ce14c80e7060102b6251810e812312d40874079896e043a029c05302ae0ba402980e700f2002c01a806b00fa039c07d802d02ea063c0358c3305ee12c401687f9028d01e625484a700fa01aa029c05300d6039c03c4053896a01f2028c02d015a0242007c03102d6013407d8031006a014403581a1051602cc05c80f106a6003c0298e0f0bb6) (ReplayFast.packedGroup 6 0x118c37b874917b9013e00c847f1a3a05fc60e40199a4a05fc60f400b809a18ac31186290b06012c00f806b0012001c00880350016000c01c8061026e114c0af804f0df2006423182c31251013e373805510da07fc03e80aa8007000c07d400b803e01ac0048007006a013c03088d7026a002a027c00900222512026c0050086001c095400b80c2235c229877d02be15b2002c0270086001c0328011003603ec00f806b009a012c311800b000a11fc650817f180a013c65f404d804e310c025c043000e012c02680270359013e00e80110a8e3b9c2cc859100b9013600d80070022007c02d404b8086001c095862b030d010e0038011003e00d475d804300d607a4074404384d20ea2016c001040d00ae0ba8319064e0b2c51d8a1b14a6101452f400b803603ec51d80c114d500260038011006a00b4779804300961cdc0058637001600b4779804300560024003804f00b1002e025802d1de6010c0158009003e00440358007006a1cac026800b0a9d013e0168ef30086002400f801100d6001c07d804f018a01f40ff8bb4809f001c008804b005a3bcc021802b0012007c035803500ae04840ac804d827a137a025c02d1de6010c0048007016a00b477980430056007c035804b07e60252025c007006a122c0168ef3008600ac004801f002201ac027804b1af20eb4316804d00ae2014097404d82b237ec1a482a6808f019c62f404180d20fac39b804080870024016800b0056001c00f8009005a01ac01a8153027a0502015c02d003e0044003802b04d23bcc6ef402b803e017c0048007006a011c0ac8062801300b41c38293003e00240088007005a010c01b8387005607bc0fc862d0ece001c057402b806a007c0088007005a0024021803704d205d41d4802b0c4602ba023c02d0022007c7a881748087006c02d4009803600b400f800700120e1c14c8301009a01ba004c02d006a007c003806b070e006c0748075009a014c02180471f2e06bc0044075800e00b401a801f002201ac0748663003a05641a48383064201d431485eb00ba105403f407580ea00b400f806b01d200d40ac80f3070d01d6016801f00d603a401a815906920e0c190831d000e198c01186230c3a0cac7f0808100fd01be016838700360a64063405b84d2377a01bc01d0a8200da027c05b009e137c0be818303d63142027c05b009e137c0bf8b6d03ce2da202dc08b00b630940f58c2680c701ac01dc13d00762df202dc08b010e06fc611405980de020c10481bf18ad013e5cb8b9503ce2e6201dcc070306328a004c0090076013c0f58cc88013002465f404f809e18ac5df404f807600240278bad1766079c5db404f809e06fc0f58d50809f355c0f68d4a8077009c66e4037804601cc047808102f6018a004ccdd004e2e0400481f7199100be315800e8013024c0048b2d15fe152c0664009812629dc0178415196a013c53b809d1b8e107420d8737032e00240488058805f00bc03a80931a860f9c62d801f00d606040ca402f806201d40498a77007600bc02d866300f6025c01b402f94ee065c017846709c500ee6e38093084a108c01d8737032e00242388ebb00b333ac5fb8d611a06358c61680591aee059201dc07501260efc7f7803b1d7600dc03d8c2d02fa319a049c09300eb01d45d2409d940600c420a846a812300c420a846c80eb024439b8b8d13b629dc6e38ebb032e2e245af802f08e2119c0188427177a138c5a7816508461a8403a8bba812729dc0df8cb5006e024439b8dc71d76065c017847108ce0204614817d0125020601884150101024e0df83b114ee2c9467e8c751aba063421381650af22fd43508d5b1aea27a2048c03709223aec0d3403780d600dc051408f804600fc71c8415010201ac01b8df4811703dc5ad408982be0552043c1ed03ce2d6a03cc89d00f223ca03fc07f1aa634ec1048bae80ff01fc0ef81ed174d020600e84e280ff2ee40f28d4480f3058c46e406798ba076c632405180a200040ad818700ce0b7a038cca3194a07c464f406f96d62d9c0f88b6c807b0dd41cb800d0079018e094841902e500ce03782ef00660044315808500c501be09e8027006a18ac39780f480cf00041f5806f023500ae77083631ad1000e015800280c7021c001405f833a000a01ec03d000501760ec800280b706cc0014057820a000a02acf550005014604f8002809f121c001404d9dc6000a01fc50b000500ee24d8002806f12bc0014035895a000a018c4f5000500be2728002805b196c00140298a2a000a013c5130005009628880028047143c001402189ce000a00fc4b70005007600184b50089006e22780028023128c001400f96e6000a005c1b50005001e25a8003800600742ba800e8007059c0018185001e00741a5801b0022001c0bd800b0062000404e802d068218ec7dd87430d7e007c02e8f3d020604e406782a305ee0ee424e82e304a200a200fc00b00220074016801b001e001c018819f093e040c15e8060803b013c001818b003a16740b3401d8006062c01f8011001e001c0bd800b006200dc07081508037000c008800f000e002c018809d026200b43fc82e500c2040c00d838f009d006e00580110006003c003817b0062062c7e181508007002c018800f003600bc0388011000e013c01a803701c2059c00180208037003c00580310002))) (q (ReplayFast.packedGroup 4 0x390c31685f107d23a4405f805106f1004e0038003006200d471c8df5003e150427184070026001c00f8003006e0f9c00882271fde016c00082168027001c00f8003006e0f9c00880730e6e01ac105803b0246012400b40058006007c0358007002200d400283eb0e56005400e80130332153c04c4015800e0044001872b07d6007c01a80210046153c0314013800a18ac0188029001b000c00380110e56004c1f58629003e01ac01a801b01d21054040854f002a01742ee83511e2e2ad2002c003003e01ac0218007000a01640748a3b00170074011803f004e004401a84150102017409385d90275001600180070022007c01a80690152001400d80231f360dd402081fd001a00ac7e48080800b0014003800b18ca07c4634400b800e00cc63181f1187500160218c348007010c003804b000a01343158047009a18ac3118629000a012c00f806b0086001c00880350016000c02a8053016a01dc02782f100f200640ac8ef70402161c0cd8125055e3f9404d851d1a8d006619c801900ae05fc610405799e60624170899c809f001c021862b009d014e31586230086001c01a816300c2055402988d480ab001c01a808c8007001c01a806102be000a029c2f1009f07ec05a4003809a007c035800b0086188c0088003009e04b401a806108a6) (q (ReplayFast.packedGroup 3 0x1a4042862d0a4e146c2f8800900e205fc0ae8c0280133984164802c8003007400980050006007c0358009000e004401a80010032003c006800a803301ac00d80fb02c601a4054803d00c200e404488d48017000400980050006007c03580e90016003e52f8181138100060008621001d00060178001000e004c021801f00d6001400bc0a5030204f45be4001800e0044001873700260bc40178005003e01ac02180350032000400b401980d238cc10b8084802f03ec062806103fe01b2009c007002e01140094017800e04f4003801f000600dc1f3804301ea001c0088003044e007c01b83e7004a3fbc28d8e39006a) (ReplayFast.packedGroup 0 0x10c0038011003e00d403580030e6e004c00280010046009400a801705e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22612 : (runProg 6 (evenMask 217) (s22612,get4 s22612 0) p22612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h15 h16 h38 h56 h62 h64 h79 h80 h84 h92 h102 h103 h108 h124 h126
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22612 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4330,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z1031 84),Z6114,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R (R Z7191 u16 16) u80 80) u92 92),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,(R Z3024 u60 60)⟩,⟨⟨(R Z164 u20 20),Z4812,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u56 Z1210 56),(R (R Z6342 u16 16) u80 80),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2210 u44 44),(R (R Z7414 u16 16) u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3382⟩,⟨⟨(R Z379 u16 16),Z5182,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6554,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z7610,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3733⟩,⟨⟨Z573,Z5576,Z573,Z573⟩,⟨(R Z1654 u92 92),(R (R (R Z6788 u16 16) u54 54) u80 80),(R Z1654 u92 92),(R Z1654 u92 92)⟩,(R u113 Z2617 113),Z4022⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4442,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1091,Z6180,Z1091,Z1091⟩,⟨(R u103 Z2013 103),(R Z7256 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨(R u65 Z232 65),Z4920,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1251 u120 120),(R Z6408 u92 92),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2272 108),(R (R (R Z7435 u16 16) u80 80) u92 92),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3488⟩,⟨⟨Z429,(R (R Z5229 u15 15) u79 79),Z429,Z429⟩,⟨(R u93 Z1491 93),Z6606,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2509 113),(R Z7691 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3800⟩,⟨⟨(R Z692 u16 16),Z5697,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u38 Z1729 38),Z6840,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R (R Z2785 u102 102) u126 126),Z4104⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1140,(R Z6252 u92 92),Z1140,Z1140⟩,⟨(R u38 Z2045 38),(R (R Z7305 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z294,Z4980,Z294,Z294⟩,⟨Z1329,Z6454,Z1329,Z1329⟩,⟨(R u45 Z2305 45),(R (R Z7458 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3575⟩,⟨⟨Z491,(R (R Z5258 u15 15) u79 79),Z491,Z491⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z6688 u54 54) u64 64),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2530 49),(R Z7747 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3868⟩,⟨⟨(R Z906 u20 20),(R (R Z5970 u16 16) u80 80),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1809 103),(R (R Z6886 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R u56 Z2846 56),(R (R Z4194 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4758,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1181,(R (R (R Z6308 u16 16) u80 80) u92 92),Z1181,Z1181⟩,⟨(R (R Z2157 u44 44) u46 46),Z7371,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3319⟩,⟨⟨(R u103 Z342 103),(R (R Z5072 u15 15) u79 79),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1380,(R Z6498 u92 92),Z1380,Z1380⟩,⟨(R u109 Z2326 109),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3645⟩,⟨⟨Z512,Z5433,Z512,Z512⟩,⟨(R u29 Z1568 29),Z6761,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z7833 u54 54),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3974⟩,⟨⟨Z962,(R Z6028 u64 64),Z962,Z962⟩,⟨Z1848,(R (R Z7069 u16 16) u80 80),Z1848,Z1848⟩,Z2946,(R (R Z4216 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4370,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1038 84),Z6134,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R u38 Z1937 38),(R (R Z7196 u16 16) u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u84 Z173 84),Z4825,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u56 Z1217 56),Z6350,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u108 Z2219 108),(R (R Z7421 u16 16) u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3393⟩,⟨⟨Z386,(R (R Z5210 u15 15) u79 79),Z386,Z386⟩,⟨(R u29 Z1471 29),Z6564,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z7647 u54 54),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,Z3759⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5597,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R (R Z1658 u80 80) u92 92),(R Z6801 u54 54),(R (R Z1658 u80 80) u92 92),(R (R Z1658 u80 80) u92 92)⟩,(R u124 Z2668 124),Z4050⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4470,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1117 u54 54),Z6196,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u103 Z2022 103),(R Z7267 u54 54),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨Z261,(R (R Z4925 u15 15) u79 79),Z261,Z261⟩,⟨(R u93 Z1287 93),Z6416,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u124 (R u108 Z2278 108) 124),(R (R (R Z7440 u16 16) u80 80) u92 92),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,Z3496⟩,⟨⟨(R u65 Z447 65),(R (R Z5236 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z6616,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2513 113),(R Z7697 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3829⟩,⟨⟨(R Z719 u80 80),Z5733,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1760 u102 102),Z6848,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u56 Z2791 56),Z4130⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1145,Z6272,Z1145,Z1145⟩,⟨(R u56 Z2050 56),(R Z7332 u92 92),(R u56 Z2050 56),(R u56 Z2050 56)⟩,Z3246⟩,⟨⟨(R Z298 u102 102),Z5007,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1353,Z6462,Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R (R (R Z7463 u16 16) u54 54) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3589⟩,⟨⟨Z498,(R (R Z5267 u15 15) u79 79),Z498,Z498⟩,⟨(R u93 Z1527 93),(R Z6712 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z7770,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3876⟩,⟨⟨(R u84 Z922 84),Z5980,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1821,(R (R Z6934 u16 16) u80 80),Z1821,Z1821⟩,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z4200 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4771 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1193,(R (R Z6313 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u108 Z2166 108),(R Z7387 u64 64),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3326⟩,⟨⟨Z354,Z5110,Z354,Z354⟩,⟨Z1406,(R Z6512 u92 92),Z1406,Z1406⟩,⟨(R u109 Z2362 109),(R Z7511 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3671⟩,⟨⟨Z546,Z5459,Z546,Z546⟩,⟨(R u93 Z1590 93),Z6770,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2588 49),(R (R Z3982 u15 15) u79 79)⟩,⟨⟨(R u84 Z972 84),Z6054,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u108 Z1853 108),(R (R Z7074 u16 16) u80 80),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2970 u60 60),(R (R Z4232 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4384,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z6148,Z1042,Z1042⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,Z3038⟩,⟨⟨(R u84 Z183 84),Z4852,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1230,Z6366,Z1230,Z1230⟩,⟨(R u108 Z2224 108),(R (R Z7425 u16 16) u80 80),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3433⟩,⟨⟨Z398,(R (R Z5216 u15 15) u79 79),Z398,Z398⟩,⟨(R (R u29 Z1483 29) u61 61),Z6578,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2473 108),(R Z7673 u54 54),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3763⟩,⟨⟨(R u108 Z606 108),Z5616,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6828 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2713 113),(R (R Z4056 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4516,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1122,Z6210,Z1122,Z1122⟩,⟨(R u103 Z2027 103),(R (R Z7295 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z268,(R (R Z4931 u15 15) u79 79),Z268,Z268⟩,⟨Z1304,Z6428,Z1304,Z1304⟩,⟨(R u124 (R u108 Z2282 108) 124),(R (R Z7445 u16 16) u80 80),(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,Z3505⟩,⟨⟨Z466,(R (R Z5242 u15 15) u79 79),Z466,Z466⟩,⟨(R u93 Z1499 93),Z6660,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2517 113),(R (R Z7707 u54 54) u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3850⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5746,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z6857,Z1765,Z1765⟩,(R u103 Z2827 103),Z4146⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4707,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1149,Z6288,Z1149,Z1149⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z7344 u92 92),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3261⟩,⟨⟨(R (R Z324 u15 15) u39 39),(R (R Z5059 u15 15) u79 79),(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨(R Z1357 u92 92),(R Z6473 u54 54),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2318 109),(R (R (R Z7467 u16 16) u64 64) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3615⟩,⟨⟨Z503,(R (R Z5292 u15 15) u79 79),Z503,Z503⟩,⟨(R u93 Z1532 93),(R (R Z6749 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2554 113),(R Z7782 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3880⟩,⟨⟨Z926,Z5994,Z926,Z926⟩,⟨Z1828,(R (R Z6938 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2895 49),(R (R Z4206 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4777 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1198,(R (R Z6320 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u108 Z2176 108),(R (R Z7401 u16 16) u80 80),(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3335⟩,⟨⟨Z360,Z5126,Z360,Z360⟩,⟨(R Z1410 u92 92),(R Z6528 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2385 45),(R Z7577 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3677⟩,⟨⟨(R Z559 u79 79),Z5494,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R Z1628 u64 64),(R Z6778 u64 64),(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2602 113),Z3991⟩,⟨⟨(R u84 Z1016 84),Z6066,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1857,(R (R Z7080 u16 16) u80 80),Z1857,Z1857⟩,(R Z2997 u126 126),(R (R Z4250 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4422,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1076 93),(R (R Z6173 u16 16) u80 80),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2008 103),(R (R Z7243 u54 54) u92 92),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u124 Z3079 124)⟩,⟨⟨Z189,Z4907,Z189,Z189⟩,⟨(R u84 Z1238 84),Z6386,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2241,(R (R Z7431 u16 16) u80 80),Z2241,Z2241⟩,Z3454⟩,⟨⟨(R Z403 u80 80),(R (R Z5223 u15 15) u79 79),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1487 93),Z6588,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2505 49),(R Z7686 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5658,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6833 u92 92),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),Z4074⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4534,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1134,Z6228,Z1134,Z1134⟩,⟨(R u38 Z2041 38),(R (R Z7299 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z284,Z4961,Z284,Z284⟩,⟨Z1321,Z6440,Z1321,Z1321⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,Z3531⟩,⟨⟨Z475,(R (R Z5251 u15 15) u79 79),Z475,Z475⟩,⟨(R u29 Z1503 29),(R Z6673 u54 54),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2522,Z7735,Z2522,Z2522⟩,Z3856⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5954,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),(R Z6873 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2831,Z4168⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4740,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1167,(R (R Z6300 u16 16) u80 80),Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z7356,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3300⟩,⟨⟨(R u103 Z330 103),(R (R Z5063 u15 15) u79 79),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1368,Z6481,Z1368,Z1368⟩,⟨(R u109 Z2322 109),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3633⟩,⟨⟨Z508,(R (R Z5302 u15 15) u79 79),Z508,Z508⟩,⟨(R u29 Z1555 29),Z6755,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),Z7806,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3885⟩,⟨⟨(R Z957 u20 20),Z6008,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1837,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1837,Z1837⟩,(R u113 Z2933 113),(R (R Z4210 u15 15) u79 79)⟩⟩,⟨⟨⟨Z146,Z4799,Z146,Z146⟩,⟨Z1203,(R (R (R Z6332 u16 16) u54 54) u80 80),Z1203,Z1203⟩,⟨Z2180,(R (R Z7409 u16 16) u80 80),Z2180,Z2180⟩,Z3352⟩,⟨⟨Z369,Z5143,Z369,Z369⟩,⟨Z1419,Z6540,Z1419,Z1419⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7597,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3712⟩,⟨⟨(R Z563 u79 79),Z5516,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z6783 u16 16) u80 80),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u113 Z2613 113),Z4005⟩,⟨⟨(R u84 Z1022 84),Z6106,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u108 Z1862 108),(R (R Z7173 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R Z3020 u60 60),Z4316⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4350,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1034 84),Z6118,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z7192 u16 16) u80 80),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z165 u20 20),Z4813,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u56 Z1211 56),(R (R Z6344 u16 16) u80 80),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R Z2211 u44 44),(R (R Z7415 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3385⟩,⟨⟨Z380,Z5186,Z380,Z380⟩,⟨(R u29 Z1468 29),Z6556,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R Z7618 u54 54),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3735⟩,⟨⟨Z579,Z5580,Z579,Z579⟩,⟨(R (R Z1655 u80 80) u92 92),(R (R Z6790 u16 16) u80 80),(R (R Z1655 u80 80) u92 92),(R (R Z1655 u80 80) u92 92)⟩,Z2628,Z4030⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4451,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1095,Z6184,Z1095,Z1095⟩,⟨(R u103 Z2015 103),Z7257,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨(R u65 Z233 65),(R (R Z4922 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1255 29),Z6410,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u124 (R u108 Z2274 108) 124),(R (R (R Z7436 u16 16) u80 80) u92 92),(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,Z3489⟩,⟨⟨(R u65 Z434 65),(R (R Z5230 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1492 93),Z6608,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2510 113),(R (R Z7692 u54 54) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3823⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z5701,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u38 Z1730 38),Z6842,(R u38 Z1730 38),(R u38 Z1730 38)⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z4122 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4571,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,Z6256,Z1142,Z1142⟩,⟨(R u56 (R u38 Z2046 38) 56),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z295 u102 102),Z4981,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1330,Z6456,Z1330,Z1330⟩,⟨(R u45 Z2306 45),(R (R Z7459 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3581⟩,⟨⟨Z492,(R (R Z5261 u15 15) u79 79),Z492,Z492⟩,⟨(R u29 Z1508 29),Z6692,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R Z7754 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3873⟩,⟨⟨(R Z907 u20 20),(R (R Z5972 u16 16) u80 80),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1815,(R (R Z6902 u16 16) u80 80),Z1815,Z1815⟩,(R u56 Z2847 56),(R (R Z4195 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R (R Z6309 u16 16) u80 80),Z1183,Z1183⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z7372 u54 54),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R u103 Z345 103),Z5089,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1381,(R Z6500 u92 92),Z1381,Z1381⟩,⟨(R u109 Z2328 109),(R (R Z7486 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3649⟩,⟨⟨Z522,Z5438,Z522,Z522⟩,⟨(R u93 Z1580 93),(R Z6763 u64 64),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),(R Z7834 u54 54),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3976⟩,⟨⟨(R u84 Z967 84),Z6030,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u108 Z1849 108),(R (R Z7070 u16 16) u80 80),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u62 Z2952 62),(R (R Z4226 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4372,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 Z1039 84) u92 92),Z6138,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R Z7197 u16 16) u54 54) u80 80),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u84 Z175 84),Z4828,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u56 Z1221 56),Z6354,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u108 Z2220 108),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3395⟩,⟨⟨Z391,(R (R Z5211 u15 15) u79 79),Z391,Z391⟩,⟨(R u29 Z1473 29),(R Z6568 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2466 108),(R Z7651 u64 64),(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3760⟩,⟨⟨Z593,Z5598,Z593,Z593⟩,⟨Z1659,Z6810,Z1659,Z1659⟩,(R u124 (R u84 Z2669 84) 124),Z4052⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4476,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1118 u54 54),Z6198,(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R u103 Z2024 103),(R Z7271 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R u38 Z262 38),(R (R Z4926 u15 15) u79 79),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u93 Z1292 93),Z6418,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u108 Z2279 108),(R (R (R Z7442 u16 16) u80 80) u92 92),(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3498⟩,⟨⟨Z455,(R (R Z5237 u15 15) u79 79),Z455,Z455⟩,⟨(R u93 Z1496 93),Z6620,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2514 113),(R (R Z7700 u54 54) u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3830⟩,⟨⟨(R Z720 u80 80),Z5737,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1761 u102 102),Z6850,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u56 Z2792 56),Z4132⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4670,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1146,(R Z6276 u54 54),Z1146,Z1146⟩,⟨(R u103 Z2061 103),(R Z7338 u54 54),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3255⟩,⟨⟨(R Z299 u102 102),Z5011,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1354 u92 92),Z6464,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2315 109),(R (R Z7464 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3596⟩,⟨⟨Z499,(R (R Z5271 u15 15) u79 79),Z499,Z499⟩,⟨(R u93 Z1528 93),(R (R Z6716 u16 16) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),(R Z7771 u54 54),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3877⟩,⟨⟨(R u84 Z923 84),(R Z5988 u92 92),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1822,(R (R (R Z6935 u16 16) u80 80) u92 92),Z1822,Z1822⟩,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z4202 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4772 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1195,(R (R Z6314 u16 16) u80 80),Z1195,Z1195⟩,⟨Z2170,(R (R Z7391 u54 54) u64 64),Z2170,Z2170⟩,Z3328⟩,⟨⟨Z356,Z5114,Z356,Z356⟩,⟨(R Z1407 u92 92),(R (R Z6516 u54 54) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z7552 u54 54),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3672⟩,⟨⟨Z548,Z5463,Z548,Z548⟩,⟨(R u93 Z1592 93),Z6771,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2589 49),(R (R Z3983 u15 15) u79 79)⟩,⟨⟨Z979,(R Z6060 u92 92),Z979,Z979⟩,⟨Z1854,(R (R Z7076 u16 16) u80 80),Z1854,Z1854⟩,(R u124 Z2976 124),(R (R Z4234 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4402,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z6154,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z7219,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,Z3043⟩,⟨⟨(R u84 Z184 84),Z4858,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1232 84),Z6368,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u108 Z2225 108),(R (R Z7426 u16 16) u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3434⟩,⟨⟨(R Z400 u80 80),(R (R Z5217 u15 15) u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1484 93),Z6580,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2478 108),(R Z7678 u54 54),(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3764⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z5633,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6829 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2714 113),Z4062⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4526,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z6216 u54 54),Z1128,Z1128⟩,⟨(R u103 Z2028 103),(R (R (R Z7296 u16 16) u80 80) u92 92),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z275,(R (R Z4932 u15 15) u79 79),Z275,Z275⟩,⟨Z1307,(R Z6432 u54 54),Z1307,Z1307⟩,⟨(R u124 (R u108 Z2284 108) 124),(R (R Z7447 u16 16) u80 80),(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,Z3506⟩,⟨⟨Z471,(R (R Z5246 u15 15) u79 79),Z471,Z471⟩,⟨Z1500,Z6662,Z1500,Z1500⟩,⟨(R u113 Z2518 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3852⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5782,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1786 u39 39),(R Z6858 u54 54),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2828,Z4148⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4734 u15 15) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1154,(R (R Z6294 u16 16) u80 80),Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R Z7345 u92 92),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3263⟩,⟨⟨(R (R Z325 u15 15) u39 39),(R (R Z5060 u15 15) u79 79),(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1358,(R Z6476 u54 54),Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R (R (R Z7474 u16 16) u54 54) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3618⟩,⟨⟨Z504,(R (R Z5293 u15 15) u79 79),Z504,Z504⟩,⟨(R u93 Z1534 93),Z6750,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2555 113),(R Z7786 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3881⟩,⟨⟨Z927,Z5996,Z927,Z927⟩,⟨Z1830,(R (R Z6940 u16 16) u80 80),Z1830,Z1830⟩,(R u49 Z2908 49),(R (R Z4207 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4778 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1199,(R (R Z6326 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u108 Z2177 108),(R (R Z7402 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3337⟩,⟨⟨Z363,Z5132,Z363,Z363⟩,⟨(R Z1411 u92 92),Z6534,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2394 45),(R Z7578 u92 92),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3707⟩,⟨⟨(R Z560 u79 79),Z5498,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6779 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2604 113),Z3992⟩,⟨⟨(R u84 Z1018 84),Z6070,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1858 108),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2999,(R (R Z4251 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4423,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1077 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2009 103),(R (R Z7247 u64 64) u92 92),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u1 Z195 1),Z4910,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1239 84),Z6392,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u108 Z2269 108),(R (R Z7432 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3455⟩,⟨⟨(R Z404 u80 80),(R (R Z5224 u15 15) u79 79),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u93 Z1488 93),Z6592,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2506 113),(R Z7687 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5662,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6834 u54 54) u92 92),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R Z2782 u120 120) u126 126),Z4078⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4535,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1137,(R (R Z6234 u16 16) u80 80),Z1137,Z1137⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R Z7301 u16 16) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z285,Z4965,Z285,Z285⟩,⟨Z1322,Z6444,Z1322,Z1322⟩,⟨(R u108 Z2290 108),(R (R Z7453 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,Z3536⟩,⟨⟨Z478,(R (R Z5252 u15 15) u79 79),Z478,Z478⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z6676 u54 54),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2524 49),(R Z7740 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3857⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5958,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),(R Z6874 u54 54),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u103 Z2832 103),Z4170⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4746,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1170,(R (R Z6302 u16 16) u80 80),Z1170,Z1170⟩,⟨Z2133,(R Z7357 u54 54),Z2133,Z2133⟩,(R u124 Z3309 124)⟩,⟨⟨Z332,(R (R Z5066 u15 15) u79 79),Z332,Z332⟩,⟨Z1369,Z6484,Z1369,Z1369⟩,⟨(R u109 Z2323 109),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3639⟩,⟨⟨Z509,(R (R Z5306 u15 15) u79 79),Z509,Z509⟩,⟨(R u29 Z1557 29),Z6756,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2574,(R Z7808 u54 54),Z2574,Z2574⟩,Z3886⟩,⟨⟨(R Z958 u20 20),(R Z6012 u54 54),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1844 u44 44),(R Z6977 u54 54),(R Z1844 u44 44),(R Z1844 u44 44)⟩,(R u113 Z2934 113),(R (R Z4211 u15 15) u79 79)⟩⟩,⟨⟨⟨Z148,Z4800,Z148,Z148⟩,⟨Z1204,(R (R Z6334 u16 16) u80 80),Z1204,Z1204⟩,⟨Z2182,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2182,Z2182⟩,Z3357⟩,⟨⟨Z372,Z5147,Z372,Z372⟩,⟨Z1425,Z6546,Z1425,Z1425⟩,⟨(R u109 Z2420 109),Z7606,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3716⟩,⟨⟨Z565,Z5527,Z565,Z565⟩,⟨Z1641,(R (R Z6784 u16 16) u80 80),Z1641,Z1641⟩,(R u113 Z2614 113),Z4006⟩,⟨⟨(R u84 Z1025 84),Z6108,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1863,Z7180,Z1863,Z1863⟩,(R Z3021 u60 60),Z4318⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4352,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z6128 u92 92),(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7193 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z166 u20 20),Z4816,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1215,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1215,Z1215⟩,⟨(R Z2212 u44 44),(R (R (R Z7418 u16 16) u54 54) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3386⟩,⟨⟨Z383,(R (R Z5208 u15 15) u79 79),Z383,Z383⟩,⟨(R u29 Z1469 29),Z6558,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R Z7641 u92 92),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z5587,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1656 u80 80),(R (R Z6791 u16 16) u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R (R Z2652 u20 20) u60 60),Z4031⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1101,(R Z6192 u92 92),Z1101,Z1101⟩,⟨(R u103 Z2016 103),Z7259,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u124 Z3089 124)⟩,⟨⟨Z244,(R (R Z4923 u15 15) u79 79),Z244,Z244⟩,⟨(R u93 Z1281 93),Z6412,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2275 108),(R (R (R Z7438 u16 16) u80 80) u92 92),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3493⟩,⟨⟨(R u65 Z440 65),(R (R Z5234 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z6612 u54 54),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2511 113),(R Z7695 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3826⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z5712,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨Z1736,(R Z6843 u54 54),Z1736,Z1736⟩,Z2787,(R (R Z4123 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4588,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1143,Z6260,Z1143,Z1143⟩,⟨(R u56 Z2047 56),Z7320,(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R Z296 u102 102),Z4986,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1341,Z6458,Z1341,Z1341⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,Z3582⟩,⟨⟨Z496,(R (R Z5262 u15 15) u79 79),Z496,Z496⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6696,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2532 49),(R Z7758 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3874⟩,⟨⟨(R u84 Z920 84),Z5974,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1818,(R (R Z6917 u16 16) u80 80),Z1818,Z1818⟩,(R u56 Z2850 56),(R (R Z4196 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4769 u15 15) u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R (R Z6310 u16 16) u80 80),Z1184,Z1184⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7376 u64 64),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3324⟩,⟨⟨(R Z347 u79 79),Z5097,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1383,(R Z6502 u92 92),Z1383,Z1383⟩,⟨(R u109 Z2356 109),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3651⟩,⟨⟨Z536,Z5442,Z536,Z536⟩,⟨(R u93 Z1581 93),(R (R Z6764 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z7836 u54 54) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3978⟩,⟨⟨(R u84 Z968 84),(R (R Z6042 u16 16) u80 80),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1851,(R (R Z7072 u16 16) u80 80),Z1851,Z1851⟩,(R u62 Z2963 62),(R (R Z4227 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4374,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1040 84) u92 92),Z6140,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨(R (R u38 Z1946 38) u46 46),(R (R Z7199 u16 16) u80 80),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u84 Z179 84),Z4837,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1228 84),(R Z6360 u92 92),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u108 Z2222 108),(R (R (R Z7423 u16 16) u80 80) u92 92),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3410⟩,⟨⟨Z392,(R (R Z5212 u15 15) u79 79),Z392,Z392⟩,⟨(R u29 Z1474 29),Z6570,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2467 108),(R Z7662 u54 54),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3761⟩,⟨⟨(R u108 Z595 108),Z5603,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6813 u54 54),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u124 (R u84 Z2674 84) 124),(R (R Z4054 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4492,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1119 u54 54),Z6200,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u103 Z2025 103),(R Z7278 u54 54),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u124 (R Z3100 u92 92) 124)⟩,⟨⟨(R u38 Z263 38),(R (R Z4927 u15 15) u79 79),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u93 Z1293 93),Z6420,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),(R (R (R (R Z7443 u16 16) u64 64) u80 80) u92 92),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,Z3500⟩,⟨⟨Z459,(R (R Z5240 u15 15) u79 79),Z459,Z459⟩,⟨(R u93 Z1497 93),(R Z6656 u54 54),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2515 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3847⟩,⟨⟨(R Z721 u80 80),Z5738,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1762,(R Z6851 u54 54),Z1762,Z1762⟩,(R u56 Z2794 56),Z4134⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1147,Z6278,Z1147,Z1147⟩,⟨(R u103 Z2063 103),Z7341,(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3258⟩,⟨⟨Z300,Z5037,Z300,Z300⟩,⟨(R Z1355 u92 92),Z6470,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2316 109),(R (R Z7465 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3613⟩,⟨⟨Z501,(R (R Z5272 u15 15) u79 79),Z501,Z501⟩,⟨(R u93 Z1529 93),(R (R Z6733 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),Z7774,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3878⟩,⟨⟨(R u84 Z924 84),Z5990,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1824,(R (R Z6936 u16 16) u80 80),Z1824,Z1824⟩,(R (R u56 Z2865 56) u64 64),(R (R Z4203 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4773 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1196,(R (R Z6316 u16 16) u80 80),Z1196,Z1196⟩,⟨Z2171,(R (R Z7398 u16 16) u80 80),Z2171,Z2171⟩,Z3331⟩,⟨⟨Z357,Z5117,Z357,Z357⟩,⟨(R Z1408 u92 92),(R Z6520 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2382,(R Z7567 u92 92),Z2382,Z2382⟩,Z3674⟩,⟨⟨Z554,Z5468,Z554,Z554⟩,⟨(R u93 Z1594 93),Z6773,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2590 49),(R (R Z3984 u15 15) u79 79)⟩,⟨⟨Z980,Z6062,Z980,Z980⟩,⟨(R u108 Z1855 108),(R (R (R Z7077 u16 16) u54 54) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u124 Z2987 124),(R (R Z4235 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4404,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1051 29),Z6156,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u103 Z2004 103),(R Z7237 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z3044⟩,⟨⟨(R u84 Z186 84),Z4888,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1233 84),Z6378,(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨Z2230,(R (R (R Z7429 u16 16) u54 54) u80 80),Z2230,Z2230⟩,Z3451⟩,⟨⟨(R Z401 u80 80),(R (R Z5221 u15 15) u79 79),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1485 93),(R Z6584 u54 54),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2485 u80 80),(R (R Z7681 u54 54) u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3767⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5642,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6830 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2719 113),Z4064⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4528,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1132,Z6218,Z1132,Z1132⟩,⟨(R u103 Z2029 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z276,(R (R Z4936 u15 15) u79 79),Z276,Z276⟩,⟨Z1309,Z6434,Z1309,Z1309⟩,⟨(R u124 (R u108 Z2285 108) 124),(R (R (R Z7448 u16 16) u54 54) u80 80),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,Z3527⟩,⟨⟨Z472,(R (R Z5247 u15 15) u79 79),Z472,Z472⟩,⟨(R u29 Z1501 29),Z6666,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2519 113),(R (R Z7718 u54 54) u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3854⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5842,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R Z6862 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u103 Z2829 103),Z4152⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4737,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1155,(R (R Z6296 u16 16) u80 80),Z1155,Z1155⟩,⟨(R u109 Z2110 109),(R (R Z7352 u64 64) u92 92),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R Z326 u15 15) u39 39),(R (R Z5061 u15 15) u79 79),(R (R Z326 u15 15) u39 39),(R (R Z326 u15 15) u39 39)⟩,⟨(R Z1359 u92 92),Z6478,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2320 109),(R (R Z7477 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3619⟩,⟨⟨Z506,(R (R Z5297 u15 15) u79 79),Z506,Z506⟩,⟨Z1553,(R Z6753 u92 92),Z1553,Z1553⟩,⟨(R u113 Z2556 113),(R (R Z7790 u54 54) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3882⟩,⟨⟨Z934,Z5998,Z934,Z934⟩,⟨Z1831,(R (R (R Z6941 u16 16) u54 54) u80 80),Z1831,Z1831⟩,(R u113 Z2921 113),(R (R Z4208 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4779 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1200,(R (R Z6328 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u108 Z2178 108),(R (R Z7403 u16 16) u80 80),(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3339⟩,⟨⟨Z365,Z5133,Z365,Z365⟩,⟨Z1414,Z6536,Z1414,Z1414⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7580 u92 92),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3708⟩,⟨⟨(R Z561 u79 79),Z5502,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6781 u16 16) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u113 Z2605 113),Z3998⟩,⟨⟨(R u84 Z1019 84),Z6078,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1859 108),(R Z7147 u54 54),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z3018,(R (R Z4252 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4426,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1082 93),(R (R Z6176 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2010 103),Z7248,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u65 Z221 65),Z4915,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1241,Z6402,Z1241,Z1241⟩,⟨(R u108 Z2270 108),(R (R (R Z7433 u16 16) u64 64) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3456⟩,⟨⟨(R Z405 u80 80),(R (R Z5225 u15 15) u79 79),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1489 93),Z6596,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2507 113),(R Z7688 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3797⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5687,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,(R (R Z6838 u64 64) u92 92),Z1712,Z1712⟩,(R (R Z2783 u102 102) u120 120),Z4082⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4552,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1138,(R (R Z6236 u16 16) u80 80),Z1138,Z1138⟩,⟨(R u38 Z2043 38),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u38 Z2043 38),(R u38 Z2043 38)⟩,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩,⟨⟨Z287,Z4974,Z287,Z287⟩,⟨Z1323,(R Z6448 u64 64),Z1323,Z1323⟩,⟨(R u45 Z2302 45),(R (R Z7455 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3566⟩,⟨⟨Z486,(R (R Z5253 u15 15) u79 79),Z486,Z486⟩,⟨(R u29 Z1505 29),(R Z6680 u54 54),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z7742,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3861⟩,⟨⟨Z883,Z5964,Z883,Z883⟩,⟨(R u103 Z1798 103),(R Z6875 u54 54),(R u103 Z1798 103),(R u103 Z1798 103)⟩,(R u103 Z2833 103),Z4186⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4750,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1172,(R (R Z6304 u16 16) u80 80),Z1172,Z1172⟩,⟨Z2136,(R Z7361 u64 64),Z2136,Z2136⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨(R u103 Z333 103),(R (R Z5067 u15 15) u79 79),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1370,Z6488,Z1370,Z1370⟩,⟨(R u109 Z2324 109),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3642⟩,⟨⟨Z510,Z5425,Z510,Z510⟩,⟨(R u29 Z1564 29),Z6758,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2575,(R Z7809 u54 54),Z2575,Z2575⟩,Z3922⟩,⟨⟨(R Z959 u20 20),Z6014,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1845,(R (R Z7053 u16 16) u80 80),Z1845,Z1845⟩,(R u113 Z2939 113),(R (R Z4212 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,Z4802,Z159,Z159⟩,⟨(R u56 Z1205 56),(R (R Z6336 u16 16) u80 80),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2189,(R (R Z7411 u16 16) u80 80),Z2189,Z2189⟩,Z3359⟩,⟨⟨(R Z374 u16 16),Z5152,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1435 u20 20) u60 60),Z6548,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z7607 u54 54),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3718⟩,⟨⟨Z567,Z5537,Z567,Z567⟩,⟨Z1647,(R (R Z6785 u16 16) u80 80),Z1647,Z1647⟩,(R u113 Z2615 113),Z4008⟩,⟨⟨(R u84 Z1027 84),(R (R Z6110 u16 16) u80 80),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1867,(R Z7187 u64 64),Z1867,Z1867⟩,(R Z3022 u60 60),Z4326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4366,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1037 84) u92 92),Z6130,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7194 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 Z3030 124)⟩,⟨⟨(R Z167 u20 20),Z4819,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u56 Z1216 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2217 108),(R (R Z7419 u16 16) u80 80),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3390⟩,⟨⟨Z385,(R (R Z5209 u15 15) u79 79),Z385,Z385⟩,⟨(R u29 Z1470 29),Z6560,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7642 u64 64) u92 92),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5593,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R (R Z1657 u80 80) u92 92),(R (R (R Z6792 u16 16) u64 64) u80 80),(R (R Z1657 u80 80) u92 92),(R (R Z1657 u80 80) u92 92)⟩,(R u124 (R u84 Z2663 84) 124),Z4032⟩⟩,⟨⟨⟨Z35,Z4468,Z35,Z35⟩,⟨Z1107,Z6194,Z1107,Z1107⟩,⟨(R u103 Z2021 103),Z7266,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨Z247,(R (R Z4924 u15 15) u79 79),Z247,Z247⟩,⟨(R u93 Z1286 93),Z6414,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R (R (R (R Z7439 u16 16) u54 54) u80 80) u92 92),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,Z3495⟩,⟨⟨(R u65 Z441 65),(R (R Z5235 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),Z6614,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2512 113),(R (R Z7696 u64 64) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3827⟩,⟨⟨(R Z718 u80 80),Z5716,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1759 u102 102),(R Z6847 u64 64),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u56 Z2789 56),(R (R Z4124 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4655,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1144,Z6270,Z1144,Z1144⟩,⟨(R u56 Z2049 56),Z7324,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3244⟩,⟨⟨(R Z297 u102 102),Z4997,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1350,Z6460,Z1350,Z1350⟩,⟨(R u109 Z2313 109),(R (R Z7462 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3585⟩,⟨⟨Z497,(R (R Z5263 u15 15) u79 79),Z497,Z497⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6704,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2549 113),(R (R Z7762 u54 54) u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3875⟩,⟨⟨(R u84 Z921 84),Z5976,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1819,(R (R Z6932 u16 16) u80 80),Z1819,Z1819⟩,(R u56 Z2859 56),(R (R Z4198 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4770 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1187,(R (R Z6312 u16 16) u80 80),Z1187,Z1187⟩,⟨(R u108 Z2164 108),(R Z7383 u54 54),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3325⟩,⟨⟨Z353,Z5101,Z353,Z353⟩,⟨Z1400,(R Z6504 u92 92),Z1400,Z1400⟩,⟨(R u109 Z2359 109),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3656⟩,⟨⟨Z541,Z5449,Z541,Z541⟩,⟨(R u93 Z1583 93),Z6769,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2587 49),Z3980⟩,⟨⟨(R u84 Z970 84),Z6046,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u108 Z1852 108),(R (R Z7073 u16 16) u80 80),(R u108 Z1852 108),(R u108 Z1852 108)⟩,(R u62 Z2965 62),(R (R Z4231 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4378,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 Z1041 84) u92 92),Z6146,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z7200 u16 16) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u84 Z181 84),Z4838,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1229,Z6362,Z1229,Z1229⟩,⟨(R u108 Z2223 108),(R (R Z7424 u16 16) u80 80),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3422⟩,⟨⟨Z395,(R (R Z5215 u15 15) u79 79),Z395,Z395⟩,⟨(R u29 Z1475 29),Z6572,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2472 108),(R Z7666 u64 64),(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3762⟩,⟨⟨(R u108 Z600 108),Z5607,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6824 u54 54),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2708 113),(R (R Z4055 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1121 u54 54),Z6202,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u103 Z2026 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u38 Z267 38),(R (R Z4930 u15 15) u79 79),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u93 Z1299 93),Z6426,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2281 108),(R (R Z7444 u16 16) u80 80),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3501⟩,⟨⟨Z460,(R (R Z5241 u15 15) u79 79),Z460,Z460⟩,⟨(R u93 Z1498 93),Z6658,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2516 113),(R Z7706 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3848⟩,⟨⟨Z722,Z5742,Z722,Z722⟩,⟨(R Z1763 u102 102),(R Z6855 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u56 Z2796 56),Z4138⟩⟩,⟨⟨⟨Z88,Z4676,Z88,Z88⟩,⟨Z1148,Z6280,Z1148,Z1148⟩,⟨(R u103 Z2065 103),(R Z7342 u64 64),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3260⟩,⟨⟨(R Z323 u39 39),(R (R Z5058 u15 15) u79 79),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R Z1356 u92 92),Z6472,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2317 109),(R (R Z7466 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3614⟩,⟨⟨Z502,(R (R Z5276 u15 15) u79 79),Z502,Z502⟩,⟨(R u93 Z1531 93),(R Z6743 u54 54),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2553 113),(R Z7775 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3879⟩,⟨⟨(R u84 Z925 84),Z5992,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1825,(R (R Z6937 u16 16) u80 80),Z1825,Z1825⟩,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z4204 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4774 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1197,(R (R Z6318 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u108 Z2175 108),(R (R Z7399 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3333⟩,⟨⟨Z359,Z5122,Z359,Z359⟩,⟨(R Z1409 u92 92),(R Z6524 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2383 45),Z7576,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3675⟩,⟨⟨Z558,Z5488,Z558,Z558⟩,⟨Z1606,(R Z6774 u54 54),Z1606,Z1606⟩,(R u49 Z2591 49),Z3990⟩,⟨⟨Z988,Z6064,Z988,Z988⟩,⟨Z1856,(R (R Z7078 u16 16) u80 80),Z1856,Z1856⟩,(R u124 Z2988 124),(R (R Z4236 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4418,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1070 93),Z6164,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2006 103),(R Z7240 u92 92),(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z3051⟩,⟨⟨(R u84 Z187 84),(R (R Z4904 u15 15) u79 79),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1235,(R Z6384 u54 54),Z1235,Z1235⟩,⟨Z2235,(R (R Z7430 u16 16) u80 80),Z2235,Z2235⟩,Z3452⟩,⟨⟨Z402,(R (R Z5222 u15 15) u79 79),Z402,Z402⟩,⟨(R u93 Z1486 93),Z6586,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2496 49),(R Z7684 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3773⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5646,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6831 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2731,Z4070⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4530,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1133,Z6224,Z1133,Z1133⟩,⟨Z2030,(R (R Z7298 u16 16) u80 80),Z2030,Z2030⟩,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z281,Z4953,Z281,Z281⟩,⟨Z1311,Z6436,Z1311,Z1311⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z7451 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,Z3528⟩,⟨⟨Z473,(R (R Z5248 u15 15) u79 79),Z473,Z473⟩,⟨(R u29 Z1502 29),Z6668,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2521 113),Z7733,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3855⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5846,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z6869 u54 54),Z1789,Z1789⟩,(R u103 Z2830 103),Z4162⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4738,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1158,(R (R Z6298 u16 16) u80 80),Z1158,Z1158⟩,⟨(R u109 Z2122 109),Z7354,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z329,(R (R Z5062 u15 15) u79 79),Z329,Z329⟩,⟨Z1360,Z6480,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3620⟩,⟨⟨Z507,(R (R Z5298 u15 15) u79 79),Z507,Z507⟩,⟨(R u29 Z1554 29),Z6754,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2557 113),(R Z7803 u54 54),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3883⟩,⟨⟨Z936,Z6000,Z936,Z936⟩,⟨Z1834,(R (R Z6944 u16 16) u80 80),Z1834,Z1834⟩,(R u113 Z2927 113),(R (R Z4209 u15 15) u79 79)⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u15 15) u79 79),Z141,Z141⟩,⟨Z1201,(R (R (R Z6330 u16 16) u54 54) u80 80),Z1201,Z1201⟩,⟨Z2179,(R (R (R Z7406 u16 16) u54 54) u80 80),Z2179,Z2179⟩,Z3351⟩,⟨⟨Z366,Z5142,Z366,Z366⟩,⟨Z1416,Z6538,Z1416,Z1416⟩,⟨(R u109 Z2411 109),Z7589,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3710⟩,⟨⟨Z562,Z5514,Z562,Z562⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R (R Z6782 u16 16) u80 80) u92 92),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u113 Z2612 113),Z4002⟩,⟨⟨(R u84 Z1021 84),Z6086,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z1861 108),(R Z7158 u54 54),(R u108 Z1861 108),(R u108 Z1861 108)⟩,Z3019,Z4314⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4430,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1083 93),Z6178,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2011 103),Z7255,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z227 65),Z4916,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1244 84),Z6404,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R (R (R Z7434 u16 16) u80 80) u92 92),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,Z3458⟩,⟨⟨(R u1 Z408 1),(R (R Z5228 u15 15) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1490 93),(R Z6600 u64 64),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2508 113),(R Z7689 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3799⟩,⟨⟨Z671,Z5688,Z671,Z671⟩,⟨(R u38 Z1723 38),Z6839,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),Z4094⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1139,Z6248,Z1139,Z1139⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z7304 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,Z3211⟩,⟨⟨Z290,Z4978,Z290,Z290⟩,⟨Z1327,(R Z6452 u92 92),Z1327,Z1327⟩,⟨(R u45 Z2303 45),(R (R (R Z7456 u16 16) u54 54) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3572⟩,⟨⟨Z488,(R (R Z5257 u15 15) u79 79),Z488,Z488⟩,⟨(R u29 Z1506 29),(R (R Z6685 u54 54) u64 64),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),(R Z7743 u54 54),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3866⟩,⟨⟨(R Z905 u20 20),Z5968,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u103 Z1808 103),(R (R Z6877 u54 54) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2835 u120 120),Z4188⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4751 u15 15) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1180,(R (R (R Z6306 u16 16) u80 80) u92 92),Z1180,Z1180⟩,⟨Z2156,(R Z7369 u64 64),Z2156,Z2156⟩,Z3318⟩,⟨⟨(R u103 Z336 103),(R (R Z5068 u15 15) u79 79),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1375,(R Z6496 u92 92),Z1375,Z1375⟩,⟨(R u109 Z2325 109),(R (R Z7484 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3644⟩,⟨⟨Z511,Z5426,Z511,Z511⟩,⟨(R u29 Z1566 29),(R Z6759 u54 54),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),(R (R Z7811 u54 54) u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3954⟩,⟨⟨(R Z960 u20 20),Z6024,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u108 Z1846 108),(R (R Z7068 u16 16) u80 80),(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2942,(R (R Z4215 u15 15) u79 79)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4803,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1209,(R (R Z6340 u16 16) u80 80),Z1209,Z1209⟩,⟨Z2209,(R (R Z7413 u16 16) u80 80),Z2209,Z2209⟩,Z3373⟩,⟨⟨(R Z377 u16 16),Z5173,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R Z6552 u54 54),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2435,Z7609,Z2435,Z2435⟩,Z3719⟩,⟨⟨Z568,Z5546,Z568,Z568⟩,⟨(R (R Z1653 u80 80) u92 92),(R (R Z6787 u16 16) u80 80),(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,(R u113 Z2616 113),Z4012⟩,⟨⟨(R u84 Z1028 84),(R (R Z6112 u16 16) u80 80),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1871,(R (R Z7190 u16 16) u80 80),Z1871,Z1871⟩,(R Z3023 u60 60),Z4327⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22612 ok22612)
