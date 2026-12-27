import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s34439 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293509) (lf 6789077437138304417806) (lf 90117)) (node (lf 90673421238059478307651620) (lf 918828887084204048) (lf 8781695115361749106744) (lf 90673421238059478307651620)) (node (lf 130306155323589) (lf 8265105215404137693238) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104396091597) (lf 1130537658700693552) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1138699) (lf 3277175) (lf 8707601874500905631764) (lf 1138699)) (node (lf 106114751783085) (lf 123155906297886) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 698140414741495816) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367650955440) (lf 1071986464089030764) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10000416900) (lf 16107724912) (lf 7674737329858134196246) (lf 10000416900)) (node (lf 8120639541) (lf 117661971955796) (lf 8120639541) (lf 8120639541)) (node (lf 8389369941) (lf 747682759824424974) (lf 8389369941) (lf 8389369941)) (node (lf 8121131097) (lf 7674593206973476683784) (lf 8121131097) (lf 8121131097))) (node (node (lf 1351843) (lf 954875276826345539) (lf 1107975676206186532) (lf 1351843)) (node (lf 581699) (lf 8855301941074556616748) (lf 581699) (lf 581699)) (node (lf 15906676933) (lf 1130537656955863062) (lf 15906676933) (lf 15906676933)) (node (lf 3178765) (lf 8559964867118130970636) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3178833) (lf 9002749776382260445198) (lf 1335435)) (node (lf 6936768500368374268044) (lf 1135002771930857488) (lf 1071971067906162768) (lf 6936768500368374268044)) (node (lf 61028197556295) (lf 9298113881832055013440) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856700463) (lf 1098979471933243419) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 112161729912970) (lf 3244417) (lf 8707691946493453205524) (lf 112161729912970)) (node (lf 31339638464533) (lf 11677368366) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511405016791359471638) (lf 1130517864806744072) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 68727329169461) (lf 7674476113383164837896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 100615985488007) (lf 878297596391964716) (lf 7674593222366639472676) (lf 100615985488007)) (node (lf 1548459) (lf 7895981169550786134046) (lf 1548459) (lf 1548459)) (node (lf 6376054815) (lf 1130533258372415502) (lf 6376054815) (lf 6376054815)) (node (lf 1121531563521933496) (lf 7674674271766769500168) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 127005875364007) (lf 136352529055822) (lf 8781478932684030279718) (lf 127005875364007)) (node (lf 14295801989) (lf 9150666019036560490540) (lf 14295801989) (lf 14295801989)) (node (lf 16577798375) (lf 90170356072484) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 6494001588452941152268) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 9002839848374808018958) (lf 10000375941)) (node (lf 97318524510375) (lf 112155421147152) (lf 9076897090125446414440) (lf 97318524510375)) (node (lf 53331750395921) (lf 9150593979034708475980) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129856946257) (lf 108862053744710) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 783713206178758790) (lf 131952334995472) (lf 9003083046053221351444) (lf 783713206178758790)) (node (lf 101717107957927) (lf 15033172020) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 698139315498287116) (lf 66526963769429) (lf 66526963769429)) (node (lf 1135041812513980628) (lf 6051198663690790535176) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3825377289) (lf 954870335063883822) (lf 9076590807967389319204) (lf 3825377289)) (node (lf 4094074925) (lf 819741998834958366) (lf 4094074925) (lf 4094074925)) (node (lf 942181) (lf 1130511268542185492) (lf 942181) (lf 942181)) (node (lf 974959) (lf 9076861008551869251592) (lf 974959) (lf 974959))) (node (node (lf 7046750217) (lf 1135030262339436640) (lf 9002839867066505691184) (lf 7046750217)) (node (lf 14027382921) (lf 963865983540903982) (lf 14027382921) (lf 14027382921)) (node (lf 16175145189) (lf 1130511269750145062) (lf 16175145189) (lf 16175145189)) (node (lf 3457325) (lf 9002839847275296391180) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764917767) (lf 3211625) (lf 6493929535256949604372) (lf 4764917767)) (node (lf 8781505959783715618958) (lf 1080981565829988368) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16309199059) (lf 9298239993616737894484) (lf 16309199059) (lf 16309199059)) (node (lf 62129454063665) (lf 1130538760359821392) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10035244958226898321416) (lf 12885450816) (lf 9076545764274534137878) (lf 10035244958226898321416)) (node (lf 7010591510958326464662) (lf 131954281152576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 936833944040112140) (lf 1810587) (lf 1810587)) (node (lf 135805189939383) (lf 8707538817509052563464) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960982613777399822) (lf 963877534855512118) (lf 9076680879959936892964) (lf 10551960982613777399822)) (node (lf 12953575607) (lf 1080950779504345118) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 792718756635082774) (lf 1990851) (lf 1990851)) (node (lf 8389533793) (lf 6789068428839538032652) (lf 8389533793) (lf 8389533793))) (node (node (lf 11611234443) (lf 16107044880) (lf 7674728341350577111096) (lf 11611234443)) (node (lf 1053954476615417994) (lf 954868679756480564) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 1130504673351368752) (lf 68727060930637) (lf 68727060930637)) (node (lf 3506487) (lf 1062926485121859596) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 8781325797102559870990) (lf 155659)) (node (lf 97318390292645) (lf 1008900880973791248) (lf 936856480538820676) (lf 97318390292645)) (node (lf 121509793800333) (lf 9150593966940080570422) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 1130511270958104632) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624270987) (lf 3219847) (lf 6789149498030877360148) (lf 13624270987)) (node (lf 105564995961004) (lf 95669054717996) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098995421161226388) (lf 747672307484549128) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896691) (lf 1130538762238869612) (lf 16577896691) (lf 16577896691))) (node (node (lf 14228299908) (lf 16912769148) (lf 8707800033984021921814) (lf 14228299908)) (node (lf 136902151184567) (lf 138552693194836) (lf 136902151184567) (lf 136902151184567)) (node (lf 16980386013) (lf 828747553117241358) (lf 16980386013) (lf 16980386013)) (node (lf 66528305946681) (lf 9002758780282980319240) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1351717) (lf 1080976071694614604) (lf 6789194543922755797030) (lf 1351717)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 747687708499165220) (lf 15369543845) (lf 15369543845)) (node (lf 3211535) (lf 6125057699778824273932) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3375445) (lf 8560036925811680657422) (lf 1089541)) (node (lf 8707709974640019669132) (lf 136347495333904) (lf 8781695128555888640080) (lf 8707709974640019669132)) (node (lf 100949364581849158054887438) (lf 9298167925027583557696) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 110620845065368920025317422) (lf 1130512371275055172) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 25839664226315) (lf 94568939094032) (lf 7674737328758622568468) (lf 25839664226315)) (node (lf 64324987297813) (lf 116559910174766) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 112434676557187076642734132) (lf 8781280757807751200776) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 819742003734659206) (lf 918828892922937388) (lf 8781397866791225835556) (lf 819742003734659206)) (node (lf 1564843) (lf 783713201815928862) (lf 1564843) (lf 1564843)) (node (lf 15101321431) (lf 1107970730014720014) (lf 15101321431) (lf 15101321431)) (node (lf 2056435) (lf 8781478916191355863048) (lf 2056435) (lf 2056435))) (node (node (lf 1035923583015338118) (lf 1080980466318344259) (lf 8560226090190170095654) (lf 1035923583015338118)) (node (lf 12027736550504854511682) (lf 1008901980485484590) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 1130533259848810532) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 7305703363693911605260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 9076689875064563744782) (lf 13221666949)) (node (lf 131404458762415) (lf 1080976068271767568) (lf 131404458762415) (lf 131404458762415)) (node (lf 12396644407632502292496) (lf 9298276018015710412876) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913457) (lf 1062958374113345606) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 95668115988614) (lf 138549404860432) (lf 6789140491931134230550) (lf 95668115988614)) (node (lf 105015777091735) (lf 112162400469046) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691900407449987498068) (lf 1130493675819008012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147447) (lf 7674512142180183867400) (lf 8121147447) (lf 8121147447))) (node (node (lf 1261038683465875464) (lf 1135014320159031342) (lf 828752497295687716) (lf 1261038683465875464)) (node (lf 16980123837) (lf 9150404802561591132190) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 81369766256660) (lf 1892581) (lf 1892581)) (node (lf 1024121) (lf 6493893502061884063756) (lf 1024121) (lf 1024121))) (node (node (lf 3825508361) (lf 1135043458626453624) (lf 891809489148756016) (lf 3825508361)) (node (lf 15637979273) (lf 1135002771931119662) (lf 15637979273) (lf 15637979273)) (node (lf 1925227) (lf 91269867700262) (lf 1925227) (lf 1925227)) (node (lf 3457327) (lf 7674737324360576057356) (lf 3457327) (lf 3457327)))) (node (node (node (lf 11208302727) (lf 3244397) (lf 675621313871790100) (lf 11208302727)) (node (lf 26941189365777) (lf 1117024657037197328) (lf 26941189365777) (lf 26941189365777)) (node (lf 16309182611) (lf 9150666042126304673878) (lf 16309182611) (lf 16309182611)) (node (lf 132507192107185) (lf 138004547862616) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10035389090457605734408) (lf 1335374) (lf 792716003695263766) (lf 10035389090457605734408)) (node (lf 9076653869361651826838) (lf 116561923440716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 137998105247756) (lf 1826971) (lf 1826971)) (node (lf 9150697582724241866934) (lf 6125057697579801018376) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 8707755005684329529380) (lf 12819095695)) (node (lf 12819292319) (lf 9298113863140357341214) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 1130511268676403222) (lf 7315726437) (lf 7315726437)) (node (lf 14167657960940944228416) (lf 666609716570521612) (lf 14167657960940944228416) (lf 14167657960940944228416))) (node (node (lf 15771984011) (lf 783713199668314128) (lf 891813887195267128) (lf 15771984011)) (node (lf 44535388872717) (lf 117653516173364) (lf 44535388872717) (lf 44535388872717)) (node (lf 110016824881924623630630988) (lf 1130512369932877872) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473723) (lf 8781713105571002810380) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 6789140487533087719438) (lf 1204357)) (node (lf 103915728511141) (lf 819750793317302288) (lf 9076734941847163109446) (lf 103915728511141)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 101165472350264) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 42334217707533) (lf 3441021) (lf 792714904183635988) (lf 42334217707533)) (node (lf 1466419) (lf 112161729380396) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1130500272620437512) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880243) (lf 5239505895649074839560) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691241495) (lf 878296495940796446) (lf 8707908120375079010326) (lf 3691241495)) (node (lf 16644571321) (lf 138552827412566) (lf 16644571321) (lf 16644571321)) (node (lf 1135030266232471756) (lf 1130512367651176462) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 66527500640313) (lf 792708307113869320) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 125355869642914) (lf 1117004865827602499) (lf 8707655927592038826022) (lf 125355869642914)) (node (lf 11953940565911115702338) (lf 1008900880974069804) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047274567) (lf 1130500274499485732) (lf 7047274567) (lf 7047274567)) (node (lf 3440913) (lf 7305649320498383061004) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8560081961807954444302) (lf 2483134469)) (node (lf 26941189316623) (lf 1116992771199516688) (lf 1062977062656868440) (lf 26941189316623)) (node (lf 1712209) (lf 1008918473160114252) (lf 1712209) (lf 1712209)) (node (lf 1080995317913796782) (lf 1044942876092203076) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 43433863667727) (lf 105564055535632) (lf 8781587009179482718228) (lf 43433863667727)) (node (lf 93091568007182266614972436) (lf 136351119769646) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951382) (lf 1130534357481406472) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139104933028069) (lf 6124958618387998687240) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 963870386419851398) (lf 963877534184423468) (lf 7231916400593078714404) (lf 963870386419851398)) (node (lf 1466523) (lf 8855220868584682405918) (lf 1466523) (lf 1466523)) (node (lf 6510338137) (lf 738675560972320788) (lf 6510338137) (lf 6510338137)) (node (lf 68727329366077) (lf 8707745983091911983112) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825524773) (lf 1135023665269669972) (lf 8781695105466144456742) (lf 3825524773)) (node (lf 15503909063) (lf 8264961095818015064110) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1107975678689460260) (lf 15503777959) (lf 15503777959)) (node (lf 3227943) (lf 8707655913298387664908) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3473761) (lf 9076734911060837531662) (lf 1006706695)) (node (lf 131403384971407) (lf 117653516173328) (lf 131403384971407) (lf 131403384971407)) (node (lf 15101206733) (lf 1117010363385823310) (lf 15101206733) (lf 15101206733)) (node (lf 7584194665) (lf 1130537660177088582) (lf 7584194665) (lf 7584194665))) (node (node (lf 44531361898509) (lf 11544059948) (lf 738672808166719510) (lf 44531361898509)) (node (lf 135802102669463) (lf 123157516910646) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 792718755963994124) (lf 778323) (lf 778323)) (node (lf 7986667575) (lf 9002677715489687502856) (lf 7986667575) (lf 7986667575))) (node (node (lf 253979) (lf 10939383860) (lf 9002839860469435924516) (lf 253979)) (node (lf 4362592287) (lf 918821190637289502) (lf 4362592287) (lf 4362592287)) (node (lf 1876131) (lf 1130531059751780372) (lf 1876131) (lf 1876131)) (node (lf 991345) (lf 639588118806249484) (lf 991345) (lf 991345))) (node (node (lf 7046897713) (lf 426000) (lf 8707800048277673082928) (lf 7046897713)) (node (lf 1044949476048404616) (lf 8855446057362144362542) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 15906726059) (lf 1062940781927301158) (lf 15906726059) (lf 15906726059)) (node (lf 3391797) (lf 9076689873965052117004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 6125057704176870785044) (lf 13355835527)) (node (lf 62125695688721) (lf 95668115193886) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327403610181) (lf 138002668584987) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507057856721) (lf 135250333057112) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 14228676692) (lf 7305739397988488773654) (lf 12013707411)) (node (lf 3825655861) (lf 136353133035596) (lf 3825655861) (lf 3825655861)) (node (lf 2056395) (lf 1130533258238197772) (lf 2056395) (lf 2056395)) (node (lf 8121147509) (lf 7674584199774221926408) (lf 8121147509) (lf 8121147509))) (node (node (lf 1573022) (lf 1008911880586788928) (lf 8560226089090658467876) (lf 1573022)) (node (lf 11806208975238779568176) (lf 9298239963929923944478) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 137998776336406) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 9002677717688710758412) (lf 3219847) (lf 3219847))) (node (node (lf 59926672416811) (lf 86866653331472) (lf 8560226100085774745656) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 1117015860944044084) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057873101) (lf 138000521166896) (lf 132507057873101) (lf 132507057873101)) (node (lf 3408193) (lf 6493920524759159963662) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 738668410120208398) (lf 1204359)) (node (lf 130304812916909) (lf 954858784151683088) (lf 9076843028238220197958) (lf 130304812916909)) (node (lf 8707854109071898083468) (lf 1135012667535769664) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 1062950677531951160) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 112711552835717) (lf 3441023) (lf 7231952420594004721684) (lf 112711552835717)) (node (lf 16308953267) (lf 123156845821996) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003847) (lf 1130511267736879112) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727597867123) (lf 6124949611188743929864) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 6494001601647080685604) (lf 47832447049751)) (node (lf 417819) (lf 136355548954736) (lf 417819) (lf 417819)) (node (lf 794719) (lf 137998239465486) (lf 794719) (lf 794719)) (node (lf 136905641238713) (lf 9002803816279254106120) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368103) (lf 116553870327875) (lf 7674674288259443916838) (lf 1368103)) (node (lf 14295867589) (lf 8855392013067104190508) (lf 14295867589) (lf 14295867589)) (node (lf 7986798663) (lf 891802896575283236) (lf 7986798663) (lf 7986798663)) (node (lf 3277079) (lf 8707601870102859120652) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9463472261) (lf 3227993) (lf 7674674275065304383502) (lf 9463472261)) (node (lf 61026049777679) (lf 954868679756480528) (lf 1108015258624950360) (lf 61026049777679)) (node (lf 62128917192783) (lf 9298113888429124780108) (lf 62128917192783) (lf 62128917192783)) (node (lf 131407344877742) (lf 1130534361507938372) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 81605370723245044590043146) (lf 112163272884240) (lf 1098959680724205588) (lf 81605370723245044590043146)) (node (lf 65424633159703) (lf 13690830900) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 1130538755527983112) (lf 66526426882133) (lf 66526426882133)) (node (lf 9298276040563618513108) (lf 639585919782993928) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 5972877333) (lf 1135001675037114412) (lf 8560081973902582349860) (lf 5972877333)) (node (lf 2056347) (lf 1008893184392462366) (lf 2056347) (lf 2056347)) (node (lf 15101305041) (lf 828743699054944276) (lf 15101305041) (lf 15101305041)) (node (lf 1139548161054703804) (lf 8781587002582412951560) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3288653833) (lf 1135024764781297750) (lf 828759094365454384) (lf 3288653833)) (node (lf 14027382981) (lf 918829986730311726) (lf 14027382981) (lf 14027382981)) (node (lf 136905372803303) (lf 828753594659684379) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 828739303156154380) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1543626759) (lf 3162467) (lf 1107963581578280974) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 138546787237904) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131956429430988) (lf 8855401042256591503444) (lf 131956429430988) (lf 131956429430988)) (node (lf 7584194609) (lf 1062963871671484496) (lf 7584194609) (lf 7584194609))) (node (node (lf 26939175837705) (lf 1335348) (lf 9002749780780306956310) (lf 26939175837705)) (node (lf 105015642742935) (lf 12885540928) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 882790748511567884) (lf 1827037) (lf 1827037)) (node (lf 136905775440087) (lf 7305586267904576503816) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1302559) (lf 131952334995508) (lf 882795692824231972) (lf 1302559)) (node (lf 516151) (lf 9298077834343338311710) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 1130537656821645332) (lf 1892515) (lf 1892515)) (node (lf 925761) (lf 5534689831825006821388) (lf 925761) (lf 925761))) (node (node (lf 10920940896786848186376) (lf 638992) (lf 1107982273275953200) (lf 10920940896786848186376)) (node (lf 5302231115) (lf 864791188308672564) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023324234301610) (lf 1130537658029604902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 8781587004781436207116) (lf 3359031) (lf 3359031)))) (node (node (node (lf 7305658333200028598407) (lf 3277173) (lf 7305649324896429572116) (lf 7305658333200028598407)) (node (lf 35737416605713) (lf 112160789856286) (lf 35737416605713) (lf 35737416605713)) (node (lf 102762974726248130400632900) (lf 1130481580922486792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 1071984265065775208) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14161436819) (lf 15033172035) (lf 8707691947592964833302) (lf 14161436819)) (node (lf 466999) (lf 15033172046) (lf 466999) (lf 466999)) (node (lf 6510321749) (lf 698140415144149006) (lf 6510321749) (lf 6510321749)) (node (lf 8121147481) (lf 9002749773083725561864) (lf 8121147481) (lf 8121147481))) (node (node (lf 1835200) (lf 1135012670153392192) (lf 9076734923155465437220) (lf 1835200)) (node (lf 12953559217) (lf 7895990184446622285868) (lf 12953559217) (lf 12953559217)) (node (lf 16443580645) (lf 1130533258909286422) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 6789077436038792790028) (lf 3449251) (lf 3449251))) (node (node (lf 59926672416805) (lf 1116979577059786768) (lf 1044936275599753272) (lf 59926672416805)) (node (lf 130306155323595) (lf 9150449851752004452406) (lf 130306155323595) (lf 130306155323595)) (node (lf 130307900154029) (lf 1130533260654116912) (lf 130307900154029) (lf 130307900154029)) (node (lf 3178821) (lf 8781316789903305113614) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 7305586271203111387150) (lf 155653)) (node (lf 90673421184014633310388236) (lf 94563234840592) (lf 9076861034940148318264) (lf 90673421184014633310388236)) (node (lf 114912724033677) (lf 8855401025763917086774) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104396091565) (lf 1107982275759226928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 3309943) (lf 8781388850795878055956) (lf 1006739467)) (node (lf 132503030849709) (lf 131951999451166) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364932) (lf 1130485978969063432) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1085497268139327664) (lf 1130534364192292972) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 116558232961156) (lf 16644333688) (lf 8560181045397803286550) (lf 116558232961156)) (node (lf 8120639541) (lf 123159530176596) (lf 8120639541) (lf 8120639541)) (node (lf 8389369933) (lf 1130494775464869902) (lf 8389369933) (lf 8389369933)) (node (lf 8121131065) (lf 747672310840082440) (lf 8121131065) (lf 8121131065))) (node (node (lf 1368227) (lf 963882476215304259) (lf 8781695104366632828964) (lf 1368227)) (node (lf 614467) (lf 918828887218683948) (lf 614467) (lf 614467)) (node (lf 15906676901) (lf 1107970730551590934) (lf 15906676901) (lf 15906676901)) (node (lf 3195149) (lf 8707538819708075819020) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3211601) (lf 9076536752677232869390) (lf 1597579)) (node (lf 8707709976289488486564) (lf 5234917392) (lf 1098992666073038928) (lf 8707709976289488486564)) (node (lf 61028197523471) (lf 8855401031261475225664) (lf 61028197523471) (lf 61028197523471)) (node (lf 7449960527) (lf 1130537659237564472) (lf 7449960527) (lf 7449960527))) (node (node (lf 918828891447050372) (lf 1335312) (lf 8781478922788425629716) (lf 918828891447050372)) (node (lf 64325255864357) (lf 105564793733166) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215052822) (lf 85221278679048) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187077582389332) (lf 630578720528236552) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 118208171532423) (lf 94568939159596) (lf 747687704002871332) (lf 118208171532423)) (node (lf 1548443) (lf 8855211861385427648542) (lf 1548443) (lf 1548443)) (node (lf 778319) (lf 1071941932995690510) (lf 778319) (lf 778319)) (node (lf 136905708339384) (lf 828737104132898824) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 127005338427527) (lf 138551552344142) (lf 9002839861568947552294) (lf 127005338427527)) (node (lf 125908377247941) (lf 9298239971626505338924) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257863) (lf 1044925283906158628) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 7674593209172499939340) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3473755) (lf 9076626824669780443150) (lf 11074117765)) (node (lf 105015240155303) (lf 954875276826345488) (lf 9076870070726705397868) (lf 105015240155303)) (node (lf 62127843418129) (lf 9298167931624653324364) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946225) (lf 138001997561926) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 86871016292486) (lf 131948912074768) (lf 9076870022348193775636) (lf 86871016292486)) (node (lf 101717107957911) (lf 16107044916) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510288981) (lf 1130484879725854732) (lf 6510288981) (lf 6510288981)) (node (lf 1135043461982748884) (lf 6124985639985762959368) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 5972860937) (lf 1008901984982138926) (lf 7231952429390097743908) (lf 5972860937)) (node (lf 8389107765) (lf 7822239229252087496734) (lf 8389107765) (lf 8389107765)) (node (lf 843811) (lf 891797948303196180) (lf 843811) (lf 843811)) (node (lf 7986864223) (lf 5534662810227242549260) (lf 7986864223) (lf 7986864223))) (node (node (lf 3825606693) (lf 1117024659922944112) (lf 9076626843361478115376) (lf 3825606693)) (node (lf 15637995657) (lf 1008901980485697582) (lf 15637995657) (lf 15637995657)) (node (lf 16712016101) (lf 891803996086911014) (lf 16712016101) (lf 16712016101)) (node (lf 3506477) (lf 9076626823570268815372) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4765048839) (lf 3228009) (lf 6789077440436839301140) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1080987063388209168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 9298276022413756923988) (lf 14295916691) (lf 14295916691)) (node (lf 7583965233) (lf 127553751547992) (lf 7583965233) (lf 7583965233))) (node (node (lf 10035389073414974177288) (lf 13691543628) (lf 6789194535126662774806) (lf 10035389073414974177288)) (node (lf 9076653869361651925158) (lf 136352327729216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 1130517865075179532) (lf 1827027) (lf 1827027)) (node (lf 1117028513516142806) (lf 8781325793804024987656) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 86441664369572064459407374) (lf 1008906383028650038) (lf 7674737337554715590692) (lf 86441664369572064459407374)) (node (lf 12953575599) (lf 1116979577060179998) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1130500273559961622) (lf 1990819) (lf 1990819)) (node (lf 8121098337) (lf 7231790286609372577804) (lf 8121098337) (lf 8121098337))) (node (node (lf 15772000427) (lf 16643981328) (lf 8707746009480191049784) (lf 15772000427)) (node (lf 1679437) (lf 1116998268757737524) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 882802294390292528) (lf 68727060930605) (lf 68727060930605)) (node (lf 3359035) (lf 1071933684510818316) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 9076473702282449567758) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1080958476085461008) (lf 1062957271447437380) (lf 97318390292621)) (node (lf 130305886822541) (lf 9150666024534118629430) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 891813891691561016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624500363) (lf 3375485) (lf 6789194534027151147028) (lf 13624500363)) (node (lf 131953275027628) (lf 11543150636) (lf 131953275027628) (lf 131953275027628)) (node (lf 9003002017000365523092) (lf 747682759421771784) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662547) (lf 1130537662861443182) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 16912449603) (lf 9076734915458884042774) (lf 1237015)) (node (lf 12886417590) (lf 123159664394326) (lf 12886417590) (lf 12886417590)) (node (lf 14832804045) (lf 1130504671069667342) (lf 14832804045) (lf 14832804045)) (node (lf 8121032793) (lf 6789194527430081380360) (lf 8121032793) (lf 8121032793))) (node (node (lf 3557138469) (lf 1080976068271767619) (lf 7674638259462424887334) (lf 3557138469)) (node (lf 1663171) (lf 9298077842039919706156) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 1130494776941264932) (lf 1892455) (lf 1892455)) (node (lf 3244303) (lf 6493992581253686394892) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3391829) (lf 6789194530728616263694) (lf 872488965)) (node (lf 8707709976289488437388) (lf 138546787024912) (lf 9003056057440805912656) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 9150666030031676768320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192090799) (lf 936856485035114564) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 25840603766799) (lf 95668450738192) (lf 936830092259754004) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 117659421818926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804116066455) (lf 1062934733338279944) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028083) (lf 5460875831733246869512) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963857191810515078) (lf 918841537910636588) (lf 9002758795676143108132) (lf 963857191810515078)) (node (lf 1564827) (lf 7822203200455068467230) (lf 1564827) (lf 1564827)) (node (lf 15101321375) (lf 1130538755930636302) (lf 15101321375) (lf 15101321375)) (node (lf 2056427) (lf 9002839845076273135624) (lf 2056427) (lf 2056427))) (node (node (lf 1035927981061849222) (lf 1117009266760155220) (lf 8707800042780114944038) (lf 1035927981061849222)) (node (lf 12027664488512300269574) (lf 1135002771930906670) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 1071946881670430756) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 7674638245168773726220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 936826793724870670) (lf 13221798021)) (node (lf 131403519221903) (lf 1117004865827602448) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540220432) (lf 1135023662652096590) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7584211025) (lf 1130533262130511942) (lf 7584211025) (lf 7584211025))) (node (node (lf 783713206178758790) (lf 138551552344080) (lf 7231862349700968775702) (lf 783713206178758790)) (node (lf 135802505339063) (lf 12214452278) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 747682759690207244) (lf 761939) (lf 761939)) (node (lf 66528440148023) (lf 666607517547266056) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1261056277933637652) (lf 100066497314868) (lf 8560118002699601379364) (lf 1261056277933637652)) (node (lf 16980091053) (lf 9297978755151535980574) (lf 16980091053) (lf 16980091053)) (node (lf 1925349) (lf 85222083985428) (lf 1925349) (lf 1925349)) (node (lf 1024113) (lf 6789041407241773760524) (lf 1024113) (lf 1024113))) (node (node (lf 7046897701) (lf 10603446288) (lf 9076689893756261417008) (lf 7046897701)) (node (lf 15638077577) (lf 7896161322331974303790) (lf 15638077577) (lf 15638077577)) (node (lf 7449976939) (lf 137999850078246) (lf 7449976939) (lf 7449976939)) (node (lf 3506479) (lf 891789697939456012) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13355786375) (lf 3309933) (lf 8559964871516177481748) (lf 13355786375)) (node (lf 4362477615) (lf 1135039055815114768) (lf 4362477615) (lf 4362477615)) (node (lf 8929188018558074372242) (lf 9150666047623862812768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192074449) (lf 130852286480472) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1204243) (lf 639043) (lf 8560081966206000955414) (lf 1204243)) (node (lf 9076653868811560468630) (lf 117661435084876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 1044920335097200652) (lf 1728715) (lf 1728715)) (node (lf 1117028512710705334) (lf 6493992579054663139336) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14966579343) (lf 918839888039215168) (lf 8781541981979301953572) (lf 14966579343)) (node (lf 12819226783) (lf 8855401012569777553438) (lf 12819226783) (lf 12819226783)) (node (lf 7852597349) (lf 891797948437413910) (lf 7852597349) (lf 7852597349)) (node (lf 3162371) (lf 8559955859918876213260) (lf 3162371) (lf 3162371))) (node (node (lf 8633859947400709554314) (lf 86864908501008) (lf 8560181064089500958776) (lf 8633859947400709554314)) (node (lf 59928820162573) (lf 1080980466318344244) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630956) (lf 936845489918836784) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3506491) (lf 9076861010750892507148) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 7231862345302922264590) (lf 1335429)) (node (lf 97318390243469) (lf 864786790262095888) (lf 1044943972181147718) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 9298077853035035983936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 138001058037816) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 8781442893991406600212) (lf 9887797105876965343236)) (node (lf 3691421747) (lf 11543363628) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 828747552714588168) (lf 65426915254343) (lf 65426915254343)) (node (lf 16309182643) (lf 5460866824533992112136) (lf 16309182643) (lf 16309182643))) (node (node (lf 5838725143) (lf 783715955963707422) (lf 9076843001849941131286) (lf 5838725143)) (node (lf 499755) (lf 131956428636256) (lf 499755) (lf 499755)) (node (lf 1826911) (lf 936833944174329870) (lf 1826911) (lf 1826911)) (node (lf 136905775554793) (lf 8560081958509419560968) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1026915284114751620) (lf 1117004870861127756) (lf 9002803832771928522790) (lf 1026915284114751620)) (node (lf 11953868503918561476612) (lf 1080958476085739564) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7047274535) (lf 828752501791981604) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 7674584201973245181964) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 8781442890692871716878) (lf 4630618117)) (node (lf 61026184060967) (lf 1135007169977434128) (lf 1071984262045827160) (lf 61026184060967)) (node (lf 53331750412365) (lf 1080976068271784012) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080995317913796782) (lf 1130531062973005892) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 81604190059559036492267526) (lf 112155286593552) (lf 9002947938064399990804) (lf 81604190059559036492267526)) (node (lf 93091568025198314593222676) (lf 138550143057966) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108003719927611542) (lf 1098963530357309448) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104933028053) (lf 6493893499862860808200) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7896026205551422750854) (lf 1008900885470511148) (lf 7305703376888051138596) (lf 7896026205551422750854)) (node (lf 2056371) (lf 9150368773764572102686) (lf 2056371) (lf 2056371)) (node (lf 6510288977) (lf 1130493676355878932) (lf 6510288977) (lf 6510288977)) (node (lf 14020088509751603462204) (lf 936823495189987336) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 2617548809) (lf 1135023667417153620) (lf 9076861025044543668262) (lf 2617548809)) (node (lf 14430036103) (lf 7822284274044454305838) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 1130538757407031332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 9002803818478277361676) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1044913185855569934) (lf 1543577607)) (node (lf 131404458746023) (lf 123151745400848) (lf 131404458746023) (lf 131404458746023)) (node (lf 16174948557) (lf 1117024657037197390) (lf 16174948557) (lf 16174948557)) (node (lf 62129722695761) (lf 1130538759688732742) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 26939175854089) (lf 11543273516) (lf 8560027923010472411158) (lf 26939175854089)) (node (lf 100617327796375) (lf 136351656640566) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 1130500272888872972) (lf 778315) (lf 778315)) (node (lf 113038991888536552793096246) (lf 6051207670890045292552) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1302683) (lf 116559171977268) (lf 9076626836764408348708) (lf 1302683)) (node (lf 532543) (lf 7896125284738862252062) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1062934734143586324) (lf 1925351) (lf 1925351)) (node (lf 991329) (lf 8559928838321111941132) (lf 991329) (lf 991329))) (node (node (lf 7046832137) (lf 12214255632) (lf 8781587024572645507120) (lf 7046832137)) (node (lf 127556637982856) (lf 9150593962542034059310) (lf 127556637982856) (lf 127556637982856)) (node (lf 16040943819) (lf 1130533259983028262) (lf 16040943819) (lf 16040943819)) (node (lf 3424565) (lf 936825694213242892) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3309935) (lf 6493992585651732906004) (lf 11208417415)) (node (lf 4362477613) (lf 10603626526) (lf 4362477613) (lf 4362477613)) (node (lf 48933972254741) (lf 698134917183275016) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057856689) (lf 138005219033176) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14161191059) (lf 14362632278) (lf 7674674279463350894614) (lf 14161191059)) (node (lf 3825655861) (lf 138552156323916) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 1071941932861472780) (lf 1663131) (lf 1663131)) (node (lf 66528440393833) (lf 738665111585325064) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1835166) (lf 1080969471201902627) (lf 8707800041680603316260) (lf 1835166)) (node (lf 12953575609) (lf 9298275992726942973982) (lf 12953575609) (lf 12953575609)) (node (lf 7852564549) (lf 1044920335768289302) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 6051207673089068548108) (lf 3293443) (lf 3293443))) (node (node (lf 24741897609229) (lf 954849988058529808) (lf 8707800052675719594040) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 1135030259721961524) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 1044931880975925296) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440961) (lf 6789068429939049660430) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3440975) (lf 8560027918612425900046) (lf 1335431)) (node (lf 130304007577741) (lf 963865983540641808) (lf 9076861042636729712710) (lf 130304007577741)) (node (lf 61028331806791) (lf 7896161332227578953792) (lf 61028331806791) (lf 61028331806791)) (node (lf 1957999) (lf 1130533261190987832) (lf 1957999) (lf 1957999))) (node (node (lf 94567463469188) (lf 3473791) (lf 7305739396888977145876) (lf 94567463469188)) (node (lf 16308920467) (lf 131952938975276) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 891797947497889800) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727597867093) (lf 6493884492663606050824) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84023517546408279781031942) (lf 1116982328389730334) (lf 6789149506826970382372) (lf 84023517546408279781031942)) (node (lf 11584834534455200006170) (lf 138554572243056) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 1044920335231418382) (lf 6510338079) (lf 6510338079)) (node (lf 136905708437736) (lf 9076590792574226530312) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3691372583) (lf 117653516173347) (lf 828753596807315494) (lf 3691372583)) (node (lf 15369609413) (lf 8855401020266358947884) (lf 15369609413) (lf 15369609413)) (node (lf 7986798631) (lf 1130512369127571492) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 8781388846397831544844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3277145) (lf 828740402667782158) (lf 10000343173)) (node (lf 91276186993368266130636814) (lf 1008911876090232848) (lf 1108019656671527000) (lf 91276186993368266130636814)) (node (lf 53331750412305) (lf 8855401037858544992332) (lf 53331750412305) (lf 53331750412305)) (node (lf 1974385) (lf 1130537660042870852) (lf 1974385) (lf 1974385))) (node (node (lf 81605370723245044590043142) (lf 13086867472) (lf 8707908119275567382548) (lf 81605370723245044590043142)) (node (lf 93694038668630720082395158) (lf 639028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973401685) (lf 698136016963354636) (lf 5973401685) (lf 5973401685)) (node (lf 1135043461982863588) (lf 8559928836122088685576) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3825393673) (lf 95668450787374) (lf 8707655926492527198244) (lf 3825393673)) (node (lf 9224227824150015983770) (lf 1116979577059967006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 828747553519894548) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054572732) (lf 1044909887320686600) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7046832167) (lf 1080987066810892384) (lf 8560118009296671146032) (lf 7046832167)) (node (lf 15637995717) (lf 7822338317239982850094) (lf 15637995717) (lf 15637995717)) (node (lf 16175145191) (lf 828753601303609382) (lf 16175145191) (lf 16175145191)) (node (lf 3375405) (lf 8560117989505461846028) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617368583) (lf 3195235) (lf 8781695092272004923406) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1080980466318344208) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 62129722499121) (lf 1130533262801600592) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 44531361882121) (lf 12215148598) (lf 9076536757075279380502) (lf 44531361882121)) (node (lf 135802505322663) (lf 116561118134336) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 1130511268005314572) (lf 1810643) (lf 1810643)) (node (lf 136905775440055) (lf 7674521149379438624776) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10551816850382935736334) (lf 136350381572148) (lf 8560172045895129923620) (lf 10551816850382935736334)) (node (lf 4228243487) (lf 954849988058923038) (lf 4228243487) (lf 4228243487)) (node (lf 1990891) (lf 738675561106538518) (lf 1990891) (lf 1990891)) (node (lf 794689) (lf 6051198665889813790732) (lf 794689) (lf 794689))) (node (node (lf 1400875) (lf 14227767312) (lf 8707908134668730171440) (lf 1400875)) (node (lf 15772262603) (lf 100060793061428) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 1130538757541249062) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 9002947933666353479692) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1122313) (lf 3309941) (lf 7674584206371291693076) (lf 1122313)) (node (lf 62125695672337) (lf 10603839518) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762089264516544363790356) (lf 698139315229851656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1085498367919587504) (lf 1130534363923857512) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 7748434236364146507923) (lf 15033983072) (lf 8781478923887937257494) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 16107044942) (lf 4362543157) (lf 4362543157)) (node (lf 6510321741) (lf 1130485979371716622) (lf 6510321741) (lf 6510321741)) (node (lf 66528440295513) (lf 6494001586253917896712) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 319523) (lf 112155421147203) (lf 1044925280483475492) (lf 319523)) (node (lf 12953526449) (lf 8264925065921484406828) (lf 12953526449) (lf 12953526449)) (node (lf 15638241477) (lf 1071941933532561430) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 7305586270103599759372) (lf 3482023) (lf 3482023))) (node (node (lf 59926672416781) (lf 1134993975837704208) (lf 1071957873766629432) (lf 59926672416781)) (node (lf 130305886871749) (lf 7896125297933001785398) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091621) (lf 1071953478740197424) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195205) (lf 9002677718788222386190) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 7674521152677973508110) (lf 286725)) (node (lf 90673421238059478307651596) (lf 954857684640038928) (lf 9003083065844430651448) (lf 90673421238059478307651596)) (node (lf 130306155323533) (lf 9150548930943806783542) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 1130538758212337712) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 9597722763) (lf 3449251) (lf 9002749779680795328532) (lf 9597722763)) (node (lf 132504104607919) (lf 136350046027806) (lf 132504104607919) (lf 132504104607919)) (node (lf 990909030104334484) (lf 738675560167014408) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1990771) (lf 1130537662727225452) (lf 1990771) (lf 1990771))) (node (node (lf 14228299922) (lf 16643981379) (lf 936831191771381782) (lf 14228299922)) (node (lf 532537) (lf 131955623329876) (lf 532537) (lf 532537)) (node (lf 15101305045) (lf 792718756098211854) (lf 15101305045) (lf 15101305045)) (node (lf 66528306077785) (lf 8560036922513145774088) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1400995) (lf 963882483530252364) (lf 9076861023945032040484) (lf 1400995)) (node (lf 680003) (lf 7822338316140471222316) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 1130538756467507222) (lf 16443547845) (lf 16443547845)) (node (lf 3244301) (lf 8781325796003048243212) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3244369) (lf 6494001589552452780046) (lf 1335443)) (node (lf 8707655931444491223180) (lf 116553870114832) (lf 1107999865461997648) (lf 8707655931444491223180)) (node (lf 100949364644900102929465414) (lf 9150548936441364922432) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449927759) (lf 1107986673805738040) (lf 7449927759) (lf 7449927759))) (node (node (lf 112161729912964) (lf 548880) (lf 9002839851673342902292) (lf 112161729912964)) (node (lf 64325255864341) (lf 112161863598126) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038389123694614) (lf 137997836812296) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 112434676557187077582258228) (lf 8559919828922833928200) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 118209782210711) (lf 819749701120606252) (lf 8560036937906308562980) (lf 118209782210711)) (node (lf 2056381) (lf 9297933719155262193694) (lf 2056381) (lf 2056381)) (node (lf 6375989279) (lf 1130534357884059662) (lf 6375989279) (lf 6375989279)) (node (lf 136905574121656) (lf 8560117987306438590472) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 819750800901554310) (lf 963886881576763476) (lf 8560181054193896308774) (lf 819750800901554310)) (node (lf 8412670172895966150788) (lf 819750793317351470) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 1130531060825522212) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 747674509863337996) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 7674737325460087685134) (lf 13221601413)) (node (lf 97318524477583) (lf 963882476215304208) (lf 9076897092324469669996) (lf 97318524477583)) (node (lf 62128917192721) (lf 9150666036628746534988) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211049) (lf 1044943975603830854) (lf 7584211049) (lf 7584211049))) (node (node (lf 95667109314694) (lf 131954482479120) (lf 6125057705276382412822) (lf 95667109314694)) (node (lf 135802102669491) (lf 16643981364) (lf 135802102669491) (lf 135802102669491)) (node (lf 8120901717) (lf 698140415009931276) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 6493920521460625080328) (lf 2023543) (lf 2023543))) (node (node (lf 5973155861) (lf 1116988376039227438) (lf 7305739405685070168100) (lf 5973155861)) (node (lf 8389107757) (lf 7896026205547059920926) (lf 8389107757) (lf 8389107757)) (node (lf 942187) (lf 1130512368053829652) (lf 942187) (lf 942187)) (node (lf 7986864191) (lf 6051171644292049518604) (lf 7986864191) (lf 7986864191))) (node (node (lf 3288637449) (lf 1135039058432458864) (lf 882802289893998640) (lf 3288637449)) (node (lf 15638077637) (lf 1080959575597367342) (lf 15638077637) (lf 15638077637)) (node (lf 16712081641) (lf 1130512369261789222) (lf 16712081641) (lf 16712081641)) (node (lf 3408175) (lf 882782498684698636) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597689991) (lf 3309929) (lf 7305586274501646270484) (lf 9597689991)) (node (lf 1450033) (lf 1117015860944044048) (lf 1450033) (lf 1450033)) (node (lf 16309215443) (lf 8855446079352376918102) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 138004279394392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389090457605750796) (lf 13690830915) (lf 7305703369191469744150) (lf 10035389090457605750796)) (node (lf 9076653869361651925142) (lf 138551351017536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 76971719745548) (lf 1827019) (lf 1827019)) (node (lf 1117028513516142774) (lf 9002686722688942260232) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10671546511) (lf 1080963977066709046) (lf 891802892078989348) (lf 10671546511)) (node (lf 12953575583) (lf 1134993975838097438) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 828747553654112278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8121098305) (lf 7305577262904345001996) (lf 8121098305) (lf 8121098305))) (node (node (lf 11745452171) (lf 16912449552) (lf 9076680890955053170744) (lf 11745452171)) (node (lf 59928551710789) (lf 1135012667535654964) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722466349) (lf 1130511270421233712) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391803) (lf 1107962482066653196) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 6125057700878335901710) (lf 1106053)) (node (lf 130304007577771) (lf 1116987273641295888) (lf 9076861041537218084932) (lf 130304007577771)) (node (lf 130306960629901) (lf 918839882334961728) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 1130512370469748792) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7305703368091958116372) (lf 7453250302387237781643)) (node (lf 131954281685166) (lf 100067101294636) (lf 131954281685166) (lf 131954281685166)) (node (lf 1098999269653250196) (lf 1130494775062216712) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443662515) (lf 1130538762373087342) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080563219) (lf 16913031292) (lf 1044917583902081046) (lf 2080563219)) (node (lf 16644513974) (lf 131955757547606) (lf 16644513974) (lf 16644513974)) (node (lf 16980353237) (lf 882790748645785614) (lf 16980353237) (lf 16980353237)) (node (lf 8121032761) (lf 7305703361494888349704) (lf 8121032761) (lf 8121032761))) (node (node (lf 125905692565637) (lf 1080976073842098252) (lf 792724799788285990) (lf 125905692565637)) (node (lf 1728707) (lf 954857684640317484) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 792723697592205339) (lf 7449944167) (lf 7449944167)) (node (lf 3375377) (lf 6789140486433576091660) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 7305703364793423233038) (lf 4630585349)) (node (lf 1433647) (lf 100060793061392) (lf 8781713142954398154832) (lf 1433647)) (node (lf 100949364644900102929432590) (lf 9298239982621621616704) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507192058031) (lf 1130517868833275972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43432789811215) (lf 10939170832) (lf 8560226080294565445652) (lf 43432789811215)) (node (lf 93091568025198314593337380) (lf 123156980039726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553951430) (lf 1130533257969762312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320661) (lf 5534662808028219293704) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 963870386419851410) (lf 94568939372588) (lf 9076545771971115532324) (lf 963870386419851410)) (node (lf 2056383) (lf 7895990176750040891422) (lf 2056383) (lf 2056383)) (node (lf 14967038111) (lf 698140415546802196) (lf 14967038111) (lf 14967038111)) (node (lf 2072701) (lf 9076626821371245559816) (lf 2072701) (lf 2072701))) (node (node (lf 8486322024707295297670) (lf 1117009263874179139) (lf 1044926379995103270) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 819750794927980590) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1130534359360454692) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 792710506137124876) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 8560226076996030562318) (lf 7231862348606289805445)) (node (lf 96218744414351) (lf 1135019264605519888) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078771728) (lf 1008923970718318670) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584210993) (lf 1071965573368102982) (lf 7584210993) (lf 7584210993))) (node (node (lf 9346855575561) (lf 10940039198) (lf 7305649325995941199894) (lf 9346855575561)) (node (lf 101717107859607) (lf 116560447045686) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 1130494775330652172) (lf 761931) (lf 761931)) (node (lf 7986896983) (lf 8707529810309797806088) (lf 7986896983) (lf 7986896983))) (node (node (lf 1261056277933637640) (lf 105564055535668) (lf 8707691955289546227748) (lf 1261056277933637640)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 137998642118676) (lf 1990885) (lf 1990885)) (node (lf 1024097) (lf 7305550241306580729868) (lf 1024097) (lf 1024097))) (node (node (lf 7046733833) (lf 11543085072) (lf 936845485422542896) (lf 7046733833)) (node (lf 127557309087940) (lf 9298113871936450363438) (lf 127557309087940) (lf 127557309087940)) (node (lf 16040960235) (lf 1044926383417786406) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 8560181039900245147660) (lf 3522863) (lf 3522863)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 8707538824106122330132) (lf 10134610055)) (node (lf 3288719377) (lf 1135043453861691408) (lf 3288719377) (lf 3288719377)) (node (lf 1744981) (lf 9298276029010826690656) (lf 1744981) (lf 1744981)) (node (lf 132507192074417) (lf 138004682096728) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1543675923) (lf 14228414548) (lf 9076590800270807924758) (lf 1543675923)) (node (lf 1515577) (lf 123158993305676) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 1130531059214909452) (lf 2056403) (lf 2056403)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8191210140077751713934) (lf 918839882200670272) (lf 9076689887159191650340) (lf 8191210140077751713934)) (node (lf 1581121) (lf 9150548917749667250206) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 1130517865746268182) (lf 7047258181) (lf 7047258181)) (node (lf 3187075) (lf 8707529812508821061644) (lf 3187075) (lf 3187075))) (node (node (lf 1417261) (lf 819741997224149008) (lf 9076689898154307928120) (lf 1417261)) (node (lf 59929625468997) (lf 1135023662652096564) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016382146554406048989228) (lf 1130517867491098672) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3522875) (lf 5534689832924518449166) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7305649321597894688782) (lf 1597573)) (node (lf 130304007577765) (lf 918829986595848208) (lf 1071965570348023878) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 1008911876090347584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 1044936279022436408) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 9002803822876323872788) (lf 81000834017446539126980612)) (node (lf 7717969971) (lf 116559775957036) (lf 7717969971) (lf 7717969971)) (node (lf 48934106488855) (lf 1130504670667014152) (lf 48934106488855) (lf 48934106488855)) (node (lf 9224480056519836713138) (lf 5534653800828964536328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838921751) (lf 89620801290270) (lf 9076861016248450646038) (lf 5838921751)) (node (lf 516147) (lf 136354475212896) (lf 516147) (lf 516147)) (node (lf 6510338135) (lf 1130517865209397262) (lf 6510338135) (lf 6510338135)) (node (lf 136905775554745) (lf 8707655911099364409352) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125355399856260) (lf 1135019267223158860) (lf 7231952430489609371686) (lf 125355399856260)) (node (lf 11953940561512599404548) (lf 1116987273641574444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7449927751) (lf 1130504672546062372) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 738667310608580620) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 9002803819577788989454) (lf 4630683653)) (node (lf 61026184060943) (lf 918839882200645648) (lf 1099005860212703320) (lf 61026184060943)) (node (lf 62127843434573) (lf 1135019264605536332) (lf 62127843434573) (lf 62127843434573)) (node (lf 131957436268718) (lf 1062957274601717828) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 81605370651179753903570950) (lf 112161125400592) (lf 9076734914359372414996) (lf 81605370651179753903570950)) (node (lf 1499191) (lf 12214255668) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130537656016338952) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905641205973) (lf 6789041405042750504968) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1543675913) (lf 1080958479508570156) (lf 7674638258362913259556) (lf 1543675913)) (node (lf 1400987) (lf 9297942726354516951070) (lf 1400987) (lf 1400987)) (node (lf 12986944728738600517712) (lf 747682760227078164) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 139104664527037) (lf 8560226073697495678984) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7046750245) (lf 1080981565829988419) (lf 9076897053841562697766) (lf 7046750245)) (node (lf 15503777927) (lf 8855301942174068244526) (lf 15503777927) (lf 15503777927)) (node (lf 1908841) (lf 792724804284579878) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 7231952416195958210572) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1071934784022446094) (lf 2617319431)) (node (lf 131403384938639) (lf 131948912164880) (lf 131403384938639) (lf 131403384938639)) (node (lf 132506252353741) (lf 1135039055815114830) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695729) (lf 138002668650576) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898505) (lf 13087637548) (lf 8707601875600417259542) (lf 44531361898505)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 828747552983023628) (lf 680011) (lf 680011)) (node (lf 136905775538391) (lf 6493929528659879837704) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1269907) (lf 117658683621428) (lf 7305793448880598712356) (lf 1269907)) (node (lf 4228309039) (lf 8855355976573503766558) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 1130533258775068692) (lf 1990887) (lf 1990887)) (node (lf 991297) (lf 8781289767206029213708) (lf 991297) (lf 991297))) (node (node (lf 7046897673) (lf 12885426192) (lf 1044931877553242160) (lf 7046897673)) (node (lf 127557309087880) (lf 9298167915131978907694) (lf 127557309087880) (lf 127557309087880)) (node (lf 16040943787) (lf 1071947981182058534) (lf 16040943787) (lf 16040943787)) (node (lf 3473717) (lf 8560226075896518934540) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13355901063) (lf 3482023) (lf 6789140490831622602772) (lf 13355901063)) (node (lf 3288702993) (lf 100066161770526) (lf 3288702993) (lf 3288702993)) (node (lf 64327403610133) (lf 1130480481410842632) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057660081) (lf 1062977065811017832) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 14362001475) (lf 828744800714293270) (lf 12013723795)) (node (lf 66524279136309) (lf 14227767374) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956932425629850) (lf 1130534357749841932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 66528440393817) (lf 8560027915313891016712) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 15033958558) (lf 1080969474624847936) (lf 8781587017975575740452) (lf 15033958558)) (node (lf 12953575601) (lf 7084333445201925619756) (lf 12953575601) (lf 12953575601)) (node (lf 6778560549) (lf 1130531059885998102) (lf 6778560549) (lf 6778560549)) (node (lf 3318163) (lf 6124994649384040972300) (lf 3318163) (lf 3318163))) (node (node (lf 59926403964965) (lf 963857187447488528) (lf 9002947957855609290808) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 7896071254737473241142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127639757) (lf 1130531061630828592) (lf 139104127639757) (lf 139104127639757)) (node (lf 3522881) (lf 7674512145478718750734) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3457359) (lf 8707601871202370748430) (lf 1597575)) (node (lf 130304812884133) (lf 1080959575597105168) (lf 1044949469739286608) (lf 130304812884133)) (node (lf 44535523106831) (lf 8855392024062220468288) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584211023) (lf 1071957876786708536) (lf 7584211023) (lf 7584211023))) (node (node (lf 112159649513604) (lf 3506559) (lf 7674674278363839266836) (lf 112159649513604)) (node (lf 1089971177395601554) (lf 136350985551916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 103366625961301253300994070) (lf 1130512367248523272) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727597867061) (lf 6789032397843495747592) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 100615985488019) (lf 1134996726899245086) (lf 7231871364596804927524) (lf 100615985488019)) (node (lf 1564861) (lf 138555109113976) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1130531059349127182) (lf 6376054863) (lf 6376054863)) (node (lf 1121531563521933496) (lf 7231952413996934955016) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88859811120685952352403462) (lf 117653516173379) (lf 8560118003799113007142) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 8855446056262632734764) (lf 13758931077) (lf 13758931077)) (node (lf 6912794663) (lf 936838892849070116) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 9002749775282748817420) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 8560117990604973473806) (lf 11074084997)) (node (lf 91277957943850287122169894) (lf 1116998268757737488) (lf 8781713156148537688168) (lf 91277957943850287122169894)) (node (lf 62127843434513) (lf 9298122895628379537484) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856946281) (lf 1130538759554515012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 96217938911371) (lf 116561319460880) (lf 8781695095570539806740) (lf 96217938911371)) (node (lf 93696104730989123407855654) (lf 14227767348) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288983) (lf 1130481581190922252) (lf 6510288983) (lf 6510288983)) (node (lf 1135043461982863572) (lf 8781289765007005958152) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5972877321) (lf 819750800632234030) (lf 8781442902787499622436) (lf 5972877321)) (node (lf 4362575925) (lf 1134993975837884446) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130504671472320532) (lf 843877) (lf 843877)) (node (lf 1139548160517701820) (lf 1071931485487562760) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3825524745) (lf 1080987068958376032) (lf 8707691961886615994416) (lf 3825524745)) (node (lf 13356277897) (lf 8855355985369596788782) (lf 13356277897) (lf 13356277897)) (node (lf 16712016103) (lf 1130504672680280102) (lf 16712016103) (lf 16712016103)) (node (lf 3391789) (lf 8707691942095406694412) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764852231) (lf 3309923) (lf 9076861011850404134926) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1117009263874179088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 7718232147) (lf 9298122900026426048596) (lf 7718232147) (lf 7718232147)) (node (lf 7584161873) (lf 1130534362313244752) (lf 7584161873) (lf 7584161873))) (node (node (lf 44533509398541) (lf 12214362166) (lf 6789149499130388987926) (lf 44533509398541)) (node (lf 135802505322647) (lf 117660629778496) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 891797947766325260) (lf 1810635) (lf 1810635)) (node (lf 136905775308983) (lf 675614716802023432) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10551960965571011592206) (lf 138549404860468) (lf 8707745998485074772004) (lf 10551960965571011592206)) (node (lf 516143) (lf 963857187447881758) (lf 516143) (lf 516143)) (node (lf 1925315) (lf 747682760361295894) (lf 1925315) (lf 1925315)) (node (lf 8389599345) (lf 6124985642184786214924) (lf 8389599345) (lf 8389599345))) (node (node (lf 3154485291) (lf 14362001424) (lf 8781695110963702595632) (lf 3154485291)) (node (lf 13758980235) (lf 1008906378532012084) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 828759092217905179) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424567) (lf 9076734909961325903884) (lf 3424567) (lf 3424567)))) (node (node (node (lf 139273) (lf 3162487) (lf 738671708655091732) (lf 139273)) (node (lf 4362477585) (lf 116558836432926) (lf 4362477585) (lf 4362477585)) (node (lf 102762974726248130400632852) (lf 1130484879457419272) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8892402629997261095088) (lf 1130537662458789992) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1220629) (lf 16107462768) (lf 9076626829067826954262) (lf 1220629)) (node (lf 4362543157) (lf 16643981390) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 738675560569667598) (lf 8389402717) (lf 8389402717)) (node (lf 66528440164409) (lf 6789149491433807593480) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 352291) (lf 112163272900684) (lf 1062939679261392932) (lf 352291)) (node (lf 869299194305118384) (lf 864785691690139692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 1130534358420930582) (lf 15638241445) (lf 15638241445)) (node (lf 3514795) (lf 7674521151578461880332) (lf 3514795) (lf 3514795))) (node (node (lf 59926403915789) (lf 783720896249823248) (lf 1107986671322464312) (lf 59926403915789)) (node (lf 112713566560397) (lf 954863182198456374) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057823949) (lf 1130534360165761072) (lf 132507057823949) (lf 132507057823949)) (node (lf 3227973) (lf 6051207674188580175886) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 675618015336906766) (lf 90119)) (node (lf 90673421238059478307602444) (lf 963864884028997648) (lf 9076870042139403075640) (lf 90673421238059478307602444)) (node (lf 130306960629957) (lf 8855446061760190873654) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 882806692436803640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11476787339) (lf 3187075) (lf 9076536755975767752724) (lf 11476787339)) (node (lf 132504104607917) (lf 138549069316126) (lf 132504104607917) (lf 132504104607917)) (node (lf 1098999269653364884) (lf 1130493675550572552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7986913395) (lf 1108015261108060268) (lf 7986913395) (lf 7986913395))) (node (node (lf 116558232961156) (lf 16644595832) (lf 8560226081394077073430) (lf 116558232961156)) (node (lf 991289) (lf 136353669906516) (lf 991289) (lf 991289)) (node (lf 15101305037) (lf 1130500273023090702) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 8707610875103090622472) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1466531) (lf 1008918479804039244) (lf 9076897052742051069988) (lf 1466531)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 747687700647411739) (lf 16443547813) (lf 16443547813)) (node (lf 3162383) (lf 9076473701182937939980) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3293521) (lf 6789149494732342476814) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 123151745187856) (lf 8707908152260916215888) (lf 8707709976289488486540)) (node (lf 100948774286038799349235726) (lf 9150593972437638709312) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7449731119) (lf 891820488761327684) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 1597456) (lf 7674728321559367811092) (lf 1171471)) (node (lf 33538661720085) (lf 11677581358) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164807) (lf 1044920334828765192) (lf 135804116164807) (lf 135804116164807)) (node (lf 112434528969722038816768052) (lf 8707493781512778776584) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 118209782145159) (lf 864785697394393132) (lf 8707610890496253411364) (lf 118209782145159)) (node (lf 1564851) (lf 7527055295275178770462) (lf 1564851) (lf 1564851)) (node (lf 778271) (lf 1130537656418992142) (lf 778271) (lf 778271)) (node (lf 2072827) (lf 8707691939896383438856) (lf 2072827) (lf 2072827))) (node (node (lf 1035927981531652258) (lf 1008922875703066708) (lf 936839987864404006) (lf 1035927981531652258)) (node (lf 1630279) (lf 95662746533934) (lf 1630279) (lf 1630279)) (node (lf 16577847527) (lf 1062939682415673380) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 6789194529629104635916) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3539291) (lf 891790797451083790) (lf 11074183301)) (node (lf 131403519221927) (lf 1008918473160097808) (lf 131403519221927) (lf 131403519221927)) (node (lf 12396716473473078771788) (lf 9298239989218691383372) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856913489) (lf 1130531063107223622) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 95668115988618) (lf 136350381572112) (lf 6493992586751244533782) (lf 95668115988618)) (node (lf 105015777091751) (lf 16912449588) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120967257) (lf 738675560435449868) (lf 8120967257) (lf 8120967257)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 5973155849) (lf 1135002774548742190) (lf 7674674287159932289060) (lf 5973155849)) (node (lf 12953559213) (lf 8855256897381701435422) (lf 12953559213) (lf 12953559213)) (node (lf 106994141370981130044981282) (lf 1130517865612050452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1720439936224313406) (lf 6124958620587021942796) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 7046832165) (lf 1135043456478969976) (lf 7674737344151785357360) (lf 7046832165)) (node (lf 14027366537) (lf 1116988373153202222) (lf 14027366537) (lf 14027366537)) (node (lf 1117024664621465828) (lf 1130517866820010022) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3440943) (lf 8560172032700990390284) (lf 3440943) (lf 3440943)))) (node (node (node (lf 10134560903) (lf 3195245) (lf 7674521155976508391444) (lf 10134560903)) (node (lf 3288719405) (lf 1135030259721961488) (lf 3288719405) (lf 3288719405)) (node (lf 14430134419) (lf 9150593984532266614870) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 129752774836312) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389090457605750792) (lf 13691805772) (lf 7674638250666331865110) (lf 10035389090457605750792)) (node (lf 9076626847213796245654) (lf 13690847308) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 85221547114508) (lf 2056415) (lf 2056415)) (node (lf 1117028513516011702) (lf 9076473698983914684424) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 12819095703) (lf 1116992774085738550) (lf 8560181053094384680996) (lf 12819095703)) (node (lf 12819292335) (lf 9150539910550412492830) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 882790749182656534) (lf 1876069) (lf 1876069)) (node (lf 7584096321) (lf 7674512144379207122956) (lf 7584096321) (lf 7584096321))) (node (node (lf 15772016811) (lf 774706000279355408) (lf 7674737348549831868472) (lf 15772016811)) (node (lf 59928820162629) (lf 1080976068271767604) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792233005) (lf 891809493645049904) (lf 68726792233005) (lf 68726792233005)) (node (lf 3440955) (lf 9003056020057410568204) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1138821) (lf 3391821) (lf 6493992582353198022670) (lf 1138821)) (node (lf 130303739125925) (lf 1135001672419213328) (lf 936857580050448454) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 1130517868027969592) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 3416479) (lf 7674638249566820237332) (lf 1155085)) (node (lf 131954281685164) (lf 105564659515436) (lf 131954281685164) (lf 131954281685164)) (node (lf 1761367) (lf 792718755695558664) (lf 1761367) (lf 1761367)) (node (lf 16577880275) (lf 1130538762775740532) (lf 16577880275) (lf 16577880275))) (node (node (lf 5838659603) (lf 774708756708950046) (lf 1107967979624792086) (lf 5838659603)) (node (lf 136352328261814) (lf 136353804124246) (lf 136352328261814) (lf 136352328261814)) (node (lf 16980353229) (lf 1130511268139532302) (lf 16980353229) (lf 16980353229)) (node (lf 8120901689) (lf 7674638242969750470664) (lf 8120901689) (lf 8120901689))) (node (node (lf 94569074278532) (lf 1117004868713644108) (lf 8560081975002093977638) (lf 94569074278532)) (node (lf 1613893) (lf 963864884029276204) (lf 1613893) (lf 1613893)) (node (lf 7986815079) (lf 792723704772952100) (lf 7986815079) (lf 7986815079)) (node (lf 3408145) (lf 7231862344203410636812) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 792711605648752654) (lf 1409392645)) (node (lf 26941189349415) (lf 1080963973643681808) (lf 9076861048134287851600) (lf 26941189349415)) (node (lf 100949364644899552838074382) (lf 9298276011418640646208) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131957436268774) (lf 138001863344196) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 43433863553039) (lf 100066497314832) (lf 8707800032884510294036) (lf 43433863553039)) (node (lf 93091568025198314593337364) (lf 131953073193006) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 999917328870719638) (lf 1071941932593037320) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664576213) (lf 6051171642093026263048) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 963870385950048390) (lf 107213927071788) (lf 6789194542823244169252) (lf 963870385950048390)) (node (lf 1466539) (lf 8264925058224903012382) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 1130485979774369812) (lf 1843297) (lf 1843297)) (node (lf 8389566573) (lf 7674728314962298044424) (lf 8389566573) (lf 8389566573))) (node (node (lf 3288653861) (lf 1117009268907638868) (lf 8707908129171172032550) (lf 3288653861)) (node (lf 12027736550504384708614) (lf 7896026214343152943150) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1130537657895387172) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 8560081960708442816524) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3440993) (lf 8781587005880947834894) (lf 1105927)) (node (lf 131403384971431) (lf 116553870327824) (lf 131403384971431) (lf 131403384971431)) (node (lf 12396716473473078755344) (lf 1080981565829988430) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856716849) (lf 1130534361642156102) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 26939175854093) (lf 10603749406) (lf 7674584207470803320854) (lf 26939175854093)) (node (lf 135802102669479) (lf 117659958689846) (lf 135802102669479) (lf 135802102669479)) (node (lf 761883) (lf 792710503452598284) (lf 761883) (lf 761883)) (node (lf 7986798679) (lf 8781316786604770230280) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261056277933621256) (lf 112161125400628) (lf 8781478931584518651940) (lf 1261056277933621256)) (node (lf 4362592311) (lf 8855301933377975222302) (lf 4362592311) (lf 4362592311)) (node (lf 1876163) (lf 1044920335634071572) (lf 1876163) (lf 1876163)) (node (lf 1024065) (lf 7674485122781442850828) (lf 1024065) (lf 1024065))) (node (node (lf 3825606665) (lf 11677319184) (lf 8560226095687728234544) (lf 3825606665)) (node (lf 114362498449544) (lf 8855401021365870575662) (lf 114362498449544) (lf 114362498449544)) (node (lf 15906726091) (lf 1130531060959739942) (lf 15906726091) (lf 15906726091)) (node (lf 3375413) (lf 8781541968785162420236) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3244399) (lf 9076473705580984451092) (lf 11208351879)) (node (lf 7583703087) (lf 94568603549726) (lf 7583703087) (lf 7583703087)) (node (lf 48933972369477) (lf 9298276037806919712880) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507191877809) (lf 138005084799064) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10134659219) (lf 14227767363) (lf 7231952421693516349462) (lf 10134659219)) (node (lf 35737953558581) (lf 131955086458956) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 1062934733606715404) (lf 1728667) (lf 1728667)) (node (lf 2039929) (lf 7231862342004387381256) (lf 2039929) (lf 2039929))) (node (node (lf 15101075615) (lf 105564055650368) (lf 936838888352776228) (lf 15101075615)) (node (lf 4362543153) (lf 9150666011339979096094) (lf 4362543153) (lf 4362543153)) (node (lf 7852630117) (lf 85222218203158) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 8781316788803793485836) (lf 3195139) (lf 3195139))) (node (node (lf 26941055131685) (lf 918821190502694928) (lf 936849883469054008) (lf 26941055131685)) (node (lf 59928551661581) (lf 1080987063388209204) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104396091627) (lf 96767425839152) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 6051198666989325418510) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3539277) (lf 7674584203072756809742) (lf 1138823)) (node (lf 103915728511117) (lf 95662746484752) (lf 1107994367903858758) (lf 103915728511117)) (node (lf 8707854107422429315212) (lf 1080969471202017344) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 1130531062167699512) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835723) (lf 3383707) (lf 9076590799171296296980) (lf 112711552835723)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254295) (lf 882790748243132424) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007157) (lf 6051162634893771505672) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327059) (lf 819744752982736926) (lf 9076870023447705403414) (lf 30238650327059)) (node (lf 417835) (lf 138553498501216) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 85221681332238) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 8781442887394336833544) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1026915284114751620) (lf 1135019269370642508) (lf 7305739406784581795878) (lf 1026915284114751620)) (node (lf 11953940565910645915652) (lf 1135001672419491884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927719) (lf 882795697320525860) (lf 7449927719) (lf 7449927719)) (node (lf 3522833) (lf 8560027917512914272268) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3211609) (lf 9076590795872761413646) (lf 4630814725)) (node (lf 61026049810447) (lf 105558351282192) (lf 1108013059601662040) (lf 61026049810447)) (node (lf 44535523155985) (lf 9150539935839179931724) (lf 44535523155985) (lf 44535523155985)) (node (lf 131957436235950) (lf 1130533261996294212) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 81605370723237347941498886) (lf 112155286855696) (lf 1071938082557329428) (lf 81605370723237347941498886)) (node (lf 31339772698647) (lf 12885426228) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 1107970729612066824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461525) (lf 7674485120582419595272) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825393685) (lf 1116987276527599660) (lf 792723700276658212) (lf 3825393685)) (node (lf 2056363) (lf 954849988058710046) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 792718756500865044) (lf 15101321425) (lf 15101321425)) (node (lf 1139548161054703836) (lf 8707800026287440527368) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3825606695) (lf 1117010366271782998) (lf 7674674293757002055728) (lf 3825606695)) (node (lf 1035945575395639430) (lf 9150449847353957941294) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13282196226605860044900) (lf 1130500274633703462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3408169) (lf 7674674273965792755724) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4764803079) (lf 3539297) (lf 1098956382189322254) (lf 4764803079)) (node (lf 131404458745999) (lf 136347495546896) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079633) (lf 1135043453861691470) (lf 16175079633) (lf 16175079633)) (node (lf 7584194641) (lf 1130531063778312272) (lf 7584194641) (lf 7584194641))) (node (node (lf 44533509398543) (lf 11678277678) (lf 8781388851895389683734) (lf 44533509398543)) (node (lf 135801968418967) (lf 112163071557696) (lf 135801968418967) (lf 135801968418967)) (node (lf 12765570287955020955674) (lf 1130504670935449612) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 136905775538359) (lf 6789077433839769534472) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1269899) (lf 123156241842228) (lf 7674728330355460833316) (lf 1269899)) (node (lf 4228309023) (lf 9150503881753393463326) (lf 4228309023) (lf 4228309023)) (node (lf 1892547) (lf 1130534358286712852) (lf 1892547) (lf 1892547)) (node (lf 925793) (lf 9002650696090946486284) (lf 925793) (lf 925793))) (node (node (lf 10920724719606016802824) (lf 13690830864) (lf 1071953475720118320) (lf 10920724719606016802824)) (node (lf 127557309071496) (lf 9150666020136072118318) (lf 127557309071496) (lf 127557309071496)) (node (lf 15772246187) (lf 1130534359494672422) (lf 15772246187) (lf 15772246187)) (node (lf 3522869) (lf 8707800028486463782924) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13356032135) (lf 3195253) (lf 7231862348601457147924) (lf 13356032135)) (node (lf 7583703085) (lf 105563719991326) (lf 7583703085) (lf 7583703085)) (node (lf 64327135043605) (lf 698136016694919176) (lf 64327135043605) (lf 64327135043605)) (node (lf 132506789224625) (lf 1130533264412213352) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14161207443) (lf 15033720928) (lf 8560117995003019984918) (lf 14161207443)) (node (lf 4362543159) (lf 14362001486) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 698139315632504846) (lf 1810525) (lf 1810525)) (node (lf 8121147497) (lf 8707601867903835865096) (lf 8121147497) (lf 8121147497))) (node (node (lf 15033958558) (lf 1116998271643877440) (lf 9002947946860493013028) (lf 15033958558)) (node (lf 12953559225) (lf 783720898397323308) (lf 12953559225) (lf 12953559225)) (node (lf 15906709733) (lf 1062934734277804054) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 6493929530858903093260) (lf 3326211) (lf 3326211))) (node (node (lf 26941055082509) (lf 1080950779503951888) (lf 9076734934150581715000) (lf 26941055082509)) (node (lf 100344827939107644646129676) (lf 8265006136212335362102) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127639725) (lf 1062946279485440048) (lf 139104127639725) (lf 139104127639725)) (node (lf 3547567) (lf 666610816082149390) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3539279) (lf 8781388847497343172622) (lf 1204363)) (node (lf 130303739076749) (lf 1116988373152940048) (lf 1062963868517204048) (lf 130303739076749)) (node (lf 61028331806735) (lf 9150539929242110165056) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584210991) (lf 1130534360702631992) (lf 7584210991) (lf 7584210991))) (node (node (lf 918828891447050372) (lf 3539327) (lf 828743701202665492) (lf 918828891447050372)) (node (lf 29140480991253) (lf 138550008840236) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151126) (lf 936833943771676680) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305913909) (lf 7231754255613330292744) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 118208171532435) (lf 783720904101576748) (lf 7305658340891777351716) (lf 118208171532435)) (node (lf 1548467) (lf 7527046288075924013086) (lf 1548467) (lf 1548467)) (node (lf 778327) (lf 1062934733740933134) (lf 778327) (lf 778327)) (node (lf 136905708437688) (lf 7305739390291907379208) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 100617059360903) (lf 131954482479182) (lf 8707691956389057855526) (lf 100617059360903)) (node (lf 15369674949) (lf 9298167914032467279916) (lf 15369674949) (lf 15369674949)) (node (lf 16040927463) (lf 1130517866685792292) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 9076536751577721241612) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 8781478919489890746382) (lf 13221568645)) (node (lf 91277957943850287122169870) (lf 1135012667535654928) (lf 9076861061328427384936) (lf 91277957943850287122169870)) (node (lf 62128917192781) (lf 8855446073854818779212) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584211053) (lf 1130517868967493702) (lf 7584211053) (lf 7584211053))) (node (node (lf 96217938911367) (lf 123156241842192) (lf 9076861015148939018260) (lf 96217938911367)) (node (lf 93696104730989123407855638) (lf 14362001460) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 666609712476880908) (lf 8120901719) (lf 8120901719)) (node (lf 1117027414004498644) (lf 5534689829625983565832) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5973155863) (lf 918841538044854318) (lf 9002803831672416895012) (lf 5973155863)) (node (lf 4362575917) (lf 7527091324072197799966) (lf 4362575917) (lf 4362575917)) (node (lf 876645) (lf 882790749048438804) (lf 876645) (lf 876645)) (node (lf 9335178535360133824700) (lf 8707908112678497615880) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 7046897703) (lf 1117015863829921888) (lf 8781478938181588418608) (lf 7046897703)) (node (lf 15638077639) (lf 954858784151945262) (lf 15638077639) (lf 15638077639)) (node (lf 136905372803301) (lf 882796796832153638) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440941) (lf 8781478918390379118604) (lf 3440941) (lf 3440941)))) (node (node (node (lf 2617434119) (lf 3178857) (lf 6051207677487115059220) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1135023662652096528) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430150867) (lf 9150666041026793046100) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 1130537660848177232) (lf 7584161841) (lf 7584161841))) (node (node (lf 44533509398537) (lf 12886237248) (lf 8560036930209727168534) (lf 44533509398537)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 1130512367516958732) (lf 2056413) (lf 2056413)) (node (lf 135805995245751) (lf 8559964864919107715080) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10551960982613777399830) (lf 963870386754863158) (lf 8781532974780047196196) (lf 10551960982613777399830)) (node (lf 516127) (lf 1008893184392675358) (lf 516127) (lf 516127)) (node (lf 1925283) (lf 1130494776001740822) (lf 1925283) (lf 1925283)) (node (lf 8389599297) (lf 6493920523659648335884) (lf 8389599297) (lf 8389599297))) (node (node (lf 11745468587) (lf 15033171984) (lf 9076861030542101807152) (lf 11745468587)) (node (lf 15772246155) (lf 105558351282228) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 828759098861748272) (lf 68726792478765) (lf 68726792478765)) (node (lf 3473719) (lf 1044912086343942156) (lf 3473719) (lf 3473719)))) (node (node (node (lf 9195012228) (lf 3252619) (lf 8560027921910960783380) (lf 9195012228)) (node (lf 7583703057) (lf 117658348077086) (lf 7583703057) (lf 7583703057)) (node (lf 121510330671253) (lf 675614712708382728) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919390896) (lf 1130538761970434152) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5704687637) (lf 16107044931) (lf 7305793441184017317910) (lf 5704687637)) (node (lf 466997) (lf 16912449614) (lf 466997) (lf 466997)) (node (lf 6241820749) (lf 1130493675953225742) (lf 6241820749) (lf 6241820749)) (node (lf 8121131113) (lf 7231871349203642138632) (lf 8121131113) (lf 8121131113))) (node (node (lf 417827) (lf 954875276826345507) (lf 1071946878650351652) (lf 417827)) (node (lf 565315) (lf 8265006130714777223212) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 1098963531296833558) (lf 16443613413) (lf 16443613413)) (node (lf 3547567) (lf 675616915825278988) (lf 3547567) (lf 3547567))) (node (node (lf 90671650296583557193433100) (lf 864785690750451728) (lf 8707908139066776682552) (lf 90671650296583557193433100)) (node (lf 130305886871693) (lf 963870381587415094) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507057823917) (lf 1098975076504469552) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 6493929531958414721038) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p34439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171c2a5857922ee1a1c99f8801109221743d98547033a172c116863122e94e2e9c59178a73b4e1c9c8916f0b464e6c9b15391a2de4e4489081bd0372451c89a813d219e0b449ab53918b46060c9c881aaa737073c89a935d27294e461679360a70f45cc8b193910dde015c8b78147228e1c5c38c938722f245dc890859926be124c343872f100a202c444884910ee220c35186d308da11c423a82b922ae41ec8679399809202929c8d173075a4e448a353978b424e568ba874122f14e4e24086bea7234e1c890938f837244d49c6c37b06214e2e33693898e8245d29c3c5a5270b4af49b6d0cf027a45ba1d6d16300ae0e040de81cf224244d40c185a503524d749b6822d22ea172c2ca83ad10162124439863f0c514e0e2bb85c6a7031734309537f846618a29bec2cf03554dee1bf802d072d4de63a0917526ef199494753758d121b929b1d363228d4dce0f3833aa6e30eec8ab536f805a4cfa9b6d35d048a45d42119016a6d7169495e5367a6ce44829b4c88f109a14d29b3c5a526cb060c0d55363a57a04f48675361a2de051c8a3535f8702166424983aea6bb091c95d42178d0e1b4a105c21704160cea9add26f10094d6609d90cea6af0dec187535590921eca9a2c80b268a16da9a9c4e5081d4d4642487b310ca06749a7c5b7269b08b431d828ca697086c205809ea693169c37693478ab618e29a2c84910c94d0e96e885ea6830b448bc533f86fe15cc2388396896b059409644b38966138c25a533d88be12c299dc6890b0a159299cc473072d4cde0209302a66b0dec0b842e98b32126c1d742e785ce0c9c174533380b2020c005533190fe1e2a997c011001a04a2996c00d02554cae34487150dd11e664388798906701dc4194131807201fc00b809e825b04c400c812ca6530604021818ea64f0c1c1828be28d8703bc08046bd8d421a7458346198d86153435e46158c32152c30a532588a2141c20c47c190ea1f02991c69d0d3e3082990c1dd047d065e2c48196a63f1734318531d810a026a98bc2c5067548ae1b382e0a3eb47d498b922b24394c6e077812aa633152c3184621887a188298bd1f523e148ae384922aa62b1c348294621815e18848274c31887a11142218c30a447024457651f5a3ea488c38391eea3eb1c4438291f4a627173430b46eb810a027a373c6e70aaa1baa8e8d1d123a618f48e75311830606b62d781aca58f0d8c963530f818a07840428228a61b0e1c282850707491fb618d87f70fd94c2e15f88990fbb22143ee5309844608ac0f0809ca60f1b9437182df095d4c1616884aea607021404e530182ae027297fc4610d294bf64448876a5f7021406152f9830a078401352f799661bd465152f580361592979c59d25e30e041d652ef8702018c1d7487990e221e2976c1830b561592975c0f102014ba62d5806903514b9e1188a16944b4b9c515869b14494b9e34e869f14bd209e4248826a5cb4b7441052b380324aca971c1df04b14b8671182a11ab120b6442882c8d1f1594394868f09e94b7e2cf85c6872b0dfc1ca43a987020ea296ec88710054b6e27084f308214b5639492d4a5b30dfc2b68394a5af083419d52d58d1613d2052c0ef02050286050800f0149039622080e4a5a7142c1cc8410a5a305441ab811102bd4b3e0a8835b01620582966c5c52597114c34152c98d6e1abc2b252c783be0a0412f449f893e4b163bc87a698d71d2c3a48c6a8e7b143c39e41058e4e1cec39e86890afe1592004c10500220422001c0090006024e1f48092a587060401e858703291dc600587710edd4afe03a92bea583213c3cfc8850f3d4afe1c484ab0b5a0eda95ec183059a06aa95dc1830b4a06a295cc5790b8d4ade0b292b582564ace00f80c2a5630a6419d52ad82ca4ab406052af8092041a956c01f02554aae578809115394aa6077812e90f70e1c0c0804b004d21b6443886c8eeb1dd443d52a79a4a348c27a52a590922002951c165018d4a460b29290811b055c04652a18486090419d529f81222a6a41dc87110754a7604480c2a53749fc1e952998b5216c412d4ba38eae1d345d1529786c60df294ac42725271dec3d452918186007c094528f8b9a18ba946c5af03554a2e0c181aca51303d4094528781de04a2942c1df04bd4a0e2858484a50316b493fc389076d49f61c485b1076d49ee0c185b1035949e62838451082149de1a3837ca4eb1ff43c2c87f0f09206644b881890d321fc43452738d121ae23ebc50708211dfe3bf87d6914321fc45052718e4e1cf2937c8890ff520ce2d881aa903b21a443f87fc8ef71dec40e47bd911e1ef2418c85510651de63bc8830a4db0d1c92b48378ff6222441b52498a8e49243fc526b8ff62224430526982a6055c06152678fa6221444852658b4e18ba931c1df04b549862a486e4a4bf15542ad862ea4bb15242a5862ea4b70cbc1315259830a061c19d525783be089a92ac7270696183439f5253801e030a928c34f0c6d1e563bd879301c91df63be879490b31fc43e8c88f0fa11ebe22d849e8c6f0a4c15f4635910e1eba064c6350aa618da063c0c7002e03223fac77f0fe91f363bf87cc8edb1db442c8546913708fc44d87c990ea1f22927c0ef004d493622f8486911b223c446524b80ca030a3d1c8970f451eae42a87aa912b225c44a5249910e2162923c3db081d) (ReplayFast.packedGroup 6 0x90a9c4d147028a45ba9b6c70b22dd4d9e034937c8f6b1fbc3da41ab83564ade160833aa56b00fc03f528d80ca494e03f800f01893e4e0338f92a2eb0b3495a4243848606aa7c9c12f002201fa778c6890dd90b7e0c182df2519367e03392b69b3b494c03f478b8ee22012040c3ad1de207548a3808100ae4eec8b14081875a3bc40e0912103aa451c04093b926d902061d68ef1038244840c181d5228e4f0489a9163070216449b3848f075e201c43f878b010241ec8b7813d219e0b3403992bd250e06942d58159045a09148ba9017084601f405d42438b564e22040cef1075a458c2c8838126ce123c1d7880710fe1e2c0e09121030607548a393c1226a367c6ce93c7219e0b3403992bd034a16ac1168243048a45d480b842300fa02ec05b81590102020c99792891f254d9e1d68ef122c60704890818303aa451c9e0913526ce0b3403981ab034a16ac12293c322ea405c403842310fe1e2c9e09135075a3bc40e0912100e6060c0ea9147059a06941229017048608b46cf8d9d025a04bc0ac801f002203d405d80cd1f273e4c105809aa79b060c16785af034d4f2e08680b4a793060c0d581a905824a829e3c1351de14df60c1937c9057223c41553938e2a4e4a99cc37f0ada4ce20bbc15902ed4ef61c093bca78b086c147439786fe0e5a0d6c07303060b7c0d653c3848a091c80b848d22e94f0677881d307594ee60c193b8a77f141429d53bd892a0eba9ddc0552776060c890483383060b3c41953bb80aa014c89090cf27730b3441953b380e249fa9b4d36910554e4e344858527254df62d7937ca71f01dc93e44a98a5a12da253c4a9094d4e1e03892fa90cf222443346a78ae611dc353537982b204aa3c3c8870f0d21be43f886ea6ab07ec2b883ef270945c60b2812a90ef003c9b847e3912e1f8c18d43ad875a21dc0358ef100ea4db2441c37b051d21de1d6804f22e2458c1c088771106019c0348065219e448480b859d270e4d548b78495075e202c42487b302f60dec18782b5033a08b411c937905194e1e2ce86ef0e2e1c648b7917922ee12549af868705724e1a9aac0692242019480b91350462013c03390cf0b3a05ec1c0916f092a0ebc40588490f66067415a830c910745c41d6887722c63bc49aa91210b3a4e3c37787170e3245bc8bc91772722124c343880b1092220c36982b5037244d49cbc37b06154e3e1d6935522423bc49c78876a6cf4db47785359817e05c29abc6890dc54d56778807326d94d0621193a7091921de43b914700ce4ecc867487790ee3bc28b9c1030732027243bd14726b201cc0de91208ff715dc2e686650c2512362ca842325e10eb68b883ad1de20f0c24683ad1de245c48b18381275601fc8b783c9002200a401d803922ae41ec7c9847326aa4dac9a0912100c6167443b83af226a201444487fb26ce0e4c1cb917707de159c38c91730ce6171c96f9396a6ab0eb4778807f007641ec8b792b58272433a43bc59d00c605ec007801100723e4c067901702ca030409492b5045a0ad49aa880a891b0eb477891710786123241ac1831065200e36e82e6891b0eb4778917122c64d5c37793ab0e2e1c648b7917922ee124c343848d219e4dac890806326be20144018889110e21dc41a83c922ae15cc23886a3276f1d342645367805200fc99f9156891b16641c0806105d2202c42488830da60ad415c93668913122426d848ca76b150436953b3827e45ba9d8c34704414ebe36e84b2a6af458c1c083ad1de245c49d593af219e4dac89080630b3a0f248b7915700fe0044014803b00724d0483d8f93075e11cc402880b100e2224424887f0ff6220c3c583970a824d5c997830f02b205941bd9017226a020c11880b2a6af0ad4168935722f14ebe8b793ad82724e7a3b9c773100d4d062478493268204ba999d35b267d1dce43f878b01651dbe2ce806302f60e04041823126661ddc3b9876f0fde2124444880d0f661e241d7819d023202ca9d5d14722de05149cf53a9a5e24e9e05b93a5a662201a9aad35503394e8e2d085c6a7430cbc12c539fa0f64e7601d807ea73700e403f5395864209629c3c80b270e1b4a9c5c2d1061d4e162e585eca493172c92453798cda45d29b8c16501854d8e12292baa6c3155c2ac8026a56b0e041d7848f2569102620483fd09e9129e25384f4a6b34d648a343b7808202721d6d171076e4d8c8bc83ad22e64e2c9bc43ada6c20eb29b1d36307594d5e37c86d2875b0eb489081b9226a06f49c69146875b16941d6939b270a451a1d6c5a5030606ac9ab82cf22e6451c2b8937107594d862b791770e324d829c8c05726bd0b6e346833a85ab0b5416d833aa5af19cc2e343b7a2e24b5c9b19179076e4e2e2cf9388876f0edc96b936326f245e29b1c71726c14b5e1db935726c6167c9ca485b9112216c2a347358c1e184c39a92d6a70f21244415363a6ae45e42bb85c70cca4e229abc5770b42171c3399135039e06e48a39121059e4d921dbd173270e4d5c37783b722f24d8c89081bd228e1c648b791770d0e1cbc9b88775805a11c499f86a30eea200243ec88710f94d8e9c385a322de051c9b143b78b460e2438b9147037a44840c181ab0dba0eda9abd3870b4645cc1dd9157005a4e449ce912100aa06e489a938b037244d40de9357228d4e2e8bc859b02f60dfc8b782b52716)) (q (ReplayFast.packedGroup 6 0x5076a188f96a81b0dfc04192cf0066508c3fc515f883e49fc2d490830272435a8aec3bd00d6017c8ad942500d65034035939b1f1e0344035939b1f1e020c2c9805b00fe0044095812f02b20ad405a87872662217c3d8819d045a08e48af837b051a18ec33485b70ad24572a01c05b02f60ef4035805f283a4f84a16940327363e5ca18942b21a550c6019942708da11cc83f803b0149509e1bf80d101060fa4a119426a80701fc01d856d0b2606fc83a93d324de2184a01542f806a020c1f49428a85b456c0df9142a857020c01983e928524e7483f542986fe03b4239800b284f1fe41c95425a73a41dc86554238f0e002c05a937981d64de2a10c13f21a5507e9678f5aa83b107c8c1927f0b5206fc8a7541b8e1e44baa0cc5050909505e0a28feea82b141c2075129883e49fc2d49128a8270f8c1f3809f2823086c8be540f82b202d28c1c41f24fe16a48c140038ff21ff400587850005503620f927f0b52457a9cbc08300664e5a8bcc0b722f20e4a9fed3fd20ea04e48a4540ba19a432c7b9841d00ba020c1f493ada75a02da83bd07702724562967c033259d085e377871720460ae410b54098ae60e5aa03c10d016550162998448a80719742db5401a26e04e483953ffa26e125c8a053fd826e04fc83e53fb8b2616748b353f9827e45929fbd0c9218a06dc86353f5893646029f9d0d10926436a9f8d0c521a606ec86353ef89c614ea9f6c5a10e264d5a444c8892296446c0dd912ea72f4e5c96753eb8a7a0e529add35b075d4fa60348886a2db125424b916ca7cf00cc967844927cb20943fe53e39ee612547ca53e1a29245ec0df9122a2d7107c20e916aa7bf0f7404653dd9b32366c27a53db883a01749b193d105be16940d4822d01761e24998926f100e4bc429e859922c23e7c9ecc3e907294f4602e841d1f12447499d8083016a4eb63c4933124de201c9d5c3950a7a4bc29a8d133202a3e4404182b5223e4eac02d823105a202cc8b693310b364d429d5d11f228a06dc899539f81ae03447c5539780161fe29b5d17901694d8e02e9177100e4cc405a80bb010608c47c55355a2ce447c0dd9132a6a31ec40ce533b9f120fa488e532ba2860fa47c652f3a5e6455a983c59125e1209e4138864a5ff164433092f125e74b9422652d78cc2193c8c152cf87d24b6295ec7250d121c8a956d165028a41e2948c02f08e60fa41c9527b805e1dc292ac2df2045494692f86e2912f167c947488f883a106c80f4889911244e40db9124911306fc0e89118910f091c442c5ab0351220615a812c8e6b15fc39a476f819e1dba43fc5af260d21d62d38ef090e301049e8485d80da4ab242ac06d2521214e032807e9093190c9aa48478aee4b5a421c38726750ba61c082e882b705440ad416182a205821c8c37f07210e4e1bf83928fef0bbc928416382a2058a0afc15102bd05760a8815c833b05ec0ce43af87020eba1d5c38107551eb63fb87ac8f431fdc3d047978fee1e5a40ac85510a51fbe42a88148eef1fbc3bb480b9092202a409c87510251e4e43a87928fa722143e947b9910a1ee23f4c88f0fd11dae447876a901f223c40747eb912e1faa3ecc8970fb121064388880904b21fc412478391121e0a005c8870015151e42e854689af211c26b483f9082135a41ec84309ad1fae41e84d68fd320fc26b431b8fd60c6a3f3c7e706351f963f4831a8ed71f9418d400b8ed6002a3bbc777001545de2ce8063083a4bc2246c05d091945be033939a832f06040cb51638e524bfa8abc06325e51cf6393873ca28f1494967513580e64af207dc15501f51a56394869483d706140f541a9830606a20d3c183034d0f861c583e0832b06040ca4191830206420c9c181032506960c181a4874b0e1c1d245d98e56176239dc7270e751ce639387388e6f1c9c39b429d830e0a72235c38d08d5063e0c0818e82db054c0b6473f8e4e1cfa16fc07305bd4486039936a900301bc9b143ad80ee49ea121c50f24a9020602e80632019017e1d691630486020402f806700ba200280bc45f09590eb68bb808100be019c1d693b9275521de31d862e875b020402f8067075a200680b887700fd0eb602f9121075a06ec89a81bf228e02041de915722de019c02d8801273d45e63c387f89003200415a939690030eb42b6859302f64f4c400837b26a145de8bb916e8a7f14fc314517780be0eb438886fb0e0a451c8bc9177095616b4168932aa19f11b4083422b80d2060c12281a8844b0894190822aa0f71b74390405fa2de020402f8069275a433a02fd0cf224245bc09c907b00be090c040803b27af01ac03f48458c7a16da129c4d70636094c42253d5810602da9e9c03526714f46080936d803e026a121c24326da0eb29e7c5cd0c1d4f1e9ad92f0848702041d685b50486433c9e1c067278301fc9ddc03f07990b7616e816702511ece01d92e884870eb48b1916f0b220e0404085b5092a04e41d7907b101600ec424807f10ca0f3400c82430b6e15ac8bb8481020d090e8b793bb075a458c2c88381092a0ebc40588490f6604fc8a3837b048605ec31d828d045a067415a830aa777090c1d681bb22694ba6033807e84a721543f54243a242090c9dd41ab80d2060c97485ab049e094c0d553bb810241ec9c4c03b22eb01a403f424381024484034818327124d9c8bc916f22ea) (ReplayFast.packedGroup 6 0x1bbc9c681bf229141fe1d386ef079a00fc974870b21a604fc9c6914a945f017c5179125223e448c03583bd22524d3a517c05f000641fca06917b145e4594035915c945f4ff4868916500d64e6c7ca80d1145d50368b7940d01a23e5283fc05b02f6017c385916700d60ef48c1939b00fe456c7cb941d005200ec04183e921a650a483f410fa24a043c891541fa7ca112aa06d12327fa019c02d817b22f63e548b2915d28194ff68b283bd22b1043e388911a8007017c00183c30792043c8069019202a404c040859d27fa3ff424a83af1012210409f9011271a085e10b871920414ff62ce806722de4ba47a28011005200ec1f4812f1fde0ad423983930ff218d496e819d22ae08b4447859f0cda18cc98f828d051617541bc82288433455c9728448821f000c1e483c300be043c88f9123223a107402e9077218a12541d5880726622094a078f8900724e6c00b813f22360dec0bc817104320272948c47320e141de033916f25d23e24008802901a204ac0ac93d0821f000c02f805b021e10748bb8805100e49bc998882520ee4a44a078f9500724e6c8b7801700324344a0993fd2823040c04d846d043650441c853fda0fa4ff401a8673072a50462b8917ca7fb41f49fe803506f60e5414785712821503e068934aa5234a44a03c03b280b01fc9cbc01902014a4602f805b22ee2014937880726622094404883b20ee0f2420e859d25224e5c06890cf20be125409c93fd0a66132423890850e3231429fdc66d25bd4e5e02f841d26964e5c01d807f002e4fe404e83e328094fe69f18a50a7c30dec7c6539780be433c9e5905fa0be00d4239839307c60f9c098821b21a9433ea0f90cea52320343da8807104a4cc4402926f00b6019c8b792e9002200a401d812f267e0ad40ce823926560344948532ba67e4d2c948cf5b1f3a3e6c23985790cda4b7c1c98719028a4caa867cf732522417a83bc05f22ee202441d88072662016c1e4915926d603447c78039273645bc00c90cb092a4e5c26490cf20ed4e5e2999158a6d70f248ac805f083a4dac9e590caa6d7019c8b792e91f1e0044041940f0255366e2bc85a10e26171a087c00307864594087803922de43349cd801700324fe48a2837b027241e4081809d02f205c4285852b0a75086629585070a75043e00183c3079245541bf916500b605ec02f8f9101a2020c01983e9043243346cd837b021e45ac336828f051a07b411680950f021e1ca03800a821f433402f8a510a661124411810f0ee1366e866813f228908661f480330106034402d817b00ce4ba4008803b025641e40ac84730726509c3fc87fd22d61e1c3c2866d0166025411681ed0515000e10c90190432000c02f8d9b07994d3610d809aa697020c1f480b508924c5e0ac91738a5e05ca530c56d0b6d28be02d8a2f021a29826cdc03f224645ec8b293fb00b610748bb93e1100e4b741bd807f2662217c00b940322fa4d2c7ca80d1010602dc1168239051a19a48bf4a6186fe016c0bd9396945f020c9b592ce8433000c1e6803f0432403480a93fb01024ba47fe807f0032405424a83af101220ec02f81391fde14cc413d0cf09911ec65ae811117fd092692f86ec8433000c1e6803f00be0864892911f083a01742c892f125ba217ca01912725d2431412480d11f12086c205813084934f2c88f421980060f3401f805f27f6508410c9167083a01fc00b801900ce434c24a8a5101a23e5c09c917320fd086601f805f00fe005c00c80670f6210748b590cd0432034409c942e8433366c6cc837b027250bc299865d043245a4a0183eb104d08663348a61051a0a3c08a916d03be092410c9317145d420628487368f63017c3d880d128564d3409c942f22ee125440492dd1076217c264846d2806040c840542f9f2245cc83c534da19a4d348bb942d8ad2194c9a2542b8a66017a840d08126963d6a3d8c37b00b6017c3d89177100e203499888250f6a14cc226863b0ca60a3411680b7017606740418111269b3dcc9a590d48f630dec02f90cd0a6604e483c87b122e63e423d8c05f0106294402d8115022602d43c3933110421ec4226934d0339209e413844ea84b11b41d254238ad616daa10c003079a00fca11914b00fe019ca1054238006017ca11841d037e4512a11c003079a00fc03f8067002e4fec02f81bf228a43248bb849525ba217c52880d11f1a4d2c8a694038ad2194c2db53e780ce4c6a9e5c49514a1000e02f806b077a000c80691252252448c9a7d39b1f120344299911d1f124cec9f34003877a01ac02f80032036404c2c9856d27363d14967926f10c216dc323901f22bf16a493f400382f60ef4035805f00b6500c001917b22b20dfc8ae939b1f2a034404192cf006650343fc90d10f0e4f2c005515d883e49fc2d4917e800701ac02f915d00064e74035939b00b605ec8af934f21a641fca178f96a69f016c2c9934f01a23dcca0fc1391eb54d3ea0f856d06f64d3aa0fd3d3283d4d3e3fc926f0f0e21842db863b051a08b405d908382b205c2001c06b273a01ac9cd837f00b605ec9a7841f230649fc2d490831f3600d49e980d10106000a9a7d39b00b605eca0e85930ada508c068807f1eb60dec00893d3025e1fe493782b50c6a21849a7819ca84715b49cd940d06f601fc7ad801127a604ac3fc926f02b21e1c430934f0175))) (q (q (ReplayFast.packedGroup 6 0x1074001905f00d24e6c2d281a9045a0f2489082df14464d7405c8f952302020c2cc93a88173017420e9155210e4c6c0ac80b927b64cc4019880726be3e7a843d0cd00ba10740418033016e456c9988473100e4d7c843515580ba3e3c8b08083274e4d7a511c00320be01a42d282df2242043c02e805f083a4e6c0d4822d144641de8bf90771f2943367c69079828a3d6a511c41d14a2124c5119152a0ef123404193a6821f000c82f8069273616941e483c300be45547c883e9021e41dc9ae913301664ddc8b4410f87920f0c8aa85b5021e01a49cd8f910066017c2d281a9045a4574866805922b611cc9c49078a2bb01a48909145273a4ab28acc4952191432e8ac84952195456e04183e922f144a601983e90896208c410926f25ba4eaa86cc05d091a08d49d350d78cc2191c89e4a2385fe288a86ac3cd219f00fc8ba50c58b5e06a283fd0cb1f1e01649ea40bb83ce159205cc0bb000e02e283bd27d22d5417e001806904324f0280ec05d091a0eac24a90d69f374b949784a2fa68a4bc23c3c4810749150e2a9860e897301a4443939b1f350866001806924f9085e8b690cc821f45941e1917a81034f4c02dd26b0b6d000e02d901900b6000c807805f043203747a2916f1ffa403408790150b3a020424a83af1012203442087b50972406c0db9011042e09b40ce82b505721b9c81144b980b6403400181bb201d086602d901900b6403402f8003021e40542ce8081201e198c0dd901b0792404c10c888f0a66150c37780a9203a0f9c2b8844f1046208493792dd072212e41d745438cc606ec80d83c92026086444785330b3a06dc8088543075e201c40488251076113c26483e708e2407481087190151150e24a84931ffa408c38b82d10619086629992f2822f169c928410fa01e0f0c0dd901a80b7043c891805f0006043c88c80d700b6107408b93cb2189045e06b806722de08641e48117224908667c4805d083a447499d803327a2056498d907108e6509c1c98543278d045e06b805d083a164433092f1100e2094299844c821f016c02e805f083a16748bb8807101a4cc43da811701ae08c405d819d021e086408890d08433016c02f9177022e201c412821901ae107426386630899086602d805d00be45dc40687b50b3a045c118819d083a035c40393310176044402d805d00be45dc40687b50b3a045c118841d01ae201c99880b70002043c10c83c9100a49bc00193f721964cfc86c871914ad045e02d805f0006045c89b90c70f0e4e7c440c13900724e6c9cb90728f0f016c001805f022e431c89b84950a7b1074528421980b6017c8bb880d0f6a201c998859d00ba1074001821901ae08c405d819d021e04449f8421980b6017c8bb92dd10be16740019139022e4fc40df912f04324e7c01c939b002e44dc89c83a700be0f3429e94032276102c04e4219800644dc001805b00be44e41d3811727e206fc89783cd043214f637d8705228244fc9c99400843300fc24a917725ba217c404883b0b3a1074a01913b0b0214cc10c84c907c6509208bd177100a05ec02e841d0702019c8b7939f26c63e2c0ac8083263604ac83980eb24f5043e08780ba80b7000c02f805b2232447c06b83c300d60ef4894912527364474330933b1f12112c9f292ce816715c4041803303f6025493a839480b7017c001888122ca016c00c800d00ce433409c810120f1016e4409355079245541bf9165226608c406b805b02f64e6c7c8808300660fa451790cd0cc614cc2278823104249bc3b887870c6a0e54059853d022e0672517cf9107d200cc041837f2266035c517907908e60e4c3fc878700164de40594a2fa63603bc0ac9351025d22061e1806b077a4e6c440917b037644da440d39f00d622040dd823100b6460c8ad8f97010600cc1f480b70f121e1c3c18821012a09dc225488180d644e48988f8b0b261c2c89c92cf24de21842b685b70c8e457c89e410f82b222040ce40a98b3e15dc33285c68007000c05490190dde1c3c9c690108153017c08783c3079202a488f9123223a107402e9077218a12541d58805100e49bc9988825281e3e2401c939b002e006409c9071013a040c04d83e308da086c1c88571224d1d8e24a90c48153043c1e483c30006017c02d8a2f22ca45641c0841d0b3a45dc4028807101a49bc99888250f6a503c7ca8039273645bc00b801921a2504c3b180a9282241f2054d26f00b605ec07680350ee20e540548571033a45f415b86730436220c8a44763a2ee201c20e882504321d8c2254a2f87921bbc02f8a2f0b3a45dc402880d24de1ed483f80d122ba4cac82f803b00fe005c00c805f22ee201493786ef219e027404d810307c6086c23683910ae243549c6813f2299433e7b9813f271a3e3282fc6ef0b3a45dc402926f101a1ed4068932b219e417c09f8139271a41d2867c0d122ee201493790cea657016c033916f25d20044014812f267e0ad47ce819d0af208e49fd8f9aa2bb3e3c8b790cb027e4e348a1507f80b628bc02f841d22ee20149378807104a4cc41e4936b269641fc263821907c64fe4896c0392736005c04e507f80b6019c8b792e9002200a401d812b02b202ec11c932a945f0f0c377870f271a4512087c003145e41fc8919125074e1bbc37d8705021e0f34896912b06f64e4c9c590710272431283fd07f22f6) (ReplayFast.packedGroup 6 0x493a129c45b04a527d623b9408817301bc05c400b80163d0410891b313ea06cc5288047230933fe2ad86be93eb33fc85f421180163d0410889f5247d407e0238f90a03b0cec7c7c68d053908461088f8e8b13162402581949f1f002c7a081d323bd3a262c4804b07493a1e14e854d032908467c785ab00163d047448e87048e06a40d38017001a4074336923f03aa07349019185058e0b04108833b041217540f5501d9f1e091c0648f8e8a97156c2a586bea033011c3c5501580da4dc2809c3f5102620f27fec57507293fbe2ba93d89fd70f6c2ec4f9f82ca01b497d4f8fa48629447cf923f00163d047f591b3036646140238f8e99ff002c67f8f409fd7002c7a089f593ea002c7a091212406051c91c4f9f801a002c7a081c103aa074c0e691b32406477c8c28047008642fc7f58f9f2436015c7f79115059a0694116824520ba020c06693409fdf002c09a8f409f3f002c7a081d5240607048d993b9026a4452528c00b1e82294491f8f91230a06cc0e491b3240644844fac9f522293e462be81949f1f42fc67fc143247129460058f411d123a1c0e081d503a607348d9920323be4614528801900e6445409a8101217d294610893c90a920652108c211031d29162d881a893eb04f491c49ef8a5e05e2459c03d0325223e416883e8f17161c0ca477380d2046a3b7c4d9096110662be8192805f107497f400b805e002a02cc473072d00be01791df00b2461410cc03d25d101660e381af038648fc8d991212405002e02c921b00d6002c10c4059883248e41d384b3005e477c3b9923f00b206ec8d94059a22a125482e80590ee648fc2c883af100a49bc034876f245e0f1c90693d3273a42fa3b7d115092a4174017876f23bd1dce88a849520ba00bc8ef83cb245e1dbe20e80d714a110660058feb02ef00e4429400b80164174032808f222a48e401791df02ee106490d83bd07860f04906923f245e043c33083e9149219f40dd80b92365106691c9115001641740328177074e018424a84b30ede48fc2c8841926860eba3b7c08f07920f2c906922f021e0fa4522441980ca00bc8ef81bb038e46cc8c280b92586490c92286490e0a508a0bbc02f23be037491783c1078e0f2c9ce921b241a48fc85f8061092a00cc2c8935b2671002e88a9239005e477c04180cf001605640bb939d00b200bc8ef806b00d2486c8d984950b3a08c43b983ae82ef05dc88a400b805e477c0678083222a016491c800b243612cc24a89f50272043485f84190ede4e248d94419807600c40199185241a16240ca400b811e0ef41e183c1241a48fc917810f06fe00cc1f492cf116627bc3fc810d001505de09c90be805f1e2c8d993e9248601a420c905d111e486c02e848d08462014403926f266233fc7f58083005e48bc06880b7045a4aec91f92cf219e4832017d2390f1646cc1e3920d02ee42fc67f8feb005e106482e93e92486223c90d848d100a49bc99c83cb247d33fe3c591b3144701a49cd488f8f1646cc034821907821e2c8d993e9248605dc85f841920ba48bc20f80d1077a0f0c9069239247e4f4c1f48647283d1e2e91c8177217e106482e878b247e0f24906803508e60f2c1e1922f243645dc402926f072e0e4c2b3857507d246147f5803d110b084c0c9478ba47205dc85f81b5230a00f49748139222903b60768083005e0e043c58108904f00f40c74177a47200ec0bb92e9222905de01d91752366209c90d806b078605dc91f4827807645d48d9859d110a042440687b5101220ec03f801906f6042c1d384b3092a106482e8059111e209c0ce822d04720a3492184570cda48bc91f841d036a1c2c628918525861c6a413c52f00760ad418786ef104d223e442837b02f1221609f92028833019420c806500fe22148d98065001e00a401e803b230a42fc2ba81b5247e0f0c1e59239243648bc23983970ff24b748ab841b018a092c921488580ca0914929479980ca046a20cd2b52419104e12580c484334e6c7f54177836a461408dc03d00fd043e20984dd083102e612a888480074fcc24a93f48003000c0348001017249f480a40b981720004001806900be01fc014803f007200ec8098f451fde0fa406e900f110e407c4478595203211cc1c987f925ba0ea4084849324aa3ff2084c061277903ae3558564817300040018219202a043c7fe806120321254511936720460ba44048799107602e467f8cfd00d216ac0d59365056a04e47f7803b06ee0424188846d02021bbc26480eb0a5e05dc08d4a238002043c7fe9019027e4042087c001000601a480c905f2242043c80844b98d0e4cfc36988410ffd043e9ce94168173017c4478a508003000c034805f20be0f0c2d283c9035208b49cd800101a24e7c9ce807f1f223e3c7ca84b91eb600a420e8595091a11cc402880724de21bc1c98397088614fa000c00320be01a49cd85a5035208b41e483c300be043c20e805d0172288c7cf80011f2a020c1f480332759000603485a5035208b49cd841d1f3e017480e93e31ee6331c66483ab100a201c9379331016e000499f8f9d027e3e3438c81ab06ee0c4280ec05d083a020c01980b728164cc424a880707553e7e02e90cb20fe4e941d54a238172043c02e805f083a000c82f8069273616940d4822d20ee107402e901d100e4cc405b808327f102e6087805d00be)) (q (ReplayFast.packedGroup 6 0x24a63388929077e379c93480571a0a020c066928f1a0a0cd41958dfb04be4d040d482391b6924a619a832b0b3e16942d18dfb1b6a096c6f38055125224bc682808304724d02488c9111bc638ac6478def00260054059857719a237ac96d83e927ee30fc33285cd0152159430786ef0d0a1cb43558dff0eeb15cc3ba4c3f9bf631046f58def09d2138429d85330c9630fa620cdfb1bd637bc19184e909c2171429d853318821d043a48e03248a310a9fbce2b12224fd62d183ce9c5724447158deea71b154c30b4e2b9bc600ec69b8cd109c213bc2398485079637ac96d83e915d12446025803f0092363c64789111a6d24a60ab8153019a24a2488c1c90366377c6da91211ac204e46f740b3922202cc7158de3007e323c024938c9c5702cc6688df7122238ac0fe8d8f007a011c647938d9a6e050c6f74e2b89c213cc1c78417016633446fb83ef06460cd41138a9099b3358409e8dee816724441918335044e13cc27080b319de336420b8e351c5632ac01e938d1b4e4fd472c83cb038e39d29fac0dd07d228029edd2691a3d38ae0598323066a089c71593d183a639d2715c1c520ba369a66cc04b007e369c0e28caa9243050c73340b392220c8c19a822709e613840598cd903f638ac01f841727b64f4449083cb038e38c29edc1fb07de2a429eac083019e0252715c91101660c8c19a822719b238ac27984e127b60e3c1f7841727a94f6e9e88c97078a071c65353d5922202cc1918335044e33640fd926918ee033c5004e2b994607ec1918335044e13cc27484e1082a327c1f5853b0a662e22490c9211c5603745004cd989e61384639803f007a00ec20b938d198e071c67583cb1242330466c84e109de339c2428473170902ce05981d306460cd411381c527a902ce48893db0166074c9348d1a8167074c0598e3100964fce0e28da28167036405953e387de0e529edc1c527b601ec9d48323066a089c82e53db839e0c8c19a822720ba364c9ecd1211ab604f46d040b387de02ca9eaccc720ba33aa435c86b254a0e529e8d3d1009600fc64253d1992e00f46cb53c9a4d2097a9e3c2cd265d4f060aa8153028204d46c98d5b059a04a29dec0491a614eb664293a903a606a42d28da2a74b330409a8cc4a71b4e949c68ceea74b07dc0fd8da6a72f4e5c11a82311ba94e5e27984e909c213bc6808233254d24be0ab8153019524a60658d0492230c8c19a822709e605542708157122237dc668892f1b1e24a420a9397082d24a66c781fd02aa055c49483eb07de37ac6f19397870e009c0c18db5078e4e2e0d98c8e925f33446fb84f302aa13840ab818110f6009c20b8de307de239a495c15502ae24aa488d3a506460cd4113939702aa055c48881f903f6331c0c0892f004d24fe20e938a925f07ec0ab815503f2331c43d84e109e6105c6658335065649a412c8cbb125e08c42f3893e925f332c19a83230656138412c8cbb046249c44a4492b832606042a7802692230c8c19a8227272e4e949d684e109e6105c9348910925305540ab89291256009a490c92107d60f9c66c492199c20fbc7154911866a0554195815702a609644908911004e24b448793bd125124460a9892f125624449dec0b11a1a0fbc65d53ad86460cd4113815502ae0e1c4688026a7574e9c1e493a9a75206bc0e28c8aa75336240dc8c84a74f4e9c0e381bb1b114e9e6d181af1b994e961918335044e4e5c0aa81571ba24e940138181274d4e961918335044e4e5c6e893a5274f06bc6d353a58a9e064a9cbc15502ae060c013854f272e33bc9d281931b4d4e960fb88d4a72f4e5c0fc88d4a72f153c9cb81fb11a94e5e0c98cc6924305540ab8921123e009a9c6c1f9198d4e2e9348cbaa703044c0ae45f18be217f42b25379871a0e2425753778a5a1b7409284b08fe71f743f953718e56174c27a536b830a060c12c5363823e048c013535b88be12129aac1e504bd4d462fd85ef0ac94d3e13a807d01d14d2e2aa85490d7d4d161eb83cf0b4649fa99dc79710ad0c4e2dd83b10799081e27584e50961080e103831304054ce6333938088fb116c25d847ca657156c36042618b0e064a12ec261065209723f5c46f0fd54c6e058823f8c4e08fa97fc50924e1226e313889b0e8d4ad62d781a6a55b0d24938527d89b612c293dc06f034949d62c181928f9b08fc3e6842a99ff15fc67f861283df07bc1555267859a01cc9435255a49e08fa929c0730349490e1a0829305e2062c1559243040d49462c18190a49f1eac3e5473f8322161c2c1873ea48b17bc08252438fa61efa91fc31703de0ab218ac315055d48e61ec83f4a45f134423e521b8bfe17cc2b251df8696477a906c4e50829480e1a585090e75477e284916aa36716ac0d3518580de097a8c1c1b3231d058e29280b102c545fe110917d8b0606528bcc45f095d0af60cd82bca2db01bc01350778a9a41da8b5c60324e11f96949842a8493169c124423d8526066c3f287c9047945a62d386e2a2c31b243688c68a2bb499c157515b8bce2c6a8aac82d08f144562d281a68f9b1f3440f50cf90622272866c5870321432e1f084f4a17f1604843c22120ff078c30750778ab6183a82fc047031d3e667538f9903923ef282ec57d0321408e0c8818f0a9200340d440e5812202ac134816101ca3d063c987a8916715f44594a5180da) (q (ReplayFast.packedGroup 6 0x326c06e83e9192e21ec1108c850ff607dc5c34053816600c4621836f02ea2eec279815509c2055c0298c731262321443d8411192e18cc29f40078066112c8948823000e1e0c04a46338b3e19942e68181193618cc410841d18ee09546458663131a4f24a0048218cca198c619453f993600cc06e815702a632bc327841b0b2a43644958c7710462084065926f10da08b429f83949263014c191833503120884639803103ee03740ba8c9b12622e1e657841b140524c6191833503120884639803103ee02cc621836f02ea2eec0aa81570cca1fec96d8387073a24c40134935838a4f72029c03106de05d40aa815700a607146a18cc680a700c40e280529263198c49a405380a600c41b78c4302ea2eec279833502aa0c8c27484e109de055c6cc822127ba4ea4a0e818322424df46ad84b71b62126c4988b872782009c9de92da9b330dbc0ba8d989b8717342cf86650c5d34fe9fe8d3e9b33055c0aa8d4390f60f3a495c64f0836112a029c03103ee07b41b78c4302ea2eec9d6805700aa014c6e18d991ad624ac89080471c1605046a153ad806207dc1b78c4302ea2eec0dc81cf275a370c6cc8e0b2242407c6b581351a854eb60188277039e06e40fb836f27f2310c0ba8bbb016605540ab93ad0896208496e92f10b161654a09838710f636246d593611b254eb601881b903ee05540ab841b083a504c43d8d891b564eb412a8cfca8270dbc0ba83cea81f44846bd4bbb994e05540ab81c51b4621ec1e841758062310c0ba8ca702ae05541c48bbb0306009c0e28da3008e353ca07815702aa0e240c18027038a368c0238d4f2772050470a540f826a35caa04c6ab0d294d860c193c882eb2eec1b784e909de0eec0ba93b926fa12c49a2417586de0c8c195837d09c213a429d815302e92f2e6c981471b412eee9b08c8b06de327c6398bcb0b4602cc1c4803109e60cd40aa832b09c213bc0ab81b72752324c0c0887b203e104464b8c7b090a328c1f484732792096c657823317754f262bb833109de173405485650e321c5c34a5361979600c40dc93a9203e34d40a18dc89a031aac39d4bcb98862f2a1b7cc4300620dbc6538d0126c2504c1c4815502ae060c013804727e54d86621836f194e353c0a18e629a03310c1b79409066a0cac72293c918860dbca048e7919d600c40ab815321b2032c68d4bcb994e504c018436fa81200c40598335064615dc3389361044234046398bcb077e326c657859502ae055443d8c9700660cd4191832b0b8e43646518c77125e096c9b282b5281e32dc16f87170dba32041be8c93092a19341b78c22a81f171c3778493097232cca0b90191926051463d4bcb995e055c0aa887b066a0cac2d285a30b4224a4645825b008e08cc63d8cb71936325c27484e109de328c256848508e6124c5e54d01806249a4a04940f0b4a168c680540f806249a419a94090656097c1df81a91a0306e46658dd51b8643646805361a8124d84a07539786460cac1be5361a4d200c49b083350656097c0598671283e4aec9cb541f93fa09dc50e541d838a073c6c954178e32171aa07c0b30aee00c4a0781912751503e0189409016615dc338940f0c22154c19a832b24d2097c0d4540fa0ba19c42bb832309c23214a0b81c3281d505e2d293a8a81f324c2e387190e75502605985cd0cce50440599409188600c465381c524a2368aa05c0150ac950260598c4300625024a07940b0b56504e0dc8dcca63f199c98f540fa81e02caa08c59f0c5d503e2cf940b8cce4a3aa04c031188602cc2e6866706460cd4110858302ae055443d818109c213bc64b8ca70b3e0efc651940b004e15940238c7b090a171c2399411191650246518c9b09d213bca0754119946326c27484ef26ca1b5ca07ccb7095a124c580540d802a0652a05c01522f9502638b9401836e324a9fec1351acd310e01881d318854fee2d4862e9c5716047154d0d883a49a468653f981be0364670536181a6036465d4c439886328a86cc083019e108c86c4c43806205540ab8c4326c2325c43d93f7838e32129b0c1d30061491602486c29c57100499c4c4380621c2c0e98c429bff05540238102988707442b68c73192600cc0e381bb190a322c62193d3267e31ec80c8cb298874df465b858f09d213bc3fc926f25ba21842db8649195e16ac89a8c810962042493f8c9a930f1734976403180620c8c195815306fa05c2018c0311be605540a98987025604a416682d11b6a37fc27784e9095a0e240aa8157004e060471549879bde35844c38c431fdf05540804e2b836a363a4c3c9871bdd37fe0da81c11b1e00f464749879ac2261c01d8c43827234da4c3cd61027a323a488cd8f036a36d2018ccd109e605542708157122200c401383871bc6310c6f5841107d237bc6f584e909c214ec29989869887055c0aa89110062009c49480b30aee19c42e383cb191e37bc4d281471bbd26966f783891bce0e1c6f184e909c213bc38c87171bfe120c70184ad08e2124c4d24031806237ba620c6b30e7500c66208c8f00620f0c6f340319882323c66881811b1e00c462187f90792378c7f783cb1bd5310e0c18db500c616740c08d8f02aa054c96e810926be0ebc6b08e03091e04cc16881b11bbd31060c08d8f030606cc6da492982aa055c9b049118166334471589111252323a61fc30902e1) (ReplayFast.packedGroup 6 0x24e0158a071a3d00ae21884f309c2023c20a815502ae03440158cab0126374405a841d1c920e2403583bd1c6a0f0c1f48e750f0622d40134783807a2e1a05ac02b1956034427484ef016a01ac0338e491aee12bc9e58e66816b00ac65580d1086213cc270808f082a02d471a821187d2290205ac8e90981024e0158cab01a210c427984e1011e10540c18069098202cc71a93e907d23a0420f8a40805703440478921005600c403b8b8d1c9100ae490802b01a2020c05a8e1904223a043c487830eee2e440498e34972305540ab887b00e62d76733899b827a35da3bbc1c91b4d084605a8e191242221c039813b1aed02d6490802b01a2020c5ca82111b4e02d4123877712620e0472440b5924200ac06880831d02073473a853f1c920e0405a453fa242169427484ef00ee14fa108c08301a224845ca802b09d213bc5c887771d0202d4086d3b900ee16c429f40b5883e01447249341091a08b440393cd2662084405a810d1aee1dc603982cd0349043627484ef0216126c08684b713361dc23bbc05109d213bc0a985ab048e44d449893cd1aee12dc7248211083a0ba424d880d16ba266c0868776972b014440287891d0216ac123913512624f346bb8e4905d208423c4c8050f12014420f80b7045a24c42468e4897230dfc2c48e349243374459081b31b4e407c4908d52971b10744ec4b87836a369a596c52702c12c866e881c11ce9296e20c853c948b4f941ca40cb82ae054c03780ca943716dc93592ce940f0194934493f9af604f47354935883e1074726493180ee2912497d37d096124b6496892f019a034464f492f98e60354670492d98ee32ec06d8d129253054c0b8453d8a7a36d40e98dcc8a7b06e40e08df28803054c0b9436f80620034647836f18ee01bc2008323066a14f46478929125a1934657492d880200c41b78c7700de322c64781b71256324a494c40100620dbc63b807100de01b402985771916326c647800d066a0cac9d481b70326324c4958caf04b608cc49485a10e2e171c3388603193e106c979874d179124ae00d801d0b3e4f22200c03106de31dc6478401194d24a66408c8b193613a4195833109de32dc17584b709360ae45d7440180de06ec645436f991e00c41b78c9b00ee322c20081bb194d1006647803106de326c03b8075066a320400683230802088480f8ca30ff704e463d453d844e100620c93a886df328c1d38053006213a4277836f191601cc64084af092a100429e8c9e880300c41b78c8b00e6320424a84e909de0e9c2578c73191e0cd41918153080208b411a8caf0ff6089c65581fb164202c45c747fb8b564c7a3c0c5cd0b560cac198857726c202a497686d705c91006018836f191601cc64084e909de0e9c2578929080212546398c8f00a60cd41918227195607ec5034401866a029c195825f006201cc6398c8f009e00343c0840103ee49d464244019c56320424a83a708021fec1e94781866a00c4006832322fd10061f18401192e00cc9ea87810f0a4b743fe93eb075d24a601880731902125427484ef074e12bc0298a1a86df323c018800d03324ea40dd8f91194d014e029836f1252033c0698c7292530dbc018892918e632ec0368cc5027a339a494c36f00a600c402783230656054c06e80d9193e31dc038806f00da326c6458c810b3a05c41be8ca3092a24ac40687b504da24a40ce82b9196d24ae645859d075d24a61b78c8b00a600c4006833506464ea40dd8ca70afa106438b85a1044e19c42e3436f80a600c4033806506de33140678cf8904304e469a436f806200347f7805300ca20841b7813919ed208667380cf1a2d0dbe0aa80cf02720404660405380620cd4274832b09de054c66880531a0a0334647806700d201ac6b082591bce37bc257849504ef09dc59680af16b909de0558aaa80a701940368cd9191d00c6029836f007600f413b88210062054c0e881c7274e364c6988da1278e04e46ad436f80fe014a13bc05306de130413b436f904200c40c08183274d09de4108e31125233ac018805306de49a468d80cf0166199c19a8155064613842778157273a398c2428d4f08e6296c45e8277004e281401e8220925320840298031016624ac93488211cf200c419a832b04be346c11a88211cf233ac0298031066a0c8c4978a450352346c7228929084600f41108da303ee2dda495d3a710db160c411c03d032920861b783cb00a518ce0e3805e8a7f4df4258927e800f0fa400344c182aa055c1c3803f004d0dbe27484e102a605d629d817280a70dbc0298c9f006205d40aa8157038a350c02f405380a605d4260853f0c660fa449f8cdc8c673434713453f80a614fc260803106de0f8c6218175177602cc279833502aa0c8c27484e109de055c43d82210ff624d420d8632898314fc0ba84c100620dbc6218bbb037207140e78ccb198e335480f91212749130629f80530062310c1b7817517760fa426081b9038a073c6df8d971c0e407c8908d3e898314fc018836f00a60f8c6218175177602cc19a81550646055c43d82210ff6130457d864f0c6707146d544c187c61fec0ab815510f613040fb8dab0e824ea4a0e937d1b6113060ab815510f60e1c27484e1125a009c2e283a10a762e545c681c5172213046d0453f80a60f8c0188c4306de05d45dd80b3066a0554191815718e6))))) (q (q (q (ReplayFast.packedGroup 6 0x13a4195833109de1ed459084c109620bac65b859b0572125c60186a7126a24ac657861d17fd1a9e05a86730aee130465b8ca30052012464b880d0619172605a8c8b0b921a9c59087b5808e1e0a353c0b5194619cc2bb815509d213bc0a984c1203e32dc642859b0d4e0ad43da8c971fde00dc006812b091e12b42d185c7101b1bbc38c84b919651ed60aa804902011a9e27484ef02a64a1c09680750959172605a8c8b194619cc19184e109de31ec2e486a7164232143da8cb3090e11d41548beb0e761d2c5f647b5816a15dc2608cb70b36328c27484ef0e320eec0548c9b095a0f1465780630926327c9af841b101a3144627861f0f6a1b240ce46a780961e0a2e4c0b518f6328c3398c970b921a9c0a28c928d4f02d42bb84c10e3232dc0548b868b9302d46518c7b08e600d41bf8c8b02f619cc2bb8cb30ae64cfc3fc87ff10f22e342608cb70b364bdc34386a70d461db4154872d0b92257c6424b8d816a2c844cdc21520b9087e0158777043d208610d84050141087e05a8b8d1042087c4cd4821992620846534b8d816a1e0c0238b8d192631ec0a28ca2971b2e3473181471c292e360ea8d3b0286384243dc87b194e322c0df8c92970f1d046574b219642321464581b119252d760ab934c92c337540d98daa922325844888ca692bf0854308487b90f6257a590cb21039206f46c44b219b7606cc6c9499b9c2a07346c9421f83aa087a4b0c9611b9a06cc6d14961838207346c4495f9c2a07046dd4911991606d4642487b83aa06f46e6482183960754642421f994e07246d141758b06087c0c940b582ea21ec03380b502aa13a4270815322de00c4095821102e614ec41082df133521ee05a8911007605d443d491182ea244249ac15502ae257c4b0802682eb13a42708153079605d2488c0b5126a24424cdc99b1c2a368c0d88dcc9337266c0e581bf1b11266e6c981b51b7524d649a899b140f359469d81391c21266e01e81cb1ab604dc69849359ae6353c09b8e14922302d443dc9111c2a21ec1088da3036245d46e6487b816a385443d8df3036e3732488c0b5122221ec49a8db5037e377a49ac1d1037636ea43dc06910f5244605a82111222072c0da91751b7524466c981bf22ea362205ac3350656138427780b50eee2444032806900d6019c12c8d5d1ac233e46b581bb035e08c46b98d5b1256407c9618d7b079234b46bf848b0846359c494c477177d24463bb887ba73600c2410c4e909de0f0425644c18e2e4e8a108c03d0f0503b633985770c2502d605a8039001a24a41bd8030816b1ddc8be80ed098201fc032806900d62084108810b09d213bc2578fef016a06bc0004211925615dc035806900ca055c10889110e2e16842e393010c0a026a260d17d126a13040c1887a926b01a443d491189d2042c27784b706560cd412c8deb1a0a379c6da8dfb1c0624d411c849b178120869d3882090f70f249d58821922237ca108c4f309c21044018806500d6014c6f58d0519a2378c6f3841d042103b603f83cb0782013c03280691fde02d441085830f06064c10f80ed1a9e04e473140ed82f6164c0dd8d0519a237bc6f380ed1a6d208641081391b4206d473148219a9e06d46984783842a49d205ac8211b9100ae0a9802b1cb21e0c71a887b1b4e00dc2ba80b519560f2c1e08e671cea39242c881b50396374470c899b1aee0424402926f00b2354c01d8fee93374f1c97449218076040a05ace67133601ec05a878307a621ec6d381b3039237448908e18816b02d443dce67124200f4655804710f524864908e75203e248473a802b1cb2399c1e5887b195524863c184e109de281c2418dff005639644908cab1cce1e0c71a83c11c9216442b6818102aa055c6a9803500b21fe496e81091aee019c013854f0329281e49092c3195524860c0815502ae24847248389004e399c03a899a924301ec2da8783116b0e9c1e94783805639641e38cab1cce1e0c43dc1431aa51e0e3c18da700963fba3c1c02b1cb20f1c65583c50f051dde0a993348a7f0cd41918157013a028402182228127098c145402b8a7e00ac0498da7079239d443d84c100d21dda43dc53f00560f2473a80931b4e060c3bbc1b51ba114fe65580931b4e14fc70c81b3039a374473a85a5226a2d7229fc53f195502ce0aa8157030601dc013402b812600ac6778431066a0c8c059843109c213cc207802b19de055c3bb8789807202723bbc153195614fc99a8e188a7f024c3bb40b59b4e06cc0e681c91ba239d429f8e188167088c27984e102ae028404d8045081d024e0158cef086213cc0aa84e102ae010c04980b51c9202cc6e8802b19de0cd419587891a3e107443d8df704b2035c973487b8086055c43d4789805633bc02181570f1237dc43dc21301351e260328cab016606e46e840b580d632ac0598dd1005633bc21880b5042606e46fb40b3805633bc0218431016601a405a82131bee3e449e88caa816b010c27984e102ae028c0cb840e816700ac6778157008610c427084f302aa024e43d840f260100ae047802b1a3e024c0598dd08127024c6558199016a00ac68f8b21203e354c3c4806d026a35da3c4c02b27b502d60498cab1b4e02d43c1c1cd1ce902ce0ab815300de02cc12280c08197091406540b58056347c04780b51ba220040378030816b369c04981b31955) (ReplayFast.packedGroup 6 0x39d62e287229ce314b4092816c9cd716b43724e678e962c4a731c1cb231d396677e8ee903963c12726c4e309b21212724c4ed09be12125bdc26d04ea2dea722c4c5029d39062d7871c893f148424f4e3580fe01ac22c83cc9c3b387489c91831e25387670e81c1039a4462718c5bb0cf938ae1ab895e9c4f019403482589c4b01f46f34dd180fa374270eceeb036a3bea70cc3631c2b0a041be4e118aae15743174e0ba73a00ec00c81029c0f05cc1b2837c8c6316ac3184e038b4a171a6ffc1a72366325c2d28f17237e07548ee4dfb802e06926fbc6030cf536862d08da10dc937ae6f587a69be71b4408a8ee69bdf116c24f4c0198121b1c6004deb8f3e05326f3c26d03363bea6f1c66b079d378678c872f1e2910162028220908b21148014ddf9baa32540e88ca89bab32446f081d51be937467598e9b01a23c3a6e6c0670251372619782209b7f21a42f64dbb9d5e3ad40e58eba9b6b16bc03781a89b63301c03e82f91d6936ae032807f001e03026d3d32f25d1368e23584f49b4315342e34bd18e962f426ccc07d1b31301e3a58c06984f1d246134d9983360be477e4d9780ce04ba6c9c0692189363e12f82590b56360e03493649aff3eb478880cd205d35ee03493109aef0db40bc4d738fb21e6a3d7c4bb0f5d35ae36e812505c9359e08882be9ac3149c9684d5d801a06921d6d2b5075a069403984b29aa702b4292895e9a9f1f043d44d438b4e1bb269fc6010e7934de30282229a630fbc8f04d2989b2483268fc72b03c60cea0b0c52702c11e563ca87a8937b02fc4de4d1ba05649ec8c44c6581560d6c6324d17a37a1cbc8e04d1380e606a240ec81d0bd932162858c8498f7140c2f38c7a9a1b077c66e4d058b9a088a67ec32f06420cd405d49bd817a009a4ddc9bb137a159267cc50315d933be0cd902499cf451c1ad925499c3326c006803f24fe0f5266ec25b198a097a1eec3db07ba07aa66cc04507ad02ee92c80bb0675334602184189997010c98e4cc780de4df2662c06f26c933062e2868099770e1c1c483cc82c302ac0b0415b8232056a65bd3c307a932ce42f92dd091932ae02283a49947007c0974c9f8b02326e1eb83cd00d649fa64bc069034932161cc840e990302b4292816081cf02bc21b80e698f7024463bc437247108162f3820498e7078c7f54c658a420582442c0431109310e08c852102bd2fb636b86db0ac908160488204979710dc5ca4bbb83be088a5d7c07d01cd2e56048934e972318ac316856481cb0d6c072402f81ae00ba5c6c341247d1e062c68780970f1694a0b4b5d8a424e025a4c06d22e1016601a805893eb00dc7fe4847806a27d2174c5a5108d018603082e88c53108c3218595046a172c31447838b0a1e0a0cbc34925fd012e0258196934b1b5c36d85f09337141c22a853a867f0cfc13c837092c333a467384f4893f127c0af495f82c23d04073493f8a42044c0af493587b213fc26b492b84b6097c042916c908b402c406c493200d1836306873c880f186c33f43fb87f6101c27a47fb8afe261a3dac525252a05723c3c0f11f1d016e2b6936f0e0a016a3c1c0490f0d1e062b488448aeb00dc2ba83968eef1ddc3c081d3038240923c0d031037240a23bbceb11d6606ec75d46a79d6206bc75745c9a01e40940d98eb28b37044c08a8b48816705540ab80b289e717349fd44058c0a027210fc06f25f505d600e92f4816b03fc4e840b38302010c01340518056014405980b5043e160c0ba421f843e37cc0e68d8e843f074c9f940b5816602d41b78c8f194e032c9fb4175819600c40068194816702cc0658031001a15dc0ca40cb808605d2059c0b5012602cc6478c850386324c89080cb015232bc10f8741196d032e05a81c31926320427484ef0e321c5c2588cb3196e032c3328b86819702d4651849709d2138420280cb193d10161df83c51936325c03082e9006e4cca059c0b5012602cc6c793d92839032e29d86630a663192059c1c9038a377c05980cb043f0cd419593cd230a4df2065c0b31bf61d0470140b38b4a060c05489a52791024e9d48db52716363a028c02b043e014404980b50eee2c82049c0b30c36014410a8783001a19cc19a832b24d2024a059c673112e01442cd857701662582028c051019639ac2cd899b1b56072409e940f1c39032e2d28887048e00740398781034d01462bb8051016708540c840518aee19cc2cd805105be130435381c91795014633980cb0b3602d427984e909c213bc2e48da119fa36c402880b3095a10149ee8cc70926108c0668083189e187c9a040b389d216942778153071201dc93f80b309624f1c5e545c989d216942cd84ef02a607242e4838900ee49fc05984b1278e1d0471245c982aa13a42778153095a1724039812a8b93166c2e48e41027a35aa2e4c5770ce616942e3859b019607242e487fb00fa1ed23fdc7411a511ed6353842302a630fc516440584362d740508045080a0f3a2e4c5a50b360ad49b280730b921ed4738813d1b051ed62bb86730b36169415a936500e6130417c86a79aca04f470845c9856a16940d3824726ca01cc2cd8741127d166e05a86730aee17242608cb70b361a9c4958b868b93166c05a85c9190201cc16f8cb70d4f4d745c345c9816a324c09f8ca28b3702d465185c919021fec05a85c91902322c65186730aee)) (q (ReplayFast.packedGroup 6 0x6466ff8ac1047a2c4c3a58199162e05e454c834918820d8c3938b9d03160d045ee8ad11606014414982f11852488c626850f03221cec34b82ad0faa1f0410081db06763e3c3c38011003201f403f80ff1d8130a61a48c4116062f7407f924283332c4c0cc8179069231041848a9903160bfc0048bdd160603fc83a925121410666589874b18520c240cc423d847a37fe5898751162908f6560823d02e536361a48bb186c237fa11ecb9d05162c4c3a58b1727f22ec456f836506920df462080091f5e494411e873b0a1e4b6c0508f5f1f160aa47d9423d8e322a640c591390c8a2ab41a0818b03ba363411e8ad09f5f1cf439c92db01421c647d886511f5d4fe61b48179069237fa9fbc3491881200e0928802a2bb457439953f388ca13d29f5c6d508ca12b29eec6970e354f6e36a86d924350cce23380fb066613d2347c5ad0d1d4f6607f847ca7a3358436487a70fba359a9a3c1dd06821daa6b3c29305e6359a862c6271bb91cce1a18732852315549a3423b8f4a1ea43b587c90522431411d4d01869634029a0c02100364d029e5d259069627023f9c34b06750bbe17787f2a793160c30753c78042006c06053c3803e006406253c185e60afa9dec459211d4eb628584f507fa122a9afc1351e154c460208100a6171a4c233829ca52f180c6338738a52b0a64171527785260ab2902c4690d2947061ac90d90da204549854ef18e463bc439251b3803e004404e51a3803e027286cc51f262139c607f8b029ccf14b499e4e4186961832710c22703c618e24b8c971138138561b2830d06f937fe184837c988314346204ddd87b210dc2154db98c021cda6d8c0210026026a626c50f189936662ed92ac9a37143439d4c6b86921cea626c6070d621cda075c50f0e7a1cec2fa860701d5310e2d18564980f1acc39b4bf3801a03125f7c3691ce10af615e8b128fcf1f4c3f34bdd8bb6179439e8aec97630d741ac8bb097a3186c2ed867a83df02b45ae41eb8fa607ba0cccb17033236e40f58ac100fa2a6417f827503162f420f5c19903d60d841a38e149137077c92b87f784461f1e0218f908f231ee43c847c5839a46ea0ccc1991cce2c5a11fc5790b8e155435d4199962e1fdc143826503d60d845568ac105fe2a6403e8af906ba07740c58343015e148c11f889b0f8a1f1c36287bd0fa21ee410081d70e5e0664156829105c52dee0e4901a8fef1fdc5bd8ac11532062c03e82ff17a33c2c413912e8fef07ac1b0927683d707ac0bc47f38fe61fda0f5cb1703d60de41a38ac115a22a641788275031644bc86692511a2d1fce3f9837097531ad43924b9f8076040259cc35718851c762a486ba83d707ac0bc42bd8eb22b7a0f5cb1721b207aa11bc0f5053907ae0bc8b1715a21c740f58b3917ba08dc560869d0e5e2c54556828b1752066c8cf86730e4908de5bd8e211b622b0455691a306aa49ec8d982bd208208dc9024b3996f60df41a68c4d15823774556819b057a346c8c482371bfd1c7656881eb17ba2e7c59c8e07050e0dd40b9815317a21cbc635871d033636f46cc919f042a083488d833b0552422401d92ea8e3b4ad40d385a50e392ea672081a696732ea4136819b16720a1c5f74b3997520df468d836501562ce25cfc1eb17ba2ab4136819b2382468c14392b5034e169438e8c6a83d707ac5684859850a4a5a0f5cc0703d61a5c9d6935f17ee4a545f98b9f18520a4c0c58341069e0dc442c82aca75b2c5c86cc36306fa36e61428e6683d707ac0bc4db183362ab20f5cc0716f6381c1ba8bdd02e62b040f58b1715a22ab41ae819b1b722a640ee82bc83d7069c0d293bd0aa6005c0f542bd86860a4c3f3823d0fba1d0415e4bdd85f20bfc5ee4c4d85e22b02603c1791c3243641be8265050e05cc9d681db041a2c5c5e8835d180e4f0464b92b524f60694039816d1b6214b4057807d1be631329e0c19b17de0d0c1788db9233e08f431f8b12a75b054c9de8b1717a24eb460353bd82a649ec0d2807302da0064273901ca75b066c5f782f11b7a0cec7c78d992757004400c807e97df1d2c5f753a98d6a1592633c22704463006021878a8d530084009809c8d4b300436486d118cd150635485410d494e9e787865d1e254e967dc870b1f754e8e0068102a717149c1af815e965b0d7c5964bf7860a0be45fb5381996a1cbc656537387620f52715c525015a10f4715536b84b609740f2924aa6c3117c941c39925054d7e13e827516fd1ba62d786e89c8316e472049718e9e25c29aec1850306096a9a6d1bd225e07f47d3421f84be087c12d534181864daa999c06525f54c7e2c18610a6231b443a352ff8e564dca97bc45f0a160e6424141218aee171c2a98610823b048408e8026a5eb4bcc0398258973b09d413f8b9ca5e7097c12c92e78b564d9296dd22315314a563a78adea4eb4f942235261a73600e400b809aa4ab1a643b6523f8d12498435c523988ce13d28f0c7a70f3e052a6b5c3691ad546fe03a812ea31f0d7405786270a4610dc1ec87cc984f1d3c613431b863605828c2c4c5060e40ea6f7c521097637ba18dc7ab0635460e291889a82931e9c3cf8148a2e322743a3516d8b8a19e286cc36502e543160cc82e29ffb01b40944045808a4c727f7c52d02d93ace2e28724847f0d74057823e93eb0f9c4fa4e8180fa038273cc3070299) (q (ReplayFast.packedGroup 6 0x1cac3948727030216f42b2948518fa51cc03e88b888270fbc0668e390826343a45cc8cb0bc222e2a39c72b28e5521603e88c492c30fbc4b04c7d8c3a01f445d4879879621e4338872b282215f43958729030232c463e93818aca00547c84c7d8b421d0465c4879879632b42be83a709ce137c2768c990ae25214a438cb510f2171c2d08483194a12b465c86f588e21bd42498c5a90f332d464c857d0e561ca426f872709da060443c8cb90b4215942418ca5270211c44d94879996a32643438879203e31f243cc6ef196a211c23b87ff10f24e0435154878afa1ca4393901918fa392465286b90e32051464a54858afa1cac39484df0e4e06043358cb10e8232e42d08565290a40649f6871326b61ae2a42c727196a4e042e289c90e023292977c72b0e4e19c43074417a90613c426f931f25de105aa41c4f109be1044065840ea9030cdc192818f032a160c113547f8dde1bcc82b8e3aa8fb3a343798e8a8bdb172c31e85eca8f738dc98f8de4a8f332340dd8c90988706042be8c42a8ef06e46fa54758cde18baa39c62f1d0550c63958729071250c22eec5dd000a216aa38c72928df16bc371546d808e0292735c7291cd5415e394872720ad4dee2b6937aa8d739443798e52816f4acc5a4405580aa033421180b698871cac3948389188551a602182130dd54c7e33a872b0e4e085498f54678ade11c41f38390a8cb16442c98dc4a4eb15b42b58e3a948b0f9c2b88a45089d27d64fa83e724e929365268a6b0bce2922526c5e50bc62932a31c4930b321b4aa30c52706ba451c31387ab22e1478608892d105e64782a2fc02d0ae20e5aa2ec3db082902de0418239016d516e36e8128a5df084c668486b8b3a4bba424c3ef006621ac424545982764412795c4711e55515e0c582ff225d51562949178a24f14149f784829def449c77b8f2703623c1a893d455039206f48935455a29a06cc8cf54538a16120a9d1c01927454d4e28393530a7551461a48738a89f13e428a936908f95136282924ca8970d2469f52058316017a71ac06f257537de36384a296f72dec71a4cf9850e37da613c74d184d00be02e802e98630d2c618415b86ae056a27ec4fd19f12e1e2bc8b8685370a6c9025449866a01442ed8323044d24ae9ae892a89731bd425c5447838e06bc8d454458dba12b2a21c1d1039e070c77a54418b5a1bb2a1fcf0f0366462aa1ec58507490d461a8893ea877374406980cf01ae3a82a1cc0df01ba3a42a1bc017001a026aa18c5b10ac9508ea1191cc9aff35fca188eb901b23d42655c40b195550d616f84aca86707340d991a883d307a42ec4a139426508c06f8eb8996732cc3c054239426412a79dd4231e7606ec7815431819e034c75140f381e6040aa17c1af038a3c02a15c1812855377e0e08db69bab377c6ea4087810e0cea6efcddf039e074c70b542b830a088aa14c5830c2d509e2ed8050a84b037475154238372074c8d64c258d921b446124c1b898612f460d5421a1ea47f415c919aa83f13ec27c8ae8a83b1b2456754179d3a3c2c06e8f209e5f3a8479b83ef1e5d504e2a8855f0c2d4e362a4938c9cb313f427d8af29a6334c48f94cab8b0232aa5bac09114f127fe4ff941316ea06d40e68e58a82727fc0ea81bf1cb12dd677681c1223527fe4ff8b750362072472c4b75a33a06cc79249ffa29644940de8ef484d709ac4ff4a1381a6035c79949ff93fe2dd413a8a1284d709f4135540f8aaa152435c540ba33647e40da81c1229200f4791540189fa13ec27c8c38a7fb4f2c788814121214fe68748f11026a4242135c26b04e627f29e5d1b91e16050c84553bda0763c8c0668fb89947005c65149ff84da099c4ff53a98d5a4ea22b0c5610a9e1afa603c50d180d4c661ad893ea62b0dec83a509982a642640b652db80964944994810e9b3313846cc8050a5431434964873aa5274b7c2cf9318a487359c14993470fb5488e2bf932b0c1d4366149934685830cec1608258a18b044c6f550578b0e1aea820d0410e061c3c82b5041a0761c04820503da18a40f4385903aa18b1c3c98a502d892a40b284cc33b01eb0b5c07a50279d423f4c0a18f6685df0d3c1774d9d80ca36723c5c78b032a160c39c4faf80724c0a5f9c00f17e536ee007800d01852dee6dd81d516f538d6808903d039a36ea6ffd027202206d481e4d3b8f16161ca054c4d853a0cea618c6090d621ce2614d0cd24a21cda5eed1370e1644e207ac0f5173b1a4414e4b138a4602bc8624adf8a1a49c2126c24d05d51f062bf86c08f7f4ba48634199831609fc03e82ff033106460c88ac0857b01cc9444191857a2c4c0c88ade8f7306d479a479186b24362306c0ab12bd06460c887510f221ee458a83470c1a310413f80091ce230c49de47b98ea22c540c887910e961ee20b0c35d02c11ee61a38c410502002473882ff0f720dec3df807d1d8d1efe64b9089155a066c56847b9868e310417f8e7100121c9c1b083091a764f2c620860d00fa39c40048ec7225a3d845768443213a0f2c39187b9078e38d23dcc015007e42641f790a10bee18245f647918e962c5a3c3d2931bb906460c882bd86da0af23bed2a105c50bc686692510e7105261ac8527022205240af423d85fe3bb20ecc6dd025506660cc82030f7e1f0c3dc877d03b219749a741998ca2195c0ec8791269d) (ReplayFast.packedGroup 6 0x1ca40c0886f07d6336c4428de51a1e162c2cf85a51c7237042e5937e9a1f1cac39487270aca268c4cf89a18b8a1d244d0486f986625f4314c5bb0ac912363838e330afa016471681811a1e10742468807104a18a42258de5110a336a246c05d0e561ca497883ab091a162c2cc848f1c7238f431785c50dc518a606b841d0e561ca4393882510de11343148e390b3e1594659c74d13451c1e02c8e2d290616446598d191a1e3174403880b104a21946978de51a9a38dc32994030dde51fc71e844b19b622142c38e3b0e0e38246a08c7d193207046e0444b87d603442254d4d8e561c9c2c182150c2d350610892c31c6e38ec37f94029a5f07440e981bb0cc2382464c8dc1258601a49be92751c7a51fc2db4d198b6a01641d38cbb8f320f42659c0591c5a106c20e8e391a1e02e46e081c10f32326262ec05d083a4c1a62dc7290e4e1ae438c8e55028a383a45ec72b0e521c9c0c0857d0aca16842dd860f0015223e2b685731cf904c6109813090ff00cc9f1487988b6223c23e44758b8a32ea20bc58728e508ae72486c0843332b40e98df880b3105c1d383d3258608ac20b84df09da120c02c8d711aa2086409c8d7480b308ac27684df090600f42c8927508ea38ec02c810925d2360202cc80524de01646b88d5888eb49d42c8822b09da137c24183a709ce1c1423a810b092a04242578809101620ec43285b710f2197c3938de508e24edc62e4879a4ea16441158109101621942db84ed09be120c98f8d710ca204e46aa447588ea1dcc115870524ea13b426f84830b2200f4115872b10fe08646af81bb10f235c469793d324de21842db87810c7649946be487fa5d235a223ac773045613b426f8483117a21fc23884751ad251b46a0487f8ee622f427383a7045613b4256870509be120c01e841718b6124c43f4c5ba5d2361245ec4e7074e08ac27684ad0e0a164426f8483082e12540848809108222f4238887e917b38f46e086870572518a43fc71b18b521e66b1931f1af108ae43c887f117a35347098e730e0e07540df81d1194a372c6f885af263e4fa41158e691cda32cc68c4d4d882e39924b0c66f0c6122f620b8e6510fe25842b688bd03a238224b0c87f25de21849378e2f1c2639bc2c390191a9a00d41ca896103a237c24b0c4f109ce137c276931f12c14bbe2c8887f1c2639bc2c394730dde16dc31d864525de39b20cec19d1c6531f639485af059e1b9231ad2750b22202c4329378833b211c3fc863525ba31f42c585af0b4e373c73d806310d6455c247819d0dcd31f639486e30dca123c167886b1b9d21fe43c8417074e1ca427384ed1cca38bc7398591270239bc9bd8c7d10fe353438485490dc64c14372487f874e1ca427684e710fe372c03188470ff218d496e915710d6123c08b86e71cda067615a8627033931f69c08e6f09da137c2418e2f1cca15b4377945f1a9a211c93788610b6e194432f8c7ca8bf35c41e953818e2a415a9bdc63b1c5e39942b684df09da0f4c96184831cde35c46a6884724de21849bcc6ff0b6d35c601e93ab020d21e620b83a710f218ec7328d7107a517760e98de4872315b434386f30b6e218493792fd26f60e5c1c886a30bba32b24b0ce69110a2582977c1d1037e37c43188dca9ae300f4717856d0b32137c27692c3090639bc37985b710c2217c93792dd108e01846a680a51ae121e620b88791cc949563978e7c90f31d0443c8e6c9a2f0f8c10980a0945f348471b805d0ada28ba318c72b048e18c243cc6f70b321cac064862f045a16ac43c885f1a2e37042b685b70ca2197c6e9931f1b6d345e37b8599037622f42db865118fb37c498f8e68935f32b498f8c90917b15b42b4947a90f34b7431a85991b96018c0ce86d110d51c2602381948deb386c0ea8cac8adf1bdc3788e7c882f21e42be84170ade1c24a3986f5135e38bc73788bd203e353245ec8470ff24b7403088bc935f15bc43c9391100a49bc4d7936f0286407c6a049af90f215bc36287090afa51cc9c8880524de38ec4d7901f08e635624d7c02d28be0e4ca4383e325dd1bd627684df0906139c1d386c5095a37946f886f51c011c262be872b0e52060438448bd9ae206e40e78dcb2242384a2b7c57d0e561ca40c0856f0e1316f49c0456f882e21e42be83a709be13b40c09473090626bc45e87091c0a002c3388e030add1c2639583370e52139c196872709da168437286e310fe15942e393790ce219ac1688e691d0a096c38449af874e1ca427384ed1bca38f443f81b91b8122f62ed84ed09be15f4a398483082e21e41d3872b066e1ca4273832d0e4e060463e85a10dca1b8c43f85650b8e4de433582d104b622f43848dd90372380245ecdf10372372a384c471135e26cc45e89410e1209b468b4c7d89da137c2be9473090621e40c08e051ce63a3c2388c7d0e561ca42b28701135d31f62d2856f8372376a20bc8790afa0e0426f872709da4c7c33b841725be171c701858b0b4231f4a398483290e172ca42856f0e8238f47478e731bb611c49b7817b18be318492a87f88adf15c42b78e3aa90f13b426f848309ce0e9c2568e851c6e39a437a800aa90b15f443c931f0cee4b7c2e385a10c7e31f2a39c7290e4e406472486b898fb38e47368e831d1a00b42b89391100a49bc99f80591d1640646ab4417882e19dc98f88790afa)))) (q (q (ReplayFast.packedGroup 6 0x39846e3853319c633441098ded04b608cc0dc8ca10f324b0c80f8d151cbe351c2458423125114ce0bd8571070221fc3fc92dd0eda1b344354419800e016472d80351cba172c24685710afa520c00a841903da14cc4428ce307de21fc4be87fd0c3a36fa299c00700b2396c00a8419066e0c942994035800e016472d857d0e560cdc39483250302167c2b28015083200d43368533844e001c246805909be1c9c276901f1802351c2458e5f08ee05d639789b2806b1caca084007891a0164a41872b0e52060400380350afa167c0ba8565002a1064223862f066e0c94393866d044e14cc1f385728a6719b46fc85330172374c0dc939b195914ce3938d21083a21ca223c72b0e4e19943074035891a00d41f383e9088e39dc0658cec888f14cc003848d006a0fa439587290e4e1c1c22380cb0b06334c3758cbd25da00bc20e8cb2888f001c299848d006a0fa4383859107ce111c31d8df90432202c0e881bb083a386c6e98a2f26ce4b0c00586f31d0914ce003848d006a0f9c1f484470c760164a418d4d1cee33c444294690b0e3484742863518b9111e02c9483009e39dc678844724ba221201ac007091a0164a4183a70e4e00d402785331cee18c46fa865b188e0f4496192548c63013c73b863104960322318c6311b9e15c468e925d22ee22144028ced24de21fa299c059074e0f4401e885300b200d4a41865d000e194c92e8c33110a10742998cbc8ca700d400384478e0e1cac19b832d0c5e03242d58258806b001c2468059290618ec01a86530196353467684470e0e32f2405c5911a42020c68385ab03a6074463c8d0b26ce4b0c89a8d2b1a4e33ec379942d00c11c1e05c87071b6e074c3cc8c8c8e0f07040dd879919211bae66981bb1999194e01a863b000e123402c94830e561a0c35c8653088e1baca348ccd03821e6463a46eb9a0632f40e0813118f1111e2b68591083a3174403880b104a219422387530b6d194e3938e7719da010c10988850dd6161c68e8e7d083a1cbc61a40358c76123402c83a7012a00d4341853319763472299c72b000e1ae42468095259e14cc93788610ca51ae612385ab0c71194e32981c10dde12342b6859120ae1ae43cc937919691ae637f8d26806b123431d80950066001c02c94830b06353401a85331bea037435c8d1d0172373a35cc48d00b2520c26f872709da06e465492c30e12223c73e848b1aa20e5423b87fd187220943a6844e8a6716440cec56d143500d602c94831a9a160c00380350ca606740e09476833b194c29981bb033a32a2329c6ef1b9e1bfc82b8dd8833b1bbc0dd81b71c2e4b0c3848e7d0ade35440ce8e7e8a6737d464886ff2586380204ac05d083a034489440839a3a341c0dd8d02806b1ca439389870e92265a003c48d00b2520c3958727030200d4041863b012a3a0c06585830c2e353467a81ed1bfa0fa406e8007083a34942998cb10ca639ec2c8856d259e07440dd926f1c3e375c43092c326ce51f42db46538e521c9c2b985bb243515ce4cb85c50e92264a299c3a70e52139c27681d3039e06e473d8e1f1bae44842d28cc7096e35f490d8e8d0936261204ac083006a01642468095196215cc2998dfd039e06e470f8dd7203e44846ab81351af914ce2be802d0c76221467a80db148a14cc7364573874e0f4204ac48d07ce15c42ed8083006a0164a4184f109ce137c27680951cf619f43cc92a718ba2014937887f026233d204ac63b0e561ca40c0857d10de10742b94083806a0e9c02c848d29061cac39484e709da06040278e8307ce194c73d857d010637f432d898d0aca16842de8e8d188a1b1c2568c3a810715f40278e8307ce15c4393888519ea00cc43f87fd0f0a1ae465880db010634944008dd7037a387c80f8d57026a35f40b29334810710740418c33186a178c04a46b98afa221467a84f109ce137c27688b303da1e6495380d101060252329c48d006a0164a41804f1d060f9c1d385b50ca630cc20e83d10ae71e64692403580b21234a41841b0ae600d44d0804f1cee191c6198059290612341d38573083600d44d0804f07a20fa4678813114461c1a027c72b0e4e4f2201ac059290612342b9863b0d72123420d80cb00b2520c6a6872b0e4e160c30b81ed198600d41f48cd303a6208c63a4035891a106c06580592906353439587270b06185c0f68cc30ada0e9c1e88035072a49bc0274cc399da37d406e8006806b160c065803500661c24661404f8836165440292f1009e046a35cc0592906123433c857388361cac3948727030215f42b9856512fa0f9c1f488730e561c9c307899f19e2193c4428df88ae715f420d872b0e521c9c2d285bb0c1e26846e99157100a1c1c937888519e200cc1f48393072a16f423685730d723a12383c337065a096c38349a187ce190461947079ba637e432782331789123602c94830e561ca439381811c5a1c1c719857d091a38dc30786651c72106c31488739342268a246c7071c660164716872b091a18ec32094111c71123602c8e2d091a38e420d848d1c721654687887310164bc402780571a31123624685db0e0e38cc2be80591c5a520c39583370e520c940c0859f0aca00540c98d2f19b6089c1f5866d131934be3838e330afa1ca4395859f017237040ba88851bca06e468cc11b1931343e3838e330afa016471694830e56) (ReplayFast.packedGroup 6 0x140418c9907ce0dfc654858d0c82186c2ed843129060cdc196872704ca0fb433e8bbd188e016c12d8dd500e24df41158cb9196a0e443508be6810700f49eb405b84ca186c19b832d04be24c45de82350105016620f844a806b1064a334005800e001401a805900b605f4723405b98860f2c64e4059806a001402c80070e561ca426f872709da060402d8e291c8e0dfc2b8857d203e08ac6a2848b1ca2211c23b87f9021a05d42b2410d8b16167c2d085a51c9e394c6e285cb0d0e05ec3b6405b800a0164621803500b639ec2e58e330ae208ac73e8e6526de1ff4434863f0e5e17a42f583ef03da4ca4676405b806a310c719802d000a01642b883890e561ca426f872709da06042d484470aca18bc6fa85870c7639f42418e6508e21cbc99f87010eea297c3fe854504ea21a42f54035800a001c10980351c5238e41e084470bba326201ac213000a016c02c86510b6a001c01a810d1c9e38340e881bf043104361e08cb1088e375201ac3e5078232c42238c91021a00d21f2c22b00b215a40038c9d1ca20f9493788611c861c142db858f28ca4d9c729405b84260014003805b1c9e074c0e082199bd225846e2405b8426001402c821904561234745865100b607046eb405b906a0b3c746858f00b639b2246c447021a074c6ef42198426001410c844703aa387a223c72b0b5251d210cc5b500f63752109c0050b6a086422384b91baa001402c8219091a12e431e858d088e084c299926f03aa01642b48e09005a21fc96c8d1719ad14ce2c6863d0ad2060443085b7038207546de94310b0e388c3828e12842701642b48c95042621842db87111949084e64c80590ad249bc10944b9891a111c2c680590c7a15a425c886124de14cc08685471932084e43f821318e9151e93780590ad207046e0887f04263332299cc91021a377a25cc0590ad216dc377905709721bfc65a8e8f038231f46ec44b98dde415c2da856e891b111c2c680590c7a15a40038e291bd2327425c848d24de21840e085b71b8a1bbc63e905728d512e60ea8e0c888f001c1e084471c85123643f8cdf0427084c994444780b2001c96183e51ca21066937870510c21e0210cc00504320f0420c81d31931043627384ed02191066002821900b218f42b485db109210640e98c75180232d41bf858d194a11c41c88cb9037620cc646441984ca16d46ea43ed845a08cc4988c8c87cb001c71484df09da4b0c72888471a8a120c6b84219800e01642b48e291092337c0dd81d31b8a288c64e4059800e016472585830432208c64e42538376371210cc2191c8e4c7c0e98de884334c7c6f480cb19be160c3958729030219c41e58c9d01b206e46e285a50aca384445d88c50c3a393a0bfd4111c9d01660c08c4300b239dc2c1931f286237d46e781b902fb0f04654405987121cac394818100b216a42b2862f0b0619bc0be405980b24c7c71b8e830b1a4c7c1e08cad005a1cac39481810dea07046e985b1106a44d469d82b5059e35e4742800b1cd2125c25c405983020164a18858302fb0f0410c4059806a36dc0e083c1135d00d60dd81d307823232002c0070302520c71f8c431cae001472d85831a9a50c46f681bb1b8d001602c8e2d000e38fc6218e570ada08ac72f8035000a383c0be8e5d0f022184937887f19c6084c0e88dec82fb001470780071c7e310c20c8e56800b001c71f8c431cae08ac72f803500b207b4716856d18e2111c6e3883500ee4ee415a82cf1ada3984343858f000a39744438ded0caa16dc42f887d0da6125c72a40058b1e1a1c2b6837f0b9618f43c0886110be1d143a1886724de216c43e85ed0bd605f4002817f0da60f941f6873104a60e5a223c0071c7e08ac72f80591c5a111c0c68c431cae07049eb8ca0888f310c72b859302f615b41bf83890e5613c4394833909ce137c0c0868f0e1215947308d470b521a1c42392491cb908ae39487270b0e40641154059a9064ca467180611cb601648668e5e883307440ea81bf1bda32849f48dc680c31cac393942880b338b41f7872f0d2e38b426f872709da39542418471187100d63828e54800f0164a418007006a395c223806108324ca4671441980b2520c2468007006a395c20c844700c2396c2c8838120be15b443f926f10c24a941f78e5f09be1c9c2768d47091611dc5c2897f1872177c2a385e30d3216da223c0cb1a9a37b40e98ca1007a5202030c1ed091a016400380351cae15b472d80611cba172c31e844719c60fbc40e887e888f001c02c80351cae010c1098ded03a606ec65091751b8d018600380591cb6520c24680351cae106472f856d0b22111c67182131bda074c0e881bb0caa32847078dc726ce16ac73091350de635b42db934300c1111e0038059006a395c3958337064a139c196808f044e1ae46e381c1037e3284707803d0f324ba40b69334883315b43958587088e37b46a688851cb6338c1f7887f0ffa21a486681ed0bda397435c8dc703821062223c1d308334b0c6504035800e01642be80352032351c7248c5a806b15f43958729030200d42d2940d0ac900d600380591cbe520c2be8035088e39746a68ded0bb6123419b832d09be13b46e3825b0466407c6a3848b08ee25043a088bc806b15f4003848d00b21cac19b8729065a137c27681811cb600d472e85950b9610642b285a10b4a)) (q (ReplayFast.packedGroup 6 0x7e465645cb800a19042e58da88c8307e40fb8cf08b9707ec664456d835e07146464561800a36dc6c881b31921155e2ab86270c3a2f3a2abcbc10c3e313a2a7c5490dc50fb622f848287cb366419d42038316080a059c015016600c2115c0112659008e011822b1fa60f9c7e2422b87d60fbc9044023a43e3f841f4920a802b008c0bc80150b9500ae13f8bae803b0d8c1409262802b00542a7822b032a007403f855700560d1c1438bb10ac24a2c01188fb07da171467c83e51c391586015834717620fb42ab83631a1908ae01188fb04561584015c02311f6190445388d50cd6172ca2588e70122008c47d85190ada00ac21893f711e2130c338d34f267614d22e5c0230b9519ae48680230e9a23ea329c35f127d191e03e827512bd19063a989068bdb22242f681c3038e06bc8ce45ed8bda06c4731431b82a20d7c18d45dd866e177231ec05f285e50fa31ac37b13fd18c60e281af038e3c12314c325066e0014110460da23644bc0dc8eec8bdb46240da91ba88eb02c42928787228d0fb61f6802311f50fb63a9890707da11d470843ed9c2219ac1f645e984ea062c7c543e58e9a0f94465422b8ea608aa2efc5170a69177600282228b9723ec3ab89008b2b001419b83250502088a2c9c34906f9163e0899006858f0a04163458b828241a22b0c34b0a66180c56f85608ae70d2c938457186da27ba2b7c0ff23c115b627d88e68ad30d6c306455d8b8a0c322a3c101091514ce1a586030e7112e61a5916a891b1fc419f447783ba02c4673444b86f63baa223c50d0833180c95644178c062eea209d13f225606e477c43e584da25221c4c36105c108662e2868283a3029c071402383a2008c015850904320c8ca13927084331c9c10c4387850249b2011c3ed004600ae1c4838707ca0f3a011c55d0a9e008c228860e804715742ab862f0046086401584510796240400a9301003a49a445c863f19e6348c0668cae804711441e58023133e1d2c4d14023882e15742ab862f1202007400a8387004618746588e830cb21d2c6fe89970826027467a441788a215742ab862f1176231445c861d1d050fb61c3838907a60f9600e801500fd0e4629484ac871b1b04392438b838e06bc8d6417d82fa472219cc529095d0b1e1b192e284a7142411ac5290a7508ce24d8f7e84571d344e4421987160e3429c853709e9084e0568b2c83a30e2400e8015070e115c03f83ce82ff00e466c417da3b2126c87440818b1e15b437d808082f70b1c95b41758b9a174412f41318a92154c309410d9bc64b7a030c50918d5016e630874f1839016636c84ac809f0ec425640359a0633ec15c8d2a800f12bc37340058b1200d403d80071886001421883d6800f001c0028431006a01ec1e84007806a001c714802d000a10c4a4181810afa013c725857107ce0e543fe886920ba07b402c8e4f0cae018202cc641270900d600284312906001c3958729030200d42be8c431c52327402c804f1c960f9c0308e4f10de1e6402d40618e561ca42cf8565131a1c9c2b9404f800e310c714857d000a10c4a41872b0e521c9c0c080cb009e337c1f485730c5101660038035188601646f480050862520c31d865b009e392a02cc035000e310c64e88b303da38a42be80050862520c39581811a9a22147258cdf0ae20f9c43f87fd10d2016431d864102fd01663958729270a393c2cf866d131a159201ac007006a3274723803d00c2337c03f800700b2392c0349465026101860868060826300140038e29259e49bc430940304561bfc7284061800e391c6f4877304a5016e20f8d1080b3001c714856d000a10c4a4180cb1a9a013c0308cdf1bd218ec0f6803307d24b3c3fe926f0f0a21849ea8d1104a602e4727858d0b6e0744706822b26ce51aa01ac0050862520c0c0803500b6016465685831a9a50c4a3c405980d605f410c805902f504360028431290604c202cc17d0426086473481810e521cac1c48e830b5215942c38e8508e205d4086856d000a10c4a4183e9259e49bc430887703021ca439583890b5215942c38e8500d616dc2c98dd327d2016210cc389000a10c4a41872b0e5206042c18d4d286215942d48dfd0376375a109c3890e561ca40c08e371c72160c2d4856482fb00142189483030205f471b85831a9a50c46f281bb1b8105f62c680050c8e15b40ba85b710c249bc967806b0862520c0c0817b0196160c6a694310dd505ee9cd8cf082eb0e24002843129061ca40c086ef082e05d438286fb1d0a3a3c02780610b5a486a0bac3890e5613c419c84e709be06047348e6f0b061bcc3478e72821b137c2768e492032120a02dc0350712001421894830e560cdc394832d030239dc71980cb0b06353467694310aca37d41f48dcf0b52037473d825b0466285201ac083006901660c094310b0e20d42d8927f00b2016c382907b186d016e6f881d11c25016627384ed277224ba01ac035071200143958729030232a46588c990b5215942c38cb500b2016ca01886124de519c652405b9952164c2c78c8d197201dc443937d1ba901663828ca4806b00142e58641010632a464c85690b1a0f9c02d8c91006a31d496787f90ffa49bc434882510c217a4a01805918f2043464682451261043664c837f02f61db434c822b196901663208058806b001464c88850b0e32d401a8ca480b7) (q (ReplayFast.packedGroup 6 0x26520fec5e70bc626220fdc33b1b6200c20fcc5510ac6060435d88e903f607f40fc87031f1907f62ed81810e064d320fdc18103fa07ec89787038e5e1c0c4e348e991d207f40fd913e91d33e740fc8fb28a8f18442a38377121a23a42a885630d76060c0c088d5080924361bb803511d223ee49c88ed8e9a24ca474c013004223b404d88e891db060c0c081fd03f62432474c183030223a40fc860d036e3e22474c18303023e8474d81b31f15151e0c2818711d20cea275c8ed138e257434f89b0881f004c012850b0732103c275854691db23ec4a9869b12b51846028925911da1842209c1bb1de910162098405232606cc78c492f8c623872494c18b210922ae89181bb22f518464798377115a06040c185ed0abe15440c28ef70c22199412d88a91156062c133890d9dd618340de9118920f183447ecf0b0366462247dc69d0d4226aa476c05124b223b413a88d091db157c2a888ed0c22504c22980130042026c0c1818111e60ddc47d8f8b1f4206c47d348fb8306060431e80db1e163bac0d88efa91e7004c00d807e91db060c0c0913b23220ddc0d891bc91d3004c00d8021013600c2473c185030e0d1ca159427067523664ac89c30d3a2712465c9bf12ae1a744e046a986ca0d2492c4405838a06bc7844389868e004c0c2818100420a1c202942a85471d3c47d41f392121d2c47e41d991e625e201ac1f30aa2004c0c280250ac6061c4748101006a1b041c4837b06f20dd40ec833b054623621c4c035004a004c47481010306006c0c0838912a622b446586a900fe01f47638ec103623b0a354c01300360dcc1bb807f0d510e2601a81f307111aa60c18185030e0604049833b0ac215b469943898026006c03f85510ac61b04012810111da228c48488cb0d42239a01ac025002623a4080816f03e6243446688a3004a006c0b789070256157c2ac81830026158c01080c324fe01fc1c4837306ee0dec18493410dda18e4495892902221aa4228809d0062496401a8d6301a6320a354c3cf116a0e64354492b88ae33021c4c013003600940b7812b00fe0e242ac85630dda39d449543898306061c1c4492b8ab2060c2b186ed12520444179942120c6050c76b492992d21d2c4b2490d804a006c483812b00260084456891512aa044c0618951015a401c7f6814300fe3ab2483c5050a52117c483853b07721212483c529003600948bc945b1049240636888bc91f71d644e248f38e9625d2474c8df0e9e07cc48448e780fa3b42465c0ff11b107ce45188e702b20094009810111b21424393855f0aa2061400d81870302008415b88e911da03fc0f984bb11e614a406188cb0a7605c467b845108ae0d240cb861311e30cec1ba822091d34fdc0b841f38e4e06140c38d4b02e20d2419d836106e607cc46d48e791ce2332471c8d10122238a473c5090a5605bc46f853b08ae1d6447e47e788ae14ea1a7c4510a750ade00980210136390435442178a12266c22a86012419000e001821722c90a9e085938a845f01840b841f391b20be40128013020207640f988df045e496439389090e9a1d2c47b88fd02de21649e388a3119a235c0558d0a845f0a4c0c1801b004a06041a6836506c604a446688d702a204446b0906321ba43243d282a706ea1dac11790e283e70be4012801302020d3c19e82930026060401087590e9e1d6c47e890911ee34fc8ef8c410a12028c46888ed0e7603fc34b8d3920ea3d8415781f30fcd0a863a6895683b3004c00d802502a604040ec812911ce0a8448a81111aca34b40a28d6e8543009400d815303b204a45038183030223a41508d5b056e3622474cd35056e34b2473c8db03b30cac0a98183003600940c381d8882f0a0c20b48d5926e248c34e8938919723a405688cc83b30b840ec82e2918b0c7417048bd85264f0245dc4dd0bb122e62d193b2916b3744a1d94391d6e03647a748a7949a280450585e1141d223e4478edb21e60504833488f911e3b2409d909c911f04dc09a8f208f03097c3c08258911318dc97946cb84be4d743fd4637802e003404e42f582320bd436583570c6d221e8489061092a423243fc3d9086e1e4c409877b01c60fcc213807b071e22d243ec0ff10ef1a8410e45798af249ca439c467023e12c210ec47d043a24fa437c487248a120a434c5090a5214ec35983ed077245e2416c1131bdd087641687a6841f083c10e833a90cb064445f485f8b22298200ac08500820052424c34b1a0230c493885f70ac9211e2d392710b9a0412419c5c50e351ed605683d9086e1ed2412c529202d005600a8a50903b0054950480b802a4ea208ec01502391ff600a93da81d7005407547fb802a26f205dc01501751fe600a8cfc8f3300544954785802a26923c0c015130d1dd600a87fa8ee7005490d476d802a2e423a2c01517d91d0e00a93628e6300549a845f1802a17c2383c01525f11bd600a92ec8de700549644105802a04122b2c0150ac9009e00a80268dd719cc9e246cd80824c72152c0050d9a0a946ca46cd800a072c0df8d8a800f139c2768e6b000d1ae639484df0e4e13b435d86190b0a1212152c1cb036a36f2151c005054636546d782a51a650a8e97082a3055234f22e5c0050b96364466981fd1bf11a662d28d828d1f00140e381bb1b151a1e00281c1039a362a335c1c7035e373a320c005190e) (ReplayFast.packedGroup 6 0x25c20f9c74d0eae2712010c8a303e6004c144837906ea0dec0c1801b0302008492c807f1641008614480130042026c1ba837909be228c1bd88cb0656157c2ac8183003613c40628639047219cc33b841511c633341a281b119ad08e615286411b9e08e468e44df89be138492c48cb928e1d343a48943006a25120adc15b0e9225da464c5050fcd0cae45188c90e9a1d2419546418c82387c0d88dd6869b085c1a648a3842e228a463c8b10eaa231a306c36b054503063ad80c0880f060c0c0860d080e23f245fc04b008e1222457c835286903ae1a480ea915b1a042e6868285b30b64169833a913f1b5c14c82e490e714343598c070bf617bc39d871b063e16e48b185649047170c5d447f98a060f6426b47f38a5605c23f6c28324ad1f46008800d025d1dae84f81351e451d9e28f8df6880f0994203420f800a083a3b2c50504691c0e29688728d770d1c70c43ed8a0a0fb2354c0410d850576293815c8ac70ca42b145dd8afa208a192c3250bb91a560c194308d1f17e4639466b800a362a320c0051b5918d60028c868c2300146d245df800a36421a2c00519910b061b382c085df0cf41774205868a08122e5c35d23050d5e1ab8d668ac70cdc3fc44eb85321a5220bc93105cd103e231848486370d2c18d42a38e4e1fca0ecc2a303b1101e0c1818107f718340d781c51df90f964738024869b1d9c3b2832b917e00d4463431b8c0650aa15cc34b082d085e18d8217057205ca18dc21702f10bd618789fe856f3eac32b8fb0842f0c6c01a818712ee085c3a88974830f0adc3938185030e0d2417a837507c9085e15b87270026061400d81870656085c0b78349032e0bd442c93c70cea0dd403f892d06750cae15b832b042f0c6c15b821712d6477c493894d12de115c21b818124090cae1bd82f4863700d43aa890285eb06140c083490442009215cc1530e4e1aa2150c1fb138107e61a38183003a0a041b1942b11ce02a40fc429f8306060431a4231a4fa14ea0fec2290cea08820fdc03502b71d543a789c6823306d464640e58a1e36e2060c74d12f1028e21d85de804b028c1b183610aa2158c0c080e5004a1cb406086bb023224944a5893d04ce062c89f41198aa2158c012872d01821aec05183610ab21b9407283630302046448f893b128a062c3649186823315442b1872d0d76060c0cd9193236a099c36489368183009401a88ed004a00d405183630232056c01a802501820a820adc035004a028c1b081338e9a258a08cc74d128500960518365004a0d8c489890f122a0d8448b80c183060604133819b03164462012c0e501460d8c0128133123d0096051801b06ca0d8c01080c10026009403f811903060604133819b0b924464055818b11590466009801b00fe060c71288a8804b04640518363003600841b280c106c2004c0128181124a25a44a588af03ba09a49fb834101560c6c8078107053e3fc208cc02501460d8400d836502520d8c01080c1069a15642b186e5023224944b3894b115e09a4055830306e640aa08cc18302b602ac0fd82690232248a0fdd025206e0ae47ff415b82a2231c45688a90d92490a099c36106c624f449d815106ca006c0128129022204cc3d2938a82670d841b1893d05e60a4c1a0834d0fa21dac5c6837321c504669e8893681cb028c1b1836106ca0d3407281191272257448e8969128e07741a0815105261dac3d28161119104663a68119006a028c1b1836106ca0d34499891912c6250c4ab829302a24d1c3d28d6081cb046401a88f70d2e028c18e873b0a1e0d8c1b08365069a234428c8133122a24ec4a780e5115904ce46688db11ae0a4c0a893470f4a058445141198d2e04640308133126e1d4c49941338232028c1b0836306ca0d34099895b1236259c4a2815105264d1c3d28161118d04ce34b8061063a1d4c34b89570d3e346c4d341198d2e028c1b1836106ca0d3446a84eb03f6504c08c89c712ba24744b48947052605449a387db0ea60bd4465832b137104660fd836106c60d943a481fd02a2101c27585630ab21b9434b834d0306006c012895b128a0a4c9a387a50e9a232c1958133136e0464368815b21c208c4876432b8a160cb4195845f07da14a41fd41fb83f623643a58751138d07ee1b2836106c60d340fd440792ce1a744a541fd92361a7448a41fb83fa13ac28281fa83fb13ac34b81fd08a6103a0fec1fd08ae07ee465874d03f507f62b185590dca101c0fe85e70016172c4b386d1136e1d3411a88ca8b971a74364894a83fb07f44a74407938e257448e8969128e0d040a8852705261b240ee87ed113e101c3a341fb8ea6271a051c0a303f6172c3a489028b971c9c48441fb81461c9c01a88fb0146060c00d818103f6176c2e5939b0ac215b432081b91b1507ee05180350c2207e438b81fb0e4e060434789c112ba1d5c3a0818b0cd62712347c0a3006a18440fc871703f6157c2ac85510ac606043a6874b0e82255c4dd818b0cd736a43328dac8c23028c2a3c32506f907ee0c181811c0a36cc0d78dda83f3060c0c081f91bea36440da8db683f3060c0c0868f0cd63692051c013030a006c0c3802103f20d2419d80510062176c39e80a283f307e40c2801b030e0ddc0fd41f991a2151c3088183030207e42f641fd8d3a263a0fcc5db1b6207e41e483cb0b8a043c0fe89c50bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ba613f827517350b5616a86910dd1232e31b92fa918f497c626481d903a2e3a461c75716192306a0e8b0e917f2aac0cd8ace916f2bac0488a96916322c45884795886e02b43ca485b8e524ac2153c2a710b522c63a7835786ae2b72455d36d0255202e143880a915301f413f8e2a907b176c0288577068e1aec0ef92c7003a17cc2d28cc501821ca40bd44d7868e135a1f1cfbd027e3f821abc83d13ba22a41ab816f14fe2bdc1f182850e92084c58787a5111a2afc2e292cd1086176c58088738a021a84399481f850a10ae1a3860503be15443fb868287c70d5c57b89dd02de29fc5558749161e0f8c4398a9687c70f8c143881e86af27745758af7086e0f640b78a7f0a4a02b43a48213161e1e943d487a7101e1dec3ee8c7b08562a5c3a08347050e2ec455f8357159d22a63a58b0c914b115c10c420584d2077410248a3965a3d0407147958f2a2cb2439c269004921a61e688658b5a326a424c3990abd20f641e8b0a908f09d4a2b484388a60e64340883f8c5a326a41ec74d1621207e4058aea903b062c5f4480b8c0a4b323fec26d19dd1fee055835b00fa09b44af42bb83360aea3f9c11118091b265b686c916891db6136827516f11d1610b82968e63146421983d9228e02c431387e4831f063c86688be89af0a1c5d842a586920a92263c5c10d0511e614c94088657301c19585fb0bde0dfe36c86d501810a9e153837f11f10e16296818502d90e0e0f181e121950dfe1bf84c7120a130c477875b0e9a23849fb890a86ff0a9c47c84d7054e23e4475851706fe0e141c187530e9a1d5c482890b11fe4fdc1a4944b11de507c4728433114a1cc423c86970a661ce446980a10bb6024467290128e630a9c9b488f8884f145c21344d78eb62382212c52926790d4643486b310dd0a9e153845711fe1d641a842a7854e233c26b842512150dc63f9853a862b1fd43bf831506e1135e3a78350884b14ac1c0c5090a750d4647082a702de233a153c4250a4e0e041c182a7086211444bd876d116d0a9e1538509084a14ec29483510e62135c4c1473186a2229415385090a7614a40ac84d7133a1dcc39844d78a4e0d7c26b47318a4e0d7c1c08383015a32043d487a70ef61de4213843d136a12ec3984351914a0a9c284853b0a521394271842506a11d0ea1b934486a3149c1af815907020e0c3a280ad19021ea43d3877b0ef2109c21e8743130626041a8873127ee12fc4c847438e8626a43b9d44b02e11d164bd89990e873904941887125a5135e49f84bb0e890d4629383850702260c4b6898102260d443ac84a51322262c362832a884b229421280ad11d510962938b2d0f521dec4758381070610dc21342a792160a9c218845108ae149c21242a7854e135c08988f489af149c1af890b0ee613dc281853b09ca1d0c26b87490e96239448288ff07324b4c2af878580d64e6a3a1c90b0a4e0d7c3b985010a060dfc1c0874321fe23bc1cc88e48e87242c293835f0ee613dc29d84e509c6140c26b88e525061aa496944d79216149c1af87730a0223ba153c5290a7613dc26d876512160a9c293815109ae1d244d644d7920a13143a142a78a5205441c283830a4e135c3d692d111ba1b7415384b08ee705441c2838309ae1eb40af476d815a109c40f87ad16590d462908351097e1d163d387790e610d3e283834e884b109428188e4884b05441c28383107a1dec47583810706109421380ad0c3a230a3a1c37f070a0e0c34d9155107d1cc61c2838102261272379c52d22f11a9e03e82ff029d190632080af01562d82320cbc5015a2cc22fac38b115509ce139816c852f077c18f829704461fb402180268be3077c1418c668acb17d4060455f8b8a114c1eb455995c21d2c57241038e3216841689374808301048d181028aa318141c344df83ba09a48c744778c0619fa203d3f700110f9624b849321e10e261c48f23036645221c4c1b1037a3bca1a6d1230392466a193c32724b50d1687890fd092643d2075c57f0b9e0302009c01301d50cae0098872802b004c00a431b8026211a16dc01310910a96009881c8543004c405411d8026047214fc0130ff909ce00987fa8473004c3c2421780261dca0fcc0130ed9061e0098744830b004c3a1418380261cc20c0c0130be1056e00988428267004c379410580260412060c0130ac9009e009802680370b6c39d40138182006c1a680130036085c46040c18036085c4588187003500963138476802723cc009801b0636009410b81830302030470e85c5042e231a060c013004a22c413988a880370304009802500360e240ad40358d4e06e40e2900c8037004c0608025003600d40fc88cb04da09bc1c488c08037004c06080250ab215440c18181047217b400d80350712171a00dc239002603040c2801b2736101c012834706fa0d8417c813312d108e600980c1030623cc2b0837307c9070e0db81c31dd107ee09c814521c507ce09c81431da90766294927e830b004c0c2818127620092010c5291335004e0ec802100260a1445181fb047107660108013050a237a009c1f310ca228c0ec85590aa2004c00d829e804315642a880130036008415082a510ca0a7e03f80350b8e0a7a152c02103e7228c0f942a180420a320adc1f310c9008601082871146030611c80c1054225e401a815a85431d3c15042398182) (ReplayFast.packedGroup 6 0xecc08d838a881310ec222874d18a90e2e064805f0716130c4b689830c421d84625438b871647321bfc52d02a60e6c1ce895306fe102438189030961082e2978173122a27bc1a3810f17620eb41b2820b0c7b14b40a987170b8616f44a984ad09620f0c0b28531916a1f1c31e420b821e27bc1a383650a5a2ec41d6893d251a05b4091820b22de046c38d82250afe14c249ec91507ae162431e4933874614b449c8703127a059421f80991169241639485f90649235639c89050e3d122636c871509110e261e688d507a9043e0879172869b25a41c4834c9237246c4998969129a06c476184731dfd253677784731d8124ce0e481bd22464a4488e491b923624cc1c481b31e3a11cc7634933a33624cc844491b923641d2499c4732329246e8a484732285235601f943c9177017c411c823039606c48d44823a3e206d48cc410f93de0a1c1a3836512ae043c06488bb0b7a08a436a8d9b0913235439c42298b7a0b6c26d937702a61c7c38186ab1f1e246a087c95713de0d942968287068e14bc064810f08be208c9bb85bd075a161c22c8229251a0f0c1e4816d095a24cc6cd84888b0f4bdc34782a0845314bc22c891500fa3c847808f33028a06c4764901f00bd043e4f782870192255c1b2852d021e4a340b68123023608a495d83c307964fac486868f122a017c2c384c323de06c48d345878eae260a114c10f13de0d941a389570a5a4a340b692e90246046c8b7828704ca14bc39192bd0d8a1b7436c8d7b041611642fc822903b6161c261940b05fe0be45ed8ba5015e172a2c3c96d129a0bfc6ff80af15e9082e97484ab2775043e4f782870192255c1b2852d02a60d1c29785870b862614347890d06fe1ca49f5871f07760efc346833b0416083408749858a5e27bc14389570192116448a807d1e423ccc09f82f909863b6c4c1896d0e4204943108bfc8b0f14b43918725257a1b644c285f90d1e03040ad858707a60ecc255930f02d92616296845907ae0f542c283a509562fcc0b649838e9a318245dcc310e464af436c837f11aa0b6c0f188ba9047117c9bb852d02a61c8c39286d910460a8439581e3129e4f0c84c498185022fbc467497f8502077c1a3917f070d25f608d822092f7117c1d24977a7fa4f2c0a381451d89150e2a4854292e32fbc0b9496f89de2552390c16502e5192632491d08cab3e3c5ce87208c93190c91386492459190e3218655245121ae0568bc88a63421c112441380fa104a28dc3ad018e171431d86ef091e500448b897112f210c41e083c70a6225b44b7851b11c21d345d5453184da14c48e491c5231a4754435934310bd14c613684c30a6225dc3fd902503362d0a4bcc681115a18e24b8c971086201f43bb89771e763c424bbc4c30a6225b43fd8975815e2d6a4b8c683116a32ac1eb496f8e9a2cd21c6d2bd0719104e70e863108263ba24b6c74d179925ae84891b9026e43a24b4c3891e0525761a3895c919f0d8c1a392c7058e233c92f925d25fe1bd24b3d039028a3fd24b2c143211e034c7fa48cf86c6077c97992c70032233a4b1d0ab1e6604d488249619e1e3c040dd8f3492bf0dfc391495d83be0a0411089590e11256e713939a92b3089c2c1822092af0dec4f7495589da4c2c19d495388ca4c2c4a8cd1f0181253e1bf8b9d1a3d25363ab8bea929702bc0558b6290af0d0c57242ab898603fc29a82ab0efe215a470c0ff0986238429a4949823e0a724a3c3cd007e0f524a2c6810cfe16e410b4943876216ca4a0c5ad0b420f5249ec45f095a01d499e493b8762016249cce6707471b641d146098696136c232873b0c1249c2306c1df0c19245e2aa85490db21b0438d404380864c0a305ca250c16297247fc155247110fe47f8097004d02d605a89da887310fc21c8433149110fe52a843f1481069e1ea83cf0af60e9203cc079122e069c2a483a4926f02ac0568bbe92671ecc1e749098522242431c48f791ee2d9a493cbc9015a2cd2492c92517c630bc3508c1e924b4c8c5f2869b17c1248e14e855526c9247e2618a5e923b10cc52b476f89b61dba305ca6d0d4228a22fcc60b0bf2030247fc8ff004d246e68f890c92333e442c483d2922f01e488a83d0922b111421d84411865244e10b8228921f4abc01d83d2921b16f42e180c084e70dac139490b88ca12c2484c29d1a3d241636a88d48747117c150837f0746514a481c12302ca061447fc70727bd23f600f84672195182630486be91f7077c141822091f310ec2208c0c8fd7085c2ca43f187b21fac1f848f78d421a6c59d48f58e9a1d4c53648f38e9a1d5c53548ef844208942bb907e91db1d6c3a68a3e91d701c401348e991ce22fe45888c30fce14bc4ee81730a661aac26b8c310572106428682870c060d241b2837d18ce1c640f18cf90dea2aac45f8b01098609b48c648e78ea62c3a12dc55b0aa61b8a0bdc17b10b607e412d48e58eae3162471c7530eae31a2470d2c10d4d237e7e991cd019e412a46cc1f90cfd1f9e0b881790a56236445885090fcd23767ec87411fb9236e2288399079d2366586875915b91fb61a58c408f0f1e4c5ca45f1815a1494109861d0f0d0ae61a586030be214ca121c24305720d2c3008c010fd9052e07f814a91af01f417f814c91ab18242fb80c091a71d6c3ab8c2291a330945fa48cfa4be0a72466d1611805)) (q (ReplayFast.packedGroup 6 0x3ee028853f2891013e027917280f31a0c33f85b912ad013e4f78079050e0d1c1b2837d0a5a013c0a9845f0a5e146c204812512e212c43798bf30dbe1b8449983b302021c1c981821701f510264f7804f00f20a1c20483471c29013e297804f02e5063628c818d0e9a27ec5158a5f0ade28ca0c6c74d123d013e05f852f080227bc03c8347009e23d47208603129a14cc2a58287068e0d941be8401061a04944b886390319013e4f7807906ca14b428d85c513de0d1c03c828717620df41d684190c06122426d804f0c410eb605f82978e9a2792104d27b0f39069650f80b114ad01e64f78347041224c43048e4100f2117c28692710e7617dc09985af034a10e406392a3095106961d6820880f302fc3048e410a5e116410489310e7201e421c8297254636d429684b680f324c493d8c97034a003403980788e7302fc3048e41041224c44f7829706ca1e740b293af24f5082605f8209045110e605f8bef052d08a63a9875714d108564b4805e841700fc1d24209817e27bc1a3852f0412032430493f71c8245cc22c843906ca0df420380b5091242d43a090b0841327bc05f83470a5e0dd41bd80c90c123904104829708b210e445d876104521c4c46a420988020854104878b0e720a8c008820b02e5200e2fa848500fd1e765f78dfb10051d861d885bd021d1cc63ce879f1056213c91785348c1302fc47942978c120a5c3ab8a550e622922304c75713ed16ce36f9294852f1d5c50e410f8db216ca05fc9ef0a5e043c0fe86090ec225f40b986050b2a154404b83630502077c1a38153017e0cec14b8e148ec345cc4f781fd050224ec30486bb06c6077c08783470a5a1d840b280430bfe262410b81f90762007466384b29313216c186476186c64b1c3b082c692fb1aec1b192c7058e16ac89a8fef02e525ee0ef8e2703be256c4be49578c723e444ab4721a05e0354788470782024d820fec10f03fa39044c3422798a6189c5eb41fd8a5e05cc390893b13de089c087860912f605940c6c34706ca0df470a818d0a362fcc98181fd0cf63e4498441fd8bfe45f449981fd065e1c1c03782ea831b1a0433f8e350aee16ec499818d042d261e3a9874d163925ee08789ef068e1c845f78e1492671b7c37089328dcb1b94259494f80d24aea4a5c94b178e02b4599472193de0a1c304c10f130112de30484b6844f043c4f78347130e2fcc4a79303044e167c0548e20844f27bc4c380c717e6253c064852f068e1c84981928d0a5a25ec33382272612078c0ca85490c7125ee06489790b4e25ea4c1c753130525ee064868312f217fc2d484b712f60f424b4d44712d1063614c82ea81f72564112818d01f5261e2978971021e14bc4a789ef068e0c3470349858b5225e24c1c74d18ad26063a98757163125b68079031036a40924b4d18b036a473a4abc1e31a09254e1b0885a92a31d4c3a684c318c5253e4f782870191253693887390a1a4d2a3a2c19f0e8a02cc19d49438022248a021c28103be0d1c021493d828a3b2249dc05100a614fe2ed853e8e8b0a640d0874492731a7c5b44933858a254248bc27f04da2f5a2d0c3b10b4212ca07dc32f01f61c1a48ad039019e3eda481c3d5079e15ec96f486b815a414a401cbef1aba0e12069d039236e034c79047f7a39e3cd4069904c8dcb11943724485807e00ec24245f580ce01ac8bc44eb88ca13aa0d6c1ad095d13ae36f84ea87174cbc31b838a821f27bc297810f0bea05ca3b0c16d0c5a44d231ec855096117d61a381df05022ec41b1815312aa14b429885f510aa12c4405829f00870e1c02182228beb14b41b182c7115e05b2298c34703be0d8c0a989550a5a0a044c08855096212bc36c8cdd24ba13cc4a7822300220652105c8031f1d043e4f783470a5e043c703820b1862043c4f78347091214c420c86030a66136c26c8c670d561c6425681e3018216a433d453193de0d1c1058489021e2ec41d68e410a5e245422c85f50e321cec26d84d90ede12b41e188550a6117d610589ef068e122438d86ab019214bc0878bb1075a30c40b989ef068e054c1b287031f1e347c4a180c08be717d489b918d036a4752244c6d509111446055886a8417082c4f7810f0a5e14440b9840988be17141a38bb102a614b41b2851b12761024310451b803e00449e183848a23082c08789ef101617141a38bb10a5e245c28d851102a614b41b285f3064a19ec31086390ba623fa2f9c5f30bfe0a7c10b89530e361ca434684f5067607841f04621921219ea2c3c7f7044d10262f9829f05421c6a105c9ef068e043c297820b1c0d0e8e1c4872486ff3ccc7e980d92399082e4f78347021e2ec429783ad0416032422c83a306fe05ca1d1c68f25ee161c1d1871912850dfe08789ef068e0d94297820b08b203243478bb108124f0c5f9928d10aa0dfc38b83bf09650dfe2968153122e24141bf83d307661c1c21fc33b12aa2e74258440993de0d9429681530a5e082c22c8347021e2ec40b6811f024610fc04c84090e2e170c2de83bf12a612b2204c52f041611644f78347021e2ec41d6891708120f0408d93eb0bf20892204cd7f0eee01f4261896d1bce02bc5fe438ba34604a2105c52f02e60324105868f021e0e2c22f928312661ecc49c438b821e27bc1a383650192082c3478bb1075a102431e8917120a0dfc1eb83cd251a) (q (ReplayFast.packedGroup 6 0x2ae44eb8ae901fe238417f86a708621e6c03c87d915220bc4169818b15920c2483a438583ca009a1a5c0bf002e2baa05fc571017e27ba100c75713c102fe00b80bf06960e143ab820109f6230c28a89e11536110494f8670870b02fc1a58757081226049fb851509f61d821a5c757017e1b5a100c4bd0986234c47193f711c907fe08a86d10f5d02fe05f838513de0d2c1d68519097a4fdc1a484fb00120bc40ff84df0402110405a89d1031641f2100c519097a13ec29a87870e0d07fe9fb80090a3213ec6c6830904ca0a1426f81ff088202d44e8818b05fe41d20ffc4fb0a32137c25e853510a2231c3c981dd172a12f427d8535109a20ac3de80b513b6274422d82010682062c23d83ef03fd0eb6050834927ee005c4ee8441116e01f4377863b00120bc41aa8f671d263d6c1e383c10b8a3da47b18f651ed6130c2ba926b10bd0d2e00b88b1097a14543a684fb052e0d2c54f414b9ae6052a1c2c017017e239c3a984bd0a3213ec54e89e30697110447c42b986420df205fc2b909f6005c1d685330fda1a5c1a5851918360e1405f8535109a13ec55b882b08b10d2e29986970fda0d2c27d852f050e135c03c83851c0e10c428a84bd0e3214d467c884b109a186c44a882b0f222ad49ec8acc884f1a849ec43ad802e0ae445f84d7116213ec3a683ad088227921d6c4bd0a2a14d44278ad5084e0a5a15cc409130e1d4c25c850d0a661a5c46a8b07075a2b1203cc4d7050e0ae425c84e10696180c23b8683252e01e42cf832900222422213c79f084d1ce63d5889d0f211bce03e8e788d97045408989ec86ab2afc07f8b0085770d5415d4459a7b22b6a15dc2f90575109e08a814c875b03fc1d6432b984a1b1c5fc42ad8e460b9417185b91a25038e599862716c5005e4f780e3002e07f63ab8aee829b01f417c814c81c7038c00b89d708762b9a071c1fd002e14643a6832b15e64fdc4eb80e3157107f600b879c81c7238457440178e7227bc0fe801701c64fdc27d85190eae1d1200bc0e30a5e116447980171746024430a80a1082e3f5a0fec98101c727bc474801722e607f414280a109f614643a980e30d960d2415688bd05e21c1c04887870a6a130c2f48abc855b13ec4f18b07098623e2071c74d0a320a1427d8987117a0a5c57f8ad5158e02441ec835905e62474053890109862c242e2887f0faa1f7c156810b027a1bcc07183a70f1a2064213491d850a22f456a8ac705260d0400b80a106d63fbc091809125e609d45ca81db199e1f8c3c6490189f623e629a87878f0e2142474c01722e613ec28c874d11d21b2c26f48e9802e2a7a0a5c2f302952356220891c8d971c9c29681530a1a1b2c95685ef11f922f61848bb1063e35aa2bcc27504050ab61a088bd0526062c36293dd055910e659185e716e10c5e4e9809115190aae31685788347068c12e42018682062c17f8201062e0aaa002c005087122fe3a68ae48c430bfc993417b83be23eca248959000a05ea219c8ff004d07f60fe8aa50c4222fc0fe84330a3227bc9fb88d4886710cc2208a1691ab005c27d81fd118e14d42618aa8918f21443c989cf172a2a2245fc1fd10af1d34559462183fa1d4c55841fd83fa27bc31081fd0f3313ec3ce44178bca456a0fec9ef03fa1e6442b841727ee4c5c45f8349002e00241788a7906ca082455c8ac915d203fc0cd818b20e122fe00b8a90882f27bc42b852f082e05ca42bc1fd0f3b1d4c578479983fa1e2e3a68af28ec31d1422089e08e8b2c1456188e113c11b7e3ab86d78e9a2c6a26fc9cd08821b7a0fec1fd13de1b5c8b993f709be1ce6219844113b1137e00b851913de105c36f870709be2bd44708aba8e0f27444e989db06820a4c179818b05551b7e4e68a9511c22a2a20bc125082d1b5e3a6801715fe2a7c26f89e48c870d7486c41fd8c861d4c0fe8afd09be2a72365c3490e4e14b41b2815308be1434938873b09ea17bc1f0808901162fbc80e46438ea6278a31ec15902e518863108e5886573964195941e8c731b743044621a7ee507a304c3091ce9175e0488a6e882f1b741848417275d172603981288a7f14fc1f044ad8bc2179459241ad835a12b22bcc5bb0d0115be4e78091151114fe2eb833a8a632bec3138aae8a37187459444b7801a250a199c155066500d601a85c88953196c3214385802e22fa1abc72d06ad0b4e1ac8384857b0b4c15e4489867a215a23cc72d1161102600b88e888031b5c23c43df8e2615e21d6c4bd289d0e1608a8900853f0dac36540bf91f202fa114c74d183107a63a68c20831b295430f8a16817f28d42198a36809f0f7c0f44017802e39041d6401793de013c140834703be02fc114801709ae4a5c47a401793de013c140834706c60df4186804f045227bc2978401068e0d8c0ef8955002e21540c692b31b7625fc97d8071070a0a7c259438586c60a040ef83470b2a088c743833a831b14b431e829f0085005e027822913de0ae405f83470a5e1004140836306fa077c96382c725e618b400b8019001a12244bf838509b2139c1db833b1f1e49340c6422993de013c1408347017e10245d88228881327bc027852f080202fc114828106c6077c4678531256636ec204897f0f32497492f85cd053a0a8c307448986c6255489a8835095d10e60ef874488130d8c14081df068e0e1c2ca88c7043d) (ReplayFast.packedGroup 6 0x2b4248fc0171811242600b8b0a9203005c54048f9802e2d3247bc017181d23d600b8a2691db005c5f848e1802e282246ac0171711230600b8a98917f005c576485b802e2b0242bc0171605213e00b8b149087005c4ef481f802e2be23efc01718291f3600b8a528f97005c53247b7802e299a3cdc01715591d5e00b8bc28ea7005c5e9474d802e2d7a399c7330e9a1d4c0da90f7092a47aa3a9d197092a43723a6d1f9036a466a399d14922b24512287c50f038e0734648450f995207146fa450b8a1e1d2428547318eaa1cae3a78b1c88ef176c2ff805108ed1ca6282935a8dff158c12f46df8f56149c8b846ad81fe42aa352c577279d1a6e36882f921f9190e394872b01810b6e28482da8b97172c59b869b1679172e34e89388b2b3c2c8db80db1f4d161e06a902a8ae3005c5bf82751475154606980d701be3ad2297c6650b0d145e47b8b728a231bfc91b450f8a1e1d3c3a58c2a8a1f31bc3ac8c2e8a171d443aa8c2c89f3035477644cd8a061e943d4888d0ef61ccc5e88ddc840709e410144c3802e1a920c8c017032112f60ee85ca89172c6430e8afc849b093442d447783be0d9c42d81f9000b0a0c0ef836710b624240d08005042e088a222c91f13e510ee4e5831514e108064fd82011669102628887de864f077c1408476862b02bc53d42d5816202ac4ec4229924e080605780ab16c907b64ec80b1139d07a616a8326802f005c2b840a38302114c20a407985fa0c5200bc52f02f20804114840927ee0d2400b81ed00f207a4720850f01461cec26186970d4e1cc42228a9a83db102411493f703d20804004834903da0bc40c582ff04ea4c5483941e981fe07a2100c0170401102600b86de8453005c4c041e9802e1d5c58240a3802e1d5c5cc401793de1f340518229002e028c0f488ed0876145c47040a381461f2c03c845325b623e402f874d11a9028e00b875309f223d44a880ff0d4e1e7c42780a2829b135c1a383630506077c2a886050a16207c04c84030b2a319c19d80f925d6122a00bc8bf029a0a1420488b1002e261c26386ad25ed102603c848f029a0a1442189868147028c4c1429788a624ca0a6c9ef029a01e20ebc79b11810536a25885722e6512c0a688b10812253414b944b06ca23e417f826d00fa18e410489010336075c25e86430f6d12f664488271b0d0536a2588572896253425e8297099a135c0a68900899b512c25e82970e9a2a7c2668afe8c871d343218a9e929b512c4c3429780f20a5c2978943a89605e2499c5c5073221a473a47df8fbe288248fc97516552476828904b09264112487c0670255208e411837b12d11ff605680ab178d0536149811502990aee05787fc829b053415d49098506498a421c5c5108524063a68ad491fb062c537439f873e326a47cc74d0fd5216607f8ada892312443f447eb953e062c563451b8fd6146c598432b891e0caa16ad47105a9109e2808426907b199441e460d8692216214ec1530c1903e607c829c919f0a0446748e189f22382083c90f020d1cc627c873085ab0cbc16a48f382aa23f200dc72900350c060c583012291146e3f5851a862f0c5c56448d180de2342474c18b1679239e95589e291cb16b49d948e3a1ce473424a91c691b3442c9128495242106360c686270c3a287246acaff08762792469d3b922420f4a3cdc6d10f35175e2eb8b75163d234641a93650b4a0f522d7c8350b5e4d92463c66d04c51d6e9c6867883d31d6c0f448c5906a360c2d7c5af0965230e923862e917f1d6c45f42298eb608a245ed29927651c865098721284521fe12e82590b3e158a263c4530556060426388d8870b0e14979485f83ce097a428d1050936483a0d1c62d034521361ea894710a51b9637284ae909715342a486ec8b17162c76e47538e9a1d4c63148159fd603023f5c6270fd513361ae86270999202e0c092468fd7187c5b047df816202ac52c471d95664fdc55446938aaa1c7214ec69305391f5634d8abc8ae315c43ab8ac28f97202c03c45718ae22adc3e587cda89601e23e5c74d158d131e22984c6899b09a40ee8517015e10ec99087cd0f96133440a80a28f7b0cac46847afa57e1c8a3cec9410dd91e6e3638ad28f331b1c3688a308f1700e498e416386b6058a0e0c1c120191e1e3c3878b037e0754783478ba35e06f479f4787a3fe3c9c0e0919e8ec33384a1e47458afe4cac30b4739a42a475c9199055005e4882383c7070e7205140a38ece8e7342dc0a08f3c8e0f47ec85181431e5107fe0ff90cf0f2107ce9fc81f320c204f476246f58b4e030236bc7d10d85147e006810083ff147c0ff467186be1b1c41645758ba61bd229ac31f1189052e16981150976052a28cc35d2635145622f886e89f71be48a044e183ce499226fd24f2641093e19d824f05d512e69d082ea891b4d2c95c417b850e03ec0ef8363068e05ec4a988cb043e0b0431687ea890f1414243447b8e722ce217dc5bf0bfe1a0a101c20305f61ef42464477a58e087c1d6445983be0a1c1a39296840b05846a78204888301840cb857f0692142439383630502077c07d801b02de1e0446583ad9b7625fa1a5d3f507ad07f608a8113167d02fe55c80ff15d101e603c80bf03f905366b9814c80f31d6c05f80791cb2507c56b93f70f3101e61a5852f02f212f428a80bf0f3a1e2c9fb83490012)))) (q (q (ReplayFast.packedGroup 6 0x72267c01f0c760642223c7490ea2007a1fac07122bd0d065628b070d422c72158cac30cd631bc3508c5e84c33e3486687870e5e3f02111c7490ea507d689d872f227d07c6613801e8337249c0cd879a83d709b43cd41898e06255c057874c81f7077c1b18347050e062411188fb130e20f48d9863701f64bcc7d7850f0676248c49741e185f607e44a241dba0560594871401f803e05e2045c08b067505ae13e8570813b181c4c488d4803f24e4252801f124e216c149881f088e216c00b84590f36512c45f8349050e381c17680090a661a5c3018843013a206c589409d8f3602bc14387d305620624111822503c202743c48bf300fa3aaa00fc14b124e216c252944b13120bcc14984a50c7a210ca2583490e4e24040a98365117e028426781db03ba0cec0ab879b01f2207c21b83d903e207ac956873b003617bc2fd8f8f0f02007c0b590ca83d70d0427b850d07ea002400b881103d63d7a0f8c5db03ea07c4a288f8b1f1e004413044cf86820bcc14984cf0bb6514495686970a1a002400b8cbf055e1d5c3e744cf8af2512c45f834105261eec3e187ef103e31dc267875786b21f8a381c0ab015a1d5a2bac7031f1d12960c889e088430a0c94242bf8da20d6428e82bf0fb61f843ee87e91062226425284210f210fce1ec843707e502360f29355011a096492e925f0ae90076701801c932b4584605481d903a1b860898115168107f637081fd17f5264e3a5875116e51a7e58e869f1611153e2a6854e91db435c89c46938d264d5a335c69d0d3e3182270c25909c2097205dc6430175177e17f88ec837319ac2ef81b90c692646561818b1645263e3a4884e91db0c1c47644b986ce12e24c6c0ff09761a9a4c4c843012222fa227c3e9259e4f9422749819f723de409e8e9c92d7115c2e283cd0e464af4a20495192a2050c09c8e9492a33d6409e8e928713171422b85a90b4e0e2441949498e92304a0fdc96b03f6418409f908a92673eb47af81391eed23d63038ad690b3216455b48e18c9a197c85e48d794521d2451548c38c32002405a860b2149230646088c3219204f477648c3827e051c76948c1a1a2452409d8ef2910704944a446078122052a2b2c6070ac921f607f898890ef43cc790813d23dd0736272853a8383070475d90290366406a0e0c1c11d6206d475741c1839a07023e6c41d1f3626023dcc05f28661ee478047cba40206d48d043e587ca47b23dbc493092a444a39ec0f702550c16182830705f22fe2379d1e323e60fa47de46e183fa04445a9458b8c3a2f1a1c1c61f0c3a2ee219ac3350705133616c925286a3142422f835082c32b0c07f8b0481d70184357845f0a521424956872709ea03ac37083b11049052e0a58a6f118205bc547852b0e9e2a7c1c0873d0999052e2c58a9d02c22a3c0a587511535162e0b08a8f02962a6c2c589cd118214a43a58a9f0702114454985f11521162e2c589cc82bf149c1af8deb02bd162e54b81130a4e0d7c0b08a8f02962a6c0af87a70f3e162c3a58a9e8b174fdc3db8a9482c31d640b08a9a899b1d6454d4161a106052e0ac84cd02c213340a541618b1627320a5ca970a42052c4608a93139a07bc05687a90ef61bcc548845502c11bce4608b131bba2a2430d82851255162e5378a9702262a4c0f787a70f3e2a74280c4bf0de505861cc85071092266c2e28c9b09c60f3424283b500fd052e460858b152a133454b816102962a22266c8c10a521334544899b0a0105864e681610f4e1e7c08987b78976235c5454501952227340b087a90ef62c4c549414b952a133454b8501152213fc0a586711539052e1af8285151603fc0a58a8d1b1a21dc54f450186be133454b8a9528962a7c280887d1515133646085290e7a266c266473d88ae2302266c8c10a4e0d7c1428a910eca2a5439e8a9f0e922a7454589cd15261a840568c810b8a133239ec2531181162e0b78a6e82af1e6c14281910f36162c0ab837b11060a0447088f50316453414287cd12a21d4430e87cb229e4a3c2cf85a70e45055e14088e1050a25442ed81570bc61edc1a4873c91070a140c88882914f090416c488385024334928828512a251443a587b68f0f408c928905d104e1e1a43dcf6d1f7a05147f044df86b602ac26f8c648b97172c83690f902823b822e5c5cb214204d479345cb827604dc766458b85fe23d229ec53d0b16051c0a28ebe8a7b3b5c87a814320c5145e2e58516895b4a3c46144399522178c5794417895a2c7c2f18b5886df10e45aa43239536105c5774157914e065c49988e10bca2542059c113022a2d1a049c4550d0501be43d80510bb60cd419180932892088c0bb80b300de14f2049c15702a6030c43d800d00de0194a1b836f14b6024a43dc285048a0a040ab81532496220c43d453d812614f400680b28a7b024c7c8853d194e322c0dd8c8e90f72c8482e887a931740441bd900e93130bcc14986a122b9261e1a382871a6d260e13885689303107422445818af6160434144a9895219243278661247925f689281b91de925d618f8dc8802f005c7384739802e1ce24b8c017148925a600b89f492b3005c5fb402f802e00ba4abc017165d255600b8bd48893005c2244951802e298a4a6c01718d924e600b8b169267005c523444f802e113a226c01708991da600b87688993005c2644927802e) (ReplayFast.packedGroup 6 0x5140114429885a134c2144223844621da334c7e7255a22c2301c6d5121517f62fe85ff0cbe18060be8495092643b22ffc7b7221a126c91b45fd8b2a197c2e545d988a2210a2e5d0e502fa125c8e545bf83be0d1c19dc363067516568819213092e48622c3c1550a0e13d429592b28a7f14fc27a45518f661ebc2ca87248a2b15443d985150b0e16561e983d508a21e0a2c3c0ef257e01d4391830902de04a228ac725061214522a8c5510e26145436e86c302de08aa28ac0090dae141428a455182de12a40048765077e2092254c22b0d85105e75a8eaf03623ac21b7c41706dd0bd633e84a913c107660148170827704ec17a40778b6201dc0ec40d38aa2034c2c38f0a8b17035c756453d8a7a16521bfc97706fe14f6334941686ff0dfc06f80d9204d0dfe29e814506fd14f676480dd1d2504ee09d853c86ff50941bf44c39d8a3b2406b8eaa87ff09f41ff4477929606944fc44619fe604e4800440d8f96453a1ffc27f04da2ed21c2c61f0b150bd629e876b027204f476342238446051ca2c424592c6091409c81431db50a6e28d81130aad092e79e8ecf02723b8a122d0ab20ce04f4764413b826e04fc09d8eca84870fac69842239e6604fc76d41f1827e3b8a0edc63b094506161118954823f077c2ff8477017a1e02053c79913b900a631d811f005214ac0f84029830a047c014840b07fe103430285fd0c02114c0a982430302190c27a846106d650dc359927f02da029c366878b07a219cc187830503b60e14461424386d616eca1b86b3055605b4442939b048a0bd20c2c02907fe10340a9852d030a16ec1d8873a830b17f43788180823f00a41ff840d0c0a17f4229815302de0a1408f852d08a60aac37884c6823f0a14121402988a600a40c2938f04960a1408f8071058e50da125c029030a114c1b585bf0a56092c0b683f5117219e2125c36b0d6601d442a915f084106160c2816f088e213a0c2c52d133605e208fd15f1c6249fa014c029050a047c0c284530c761b9c182830f0fce0dac93086b302f214ac0b686cd008a332c125829b0b96223c2ec849b098643244b490ee8bb33c7c87881352135130e24d841b21f50a6e00591ed23ee454c90391e5083625a2014c11f030a114c31d836b053614ac0b786e70fce0c3c18292610d6605b405386cd263a011401481db070a1e6400591f712e247921c2c6e70c0609f43de41db83b64d7c845429b823e061422982438bbe0c3442186e7098647dc8e192610bb10616121828303be0c3445886e7024606142ef84c3088e43f408a891e830b0a0c0ef81230132090c29582731192131c30c829a82470dac42a92f4823f1cec3818453023e0e741e7411f8b760dac3a688550246047c0c29365070a0794463474d8a5a09cc23384ae8e771c0c22983d48e0714b41b5803925d205dc0b646f18c864fca359cca30fa2026a33acfc301ba47da337c66f14da1d5451f466f8e921d3c51e466981be03647db4603a3ee176606f8f2c8b7f18ec0f845b9922a15c606b80dd1e9513463798fb507ce3eda126c68d0499128e0c888428943128c26884a08113022447545118c0a11549a9405380a60dec9d28c93019a40f226ed1b32621100682880b72215024e3028092865f0cbc38086f10a210cbe19792410df248d2197c6f70e1648ea190c2f91dad0c7e26d93ee846314a4118422f93a2181c55c40ed8bae272a027c72d0c76013c00f822f01da0c7c1bd892a863f03b4027830a84bf250467041fd8c0e2ba20c3c9511ed103b6396863b009e007c22b872d0c76013c00f82530a1214ec295877312d61cb431d804f003e477c02582530a1214ec295812d030e03b43c18eb2830f0f241de87250d660e8a076c8c1111e14f40fe881d086e1b2c4ee40e585f22f62027c04f0bf617bc07680e5030e30fc39140ed81ca013c2f786030c0203b46c6817081cb0394117892b009e039429585090cea14ea072c04f0c0618040bc93f71b1a0c24339925110860274050825e809f013c8ef873a809f08bc027944b01ca19e422a8178809f013c18f92710a121c0a18fc22f009e19e41a482ad88ae05e212fc0090af219bc7b541cd9e9a3d0c24a8f50809f097c027822f0b7e19dc2dc80c1055a0a240bc85630a1207342ec42ad8b7e16e412f80c1009e08bc9569451050a0dd418484dd0e260ab419785d884bf1aac20084db0e6d013e6c6804f02f103962dc85bf045e039469f86ab06422052027c22f0cf616e42df8509210249c435587190e260c7c18e832101820b94156825f009e4052117c72d0c7608bc00f86690cda15c2334c72d0c7608bc00f86690e77135c0bc4669845e19a44a187038e5a18ec00f8c070af2002442180a1013a3dac0bc945106124334337cf6103963d6a334c72d0c7608bc00f86690ae115e600b885a87131d8464d422f8cde18042bc85090a7614ac11786b30d560e240c1466f8a12065c2bc8370805f4184833906b20ca00bc7f6466b87de0fac85345798e5a18ec2bc8457003d15e622b85788c93518450145798cde15c66c681788a6709d40a544758c4e11d2286c2cd00e614349b243e187c2174c42f450d8a661434890937289531924254865d0cae476a299d3b922424352287ca43098a292a286d38f22420f541668f9289ef01fc03583cc84471bbc111401d85020d1c44d80a90aee)) (q (ReplayFast.packedGroup 6 0x9940ee81630e92295c1bd882d052e293a0eec18906be036c14281dd0e92287a0eec28501b6210c01280e30a5227741bd882d052e28620c4c26101b6210c071852913ba0a1413286c50d8e1b440c48163143e1824508416383ba058a0c4c0db14ae1824516416382c6493c28c40b18d8a1822012c0db1086038c29489dd0a56144c1438285031200944f38a01140627f450781510226058c1ad80b10c4e1ea43d587ad0ef622742178746804b036c42180e30a560a14012418f9442296410084bc8313013c06d884301c614a44ee852b050e0a140c489e7141a280c13489fc8313013c06d884301c614a44ee82870312063c1bd89e3014212fc1838301045e3ee20c4c0db1086038c29489dd0a560a141328189046a27a20c4c0db1086013c071852913ba0a141328189108614a44ee8a190ce2287a11ac9cb0313077498c87a90f9214644ec40e3850a036c421816f018e0dec464828704ca038c4e7818913ce28345018a05016246120c4c28501b600964e782650049038e2e287230d8a273c012864913cd00964ec80251395038609d878307ad036e07080e30a0e115429d818901b602ac07180e1289614a411d40db81c6036c01080e081b70384a2588b103122d743d4879304ca036c0478e8081b708d4070944b1162062408980e302de0a141bd84551336031c27290051e86400480380db028a3ab424c8e0b1fd908d607080e308aa05bc1438285045606f41bc837b10ba4ba4496823509e20f7426692db00fa105a11ac0e101c611541bd8507050e069420a867316f506f61159437115506260c480e302de29ca0d2c04b282a032c3eb418986f60624225823901c20a1c071845525b605bca258285046a06f43b286190682031c0d29020837b08d407080e308aa0a1c96d805f089608e4142823d00020c541788761286e06947578b7b037a4aec806423d81c605bc11e423581c2038c0b78287050a108c11a869d01c2038c22a828725b608e4a2587650c320c0c8a8444b846a08e4070828701c6115496d816f28960dec47e8a850d3a0c0c22591510eca1862225c285050e0384071816f06f623f4211c45525b60c0c063831580be000427c901085e3034406d8eae84d31b1ca30423581c20a1c071845525b605bca25828504ca08d459282ff11d2031c100898a846b08e407080e308aa05bc283944b050a08041348235116109a60898b5d0f4e1e7c2808b1c84730384a2580e302de08e401088b1150e1dac142828701c2512c07184550472008445892db04ca044c055814b0fd609a417f885d131508e6178826101c2038c0b78021047204b4a2588b114ea0454070828701c6115496d826885e3098407080e302de008422a8239025a512c458828725b6044c134c18b05fe0dec864423981c605bc142823914e208e4070944b01c6008411dc76b116108e6071830906c209841a180e128960084458845504ca0774178815106b602ac49f82690476186c11c916c85e3038c18480e100420a1c22a92db02de23f403e82ff1dda108c0004261850e052a11ec285018d038e3b680e283130a1c0c440e390b60384143828501c64b6c03e823d27562e7c17f93150af24d849468000847b216c132844b0479038e22980e1850e0a1407080a10c0e038c1bc837b10b6098449c804f05e2177c0c48f8c84c3181c42d82ff04c206260c5814a81c705bc0c4828701c2181c050807d01c6012c18a828506f63a7422b8e9f1d420f9c75386731d4a0f440df89311d310c5614380e300960624459803d08ae13da071c07d01c60a1c070860701423a5c211831527c1108e1428daa862b038c14380e10c0e02840c4807d1d2e0a1c050845700021d9470590791f29062614380e101c6181c0508285018e06247a28189018e0284811882706f63d1c74881bd1e95038e07082870142181c3b6807d01c60c5422b8423086e038c143828516ee062c5d344239d423f540da81cb1f463edc9b393e911b90c5603e828701c2181c05082850cee19cc33681970b8a0c546d583c30ee610dc7ec8f4f08463f223b9cbc90e922f1a18ac37b1d3a0c1c55840e3850a038414380a10c0e01f41bd83151d3a072c0d883071d4a3a6433685c510023aa474881a501c50c563038dab062a3d2c0e581b11ea6253c7a3431581560c523b6c2870296062c42d40e195ce1db414382650ee603842eb8025029503863b98ae700fa1db4057826501c21e343d1914714f11dce0b788be8edb0a14552476b850a0a1c32987a50f521e4c415814b15661d24558837b0ed62aa42138aa08ed72a9c5e5829715491d860b78285018e1d841cc84550fae13944644761850a05bc23b944b0c320d047ab47578e4a1c8c37a86808b9b24ac75988a50b9a1bd473a449988a24b4a217c3d90ff21264217474da8321d3424346f58d121bd23a6c5a702b51cee3b688b71e911c0e3a78b1a8de342ac833849521511b567e48fd3092a3df2366cf811f9a12547ef46a5892e3dea34dcfad1eee12547d445ff976609b451c4331822a1a6a0f4c33103d101e619e80788b2b17fc2ca4337a5ae23b20f0c28303c10cd619b833489bf19b4064426984d2137a0d2c7fd0349199633286a487e313fc1f8424f86ce093a359c7550e9e3122335d0af0cd63d9a28fc0190a3d134e3f393f711611026817902d1ffd08062048200885b) (q (ReplayFast.packedGroup 6 0x24ac2e28eb30556229431592bd05421f020cec27d03390956166829f04ca0954341826501ae1fdc45a80cb0c65095614f82650b8a0952166c26504aa01f414f82650b8a1ddc75d8835038e0f442c48eae853f0ffc02b81df02e20a1e132836b024605b46c7852b050d0a462c58eda850f256418580d2850b171449583d507ae22b42d4858105220302134c55f08162292130c0a103be222212ac30f060a034a11dc27d04da2eda0fac27f15c1075682284952009061613e8185015a067613f8b4e830b09fc60b410d84da2a8a084c039007a25d204dc1e503be026a081c27d0bfd0226282845f22f2022427a40ef8e962bba04ac1850ea5018e363899480af09f413f82751701015613e827f18390126016913709f601540198eeb226e051c897814320e600b4024913907a61c1404a404980663bac89b8147225e04f48638049020644fa02ad13700663bac09e90c7028641cc0778147225e01548a084ab05a246fa02ad1370df200b2024c02d0e0244da016c0331dd600b4863813d226d00b60198eeb226e050c0a39073225e0154024802c80ab0424899848f050a1b5a024c1092266018c89c9121223216740198eeb00ae44dc1d788091076132423693a2805b44dc0198eeb021244cc0319139224244642ce80ef00ae012489886a91f1600b41f7913b0aee067409492a902ca123c80783af100a201c937933126de015489f913d0e3204320cec1092266018c89c9121223216740198eeb00ae44dc0249131056a0a1416883af22822014404926f107621049b784c90da644fc23686850e321afa016c0331dd61aa47c580ef005a04a40ea8165033900b6084913300c644e489091190b3a00cc7758057009244c401682b5050a0b441d79141100a20249378841276a0e520eac033226e3bac024913102120f3c2ec802d00c644e4954848f047611b4238913f0e32143a084d13700663bac024913100c644e41df805f028641cc3548f8b07d200cc024806322720efc03a934500663bac89b814320e60124898802d091e08ec23680088093018c89c857b00663bac89b810907760f148998143028e01f4839912f01de1e0c024850d074a4464236847f0b3a075426091412722124c404883b099107560198eeb00ae017c03191390c7617140ea841d0836403c89e8b4901521d9439b81f51299075614392f082130e640198eeb226e050c9cc907280c7018c084419d819a403a084c0331dd616d470e81d511a644ba031c0331dd644dc2da8143028e41cc897804901de387403982cd0ee2499c973802703ca0a7a019c033007e44dc031907302721efa031c06300660f2489c913702121c1437d913f27264502084c033007e1b0c01983bd22660f2489c8591033a44dc8638109101220ec1ad4095a72644fa031c033077a44cc1e491390b22067489b912f027e1c440a290c720e6018c07788091076132423692ae8067025401983c317b900ce04a9133006644dc2cc859d228244649b3941a80670c5489980952262017c89b82611f1600cc1f48269218e09540844269a2620c5402f8f8b07d200cc04a913700c60956402926f098a0e4a031c19d062a017c1d483af083a106c031900f227a446412a92a284c300e43df8881226d0256898819d226e02547c587852266098413488091076132423684731c1641ca134c19d062a017c89b81090752431c20e8f9f201d098604a8f8b0f0a44cc01c859d22ea446204ad131033a0c5402f913700660fa404a900f00ca08ec239939d20e508ee13084c8812b0c5402f83e9011e06749cf8095047644cc1e182688477017420e823b0755025618a805f012a113c89983c32271098641b8392833b0c0418a819d225e0cdc863850d2232123c00082f104c244cc2cb83f522790c0619b90c7033a44bc18a848f00020ef48998285096909861808315091e000402f913104c23e2c178913307860fd4181913884c30c542478260866f44dc24a913307860ef49ff8315091e21920cec315091e000402f913705e244cc1e183bd07ea44e4898913d066e1c440a2858d033a41cc7c58015218e21a49ff42f1862a123c00082f1226d0c5689b83cb22720c5489781bf223205149c49072862b0f0489983cb062a2f741e0913306ba41cc01d91752232018c1e591390b220ebc404883b06b644da1aec3cb22720f0489983c7226244dc23993d30ffe20ec5ee831509910d6e264846d1c150d164218479099d0c5689b848f092a0c54142d137092612541429140862b3e4c8634303866e0672180c4bf226d0bc624a8d9f218d0a5e18f8338850f4b94226428585a2431a134c65d227109860bb8000847b10dc21a89e084774b94224404d809a009a11cd1070cae444211ac8bb0c96197490081b1236108be3a58b4a82bb107c20d815d258a1d9a0ffc34503fe47a424d91fc83ff12541f241dd9b3a363a0c7c45704a5058e28e887881c70fa41f78f3681b70f9c74f40b18e922792012c0db10860a1407184e50a2614a429589dd004a512c0c7816313d227ec4f889f306ba189c0ff89ed03ba20a444a87490e8e02c44fc41dd908614ac4fd89f30a52277421389ea831f115c6428499073219cc0bf818989ee0f5a0b1c0db1086038c29489dd02260984012944b01b6210c071852b050a09940c4818f03120d7c130802501b6210c071852913ba) (ReplayFast.packedGroup 6 0x25fc9818ed1275a005a073c7150ae90396251809d124e216c17980250c7a24041b2879b0526111c42781eb033601f407283450412207c77d928d057503968e0861b018b0014660409d908603140728d8d01ce128ca25809c81cf09fc0f5853308b21292072c939108606444c78843004a216c26b814b009e24e4184853300fa020442340c5804a128a05ec1b90ada158204ad17f24ad023e1a38bb080af0c749ca4043a0b61974827403d809e128a019c8430c760094019801f007a02740478532807b013c49c40339086009449d8005007a1714340868300860d1c703807d00ae207c45f84371e1e37b40d5886d104600ca02bc005004a00f4021834705f6135c2e28683108624ec03e881f117e07ac21b8363055603ec321897b00be16fc4b084b722f9010e01288430a66015a01ec03d00860314047c34706c2210c49d81eb01ca077c0b98953023d010e01e8843061a381c1a38532807b1cb4021808e800b115c2298005055a009401e809c811f0254421881f011e22fa04ec0431086207c45f879b011f01f4073878d10322c4a021c843131e24e422c80428103494486688271bc100f6156804f08a6115c012800500ae135c1a38e070102023c0b9803d013a077c4ae812303e50276421836500fa066c77d89310ee24f347868ed504123c6c24d88b0807b0ab422b8453000a009402780570102023c0b98365068e135c2e283c707824eac4bd8c97251a00f41128667013a14b49f5810f042d02765cf88b11b2e221c0b68e4d0af100f6961803d032a1c6c974854d0a923fbc3764081855a115c2298005004a015c26b85c5086218ec421809d225a18dc26e91b300fa007c27e8f1301d23b143c7880f103e22fc1f98f1103e60e3c040812f07a612ac78d409d868e381c421837300fa3a6c4bd8c9703363e8202bc8430087028404e884310b601f474d88270bd2052a002c0570086114c22b884304ca24ec421817902e614cc0f58347258e02f4002410d86c60c9a02bc45702f2114c22b810d00860d941328431033a0d1c1be81af0bb6068c0478265068e210c49d805724c623ec4bf84b7041d068e0d188be835f157433d41a3908618ec00f84fd0346205c63b881e8347210c3cb805700fa0744210419d88ae0312021c043021b115c0b9404388ae010c02bc1eb1085010e22984571086015c1b28265021a199c299838700860982086c05708a6115c42182651276199c06280e5868e0c9435d81df00860b02062c5331085015e30d845308ae210c218805711ee1f7c1ec800d11f2019629180ad0fca084a02bc27d108500ee2949444805305c4006c275029601f413e8179005211b400a800d06d209940fa91df15b22b942918009156e216417f84890d4200ec2ed860510e62b5c4458891112610dc3cf87d310261a9c157831907e100ee8ef846d0076229430c403b83be3b44713807f007a256c112402982f209f456d827d03ea14ac464401584fa0432006c27d02f2003422b81f4801b05e41328015275600ec3f38d97001a01fc9cd803f018a00a49468dbb06d6019402b81df117a0c2c072894703fe1a64124926280cb171441f892a805300ec00a800d2736046c9d58d9702e20994295816d063a0ca41b5822104d5003600a93ab0076365c3f3800d00ca01ac014830f02d6212c38b8869261a0dc20c2c1d5209505ae02a80d702d3236442884970926440202ac05502d2125c24d904682d320348014029802a01a40358065275600ec6cb87e704ca00a4181831507fe09740ef8249050e06140ce8113108900a601d87e7060a00a201dc01504ca14a41858169031e05ac135928d062a0c1411d85b92736019c2fa806b096600ec372923f0b4247d20b5c169061614a400a8265053e0c140b5807f02364e7401f83131b06068c394803a8347017c0d7919882d7019403381a300d61b920b4c05707fe077c1858529002a09943b2831f069e0c040b8836b0246389c2d7833902360f0c45d410392821c5c9d983d4802b0c2c12a801510aa088a014c6e70052410c06b91f6818b0c1418787e70dce00a433a403b860a0c3c01d801480ab412482c8495201500a613e832a802b05e421882550206021402a80150052031403880c302ca05a2062c3cf07424c0a014c84907320f3c03880850052031200ac43104aa01542828103010a099402b816b073202641e7834b07ae01c44828027081e118c00a94530b0e4d146cd820682d710c412a82f1020505a61db813a80ab0154081c265086214f412a80dd01be23440db8e9880ab05e407280df0862095446883010a0e0994791810302d60d2c02a830304d205c40b484ad24c5015606f830108623c8c081816b1e3a0f5c1a581d904aa0b3402a92b91e55040e13283ff050a040c262823a82d70ff421880df02d63c8c64a8255010a0764013858708d203dc2338ed70fce125c3ce8f2c83b310c49ac825482d702640b5826b00ae0c0c0ec403b81ae0cdc0bb803b20750cde06e803b1f710c562e2892b1d661c8c17d88ad0de90c06072830086070994135829f00ad0c062188265060200ec12a853d05e34cdc178403b81ae0374181857110a600ec7b081391ef205946d3430382ee4e6c03393a308c10c0606b80dd060240ec0bb8fb88603037c79142f190aa04ea166c085005300a406140e584fa0bfc072429f809e))))) (q (q (q (ReplayFast.packedGroup 6 0x940b88eb307120fdc7f78329063a0384035811b257a244c14444258e9e2bca1fbc0050b8a0e8c7598723257e4a340704079830e01e475143eb8e922d621a1c8f513a90b4e5a880af164d0a9695f83d2840b10dc33740db87d6036a0acc15904d629ec0cec20515fe05bc0ce8ad8840b05bc3a78ad882b305640b882a513b209ac2188aff15ce140c102834315ee194c3d387dd0e922bf426b8abb05a62b2a1a1caff004a098457a838f0c72086455d8acb0bb60d0c43e438f884a2bfa102cae715fe0094050819b0296081455382ab071e09841fb84258e922bf21fbcaf515fe009410c8abb0e8a002435080ff1ee10e3e57f874915fa031410c85c5193e4c4a152c9d906be09ac218827d009e10640cb819b0bb617bc5738afd031e2bdc0898653097e1b1c33887a50f4e127c57a880f0ef2135426582a50ece0fdc2dd83a7071e0f32135c23d15f6109411ec23d04d6275a212c9d908862b9a211c423047a109422189d8884b108c11e8afa88472bbc4eb843d0e9630d2088c2ad02d902ce0598c0302222daa210c2390ca2442220fc53301690eb64f089d70bc2279211fc23f158d0bfe856865f211d08fe07f8b08843f3c8449e8f32843724dc22241fb84ee27720afc0c7006a0d1c1b1828103be087c2cf889b0a5e4a3a01ac3ad018d00761498e41047e00741cc82fa803b00749498e41047e09a4149841502be0f241cd85891c0622c40638009006a0bfc38381af036d00d600480c706f607ec3908035097e1ff410741fb82e602d430590b882bf09a414983ab05260d1c0af81fb06c20df410d830083f739041348293082a22c40af82ff001200746d0812d060204ec063821b078605ac0fd415f803a4a4c720826905261054458823f0012057c05a89e10c1642cc32590c0882b0acc148415f803a1f1c720820f00fa0bb40898415122e12fc0af44158226026414983010aee086c70180c7082a00d49748ffe882b1ff4338893685ff230c17f88d688230f242de840f8bf20c0210bc113042d0ffe85e865f21250fee01292ca87e3512c20c80a087df009434043ed8192045c25c43e993c21d2c4f243e387c62b3a1f3c36709c10e1e1c3824281e7117c0794135826a04f485b43e584fa04121f1c115022229fa1eec74916950a8e309860f041a0a8a1e8c60713c10ede216866a875f09a41d5c41109ca0a421d4c2ad073f00940b843958c8227820e8caef0e9607421c9c3930e1e4e921c9cfdf0e1a3ee21c8c0ad01562ee20f6c1ed139509ae21e8aee844f117c1b240d58f72070406880d51d4a3a5c0da8e98832309ac11340178322005a073c0e7002d0e1e3a68016870b515400b4297852e005a0d2c1a5002d0e062888016831f063c00b43718b9a005a19cc339002d0dae24c801686cb506400b403b8076005a044c089002d0a7e14f801680ef01dc00b435d8a2a005a1adc587002d0086010801686a3154400b434f8fae005a1a5c487002d0d161a780168127024c00b431f863e005a118c231002d0cf69df8016866f0d4400b425384a6005a075c0eb002d0cae1c0801685b70b6c00b43258882005a191c425002d0c664648016862b209400b431387da005a181d44d002d0c069a9801685f7449c00b406180c2005a179c99b002d065e0cb801685e3480c00b42e3a3be005a166d30d002d0b069928016857749e400b42b38a52005a157c505002d0ab6295801682df05bc00b429388a2005a148c53b002d0a1e29c8016850b14dc00b427d8a12005a134c507002d09863b2801684ab005c283859f0959090e1c880168477424484b8493211908be035915e845b05ac0b4866113c108a639981cb0362437a04ac1df0129073e46d80168387070c0248229120d070e1fd81cf038508a60d881c91df5089e1eb804b1c390866002821884433b9c06b80dd20164ccc7c34109821216fa10bc115045e02ca107c99316de1d245b841e9822e07a2104c071253907d603d824501be07ca0f5c72112ca035406f81431fe1076e24887a483b30a4476a41d5a1ce197487541d18eb2304a0dcc6b3129230420dbc385044d06be08f9040835b0d1c35d837d004a03220d5c4bb20d1068e4568756833b013c3aa8afc8337181c573417b82f61aea0c8d1df009e239a0a7c0ab015a05245d64079826a3dfa01ec11302bd00366bb852b001a12ec07f874f0eb22c6c01e882f08fa13fc4cd8af2807b0cf417e87a10efe01e40a781c50565003601e8191009e0db4295800d01fe01e4417847d09fe1d641a78aee8323013c0c5c75913c105e670e863127e105ce25d84bf14b9055e49881ac8117022c29f41199952046431a414d8c02172a097c637236604aa091c3e31f05047e3a4822881cb039461a85e5172d043e95f938f05c503ee3ac8a7681e315242e1839e81d31a7c56340e78a5220d4457833881cb178c2f08b82813b2bbc62a85e71725022e04584f48103216400489252149018e03188cc80671bcc12184d0805b0c8c0a585e50871007e07f8a72802f05e4421817301ca08b40ab809d03b6129400f8447109e005c0a5885b0a6601f40c580810059005e42d834302a608b40ab8363013a0d1c0ef86bb024603ec4bd807d002e1a8442b814d0065005e04e81530c6a16fc07c81df068e249c42d82f306c649dc3e787d905a624242968fef01ce10fc2df801101e2) (ReplayFast.packedGroup 6 0x140778aef0e960a9a077c0ef06be275c0028aef086230d40568c81056b1ea43c9802a81df001407742a782de2d6214acaef0ea21d2c62442578e96095a13cc2791dba001424782b5052a0a9c76c84931dce092438b8ee30c8a3b7a153c005077e3b7c32286511dc613cc7704295822a0c8213cc1150526001424782b504f237cc190836d0dde092438b87151dc63b7c77280610b1a15ac2db886311421da43978ee120ee150c3764279800a04541498aef13c20e8c7718279182e1894311811512e637cc17c8c7f0dde3b5c38b87151dbe3b942b585b710c2218c15388a1052a11743b48503057d09e624782b51be6212c36881151dba12ec37782f71dae1c5c38a8edf1dca1d3c2c6856b0b6e218443392fd0a821a8c17785450d0a09e4376814b0bd6154c178860f1dc10e8e15a848f049237ca1cbc6e700c63b9a1c7c2690c8649fc060801907b6368a1c0c3810c9619748ee4381a39e19148e94371887a354a1acc70315c10d5e36d872281370d8c04d826281cb1854076836f1fad0276072809c8653229c95d431d84021d2c1ca43178772090a074c0e90d7a1f5456242b98a62187430f8aa6833b1b843d84159865209f415c8159097e0c720acc00506520cac1568171033a056413e831713b10ca615c874915fd06760ce8005057209a41798399082a0ab4194944b11620d5c3a48c4a86af1d243388b6486530ae43aa8ad8833b0ae416a819d098a12fc18e82af15e90c76002841515ed0b56002826905e60e0420a84e5057650dc166d39b26890676002819d063e0b34157826109060b541b24317800a10641f8819b1fa50b5615c86ef000a29ec57b815902261b1c882922527ce25049ab42cd800a067415c86ef14f62bd41c7867104a62bda15cc02115f90a861568344853f05bc096425f86520ae20f8cf3d03e23ca212bc9e50c0e2bca128c8cb258e028208fc11f08ed05960b8830b02ca2fba10dc11507b908662cd87f316d903fe10d80ff08760b5455041e19e42050c8f740e1a756243a062cab30ebe2a8a010c02103c2001418f817106d24ddc0628eb310660b4407040c58432001401081e102e20ab419e80c484331714002802103c205c415682f3067a0c7c9bb854907110786012830904323acc2bf8370839b0e7c19e41b5838e16520b6cff9207e051482a410386be1b7c32940e18b8a0014156816d11ca2132062c005063e171402782ad26ee0a440628ce10aaa1b6c3608832818b0b340c4403780ee49fc03a82ea8043008402789e5018a008401b40c580421714027800502e20db401283ef1396086430d89e513a627446b0847b0bb61e941ab888d04c221cc4ed403782de1d3c4ea4021809e0014070825f02060acc010860303c2028401b80c5048a01e406e860703e6009421288f4818b00141308008806f040c01080e1000a0acc12f860303c2028414b83b30b8a013c0da8037004a4e740e68f811fbe04e47b54037836a097c0028103052e0ef401080e10566180c0f080a104621b1424785c5009e1bbc10c80c5053e186c0fc87150ace160c1508fc71f2e3f7c7f3803708e2132441b8396836b097c0028103052e008407082b30c06078405083b304621b64130804f036a086406281f90b06095c024805f01ba00241284257800a013c070825f0206008411886d9052e0ecc159860303c206d4062861b0d8a095c150c19b062e148c1ac8747113a1eac96885d702de073212bc005052e0084159860303c202841d9939d038e24ca0dac0a1004a046c6c1939d039a06d4128cf5b1f2a04e47b941b5814206d40e68f5d1f4a04e47ba41cd91ea181c212410381c2097c150831d1096040c1d482f28347239442983d482070bcc15685c5000a0a84434804f1162086406281a308160614128825703ba040a0c2c8b507460ef40c286d501ae07320c2c0cf01ba06121d1c8b5077a238c34d80d108110c762e2800501c2097c150884b009e0c7414183a31d663bc443a875a863b17140028869009e0864062893b115a0aac30b81f90c86338434882cd0b7e0e7c14842a18b8a00144198723063a0fdc67083f5287a0a841d188ac87eb1714391804f116200141fd840b0746031421383f502d2053406e8233885a10bc1198fca885f124c352442d9f0e3f9424a8fd0884f22d41de816b82d605321fdc5c507f60c2a1fbc5c5009e00142aa862d03c20fbc33c938d05e60e7e1568170863b1714027800507ae0f3464d806b045e155433c81e127364e3417984e50575097e2e2800504be1f4409682ad05e60cf418e8833287a062218ec84b084e21a212fc5c5000a097c95f8cb684bf00142e28723063a0f5c12f8da6863b001441985c50e460984010943d265e097e0b7830a81c3171400280e104be0c741cf83d507460fda213c7d1025a0b34156829087ef1714002898501890e7e4198585000a0c7c02783bd007e090c16688b105220ab409680c702d60e7c0a6431d81c2171400283cd063a16a41f7830a863b1714002831c87470094185425f84be00142e286d9063b25e4012830b01c101e64a8807884bf1714002884b10d20c7415682f3067a082c12f83a4863b4d2400285c5063903862e280050e46038420a829126920ab418ec3ef02e103862e287231d660014157826907464afc070912d0b8a1c8c00282af04d20e8c95f85ad12f2)) (q (ReplayFast.packedGroup 6 0x4eac4878293079a251c8ba839b0fce00a41088885035d025e1418025009600a43f3408380720dec051407fa4c20aea033c46701cd01260da80028073020c024803f004e00e4149917500fe214c1cd825d00ce07e406587e7012e026c0a640cb84d2105204bc25d0fce025c04dc3e71a85025e11685948107012401f802700720a4c1b1808322ea01fc429839b098e0b1c033819309c212cc00081c70b2a1ba44ee408386c6012401f802700720a4c13493ab22ea01fc42983990736131c1638067032608544b684e1096605344ee866901a2102c490893280e30d8c1a3897a8093009c14983cd00730a4c1e48049007201c412e86990b4a0d9c37f407182ee0eba024c577060100e60fc825480531ccc01481cb037e448c3b1911e805300a411481b1235a12548d24029a2f6459c24a90d2804f00e41cd80270092026c041829300e2032c1de80d50526025c1de802881ab0a4c1a282b300ee4ecc4ff80d513c20dec077407180720ef401380490136020c14985b113fe01c4051c2a102e1026e2d183bb05760b041ed890d27050126013829300920eec1d74049804e00e41cd80990b62012204cc26901820f6c05140498042040401c83bd01060c444ff4039804e072415d40278f0a00e404d8099004e0a4c024828907ae0e6c20581f90cf1012601c809b0132009c14983d70736102c33e81f91262064201cc2930132020c013809b00720f5c1fe839b02fe0a3c0248269005201dc9c785b112621a5489a88ff04e605c2014c28f0052387201cc293077a00e40c4409b8f0a0264080802701060a4c134816f07ae05fc1a28415081650dc0228077032e457c0e0809b063901c61bd807082030a4c1f780250b52131c4bc4099804e0a4c13483c307760262072c2690182202c2e34099882a1d0a04bc0770689009e1498027012e168c20740978f0a009c14983d680e303bc0724027812e02641498269077a0e6c1dd83fd03a24e3c01381190d0e18440d98dce804f0ef404183bb04d20a4c04c809707360ff40e8938f12220e640138071076a03041c781e30d1e0e7c16389870191009e1de808308160eec13482930132025c1cd83fd03a24e3c4ff802722be0d1427182ad06b6070499a810083a30acc9b983b30c8610ca065c269018217e4a2e408381060a4c13485a3077615f406083db248e032c1a741c989ca0d12041c083052616241eb41af9a520d120b5c00507dd057e103820909c1040670e87b901ae0bd2014c02913c203be3dc8e1d0c6219844be40e588262782024c0e5288601240e481cb1e2503960728eed0092074c8a540e581ca3c940e38f0a81cb07143e240d380fa10dc79040cf897642aa061c00900c21014158860b00fa09fc0248ec5055208fc3ae8ac4817b02cc1cb40b987220b4a02fd0bf0449010e0e8808506f602f40368aef01de02e4050804304ae017c32586571fd1017e7ec863f1fad010e05c804300da021414581d113ae0284077816f017a0994577824700fa09ac07280c31166017c06791f3036246aa067c09d06be0dc2061c02d1e6d02e602181d1010a0a0426f81d102de07440428281008601b457780ef017102f602181d1010a01b457780ef0c2a1994140816f017309ac0af8383063a413a021c08500da2bbc0e880ef019e05bc1bd80b90086030c32b923123fe051409f80bd2175030e8f8921d028a04fc85680bd86a208e205cc1d1010a03bc067837b00da2bbc328865d017247cc90f8145027e42bc1a88420817301b40e8808502de010e30a8281008502164eb808500da074406180b9225a177405e40cf80da0a52061c1d101720d1c042816f00860d8c4bd404380da2bbc07780c701920c741c1804281730284036861515de03bc05c827b04ae0ada05ec34711dd02e60368aef0e962e2a042c9d700da2bbc077808500fa02e4787864b0cae3c5c3328f148173198c32c864d1e6e199479c408580da2bbc077827f00fa4e9a036c1d101de0094067808507de1a0c4eb807d00da22d40b7810101960fac0b583070826030c06985ab022644d40ec406d82de00941f780b9017a1a0c2ed80510826032c2c1870900d90406067802103a20094077816f16ae275c03e88b502d622c4089812f03b102160e8816f010a275a061c749187902162e085bb0c86033c0e8802501de24ec0d78085020201b2043c11316ba1e9c3cf850080db00941bf837306ee07ac42a806d0586021c06141eb83e6091406e8078820306bc9598dbb020106be0e88025004203bc067816b11621c8425f8af082d7009445a8261008207ac05f84c2819f00840e8802501de033c0b789d7045e17041e193ab063e05ac15382b304c212bc1ef80671b9a0b7c16e84eb05a221fc0d78af0854f03bc0e88025019e05bc4eb822f07864eac18f816b07920084458890f27da0bec70580bf15e2221c37883eb097e035c2c7416b848622c4487816a845f008417782a70c320afc0e880ef07de0bbc4eb80cf02de0084157826111620c7c0ac822f090a0bdc5ab80ad25d2015217bc1d102de0fac37c86f710d50bbe36282bf83a205bc07783ef0c360afc1f589d706be149c3a3889d0f56084c0ac42bf80422bc2153c021065e2bc2067c1d110a605bc6dd409f9ece3fd4067908e810b02146dd815f013d07460dc802103a107560ea86630cbe441a077c00503a2) (q (ReplayFast.packedGroup 6 0xfc00b860700d9005e00b803d002a0b8c0b785d703fa19c40c788b6807f00540b7803f007a008430c803d001e00540278e0b1b3a00fc0128005055624ec010836302b21c9c13e860d032e0d242f7818f03060414070830d0d1a1a2c175824f011601dc11983551eca027c20d8f6e809f00fc0078015004a00141558017127600f40108363116a0c1c29e83770c3209f40cb85ef031e060c08280b7049a0c3201fc01500c2005c0128159000a021421b8fdb0e023f4a00bc01502de0054012800f007a00840ac8005007e09f40cb806107e2005c155841526ae0e246e188dd086e2bc201fc159002a0094042843707b2003c1b1807d150a02b403288a30c360c9c303403d804200fc00a8005067a144c0b7800f004a056406e808507b202c421b803d150a02b4032835f0c36191c340867f107a052a01ec015004200fc058800504c222c40b78307097e1d24543807d007900fe00a8005004a003c0cb80610bde0aac099401580420c440b882ad063200843108005065618643988080801f013c156800506560394377833d001e503c2a482f302b202bc069928d041616ec5f78869065d003e02780e301ca1bbc1568005065619bc00a82f300da056404980d3225a4a34057836917de04443f392e9097e003c01f91cc815f0564069928d009e0ab417980e3000a0cac07286ef012619bc05c80af018900fe002836917de04443f3811d097e338401f86730045034e071804f055a001419580e50dde0bcc337806d060e0c4406940e581ca013c15680050655039601080e30e562b8a071c16f009d036e157845f1005013e02781708173001418783052071024e10281b8809f013c03f8093017200840ac874915622bc423a8a84812702e4027818f0042001413080c70402024c58484c5163902e6027818f004202c605889e2809f00940638159000a036c13e82e3009e512c1f880e30172005c23b8ab104da3d2205cc0c7116a01ec18380b90e7612fc01480ed1ea102e606381fb017212fc21b88de81c7036c13e83f128960b8c01280c713ba052c4eb80e3097e07b48178f5104ce15ba071c2e3009e052c13e83f128960094063801708ee287c1338f4881b7036c45881590042272c4f186c728c21d2451040db8042031c06d811f0125036e06d88b102b212fc23b80dd15622a145ae87a90ef62c4c02140dd87320b5206dc8b1018e047c04984bf09762c1a049c02502b2001481787212096037421b8f510086498416a83c90125028e79780db1d4e038c798405b8226086c2cd402f804200bc02d830906f6028c129807f04c2108c0048244814705bc1ea83d70042028c0f982450cc6278405981f503d64e1c0ec40a38012147c24092810e35016e0b88021014500be01783090042016c051c2ad0656034202dcc3f005f01ec01082ed00b6094c19582ad06160dec9fb8407005e27741aa80a301ca05245b540e583aa0bfc21e819c814727746018bff087a0bfa017c02f00d7044c08a8a7480b703bc45880e5005e028c0e6802100b612ec2119104805f0c7c010837b275607545cf80f3225a4e6c0bb928300d6058401740f393c24eac5cf80f302c20abc242836510a60612079d06720c203747ac40ef80420a5c11883b300fe4d9c21180ef06f6046c10a40ef80420342072c0211162085c0b780d18ab21d641ac405b80b61d6406840d582ca12ca068c74b1841032e1968546818704d412540bd825a3ff407b824281373ad475c81451d5502660798338812f12fc912405d80ba1f32024c4a7250100a68628b5c804f0074803903b026e3fda00ec461028a04fc7f640138fce01844584003814600a4013826901360a4c1e7857b02de000c0ac80210b76512c01281810132030420a84c7116219fc37180c70baa025c0de83470a5d000e03f8029004e0a4c1e7839d013615ec0e7834509d2007448685bd002622c4024829f0dda05a448c8009000604ec1bd8217029a198c0e281611d7d0126184836112320024360813b0e3e0b7c16b81c306f24bfc68f828a803b009c014809b0526073c1e7839d00fe0d14024848d003a018409081bd1a5101261e7857b0b8e2504701890300920dec2468919018501261738223009201f40f8864b0179026e014802705260f52041c60b015a145a024c9e113ba029c365864b222d00a61508028807317cc6c9804902f900a603f802901364eac4878039251a00840ac8293004e020c8b4809681371f9ca2588b0812f05a402a8477083a026c25f9216810700a4041816b02e1020e14983c9010500a603f80390526009c04b83cd128e0e6406593ab251a45d44878171019200a41c0827f04de06344ee8a1909761ce2065c07f2756243c01c8395012e009c149894722ea4a341e680d101960a34014c28b06f639044588589005103464f0826d155d032e2c4896c81371b1c23b409787920a4c13483ab24c20a4c208801d02e1020e01085bb0b82039203fc2b3068900e61498269082a0a846ce803880c70b9c915853503d100e601c829300c60f2403f83af0dd60c0203fc3c900720a040e4807e80c700e49d5890f01060a4c0138269079a251c8ba809701360a0402588bb000200a44ee88b10cd2159406585a705ce1c8c031843d0cba0674628911321ee1bf4886406380c6313c0598b6b015a402a065c2351619026e01380390106) (ReplayFast.packedGroup 6 0xf61b085c30e4a1c8c2c282d7021e0f4a00ac015022629f425d831d20a9005618e900880270acc1cf84d9002a2774334800f00ba019400984d306120d540048285007a018c9478dc306ad00f61598015001e2c32009c2850566005400988b109ca00f401f80451c8200242408871069d00f6142803d00ba003c15984d9002a19a4009839f055a497c3ba80a909e60f540708d9d05ce0dec1f64045801e0acc00a89dd1162138c01f8e410dd20114941803d073e01741b0800f0566136400a8669002615fc458834909d2139c1aa86bf2186425c346855706f61df2022c03f050a019400782b3002a2774271874125060d5485b80630df231a201fc285007a0e7c02e8361001e0acc00a89dd055a09ac01f832704a222dc46e403f801e0acc00a89dd055a031c064855704ee011201ec2b3002a004c9ab85ad09b219a42bf86890d7e51bc9f6800f022e0e7c02e836113ba0ab4271828507aa121401e936b034606242ab8277073209ac022403d80b60acc00a801309b219a42bf86890d7e4fb414293570b5a0f5401f84e3090a51bc0078117073e01741b089dd055a0dec02782e1007a4bac2ab827702d900fe1cf805d06c2003c159801511620d2426c866900260ab427484e709c603d416884a9007e4a0c39a4065802a0acc57b405d8566005402e8af680c710f430e90b080bb0acc00a805d09a600241aa82ad025a003c4ee83e3161a10f4142906680bb0acc1cf82ad03ae002a00ac00f002a0ab44e5807700ba0e7c00a89e102261d2c03193f7001202d40d5806480ef005403689e080bb00544f0805d00db1d444f1405d855a00544e5801513c201743a5806280bb0acc1cf86530f4e1de41af82ad016e08ac0858285002a144c03093f70d2e029405a806508b612ec416821d21563fdc24e86cf09fe0172032c39f27ee00544ed406393ca00561428014809319140b0401585660e7c156806300da01dc9fb8065002a0124184812d042e4412024c39f09b2138c8f7804906ba088c242940480930acc15690ab026e050488280e11e65005615982ad09c6012404180fd028a0d2c00a81e101c243ca00ac39f05660ab418487150e3204b400a4083873e012415980f1055a020c184812d20ce00bc28f84c10b7a49fc0b44083873e4fdc02482ad010a419c04180ad010102161cf835d280e088a024c39f27ee0ab427484e709ca136424b813f0272125410b8309213a47dc8f3851f0091020e159839f055a02dc1ae896681032a0c3a58a8680ef01b4040806d00ee00240418161019e2c12041c0ad056a194a040c00915ea2aec25d86ac80ef00241568a7d0976007c855406d84d6019421e806d04261e9c3cf8077160a2634561407785661394271928306d60e6428f82cc80cb018c57d82ad14f6194c3d3879f00ca2bd44c68aba80cb0e7c9fb874b15fd018e0318afb0ea22bf2031c2b3073e019403186c50dce045c2a78077010212fc18391ef06f60b3c26091cd234e06ec90e4081873e0ab42898b6f015a0d7c08181b70c8e04345d04077963201b425f811302ba040a036c2ad1505018e032839f055a018c135806d16de1b1c25f820f00c239048668991230101b610981130f4e1de403681030836128425f8b1880c70194156806300ee2dbc08980ad0e820acc156840080ef1b1c04b406380ca0ab403b8b6f00c6025a03bc10300db1b1c58c406585660ab421e861d00ca084c05681030f521b143bd8429074e05a405b891c80cb0ab43a88a8480c70ab43638a8480b70acc12d404f855a3672022c285209d00fe1be839e807b0acc031403784d60912012cebd201204f482a4017801e142a00ac02f0e45002e00582190ea2003c059400b802a04b4373837b21fa0c1c01280170526002c885402586f643f41838375004a0a040d681b7222d002e09680150dce0dec87e8307004a002c63483311815005e05088e71f0d002e32b864b0cba002c88b8dc322250056373812d002a442c876801701be088200bc6e7025a0054876910b001e2784330864f0cb6444c88b88970015005609686e721da00548898005221e197c3858b6f18d2122c081401587963b9c887814320de407c01f400f800a003c00a8025002e10ac00b807f002a0094007803d006e0d8c010816f03ba0c3412f403d807a002400a8025006e008414f8017289622c40b7800505e6139402d81a5009e07ac0fa82d5008a0762027c0210dce0054012829f002e512c458816f014e1b2c8768ee7007f071486d4037804200540b7803d02b200dc01f804f015a007c53e404f802a009401b804f007a005ca25861902de01f40a58275206a367478c404f802a00f400b944b0c3205bc0ac83410a2e020c00184eb010e22c201fc015006e00f400b944b0c320024074801502de009400290952166035c06f8ffb1b3a3b4201bc03d002a005ca258619000a4b6c004814b016a182c49488d6802f00540b7804f002e0084058804f002e00f40078015004a019405a8009004200fc0a583630e4e09f40cb8061069217ec2f78c290bb64d2c35f8051020a1a34345808b056600dc4ee823b02e63da40fb907c80cb013c00b800f002a0084058860d00420c3201fc00f002a008401f404f801e00541b18025014218dc0ef816f02f6043497392fb04b1005e00a816f001e00540108017007f1aec0bd830c802f)))) (q (q (ReplayFast.packedGroup 6 0x3d6402486cc805b004c00e88b1004a00141e08d9d068a44b4184812d00420154119831d007a0a040384025802600141a2802104d60074184833d065605bc00488b1025a00dc0178717078605a200ec013007e00b40128005003a00241a28021061205bc01880e7106a019c27684ef01f216fc05085c90966061c38a8061007900c6009800506ee0dec0b7803f004a0d8c00e834500420c2401893eb008212cc12180bd265e08dc277825d25fe497448680328083004c018800506ee0dec0b7803f005a00941b1801d00120d1401083090e2a1c5c270806107a621544658e8900be00f40c34031802600141bb837b02de00fc016802506c60074004834500420c241d983b10062010438a84e100c236ec465804307d202543038186806321541c5928904ba00c497f862e8083004c00283b306ee0dec0b7803f004a0d8c00e8009068a0084184803702be1dbc25883bf07720ccc27684ef01f225bc38d85bf03ca4334050804c807f00941b1800500420c240b7837b1b4e36740ee88c503ce138412e93fb096500b60098025003a00241a28021016a02fc0b0827f005a00ee0098005068a44b4184816f06f6369c0388607126500b60098005003a0d140108161016a09fc03e80bf004a0024184816f06f624ec0f988550716233c3038e9a804b05bc00e800506120bb401281ed01fe01f40a7843a804b031c0028021019200740048309004a369c15c80279d7a41540a18ff8804b0084064801d00120ae4011d00920aa04e47fc401d8026001419e801d267a0e1438a83b906250076009845f067a0abc002835d10de089c38a8316800b004c00e833d000a009c0118025053e03241ae8227078e00fa012c013004e00740b780c7067a00149fb802d070a03241e0831d05720092016c01d27ee22c4009801d067a001401380c902de031c9fb8023063a085c15c9008804f008c01388550d7600749fb802c804f1aec00e93f7004e00b60098345067a0014050802c804f004c00e8023053e1aec1b1833d000a05bc9fb834506ba028418182270d6a0f1c1e2804b12be079c02e826525e90076009801d0e4a0d14011802727461e0c80c939d07a620d44ff4027802600743918725068a008c013813b02de4cbca1e8044804f010401d8021004605bc6d38dab063a009a020c03b003a1c8c392838d0b0a0104022c2a502750106009854902de0d1435d80a1007600840118d831b3a010c020825f04ca016c1f4404186c64974131403b8026007495e87230e4a0d1401080230e4e065c0b783490d6200ec9d5912d10da19546cc80410c26174419d8013068a007439192bd004605bc39286b100764eac896819710da19546cc804100424ad414585ec8083004c1a4827d0e4e0b6c36c846b066a23c201dc13b257e4cbc019c3a507a5007600980230b8616f4321801d008205bc14f932f00660efc14393eb121a00ec0cb80610692173c8be85d10e2623fc121812912de01cc1ba81c2807700ec011801d008205bc42a802107d2011418e807d0135011600983450076008c00e804300420fa414f8033077e4fac0b78855071616f42e183630d76158c97a826500b500ce0098345004200ec011801d008209ac1958033043d01060b78da6803b004c01d8345004205bc09d83cb078644b41958297008a1aec6d5801c8077004c1a2802106ba4e8c9ce826b00760efc111403b80260d740b7803b068a101c9d1939d00420fa42de802326ca010404c80471b7601f4009816f068a008420b831d0d7600f44c08e95027e3a8a01dc013068a101c1ae93a3273a00841f4816f0082008c458821700763a5476e803d09761aec5548b0504e2015a01dc407004200ce03e83e88047004c01186dd0e46013c00785c30e3e05bc1b0834506ba018c19e8253063e00ec13583bb0d82488c2d9925f0086055c12883b70065018e00980230dba1c8c027835d07960d142de85c30e3e0efc18a93eb024e190c12184ef0d820b6c0cb93390e0e0d246c6832909b61cfc39683c5091e1bbc1b6834d1236132457a8839114218743b4404f89660efc118402386c205bc011889f0006018c007804e80c705bc01186372736137409d404f802605bc011804f011e1aec1328057027636ac00e832b05b60f2c1ab401d916202041f48113003a02ac557874b1565007600e900680af101ca0388b100860204089852107d201f476e84bb00ae2abc135856880af110c4c1874b0e39013e0b78023009e101c016c615007a00b4091404f802605bc011813b00f601140cb806106564fdc6c686b1267210c413283cb07821c8c362804f01da0d7c02b8d530335015e4ee882d13b5013e02b835502c21b34322804e80af3d847ac813f1ed1013e7f18f85092a3f3a022c8b10c2a00f443d836f02263dfc7ac81451ef100f6021825707a1008e0098361045612a405b8021068a04bc01180e1007a011435d8193009e09941bc805700ba065c30985d12672098a02ec6150086016c4f083ad04ae3e6202dc6150c0e21ec1b787950139015e0cf81a1048204ac321815505b1013e009804500460a1c1a2812f004202dc1b08bb1272e032c04683e100ae13d40cf873c808b008425480e1019200fe15c870680470384009832b067a0d14010822b034e008c03a854324fd008e009832b025e08ac01e83a50086008c01981470145) (ReplayFast.packedGroup 6 0x3849d5886d173e008c183840d03f60dec25f80388053003c0008019801a4d2c0144001803a00ac070800d000600b4007801d0056002c1b0854b0c324d2c13e8727032e0d2400485db0afe030414c82e505d60dec961917500d202040d4805102120064127807b01260fe400080330702107c470402d80060074015802d00260f2c1e08a7f000a000c00e800f060e07fc1bd85fd009d00b600e80e0805700ac18a83c104c100ae0068619001a003c0cb82530afe0f04121868b0d7d00a600686190a960d241f2402580c202ca005c00b0006001400686c70d9100760b7800e8037117c157801b06460b24161808a80370b2c162808a801f0014007875100b5005e1838980801f1d540024003800a003c0018043002e02e484180770a4a019c04d80570e92026402a80210161000e0029083001e0c1c00b80910e921e9c02a879f00c2001403380030d5e01940578e44802f00143a88028801f1d44002400d8dde00160028afd001a05bc0028a85001e01dc05287a90f26005c002804c802f0124015400d806200160068037000a2b5c006800500b600dc007801b001a007401680050686005c012402d87b2001417887ed0d2e21640048adb097613fc6a48162804b001455b401d801a001456c400d8eb200a401b80470eb2003200bc0850295003600281710036017c01b800d016202840a58017180e176c1a980a6802f02c402f82fd001202bc016400d8036017c00782f10fda1a5c0068064801f00dc00787590052005c00287e70076003c00e8025066e1d6417e80090142010c05780b1005b3da465f80b10296148c1a9808300ca1fc43fa84ff101e24d423780ac804b1d6402f401d802e00143f3801d0075003e0078017000a016a007c0170076001400785db004a2b5c2f2814a801f005c002800f0c3a2b6200ec0250bee0b6c618802d121a0ec436c80d512bd003e00b803b000a1f9c393827d001e005c002801d16fa005c0028c0d00e602145ef400f804a17dc16d802d013e0164277800e803b005c00287e7007a13bc2328467007e003e0b88017000a1f9c01d82db07620cdc01285f7121a1b64259810705e20494441816710b20074007804507fd00fe00b803b016a00143f383370012216405083431ede3db403a9338807b005c01d80050fce0cdc04a809d00b200fc16d872704fa00140a9805d0012216405080b1007a3dba02cc3b100b102560028ad68077005c00dc0050129005e00d8017009a00ec047c16f016500ee02580670e960d7c01d8c56802f005c00dc01b0061011e3ac8042806302fc571401b809a006c03f8b0e8037065c030857f02de0d24393827d016a2c3c00d80210142239c047933900e2156c2e7803100de017422f86be8063079c2ad836304c605d4174837b006219147f18cf31f7e02ec09f82bd1f0900c67ef8ceb1f7602ec09f82bd1f01006e0b78477018e02ac022801b0142239c7aa401b808a02ac0b78477018e415400d8147207e0dec0189032803705bc0638477008a02ac691819700c215fc1a48ab11d7a011c8198375041a006c05e86be817f1d64026401d85e23e3c14e400f801e0072009c013067902f600980da80770dc401d40b9801e08f205ac013065502ce007820e8113004c0444031806200ea045c0130115014e029803a8163181c01d40af801e0582056c3f3007502ae00781b68153003c28d40a7840600ea052c1ef007500ae015803a814724ec01d409f802623ca04ec5f10075026e3fd803a8133228c01d4097801e0e5204ac00f01a1024e0078cfe8123084c01d408f801e04c202cc01300b102369de803a810f35fc01d4085833200ea041c33f007502060078b8680fb004c9b8407b80264b5203bc0ad007501d6007925c80e7024401d4071801e184a036c0cd007501ae06c803a80cf01f401d4065801e2c12031c00f16d5017e0078ac280bb004c27a405b801e2b8202bc00f155d01560078b1a809f003c541404d801e2c62025c27f0075012621e803a808f09c401d4045801e0322021c00f15dd01060098290807f003c00280fb150500ee01d89d5001e2784002806c807b003c2e9862e8077003c0c5403780260d1200cc367003100ce0078990803709f400d400b800a002a018c00f122d00be13e831a805b09f4680402982b22bea012c27d0ae500867208324803b15fc15140198d12093200ac15b062d0046181831307420ee43618098800b05bc010801127ee0fa4010801127ee020403e8013000a0d1400893f70612008400e812d09a6010c176826b00d600542818521004a006457d8acb0ff609fc13c8aa7280e00ea00cc52102a21ed41ec80ad03de076c014401595fe2c6c4548ad480230014004801d061204b4010801506f607cc00888b1003202cc13f86ca80330014004837b03e600841f4827f0012058403e8ebe8023004c012800500120074184812d068a0054143837306ee0dec0108727032e018435886ab0bb61c64028802d002200649598195287a4a6c1e985a9106a09740bc829b018500b60098f8f08d6022a00ac013003a00141a2830927560054393827d032e01841a486ab0bb60dcc7c7846b00a2022a00ac02f005a001400e88b11b3a0c24096802104920ae400a402f802600140169367003a22c401283c1079636741a2912d00120c240968021058e092410b803d1f0a)) (q (ReplayFast.packedGroup 4 0x1aec14980c7005e006401284bf00220072017c00d0006003c4108197011d00b60098016803f005c157800f003e0dec020802b800a000c007816f060e00ac14980a101da3ee2015c003000a002425f801d0526089c05080ed078a0e4a00fc003000a0034007816f002e0abc004801f06ee010414980a3014203b401484bf003a0c0c35c801a8053000400b800900f2028c0438ce9003602da00fc00d0006003c1b08593011d005e007816f000a000c53e84c5002e019c00480011d95005e001801e8013003c0b78009095200dc26e8067000a003c00b837b004212fc00e4021800600040078ea3010e00d4076401d800600143a88062802f0014000800f002e0c1c35d8f23018e12fc0fd8eb4802303ac04740098006003400780110012147c03f84dd00421b0c6dd801d004b0014000800f01460dec1838d09192601b466a4021800a0984000800f070a0efc010926900470c1c029402180060034007801d81d602ca008c00904c2147c9438385064616b4006800926ea0042005c16f001500660028001018e006200bc003000a000401b80ed002d0066183808c80030034001801d001e00940108001001e02f400c4021801a0004349800d000600140148001001e1a2400e8197069200bc35b946f26ae4fb401b85530b5a01c401080a9018e) (q (ReplayFast.packedGroup 3 0x222000c0170012002c113802d0002003c00183c50025000e00b800b08be0024113802d050e000c002807d07720e1a002c00f002e002c22f802d00224b1c015837b01ce0972001c003000a003c0b780090002011405480270ea2025a009c0230009002e008800b001d0046007801f068e005c1b0800902de00441bd80130526028c00c801b05860b440978d1f062a0c0c22f82270762005200dc003001e0044004816f06f600040f9804b009d0066002800f00220dec00b80130526028c0b7801f068e002400086290036007425f8029010e008405b806b03e50046002800d0006003c0b7801f068e005c1b0802d06fa) (ReplayFast.packedGroup 1 0x3c004801102de00b400b800b044e000c000840307720e2c1c24003801a002c00b800f02de004442a80c7256636ec191806f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34439 : (runProg 6 (evenMask 217) (s34439,get4 s34439 0) p34439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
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
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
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
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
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
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 10] [12] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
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
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [12] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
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
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h14 h20 h63 h64 h72 h76 h78 h80 h84 h90 h100 h103 h108 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34439 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7057,(R u1 Z4 1)⟩,⟨Z1117,(R Z4804 u72 72),Z7719,Z1117⟩,⟨Z1962,Z5693,Z1962,Z1962⟩,⟨Z2774,Z6484,Z2774,Z2774⟩⟩,⟨⟨Z194,Z3855,Z7210,Z194⟩,⟨Z1229,(R (R Z5068 u14 14) u78 78),Z1229,Z1229⟩,⟨Z2182,Z5966,Z2182,Z2182⟩,⟨(R Z2891 u128 128),Z6674,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R (R Z4176 u14 14) u78 78),Z7362,(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨(R u20 Z1428 20),(R (R Z5172 u14 14) u78 78),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u45 Z2335 45),Z6118,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3064 64),Z6810,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4595,(R Z7550 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5460,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2554 113),Z6284,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3372,Z6926,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3689,Z7092,(R u65 Z29 65)⟩,⟨Z1142,(R Z4824 u72 72),(R Z7799 u108 108),Z1142⟩,⟨Z1989,Z5736,Z1989,Z1989⟩,⟨Z2797,Z6521,Z2797,Z2797⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3889,Z7243,(R (R Z297 u72 72) u78 78)⟩,⟨Z1321,(R (R (R Z5102 u14 14) u78 78) u90 90),Z1321,Z1321⟩,⟨Z2213,Z6000,Z2213,Z2213⟩,⟨Z2965,Z6723,Z2965,Z2965⟩⟩,⟨⟨Z555,Z4316,Z7493,Z555⟩,⟨(R u93 Z1486 93),Z5216,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2395 45),Z6152,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3102 u108 108),Z6831,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z980,(R Z4640 u103 103),Z7584,Z980⟩,⟨(R u100 Z1753 100),Z5503,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2603 113),(R Z6374 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3439,Z6959,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,Z7125,(R u65 Z66 65)⟩,⟨Z1175,(R (R Z4868 u72 72) u103 103),Z7840,Z1175⟩,⟨Z2045,Z5808,Z2045,Z2045⟩,⟨Z2843,(R Z6574 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R Z347 u72 72),(R Z4034 u72 72),Z7287,(R Z347 u72 72)⟩,⟨Z1388,(R (R (R Z5122 u14 14) u78 78) u90 90),Z1388,Z1388⟩,⟨Z2254,Z6034,Z2254,Z2254⟩,⟨(R Z2997 u90 90),Z6750,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u12 Z579 12),Z4396,Z7510,(R u12 Z579 12)⟩,⟨(R u29 Z1505 29),(R Z5250 u103 103),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2492 49),Z6196,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u64 (R u63 Z3216 63) 64),Z6876,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u20 Z999 20),Z4702,Z7640,(R u20 Z999 20)⟩,⟨(R u100 Z1851 100),(R Z5560 u103 103),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u100 Z2666 100),Z6412,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3531,Z6989,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3794,Z7176,(R u1 Z103 1)⟩,⟨Z1199,(R Z4890 u72 72),Z1199,Z1199⟩,⟨(R u109 Z2115 109),Z5848,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2859,Z6624,Z2859,Z2859⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4147 u14 14) u78 78),Z7330,(R Z374 u16 16)⟩,⟨Z1407,(R (R Z5144 u14 14) u78 78),Z1407,Z1407⟩,⟨(R u109 Z2317 109),Z6070,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3045,Z6774,Z3045,Z3045⟩⟩,⟨⟨(R Z748 u16 16),Z4492,Z7529,(R Z748 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5288 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),Z6246,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3278 64),Z6906,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z4764 u14 14) u72 72) u78 78),Z7689,(R u93 Z1076 93)⟩,⟨(R Z1920 u103 103),(R Z5601 u90 90),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,Z6452,Z2748,Z2748⟩,⟨Z3578,(R Z7017 u108 108),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7064,(R u1 Z12 1)⟩,⟨Z1122,(R Z4808 u72 72),(R Z7741 u108 108),Z1122⟩,⟨Z1968,Z5699,Z1968,Z1968⟩,⟨Z2778,Z6496,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z233 65),Z3868,Z7216,(R u65 Z233 65)⟩,⟨(R (R Z1248 u72 72) u84 84),(R (R Z5088 u14 14) u78 78),(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R Z2186 u108 108),Z5977,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u113 Z2921 113),Z6684,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R (R Z4182 u14 14) u78 78),Z7372,(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨Z1446,(R (R Z5176 u14 14) u78 78),Z1446,Z1446⟩,⟨(R u109 Z2358 109),Z6126,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3068,Z6815,Z3068,Z3068⟩⟩,⟨⟨Z883,Z4606,Z7567,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2558 113),Z6350,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3384,Z6946,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3707,Z7101,Z35⟩,⟨Z1146,(R (R Z4835 u72 72) u90 90),Z7804,Z1146⟩,⟨Z2000,Z5745,Z2000,Z2000⟩,⟨Z2810,Z6536,Z2810,Z2810⟩⟩,⟨⟨Z303,(R Z3990 u72 72),Z7257,Z303⟩,⟨Z1327,(R (R Z5108 u14 14) u78 78),Z1327,Z1327⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨Z2972,Z6727,Z2972,Z2972⟩⟩,⟨⟨(R Z559 u76 76),Z4334,Z7497,(R Z559 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5227 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2409 109),Z6162,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6835,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z985 u84 84),Z4659,Z7606,(R Z985 u84 84)⟩,⟨(R Z1786 u36 36),(R Z5516 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2613 113),Z6384,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,Z6973,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3756,Z7143,(R u65 Z70 65)⟩,⟨Z1183,(R Z4872 u72 72),Z1183,Z1183⟩,⟨(R Z2052 u36 36),Z5814,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2847,Z6582,Z2847,Z2847⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4042 u72 72),Z7309,(R (R Z351 u72 72) u103 103)⟩,⟨Z1392,(R (R Z5129 u14 14) u78 78),Z1392,Z1392⟩,⟨(R Z2263 u36 36),Z6048,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u63 Z3006 63),Z6756,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4416,(R Z7515 u108 108),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1530 93),Z5255,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),(R Z6205 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z6889,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u20 Z1003 20),Z4724,(R Z7653 u108 108),(R u20 Z1003 20)⟩,⟨(R u100 Z1860 100),(R Z5564 u103 103),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2681,(R Z6422 u108 108),Z2681,Z2681⟩,⟨Z3540,Z7001,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R Z7181 u108 108),(R u65 Z117 65)⟩,⟨Z1204,(R Z4898 u72 72),Z1204,Z1204⟩,⟨(R u109 Z2128 109),Z5857,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2870,(R Z6636 u108 108),Z2870,Z2870⟩⟩,⟨⟨(R Z379 u16 16),(R (R (R Z4158 u14 14) u78 78) u103 103),(R Z7336 u108 108),(R Z379 u16 16)⟩,⟨Z1411,(R (R Z5158 u14 14) u78 78),Z1411,Z1411⟩,⟨(R u109 Z2321 109),(R Z6076 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3049,Z6793,Z3049,Z3049⟩⟩,⟨⟨(R u80 Z758 80),Z4506,Z7534,(R u80 Z758 80)⟩,⟨(R u93 Z1591 93),Z5296,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),Z6256,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u64 Z3290 64),(R Z6910 u108 108),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4770 u72 72),(R Z7698 u108 108),(R u93 Z1088 93)⟩,⟨Z1937,(R (R Z5626 u90 90) u103 103),Z1937,Z1937⟩,⟨Z2755,Z6460,Z2755,Z2755⟩,⟨Z3594,Z7027,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,Z7084,(R u65 Z21 65)⟩,⟨Z1132,(R Z4814 u72 72),Z7774,Z1132⟩,⟨Z1972,Z5722,Z1972,Z1972⟩,⟨Z2782,(R Z6506 u108 108),Z2782,Z2782⟩⟩,⟨⟨Z263,Z3876,(R Z7231 u108 108),Z263⟩,⟨Z1254,(R (R Z5093 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2191,Z5984,Z2191,Z2191⟩,⟨(R u113 Z2934 113),Z6713,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u12 Z518 12),Z4196,Z7383,(R u12 Z518 12)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u90 90),(R (R Z5181 u14 14) u78 78),(R (R (R Z1465 u76 76) u84 84) u90 90),(R (R (R Z1465 u76 76) u84 84) u90 90)⟩,⟨(R Z2381 u78 78),Z6136,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3072,(R Z6822 u108 108),Z3072,Z3072⟩⟩,⟨⟨(R (R Z931 u84 84) u90 90),Z4611,Z7573,(R (R Z931 u84 84) u90 90)⟩,⟨(R Z1733 u36 36),(R Z5483 u103 103),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2578 49),Z6356,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3394,Z6950,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z7112,(R u1 Z41 1)⟩,⟨Z1154,(R Z4846 u72 72),(R Z7818 u108 108),Z1154⟩,⟨Z2030,(R Z5791 u103 103),Z2030,Z2030⟩,⟨(R Z2835 u127 127),Z6546,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z320,(R Z4006 u72 72),Z7268,Z320⟩,⟨Z1331,(R (R Z5112 u14 14) u78 78),Z1331,Z1331⟩,⟨(R Z2238 u108 108),Z6016,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2983,Z6735,Z2983,Z2983⟩⟩,⟨⟨(R Z563 u76 76),Z4348,Z7502,(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z5231,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2441 64),Z6178,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3176,Z6843,Z3176,Z3176⟩⟩,⟨⟨(R u20 Z991 20),Z4666,Z7619,(R u20 Z991 20)⟩,⟨(R u100 Z1799 100),Z5527,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2617 113),Z6394,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3501,Z6977,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,Z7150,(R u1 Z89 1)⟩,⟨Z1190,(R (R Z4877 u72 72) u103 103),Z1190,Z1190⟩,⟨(R u100 Z2067 100),(R Z5825 u103 103),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u64 Z2851 64),Z6592,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z357,(R (R Z4130 u14 14) u78 78),(R Z7313 u108 108),Z357⟩,⟨Z1396,(R (R Z5133 u14 14) u78 78),Z1396,Z1396⟩,⟨(R u45 Z2302 45),Z6054,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u63 Z3018 63),Z6761,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4438 u90 90) u103 103),Z7519,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),(R Z5277 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2510 113),Z6212,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R Z6894 u108 108),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨(R u20 Z1007 20),(R (R (R (R Z4755 u14 14) u72 72) u78 78) u90 90),Z7662,(R u20 Z1007 20)⟩,⟨(R u100 Z1867 100),Z5577,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2714 113),Z6430,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3564,Z7007,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7202,(R u65 Z127 65)⟩,⟨Z1211,(R (R Z5059 u14 14) u78 78),Z1211,Z1211⟩,⟨Z2150,Z5922,Z2150,Z2150⟩,⟨Z2878,(R Z6646 u108 108),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4164 u14 14) u78 78),Z7344,(R u65 Z440 65)⟩,⟨(R u20 Z1415 20),(R (R Z5162 u14 14) u78 78),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u109 Z2325 109),Z6084,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3053 64),Z6798,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80),Z4534,Z7540,(R u80 (R (R (R Z824 u72 72) u76 76) u78 78) 80)⟩,⟨(R Z1627 u16 16),Z5308,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2528 49),(R Z6268 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z6914,Z3320,Z3320⟩⟩,⟨⟨Z1099,(R (R Z4776 u72 72) u103 103),Z7706,Z1099⟩,⟨Z1945,(R Z5644 u90 90),Z1945,Z1945⟩,⟨Z2763,(R Z6468 u108 108),Z2763,Z2763⟩,⟨Z3615,Z7041,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R Z7088 u108 108),(R u65 Z25 65)⟩,⟨Z1136,(R Z4819 u72 72),Z7785,Z1136⟩,⟨Z1976,(R Z5730 u103 103),Z1976,Z1976⟩,⟨Z2786,Z6514,Z2786,Z2786⟩⟩,⟨⟨Z292,Z3883,Z7238,Z292⟩,⟨(R u93 Z1293 93),(R (R Z5097 u14 14) u78 78),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2203,Z5992,Z2203,Z2203⟩,⟨Z2947,Z6718,Z2947,Z2947⟩⟩,⟨⟨Z531,Z4234,Z7489,Z531⟩,⟨(R u29 Z1478 29),(R (R Z5187 u14 14) u78 78),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R Z6144 u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3093,Z6826,Z3093,Z3093⟩⟩,⟨⟨Z936,(R Z4623 u103 103),Z7580,Z936⟩,⟨(R u100 Z1749 100),Z5490,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u49 Z2589 49),Z6366,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3427,Z6954,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3727,Z7120,(R u65 Z62 65)⟩,⟨Z1167,(R Z4852 u72 72),(R Z7825 u108 108),Z1167⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R (R Z2839 u103 103) u127 127),Z6556,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z324,(R Z4016 u72 72),(R Z7275 u108 108),Z324⟩,⟨Z1380,(R (R (R Z5118 u14 14) u78 78) u90 90),Z1380,Z1380⟩,⟨Z2245,Z6024,Z2245,Z2245⟩,⟨Z2993,(R Z6741 u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u12 Z569 12),Z4362,Z7506,(R u12 Z569 12)⟩,⟨(R u93 Z1498 93),(R Z5242 u90 90),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2476 80),Z6189,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R Z3206 u128 128),Z6859,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u20 Z995 20),Z4686,(R Z7636 u108 108),(R u20 Z995 20)⟩,⟨(R u100 Z1845 100),(R Z5551 u103 103),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2659,Z6405,Z2659,Z2659⟩,⟨Z3510,(R Z6985 u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3765,(R Z7156 u108 108),(R u1 Z99 1)⟩,⟨Z1195,(R (R Z4881 u72 72) u103 103),Z1195,Z1195⟩,⟨(R (R Z2080 u72 72) u103 103),Z5839,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u64 Z2855 64),Z6610,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z365,(R (R (R Z4138 u14 14) u78 78) u90 90),Z7317,Z365⟩,⟨Z1403,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z6062,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3033,Z6770,Z3033,Z3033⟩⟩,⟨⟨Z724,(R Z4454 u90 90),(R Z7524 u108 108),Z724⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5283,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2514 113),Z6224,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 (R u63 Z3273 63) 64),Z6901,(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨(R u20 Z1015 20),(R (R (R (R Z4760 u14 14) u72 72) u78 78) u103 103),(R Z7671 u108 108),(R u20 Z1015 20)⟩,⟨(R u45 Z1873 45),(R Z5587 u90 90),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2731,Z6440,Z2731,Z2731⟩,⟨Z3572,Z7012,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z139,Z3847,Z7206,Z139⟩,⟨Z1215,(R (R Z5064 u14 14) u78 78),Z1215,Z1215⟩,⟨Z2157,Z5960,Z2157,Z2157⟩,⟨(R Z2887 u128 128),Z6658,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4171 u14 14) u78 78),Z7348,(R u65 Z452 65)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R (R Z5167 u14 14) u78 78) u103 103),(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u45 Z2330 45),Z6106,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3058 64),Z6803,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),Z4546,Z7544,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1646 80),Z5425,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2550 113),Z6276,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3333,Z6921,Z3333,Z3333⟩⟩,⟨⟨Z1108,(R Z4781 u72 72),(R Z7712 u108 108),Z1108⟩,⟨Z1953,Z5660,Z1953,Z1953⟩,⟨Z2770,Z6476,Z2770,Z2770⟩,⟨Z3632,Z7049,Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7059,(R u1 Z5 1)⟩,⟨Z1118,(R (R Z4805 u72 72) u103 103),Z7725,Z1118⟩,⟨Z1963,Z5694,Z1963,Z1963⟩,⟨Z2775,Z6486,Z2775,Z2775⟩⟩,⟨⟨(R u1 Z195 1),Z3856,Z7211,(R u1 Z195 1)⟩,⟨Z1231,(R (R Z5069 u14 14) u78 78),Z1231,Z1231⟩,⟨(R Z2183 u108 108),Z5968,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2892 u128 128),Z6676,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4178 u14 14) u78 78),Z7364,(R (R Z507 u76 76) u78 78)⟩,⟨(R u12 Z1429 12),(R (R Z5173 u14 14) u78 78),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2337 45),Z6120,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3065 64),(R Z6811 u108 108),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4599,Z7553,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5473 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2555 113),Z6286,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3373,Z6927,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3690,Z7093,(R u65 Z30 65)⟩,⟨Z1143,(R (R (R Z4830 u72 72) u90 90) u103 103),(R Z7800 u108 108),Z1143⟩,⟨Z1996,Z5739,Z1996,Z1996⟩,⟨(R u63 Z2801 63),Z6524,(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z3978 u14 14) u72 72) u78 78),Z7244,(R Z298 u78 78)⟩,⟨Z1322,(R (R Z5104 u14 14) u78 78),Z1322,Z1322⟩,⟨Z2214,(R Z6002 u108 108),Z2214,Z2214⟩,⟨Z2967,(R Z6724 u108 108),Z2967,Z2967⟩⟩,⟨⟨Z556,(R Z4318 u90 90),(R Z7494 u108 108),Z556⟩,⟨(R u93 Z1487 93),Z5218,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6154,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,⟨(R (R Z3103 u108 108) u128 128),(R Z6832 u108 108),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z981,(R Z4644 u103 103),Z7585,Z981⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u113 Z2604 113),Z6378,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z6963,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,Z7126,(R u65 Z67 65)⟩,⟨Z1179,(R Z4869 u72 72),Z7844,Z1179⟩,⟨Z2046,Z5809,Z2046,Z2046⟩,⟨Z2844,(R Z6576 u108 108),Z2844,Z2844⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4035 u72 72),Z7288,(R (R Z348 u72 72) u103 103)⟩,⟨Z1389,(R (R (R Z5123 u14 14) u78 78) u90 90),Z1389,Z1389⟩,⟨(R u12 Z2255 12),Z6036,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z2998 u90 90),Z6751,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨(R u12 Z580 12),Z4402,Z7512,(R u12 Z580 12)⟩,⟨(R u29 Z1507 29),Z5251,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2498 49),Z6198,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u63 Z3228 63),Z6885,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u20 Z1000 20),Z4710,Z7641,(R u20 Z1000 20)⟩,⟨(R u100 Z1854 100),(R Z5561 u103 103),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2668 100),Z6414,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3533,Z6990,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3795,Z7177,(R u1 Z104 1)⟩,⟨Z1200,(R Z4894 u72 72),Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z5850,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2860 64),(R Z6630 u108 108),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4154 u14 14) u78 78),Z7332,(R Z375 u16 16)⟩,⟨Z1408,(R (R Z5145 u14 14) u78 78),Z1408,Z1408⟩,⟨(R u109 Z2318 109),Z6072,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3046 u127 127),Z6775,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z750,Z4494,Z7531,Z750⟩,⟨(R u93 Z1581 93),(R Z5289 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),Z6248,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 Z3281 64),Z6907,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z4765 u14 14) u72 72) u78 78),Z7692,(R u93 Z1077 93)⟩,⟨Z1924,(R Z5605 u90 90),Z1924,Z1924⟩,⟨Z2749,Z6454,Z2749,Z2749⟩,⟨Z3589,(R Z7018 u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7066,(R u1 Z18 1)⟩,⟨Z1124,(R Z4809 u72 72),(R Z7749 u108 108),Z1124⟩,⟨Z1969,Z5702,Z1969,Z1969⟩,⟨Z2779,Z6498,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z239 65),Z3873,Z7227,(R u65 Z239 65)⟩,⟨(R (R Z1250 u72 72) u84 84),(R (R (R Z5089 u14 14) u78 78) u90 90),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨Z2187,Z5978,Z2187,Z2187⟩,⟨(R u113 Z2927 113),Z6692,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z512,(R (R Z4183 u14 14) u78 78),Z7375,Z512⟩,⟨(R (R (R Z1460 u76 76) u84 84) u90 90),(R (R Z5178 u14 14) u78 78),(R (R (R Z1460 u76 76) u84 84) u90 90),(R (R (R Z1460 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2360 109),Z6128,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3069 64),Z6818,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u20 Z894 20),Z4607,Z7570,(R u20 Z894 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5479,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2575,Z6352,Z2575,Z2575⟩,⟨Z3385,Z6947,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3708,Z7107,(R u1 Z36 1)⟩,⟨Z1147,(R (R Z4836 u72 72) u90 90),Z7805,Z1147⟩,⟨Z2001,Z5747,Z2001,Z2001⟩,⟨Z2817,Z6538,Z2817,Z2817⟩⟩,⟨⟨Z308,(R Z3994 u72 72),(R Z7265 u108 108),Z308⟩,⟨Z1328,(R (R Z5109 u14 14) u78 78),Z1328,Z1328⟩,⟨Z2235,Z6010,Z2235,Z2235⟩,⟨Z2973,Z6731,Z2973,Z2973⟩⟩,⟨⟨(R Z560 u76 76),Z4336,Z7498,(R Z560 u76 76)⟩,⟨(R u93 Z1491 93),Z5228,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2412 109),Z6164,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6836,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4662,Z7607,(R Z986 u84 84)⟩,⟨(R Z1787 u36 36),(R Z5519 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2614 113),Z6386,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,Z6974,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7145 u108 108),(R u65 Z71 65)⟩,⟨Z1184,(R Z4873 u72 72),Z1184,Z1184⟩,⟨(R Z2053 u36 36),(R Z5821 u103 103),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u64 Z2848 64),Z6584,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4044 u72 72),Z7310,(R Z352 u103 103)⟩,⟨Z1393,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z6050,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3009,(R Z6757 u108 108),Z3009,Z3009⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4422 u90 90),Z7516,(R (R u12 Z588 12) u16 16)⟩,⟨(R u93 Z1535 93),Z5256,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2507 113),(R Z6206 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u63 Z3266 63) 64),Z6890,(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R u20 Z1004 20),(R (R (R Z4751 u14 14) u72 72) u78 78),Z7658,(R u20 Z1004 20)⟩,⟨(R u100 Z1863 100),Z5566,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u49 Z2682 49),(R Z6424 u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3542,(R Z7002 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3816,Z7182,(R u65 Z118 65)⟩,⟨(R u20 Z1206 20),(R Z4899 u72 72),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z2133,Z5863,Z2133,Z2133⟩,⟨Z2872,(R Z6638 u108 108),Z2872,Z2872⟩⟩,⟨⟨Z406,(R (R (R Z4159 u14 14) u78 78) u103 103),Z7337,Z406⟩,⟨Z1412,(R (R Z5159 u14 14) u78 78),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z6078,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u127 127),Z6794,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨(R u80 Z759 80),Z4518,Z7535,(R u80 Z759 80)⟩,⟨(R u93 Z1593 93),Z5299,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2524 49),Z6258,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,Z6911,Z3317,Z3317⟩⟩,⟨⟨Z1091,(R (R Z4771 u72 72) u90 90),Z7699,Z1091⟩,⟨Z1940,(R Z5634 u90 90),Z1940,Z1940⟩,⟨Z2756,Z6462,Z2756,Z2756⟩,⟨Z3595,Z7029,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7085,(R u65 Z22 65)⟩,⟨Z1133,(R Z4815 u72 72),(R Z7776 u108 108),Z1133⟩,⟨Z1973,Z5723,Z1973,Z1973⟩,⟨Z2783,(R Z6508 u108 108),Z2783,Z2783⟩⟩,⟨⟨(R Z269 u14 14),Z3877,Z7234,(R Z269 u14 14)⟩,⟨(R u29 Z1255 29),(R (R (R Z5094 u14 14) u78 78) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z5986,Z2197,Z2197⟩,⟨(R u113 Z2939 113),Z6714,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z519 12),Z4198,Z7386,(R u12 Z519 12)⟩,⟨(R u29 Z1470 29),(R (R Z5183 u14 14) u78 78),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2382,Z6138,Z2382,Z2382⟩,⟨Z3080,Z6823,Z3080,Z3080⟩⟩,⟨⟨(R Z932 u84 84),Z4612,Z7575,(R Z932 u84 84)⟩,⟨(R Z1734 u36 36),(R Z5484 u103 103),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2579 49),Z6358,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3395,Z6951,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,Z7114,(R u1 Z42 1)⟩,⟨Z1155,(R Z4847 u72 72),(R Z7819 u108 108),Z1155⟩,⟨Z2032,(R Z5792 u103 103),Z2032,Z2032⟩,⟨(R Z2836 u103 103),Z6548,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z321,(R Z4013 u72 72),Z7269,Z321⟩,⟨Z1333,(R (R Z5113 u14 14) u78 78),Z1333,Z1333⟩,⟨(R Z2239 u108 108),Z6018,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2984,Z6736,Z2984,Z2984⟩⟩,⟨⟨Z564,Z4350,Z7503,Z564⟩,⟨(R u93 Z1495 93),Z5232,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u64 Z2452 64),Z6180,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3183 u61 61),(R Z6856 u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R u20 Z992 20),Z4668,Z7625,(R u20 Z992 20)⟩,⟨(R u100 Z1800 100),Z5535,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2626,Z6396,Z2626,Z2626⟩,⟨Z3505,Z6979,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R Z7152 u108 108),(R u1 Z90 1)⟩,⟨Z1192,(R (R Z4878 u72 72) u103 103),Z1192,Z1192⟩,⟨(R u100 Z2068 100),(R Z5832 u103 103),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2852,Z6596,Z2852,Z2852⟩⟩,⟨⟨Z359,(R (R Z4131 u14 14) u78 78),Z7314,Z359⟩,⟨Z1400,(R (R Z5135 u14 14) u78 78),Z1400,Z1400⟩,⟨(R u45 Z2303 45),Z6056,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3023,Z6765,Z3023,Z3023⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4442 u90 90),Z7520,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5279,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2511 113),Z6214,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z6895,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u20 Z1008 20),(R (R (R Z4756 u14 14) u72 72) u78 78),Z7663,(R u20 Z1008 20)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5578,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2719 113),Z6432,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3566,(R Z7009 u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3824,Z7203,(R u65 Z128 65)⟩,⟨(R u20 Z1212 20),(R (R (R Z5060 u14 14) u78 78) u90 90),(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2151,Z5954,Z2151,Z2151⟩,⟨Z2879,(R Z6648 u108 108),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4166 u14 14) u78 78),Z7345,(R u65 Z441 65)⟩,⟨(R u12 Z1416 12),(R (R Z5163 u14 14) u78 78),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2326 109),Z6086,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3054,(R Z6799 u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80),Z4537,Z7541,(R u80 (R (R (R Z825 u72 72) u76 76) u78 78) 80)⟩,⟨(R u80 Z1638 80),Z5310,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2530 49),Z6270,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3325,Z6918,Z3325,Z3325⟩⟩,⟨⟨Z1101,(R Z4777 u72 72),Z7707,Z1101⟩,⟨Z1946,(R Z5645 u90 90),Z1946,Z1946⟩,⟨Z2764,Z6470,Z2764,Z2764⟩,⟨Z3616,Z7042,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3683,Z7089,(R u65 Z26 65)⟩,⟨Z1137,(R Z4820 u72 72),Z7789,Z1137⟩,⟨Z1983,Z5732,Z1983,Z1983⟩,⟨Z2787,Z6516,Z2787,Z2787⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3884,Z7239,(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),(R (R Z5098 u14 14) u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,Z5994,Z2209,Z2209⟩,⟨Z2958,Z6719,Z2958,Z2958⟩⟩,⟨⟨Z538,Z4242,Z7490,Z538⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5188 u14 14) u78 78),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z6146,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6827,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u20 Z941 20),(R Z4625 u103 103),(R Z7581 u108 108),(R u20 Z941 20)⟩,⟨(R u100 Z1750 100),Z5495,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2590 49),Z6368,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3432,Z6955,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3729,(R Z7121 u108 108),(R u65 Z63 65)⟩,⟨Z1169,(R Z4854 u72 72),(R Z7830 u108 108),Z1169⟩,⟨Z2039,Z5803,Z2039,Z2039⟩,⟨Z2840,Z6560,Z2840,Z2840⟩⟩,⟨⟨Z325,(R (R Z4020 u72 72) u103 103),Z7278,Z325⟩,⟨Z1381,(R (R (R (R Z5119 u14 14) u78 78) u90 90) u103 103),Z1381,Z1381⟩,⟨(R u12 Z2246 12),Z6030,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2994 u90 90),Z6742,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4370 u90 90),Z7507,(R u12 Z573 12)⟩,⟨(R u93 Z1499 93),(R Z5244 u90 90),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6190,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3207 u128 128),(R Z6863 u108 108),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u20 Z996 20),Z4694,Z7637,(R u20 Z996 20)⟩,⟨(R u100 Z1847 100),Z5552,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u100 Z2660 100),Z6406,(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3527,Z6986,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3767,Z7159,(R u1 Z100 1)⟩,⟨Z1196,(R Z4885 u72 72),Z1196,Z1196⟩,⟨(R u45 Z2084 45),Z5840,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2856,Z6612,Z2856,Z2856⟩⟩,⟨⟨Z366,(R (R Z4142 u14 14) u78 78),Z7318,Z366⟩,⟨Z1404,(R (R Z5141 u14 14) u78 78),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6064,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3034,Z6771,Z3034,Z3034⟩⟩,⟨⟨(R Z745 u16 16),(R Z4458 u90 90),Z7525,(R Z745 u16 16)⟩,⟨(R u29 Z1567 29),(R Z5285 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2515 113),Z6238,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z6903,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z1042,(R (R (R Z4761 u14 14) u72 72) u78 78),Z7673,Z1042⟩,⟨(R u109 Z1905 109),(R (R Z5590 u90 90) u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,Z6444,Z2734,Z2734⟩,⟨Z3574,Z7013,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z141,Z3848,Z7207,Z141⟩,⟨Z1217,(R (R (R Z5065 u14 14) u78 78) u103 103),Z1217,Z1217⟩,⟨Z2158,Z5962,Z2158,Z2158⟩,⟨(R Z2888 u128 128),Z6660,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z455,(R (R Z4172 u14 14) u78 78),Z7349,Z455⟩,⟨(R u20 Z1424 20),(R (R (R Z5168 u14 14) u78 78) u103 103),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2331 45),Z6108,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3060,Z6806,Z3060,Z3060⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4591 u103 103),(R Z7546 u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1649 80),Z5426,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2551 113),Z6278,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3335,Z6923,Z3335,Z3335⟩⟩,⟨⟨Z1111,(R Z4782 u72 72),(R Z7714 u108 108),Z1111⟩,⟨Z1956,Z5674,Z1956,Z1956⟩,⟨Z2771,Z6478,Z2771,Z2771⟩,⟨Z3633,Z7050,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,Z7060,(R u1 Z6 1)⟩,⟨Z1119,(R Z4806 u72 72),Z7727,Z1119⟩,⟨Z1966,Z5695,Z1966,Z1966⟩,⟨Z2776,Z6488,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z221 65),Z3861,Z7212,(R u65 Z221 65)⟩,⟨Z1236,(R (R Z5070 u14 14) u78 78),Z1236,Z1236⟩,⟨(R Z2184 u108 108),Z5974,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z2893,Z6680,Z2893,Z2893⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R (R Z4179 u14 14) u78 78),(R Z7370 u108 108),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u20 (R u12 Z1430 12) 20),(R (R Z5174 u14 14) u78 78),(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R u109 Z2356 109),Z6122,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3066,Z6812,Z3066,Z3066⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4600,Z7559,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5474,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2556 113),Z6288,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3375,Z6928,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,Z7095,(R u65 Z31 65)⟩,⟨Z1144,(R (R Z4831 u72 72) u90 90),(R Z7801 u108 108),Z1144⟩,⟨Z1998,Z5740,Z1998,Z1998⟩,⟨(R u63 Z2804 63),Z6526,(R u63 Z2804 63),(R u63 Z2804 63)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R (R Z3979 u14 14) u72 72) u78 78),Z7245,(R (R Z299 u72 72) u78 78)⟩,⟨Z1323,(R (R Z5106 u14 14) u78 78),Z1323,Z1323⟩,⟨Z2215,(R Z6004 u108 108),Z2215,Z2215⟩,⟨Z2969,Z6725,Z2969,Z2969⟩⟩,⟨⟨Z557,Z4322,Z7495,Z557⟩,⟨(R u93 Z1488 93),Z5220,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2397 45),Z6156,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6833,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R Z983 u84 84),Z4652,Z7599,(R Z983 u84 84)⟩,⟨Z1763,(R Z5509 u90 90),Z1763,Z1763⟩,⟨(R u113 Z2605 113),Z6380,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,(R Z6964 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,Z7137,(R u65 Z68 65)⟩,⟨Z1180,(R Z4870 u72 72),Z7846,Z1180⟩,⟨Z2050,Z5811,Z2050,Z2050⟩,⟨(R u64 Z2845 64),Z6578,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4036 u72 72),Z7307,(R (R Z349 u72 72) u103 103)⟩,⟨Z1390,(R (R (R Z5124 u14 14) u78 78) u90 90),Z1390,Z1390⟩,⟨(R u12 Z2258 12),Z6038,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2999,Z6752,Z2999,Z2999⟩⟩,⟨⟨(R u12 Z581 12),Z4410,Z7513,(R u12 Z581 12)⟩,⟨(R u29 Z1509 29),Z5252,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2499 49),Z6200,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u63 Z3229 63),Z6887,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u20 Z1001 20),Z4714,(R Z7645 u108 108),(R u20 Z1001 20)⟩,⟨(R u100 Z1856 100),(R Z5562 u103 103),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u100 Z2671 100),Z6416,(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3538,(R Z6994 u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3799,Z7179,(R u65 Z115 65)⟩,⟨Z1201,(R Z4895 u72 72),Z1201,Z1201⟩,⟨(R u109 Z2121 109),Z5853,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z6632 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4155 u14 14) u78 78),Z7334,(R Z377 u16 16)⟩,⟨Z1409,(R (R Z5146 u14 14) u78 78),Z1409,Z1409⟩,⟨(R u109 Z2319 109),(R Z6073 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3047 u127 127),Z6776,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u80 Z755 80),Z4498,(R Z7532 u108 108),(R u80 Z755 80)⟩,⟨(R u93 Z1582 93),(R Z5290 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),Z6250,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3282 64),Z6908,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨(R u93 Z1082 93),(R (R (R Z4766 u14 14) u72 72) u78 78),Z7695,(R u93 Z1082 93)⟩,⟨Z1930,(R Z5606 u90 90),Z1930,Z1930⟩,⟨Z2750,Z6456,Z2750,Z2750⟩,⟨Z3591,(R Z7020 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,Z7082,(R u65 Z19 65)⟩,⟨Z1125,(R Z4810 u72 72),Z7761,Z1125⟩,⟨Z1970,(R Z5717 u103 103),Z1970,Z1970⟩,⟨Z2780,Z6500,Z2780,Z2780⟩⟩,⟨⟨Z244,Z3874,Z7229,Z244⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z5090 u14 14) u78 78),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2188 u108 108),Z5980,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u113 Z2928 113),Z6696,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z513 12),(R (R Z4184 u14 14) u78 78),(R Z7377 u108 108),(R u12 Z513 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R Z5179 u14 14) u78 78),(R (R (R Z1463 u76 76) u84 84) u90 90),(R (R (R Z1463 u76 76) u84 84) u90 90)⟩,⟨(R u109 Z2361 109),Z6130,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3070 64),Z6820,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z928,Z4608,(R Z7571 u108 108),Z928⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5481 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2576 49),Z6353,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3392,Z6948,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,Z7109,(R u1 Z39 1)⟩,⟨Z1148,(R (R Z4841 u72 72) u103 103),Z7808,Z1148⟩,⟨Z2002,Z5748,Z2002,Z2002⟩,⟨Z2820,Z6540,Z2820,Z2820⟩⟩,⟨⟨Z309,(R (R Z3998 u72 72) u90 90),Z7266,Z309⟩,⟨Z1329,(R (R Z5110 u14 14) u78 78),Z1329,Z1329⟩,⟨(R Z2236 u108 108),Z6012,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2975,Z6732,Z2975,Z2975⟩⟩,⟨⟨(R Z561 u76 76),(R Z4338 u103 103),Z7499,(R Z561 u76 76)⟩,⟨(R u93 Z1492 93),Z5229,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2421 109),Z6170,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3158,Z6837,Z3158,Z3158⟩⟩,⟨⟨Z988,Z4663,(R Z7612 u108 108),Z988⟩,⟨(R Z1788 u36 36),(R Z5524 u103 103),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2615 113),Z6388,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R Z6975 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3759,Z7146,Z87⟩,⟨Z1186,(R Z4874 u72 72),Z1186,Z1186⟩,⟨(R Z2055 u36 36),(R Z5823 u103 103),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u64 Z2849 64),Z6586,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z354,(R (R Z4122 u14 14) u78 78),Z7311,Z354⟩,⟨Z1394,(R (R Z5131 u14 14) u78 78),Z1394,Z1394⟩,⟨(R u45 Z2299 45),Z6052,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u63 Z3011 63),Z6759,(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4426 u90 90),Z7517,(R (R u12 Z590 12) u16 16)⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨(R u113 Z2508 113),(R Z6208 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z6892,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u20 Z1005 20),(R (R (R Z4753 u14 14) u72 72) u78 78),(R Z7660 u108 108),(R u20 Z1005 20)⟩,⟨(R (R u100 Z1865 100) u108 108),Z5570,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨(R u113 Z2708 113),Z6426,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3543,Z7003,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,Z7183,(R u65 Z125 65)⟩,⟨(R u20 Z1207 20),(R Z4901 u72 72),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z2136,Z5866,Z2136,Z2136⟩,⟨Z2873,(R Z6640 u108 108),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4162 u14 14) u78 78),Z7341,(R u1 Z408 1)⟩,⟨Z1413,(R (R Z5160 u14 14) u78 78),Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z6080,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3051 u127 127),Z6795,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z776,Z4519,Z7537,Z776⟩,⟨Z1606,Z5300,Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z6264,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3318,Z6912,Z3318,Z3318⟩⟩,⟨⟨Z1095,(R Z4772 u72 72),Z7703,Z1095⟩,⟨Z1941,(R Z5636 u90 90),Z1941,Z1941⟩,⟨Z2757,Z6464,Z2757,Z2757⟩,⟨Z3596,Z7037,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7086,(R u65 Z23 65)⟩,⟨Z1134,(R Z4817 u72 72),(R Z7778 u108 108),Z1134⟩,⟨Z1974,(R Z5727 u103 103),Z1974,Z1974⟩,⟨Z2784,Z6510,Z2784,Z2784⟩⟩,⟨⟨Z270,Z3880,Z7235,Z270⟩,⟨(R u29 Z1267 29),(R (R Z5095 u14 14) u78 78),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2198,Z5988,Z2198,Z2198⟩,⟨Z2942,Z6715,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z522 12),(R Z4202 u90 90),Z7390,(R u12 Z522 12)⟩,⟨(R u29 Z1473 29),(R (R Z5184 u14 14) u78 78),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2383 45),Z6140,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3082,Z6824,Z3082,Z3082⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z4614,Z7578,(R (R Z933 u84 84) u90 90)⟩,⟨(R Z1735 u36 36),(R Z5485 u103 103),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2587 49),Z6360,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3397,(R Z6952 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,Z7115,(R u1 Z44 1)⟩,⟨Z1158,(R Z4850 u72 72),(R Z7820 u108 108),Z1158⟩,⟨Z2033,(R Z5794 u103 103),Z2033,Z2033⟩,⟨(R (R Z2837 u103 103) u127 127),Z6550,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z322,(R Z4014 u72 72),Z7270,Z322⟩,⟨Z1360,(R (R (R Z5115 u14 14) u78 78) u90 90),Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6020,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2986,Z6737,Z2986,Z2986⟩⟩,⟨⟨(R u12 Z567 12),Z4354,Z7504,(R u12 Z567 12)⟩,⟨(R u93 Z1496 93),Z5233,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R Z2457 u16 16),Z6182,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3202,Z6857,Z3202,Z3202⟩⟩,⟨⟨(R u20 Z993 20),Z4679,Z7630,(R u20 Z993 20)⟩,⟨(R u100 Z1801 100),Z5538,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2628,Z6402,Z2628,Z2628⟩,⟨Z3506,Z6982,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R Z7154 u108 108),(R u1 Z91 1)⟩,⟨Z1193,(R (R Z4879 u72 72) u103 103),Z1193,Z1193⟩,⟨Z2070,(R Z5833 u103 103),Z2070,Z2070⟩,⟨Z2853,(R Z6604 u108 108),Z2853,Z2853⟩⟩,⟨⟨Z360,(R (R Z4132 u14 14) u78 78),Z7315,Z360⟩,⟨Z1401,(R (R Z5136 u14 14) u78 78),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3028,Z6767,Z3028,Z3028⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4446 u90 90),Z7522,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5281,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z6216,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 (R u63 Z3271 63) 64),Z6897,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u20 Z1009 20),(R (R (R Z4757 u14 14) u72 72) u78 78),(R Z7667 u108 108),(R u20 Z1009 20)⟩,⟨(R (R u100 Z1869 100) u108 108),Z5579,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨(R u113 Z2720 113),Z6434,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3568,Z7010,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,Z7204,(R u65 Z129 65)⟩,⟨(R u20 Z1213 20),(R (R Z5061 u14 14) u78 78),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2152,Z5956,Z2152,Z2152⟩,⟨Z2882,Z6654,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4167 u14 14) u78 78),(R Z7346 u108 108),(R u65 Z446 65)⟩,⟨Z1417,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1417,Z1417⟩,⟨(R u109 Z2328 109),Z6088,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3055,Z6800,Z3055,Z3055⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),Z4538,Z7542,(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u80 Z1640 80),Z5420,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2532 49),Z6272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3326,Z6919,Z3326,Z3326⟩⟩,⟨⟨Z1102,(R Z4778 u72 72),Z7709,Z1102⟩,⟨Z1948,Z5657,Z1948,Z1948⟩,⟨Z2768,Z6472,Z2768,Z2768⟩,⟨Z3619,Z7045,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3684,Z7090,(R u65 Z27 65)⟩,⟨Z1139,(R Z4822 u72 72),(R Z7797 u108 108),Z1139⟩,⟨Z1984,Z5734,Z1984,Z1984⟩,⟨(R u63 Z2795 63),Z6518,(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3885,Z7240,(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1304 u90 90),(R (R Z5099 u14 14) u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2211,Z5996,Z2211,Z2211⟩,⟨Z2959,Z6720,Z2959,Z2959⟩⟩,⟨⟨Z550,Z4246,Z7491,Z550⟩,⟨(R u93 Z1484 93),(R (R Z5190 u14 14) u78 78),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),Z6148,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3100 u128 128),Z6829,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z962,(R Z4627 u103 103),Z7582,Z962⟩,⟨(R u100 Z1751 100),Z5499,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u49 Z2591 49),Z6370,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3433,Z6956,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,Z7122,(R u65 Z64 65)⟩,⟨Z1170,(R Z4856 u72 72),Z7833,Z1170⟩,⟨Z2040,Z5805,Z2040,Z2040⟩,⟨Z2841,Z6564,Z2841,Z2841⟩⟩,⟨⟨Z340,(R Z4024 u72 72),Z7279,Z340⟩,⟨Z1382,(R (R (R Z5120 u14 14) u78 78) u90 90),Z1382,Z1382⟩,⟨(R u12 Z2249 12),Z6032,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2995 u90 90),Z6744,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u12 Z574 12),Z4374,Z7508,(R u12 Z574 12)⟩,⟨(R u29 Z1501 29),(R Z5245 u90 90),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6192,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3208 u128 128),(R Z6865 u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z997 20),Z4696,Z7638,(R u20 Z997 20)⟩,⟨(R u100 Z1848 100),Z5555,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u100 Z2662 100),Z6408,(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3528,Z6987,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3773,Z7165,(R u1 Z101 1)⟩,⟨Z1197,(R Z4886 u72 72),Z1197,Z1197⟩,⟨(R u45 Z2095 45),Z5841,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2857 64),Z6616,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z369,(R (R Z4143 u14 14) u78 78),Z7321,Z369⟩,⟨Z1405,(R (R Z5142 u14 14) u78 78),Z1405,Z1405⟩,⟨(R u109 Z2315 109),Z6066,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3035,(R Z6772 u108 108),Z3035,Z3035⟩⟩,⟨⟨(R Z746 u16 16),(R Z4462 u90 90),Z7526,(R Z746 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5286 u103 103),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2516 113),Z6242,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3275 64),Z6904,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R (R Z4762 u14 14) u72 72) u78 78),Z7674,(R u29 Z1044 29)⟩,⟨(R u109 Z1906 109),(R Z5593 u90 90),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6449,Z2742,Z2742⟩,⟨Z3575,Z7014,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3850,(R Z7208 u108 108),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u20 Z1218 20),(R (R Z5066 u14 14) u78 78),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2159,Z5964,Z2159,Z2159⟩,⟨Z2889,Z6664,Z2889,Z2889⟩⟩,⟨⟨Z459,(R (R Z4174 u14 14) u78 78),Z7351,Z459⟩,⟨(R u12 Z1425 12),(R (R (R Z5169 u14 14) u78 78) u103 103),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),Z6114,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3062,Z6807,Z3062,Z3062⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4592 u103 103),(R Z7547 u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1654 u128 128),(R Z5456 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2552 113),Z6280,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩,⟨⟨Z1114,(R Z4799 u72 72),(R Z7716 u108 108),Z1114⟩,⟨Z1957,(R Z5680 u103 103),Z1957,Z1957⟩,⟨Z2772,Z6480,Z2772,Z2772⟩,⟨Z3635,Z7054,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7061 u108 108),(R u1 Z8 1)⟩,⟨Z1121,(R Z4807 u72 72),Z7728,Z1121⟩,⟨Z1967,Z5698,Z1967,Z1967⟩,⟨Z2777,Z6494,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z232 65),Z3866,Z7213,(R u65 Z232 65)⟩,⟨Z1242,(R (R Z5071 u14 14) u78 78),Z1242,Z1242⟩,⟨(R Z2185 u108 108),Z5976,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u49 Z2895 49),Z6682,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4180 u14 14) u78 78),Z7371,(R (R Z509 u76 76) u90 90)⟩,⟨(R u20 (R u12 Z1433 12) 20),(R (R Z5175 u14 14) u78 78),(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u109 Z2357 109),Z6124,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,Z6813,Z3067,Z3067⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4604,Z7564,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2557 113),Z6349,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3382,Z6930,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3694,Z7096,(R u65 Z34 65)⟩,⟨Z1145,(R (R Z4833 u72 72) u90 90),Z7803,Z1145⟩,⟨Z1999,Z5744,Z1999,Z1999⟩,⟨(R u63 Z2807 63),Z6534,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z300,(R (R (R Z3980 u14 14) u72 72) u78 78),Z7249,Z300⟩,⟨Z1324,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1324,Z1324⟩,⟨Z2229,Z6006,Z2229,Z2229⟩,⟨Z2970,Z6726,Z2970,Z2970⟩⟩,⟨⟨Z558,Z4326,Z7496,Z558⟩,⟨(R u93 Z1489 93),Z5226,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6160,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6834,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z984 u84 84),Z4654,(R Z7605 u108 108),(R Z984 u84 84)⟩,⟨Z1765,(R (R Z5513 u90 90) u103 103),Z1765,Z1765⟩,⟨(R u113 Z2612 113),Z6382,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,Z6971,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3741,(R Z7138 u108 108),(R u65 Z69 65)⟩,⟨Z1181,(R Z4871 u72 72),Z1181,Z1181⟩,⟨(R Z2051 u36 36),Z5812,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2846,Z6580,Z2846,Z2846⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4038 u72 72),Z7308,(R (R Z350 u72 72) u103 103)⟩,⟨Z1391,(R (R (R Z5125 u14 14) u78 78) u90 90),Z1391,Z1391⟩,⟨(R u12 Z2261 12),Z6046,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3005 63),Z6753,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R u12 Z585 12),Z4414,Z7514,(R u12 Z585 12)⟩,⟨(R u93 Z1528 93),Z5254,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2505 49),Z6204,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u63 (R Z3237 u61 61) 63),Z6888,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u20 Z1002 20),Z4722,Z7652,(R u20 Z1002 20)⟩,⟨(R u100 Z1857 100),(R Z5563 u103 103),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2676 u84 84),Z6420,(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3539,Z6995,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,Z7180,(R u65 Z116 65)⟩,⟨(R u20 Z1202 20),(R Z4896 u72 72),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u109 Z2122 109),Z5854,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z6634 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4156 u14 14) u78 78),Z7335,(R Z378 u16 16)⟩,⟨Z1410,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1410,Z1410⟩,⟨(R u109 Z2320 109),(R Z6074 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3048 u127 127),Z6777,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R u80 Z756 80),Z4502,Z7533,(R u80 Z756 80)⟩,⟨(R u93 Z1590 93),Z5295,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,Z6254,Z2522,Z2522⟩,⟨(R u64 Z3284 64),Z6909,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4769 u72 72),Z7697,(R u93 Z1083 93)⟩,⟨Z1936,(R Z5621 u90 90),Z1936,Z1936⟩,⟨Z2754,Z6458,Z2754,Z2754⟩,⟨Z3593,Z7024,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3672,Z7083,(R u65 Z20 65)⟩,⟨Z1128,(R Z4811 u72 72),(R Z7769 u108 108),Z1128⟩,⟨Z1971,Z5720,Z1971,Z1971⟩,⟨Z2781,Z6504,Z2781,Z2781⟩⟩,⟨⟨Z247,Z3875,Z7230,Z247⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5091 u14 14) u78 78),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2189,Z5982,Z2189,Z2189⟩,⟨(R u113 Z2933 113),Z6704,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u12 Z516 12),Z4194,(R Z7381 u108 108),(R u12 Z516 12)⟩,⟨(R (R Z1464 u76 76) u84 84),(R (R Z5180 u14 14) u78 78),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u109 Z2363 109),Z6132,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3071 64),Z6821,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z4610,Z7572,(R (R Z930 u84 84) u90 90)⟩,⟨Z1712,(R Z5482 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2577 49),Z6354,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3393,Z6949,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,(R Z7111 u108 108),(R u1 Z40 1)⟩,⟨Z1149,(R Z4845 u72 72),Z7810,Z1149⟩,⟨Z2003,Z5750,Z2003,Z2003⟩,⟨(R (R Z2834 u103 103) u127 127),(R Z6544 u108 108),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z310,(R Z4002 u72 72),Z7267,Z310⟩,⟨Z1330,(R (R Z5111 u14 14) u78 78),Z1330,Z1330⟩,⟨(R Z2237 u108 108),Z6014,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2978,Z6734,Z2978,Z2978⟩⟩,⟨⟨(R Z562 u76 76),(R Z4340 u103 103),Z7501,(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),Z5230,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z6172,Z2435,Z2435⟩,⟨(R u64 Z3169 64),Z6840,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u20 Z990 20),Z4664,Z7618,(R u20 Z990 20)⟩,⟨(R Z1789 u36 36),Z5526,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2616 113),Z6392,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3498,Z6976,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3760,Z7148,Z88⟩,⟨Z1187,(R (R Z4876 u72 72) u103 103),Z1187,Z1187⟩,⟨(R Z2056 u36 36),(R Z5824 u103 103),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2850,Z6588,Z2850,Z2850⟩⟩,⟨⟨Z356,(R (R Z4123 u14 14) u78 78),Z7312,Z356⟩,⟨Z1395,(R (R Z5132 u14 14) u78 78),Z1395,Z1395⟩,⟨(R u45 Z2301 45),Z6053,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u63 Z3016 63),Z6760,(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4434 u90 90),Z7518,(R (R u12 Z591 12) u16 16)⟩,⟨(R u29 Z1554 29),Z5264,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2509 113),Z6210,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z6893,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u20 Z1006 20),(R (R (R Z4754 u14 14) u72 72) u78 78),Z7661,(R u20 Z1006 20)⟩,⟨(R (R u100 Z1866 100) u108 108),Z5573,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R u113 Z2713 113),Z6428,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3563,Z7005,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3821,Z7186,(R u65 Z126 65)⟩,⟨(R u20 Z1208 20),(R (R Z5058 u14 14) u78 78),(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨Z2138,Z5869,Z2138,Z2138⟩,⟨Z2876,(R Z6644 u108 108),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4163 u14 14) u78 78),Z7343,(R u65 Z434 65)⟩,⟨Z1414,(R (R Z5161 u14 14) u78 78),Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z6082,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3052,Z6796,Z3052,Z3052⟩⟩,⟨⟨(R u80 Z813 80),(R Z4522 u103 103),(R Z7539 u108 108),(R u80 Z813 80)⟩,⟨(R u64 Z1624 64),Z5307,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u49 Z2527 49),(R Z6266 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3319,Z6913,Z3319,Z3319⟩⟩,⟨⟨Z1096,(R Z4775 u72 72),(R Z7705 u108 108),Z1096⟩,⟨Z1943,(R Z5643 u90 90),Z1943,Z1943⟩,⟨Z2762,(R Z6466 u108 108),Z2762,Z2762⟩,⟨Z3613,Z7039,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3679,Z7087,(R u65 Z24 65)⟩,⟨Z1135,(R (R Z4818 u72 72) u103 103),(R Z7780 u108 108),Z1135⟩,⟨Z1975,(R Z5728 u103 103),Z1975,Z1975⟩,⟨Z2785,Z6512,Z2785,Z2785⟩⟩,⟨⟨Z283,Z3881,Z7236,Z283⟩,⟨(R u93 Z1292 93),(R (R Z5096 u14 14) u78 78),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2199,Z5990,Z2199,Z2199⟩,⟨Z2946,Z6717,Z2946,Z2946⟩⟩,⟨⟨Z524,Z4206,Z7393,Z524⟩,⟨(R u29 Z1477 29),(R (R Z5185 u14 14) u78 78),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),(R Z6142 u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,Z6825,Z3087,Z3087⟩⟩,⟨⟨(R Z934 u90 90),Z4616,Z7579,(R Z934 u90 90)⟩,⟨(R Z1736 u36 36),(R Z5486 u103 103),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2588 49),Z6362,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3399,Z6953,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3726,Z7116,(R u1 Z45 1)⟩,⟨Z1164,(R (R Z4851 u72 72) u103 103),(R Z7821 u108 108),Z1164⟩,⟨Z2034,Z5799,Z2034,Z2034⟩,⟨(R (R Z2838 u103 103) u127 127),Z6552,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z323,(R Z4015 u72 72),(R Z7274 u108 108),Z323⟩,⟨Z1368,(R (R (R Z5116 u14 14) u78 78) u90 90),Z1368,Z1368⟩,⟨Z2241,Z6022,Z2241,Z2241⟩,⟨Z2989,Z6740,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z568 12),Z4358,(R Z7505 u108 108),(R u12 Z568 12)⟩,⟨(R u93 Z1497 93),(R Z5240 u90 90),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),Z6186,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R Z3205 u128 128),Z6858,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u20 Z994 20),Z4682,Z7635,(R u20 Z994 20)⟩,⟨(R Z1817 u103 103),Z5539,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2649 u36 36),Z6404,(R Z2649 u36 36),(R Z2649 u36 36)⟩,⟨Z3509,Z6984,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R Z7155 u108 108),(R u1 Z92 1)⟩,⟨Z1194,(R (R Z4880 u72 72) u103 103),Z1194,Z1194⟩,⟨(R u100 Z2073 100),(R Z5835 u103 103),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u64 Z2854 64),Z6608,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z363,(R (R Z4134 u14 14) u78 78),Z7316,Z363⟩,⟨Z1402,(R (R Z5139 u14 14) u78 78),Z1402,Z1402⟩,⟨(R (R u45 Z2312 45) u61 61),Z6060,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3029,Z6768,Z3029,Z3029⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4450 u90 90),Z7523,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z5282,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2513 113),Z6220,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 (R u63 Z3272 63) 64),Z6898,(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨(R u20 Z1010 20),(R (R (R Z4759 u14 14) u72 72) u78 78),(R Z7669 u108 108),(R u20 Z1010 20)⟩,⟨(R (R u100 Z1870 100) u108 108),Z5581,(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨(R u113 Z2726 113),Z6436,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3570,Z7011,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3843,Z7205,(R u65 Z130 65)⟩,⟨(R u20 Z1214 20),(R (R Z5062 u14 14) u78 78),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨Z2156,Z5958,Z2156,Z2156⟩,⟨Z2885,Z6656,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4170 u14 14) u78 78),Z7347,(R u65 Z447 65)⟩,⟨(R u12 Z1419 12),(R (R (R Z5166 u14 14) u78 78) u103 103),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2329,Z6102,Z2329,Z2329⟩,⟨(R u64 Z3057 64),Z6801,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4542,Z7543,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u80 Z1644 80),(R Z5423 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2549 113),Z6274,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3327,Z6920,Z3327,Z3327⟩⟩,⟨⟨Z1107,(R Z4780 u72 72),Z7710,Z1107⟩,⟨Z1949,Z5658,Z1949,Z1949⟩,⟨Z2769,Z6474,Z2769,Z2769⟩,⟨Z3620,(R Z7046 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3688,Z7091,(R u65 Z28 65)⟩,⟨Z1140,(R Z4823 u72 72),(R Z7798 u108 108),Z1140⟩,⟨Z1987,Z5735,Z1987,Z1987⟩,⟨(R u63 Z2796 63),Z6520,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨(R Z296 u72 72),Z3886,(R Z7241 u108 108),(R Z296 u72 72)⟩,⟨Z1315,(R (R Z5100 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2212,Z5998,Z2212,Z2212⟩,⟨Z2962,Z6721,Z2962,Z2962⟩⟩,⟨⟨Z551,Z4314,Z7492,Z551⟩,⟨(R u93 Z1485 93),Z5213,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6150,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨(R (R Z3101 u108 108) u128 128),Z6830,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z979,(R Z4636 u103 103),Z7583,Z979⟩,⟨(R u100 Z1752 100),Z5501,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2602 113),Z6372,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3434,Z6957,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,Z7124,(R u65 Z65 65)⟩,⟨Z1172,(R Z4857 u72 72),Z7835,Z1172⟩,⟨Z2044,Z5807,Z2044,Z2044⟩,⟨(R u64 Z2842 64),Z6572,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z343,(R Z4030 u72 72),Z7285,Z343⟩,⟨Z1383,(R (R (R Z5121 u14 14) u78 78) u90 90),Z1383,Z1383⟩,⟨(R u12 Z2252 12),Z6033,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2996 u90 90),Z6748,(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u12 Z575 12),Z4388,Z7509,(R u12 Z575 12)⟩,⟨(R u29 Z1502 29),Z5249,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2491 49),Z6194,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3209,Z6869,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z998 20),Z4698,Z7639,(R u20 Z998 20)⟩,⟨(R u100 Z1850 100),(R Z5559 u103 103),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2665,Z6410,Z2665,Z2665⟩,⟨Z3530,Z6988,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3793,Z7174,(R u1 Z102 1)⟩,⟨Z1198,(R Z4887 u72 72),Z1198,Z1198⟩,⟨(R u109 Z2110 109),Z5847,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 Z2858 64),Z6620,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z372,(R (R Z4146 u14 14) u78 78),Z7326,Z372⟩,⟨Z1406,(R (R Z5143 u14 14) u78 78),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z6068,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3041,Z6773,Z3041,Z3041⟩⟩,⟨⟨(R Z747 u16 16),Z4490,Z7527,(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5287 u103 103),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2517 113),Z6244,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3277 64),Z6905,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z4763 u14 14) u72 72) u78 78),Z7680,(R u93 Z1070 93)⟩,⟨(R u109 Z1917 109),(R (R Z5600 u90 90) u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2743,Z6450,Z2743,Z2743⟩,⟨Z3577,(R Z7016 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3854,Z7209,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u20 Z1220 20),(R (R Z5067 u14 14) u78 78),(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2180,Z5965,Z2180,Z2180⟩,⟨(R Z2890 u128 128),Z6668,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4175 u14 14) u78 78),Z7353,(R u12 Z475 12)⟩,⟨(R u20 (R u12 Z1427 12) 20),(R (R (R Z5170 u14 14) u78 78) u103 103),(R u20 (R u12 Z1427 12) 20),(R u20 (R u12 Z1427 12) 20)⟩,⟨(R u45 Z2334 45),Z6116,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3063 64),Z6808,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4593,(R Z7548 u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5459,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2553 113),Z6282,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3339,(R Z6925 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z1116,(R Z4802 u72 72),Z7718,Z1116⟩,⟨Z1960,(R Z5681 u103 103),Z1960,Z1960⟩,⟨Z2773,Z6482,Z2773,Z2773⟩,⟨Z3637,Z7056,Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34439 ok34439)
